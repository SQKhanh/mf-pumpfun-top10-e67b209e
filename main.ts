import {
  runBot,
  LAMPORTS_PER_SOL,
  BPS,
  type BotState,
  type Batch,
  type OrderInput,
  type Curve,
  type Mark,
  type Fill,
} from './vendor/makefun-bot.ts';

interface RecentTrade {
  slot: number;
  user: string;
  signedQuote: bigint;
  isBuy: boolean;
}

interface CoinTelemetry {
  mint: string;
  createSlot: number;
  creator: string;
  vq: bigint;
  vt: bigint;
  rq: bigint;
  rt: bigint;
  peakRq: bigint;
  lastSlot: number;
  protoBps: bigint;
  creatorBps: bigint;
  slot0Net: bigint;
  s1to3Net: bigint;
  sellCount: number;
  sellVol: bigint;
  balances: Map<string, bigint>;
  totalHeld: bigint;
  recentTrades: RecentTrade[];
  complete: boolean;
  pruned: boolean;
}

interface PositionState {
  mint: string;
  entrySlot: number;
  peakSlot: number;
  lastBuySlot: number;
  buyFills: number;
  boughtLamports: bigint;
  peakNetValue: bigint;
  peakUnitVal: bigint;
  peakRq: bigint;
  harvest48Done: boolean;
  harvest68Done: boolean;
  harvest77Done: boolean;
  isPacing: boolean;
  reentries: number;
}

interface PendingMeta {
  mint: string;
  side: 'buy' | 'sell';
  kind: 'entry' | 'pyramid' | 'reentry' | 'harvest1' | 'harvest2' | 'harvest3' | 'exit' | 'pacing';
  spendLamports: bigint;
  tokens: bigint;
}

interface ClosedSummary {
  closedSlot: number;
  peakRq: bigint;
  wasGradeA: boolean;
  reentries: number;
}

const MIN_ROUND_TRIP_BUY = 10_000_000n;
const SOL_2 = 2n * LAMPORTS_PER_SOL;
const SOL_2_5 = 2_500_000_000n;
const SOL_4_8 = 4_800_000_000n;
const SOL_16 = 16n * LAMPORTS_PER_SOL;
const SOL_22 = 22n * LAMPORTS_PER_SOL;
const SOL_24 = 24n * LAMPORTS_PER_SOL;
const SOL_28 = 28n * LAMPORTS_PER_SOL;
const SOL_30 = 30n * LAMPORTS_PER_SOL;
const SOL_32 = 32n * LAMPORTS_PER_SOL;
const SOL_35 = 35n * LAMPORTS_PER_SOL;
const SOL_36 = 36n * LAMPORTS_PER_SOL;
const SOL_43 = 43n * LAMPORTS_PER_SOL;
const SOL_48 = 48n * LAMPORTS_PER_SOL;
const SOL_52 = 52n * LAMPORTS_PER_SOL;
const SOL_54 = 54n * LAMPORTS_PER_SOL;
const SOL_55 = 55n * LAMPORTS_PER_SOL;
const SOL_60 = 60n * LAMPORTS_PER_SOL;
const SOL_70 = 70n * LAMPORTS_PER_SOL;
const MAX_SNIPER_E3 = 900_000_000n;
const MIN_S13_NET = -1_900_000_000n;
const MIN_NET10_ENTRY = 1_500_000_000n;
const MIN_NET10_ACCUM = 200_000_000n;
const BUY_SLIPPAGE_BPS = 4500;
const PACING_SLIPPAGE_BPS = 8000;
const SELL_SLIPPAGE_BPS = 10000;

function ceilDiv(a: bigint, b: bigint): bigint {
  return (a + b - 1n) / b;
}

function cmpStr(a: string, b: string): number {
  return a < b ? -1 : a > b ? 1 : 0;
}

function quoteBuyTokens(
  spendable: bigint,
  vq: bigint,
  vt: bigint,
  rt: bigint,
  protoBps: bigint,
  creatorBps: bigint,
): bigint {
  if (spendable <= 0n || rt <= 0n || vt <= 0n) return 0n;
  const net0 = (spendable * BPS) / (BPS + protoBps + creatorBps);
  const fee = ceilDiv(net0 * protoBps, BPS);
  const cf = ceilDiv(net0 * creatorBps, BPS);
  const total = net0 + fee + cf;
  const over = total > spendable ? total - spendable : 0n;
  const q = net0 - over;
  if (q <= 1n) return 0n;
  const t = ((q - 1n) * vt) / (vq + q - 1n);
  return t > rt ? rt : t;
}

function quoteSellNet(
  tokens: bigint,
  vq: bigint,
  vt: bigint,
  rq: bigint,
  protoBps: bigint,
  creatorBps: bigint,
): { q: bigint; proceeds: bigint } {
  if (tokens <= 0n || rq <= 0n || vt <= 0n) return { q: 0n, proceeds: 0n };
  const q = (tokens * vq) / (vt + tokens);
  if (q > rq) return { q, proceeds: -1n };
  const fee = ceilDiv(q * protoBps, BPS);
  const cf = ceilDiv(q * creatorBps, BPS);
  return { q, proceeds: q - fee - cf };
}

function safeSellAmount(
  desiredTokens: bigint,
  vq: bigint,
  vt: bigint,
  rq: bigint,
  protoBps: bigint,
  creatorBps: bigint,
  txFee: bigint,
): bigint {
  if (desiredTokens <= 0n || rq <= 0n) return 0n;
  const direct = quoteSellNet(desiredTokens, vq, vt, rq, protoBps, creatorBps);
  if (direct.q <= rq && direct.proceeds > txFee) return desiredTokens;
  if (direct.q <= rq && direct.proceeds <= txFee) return 0n;

  let lo = 1n;
  let hi = desiredTokens;
  let best = 0n;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1n;
    const res = quoteSellNet(mid, vq, vt, rq, protoBps, creatorBps);
    if (res.q <= rq) {
      best = mid;
      lo = mid + 1n;
    } else {
      hi = mid - 1n;
    }
  }
  if (best <= 0n) return 0n;
  const check = quoteSellNet(best, vq, vt, rq, protoBps, creatorBps);
  return check.proceeds > txFee ? best : 0n;
}

function liquidationValue(
  tokens: bigint,
  vq: bigint,
  vt: bigint,
  rq: bigint,
  protoBps: bigint,
  creatorBps: bigint,
  txFee: bigint,
): bigint {
  if (tokens <= 0n || rq <= 0n) return 0n;
  let q = (tokens * vq) / (vt + tokens);
  if (q > rq) q = rq;
  const fee = ceilDiv(q * protoBps, BPS);
  const cf = ceilDiv(q * creatorBps, BPS);
  const net = q - fee - cf - txFee;
  return net > 0n ? net : 0n;
}

class PumpSniperStrategy {
  private readonly coins = new Map<string, CoinTelemetry>();
  private readonly posMap = new Map<string, PositionState>();
  private readonly pendingMeta = new Map<string, PendingMeta>();
  private readonly qualifiedMints = new Set<string>();
  private readonly pacedMints = new Set<string>();
  private readonly closedMap = new Map<string, ClosedSummary>();
  private firstSlot: number | null = null;
  private firstBlockTime: number | null = null;
  private latestBlockTime: number | null = null;
  private peakEquity = 10_000_000_000n;
  private txFee = 105_000n;
  private fallbackProtoBps = 95n;
  private fallbackCreatorBps = 30n;
  private maxPositions = 5;
  private maxOrderBps = 100n;
  private maxOrdersPerBatch = 16;

  onHello(state: BotState): void {
    this.peakEquity = BigInt(state.hello.capital.lamports);
    this.txFee = state.txFeeLamports();
    this.fallbackProtoBps = BigInt(state.hello.fees.protocol_bps_fallback);
    this.fallbackCreatorBps = BigInt(state.hello.fees.creator_bps_fallback);
    this.maxPositions = state.hello.caps.max_open_positions;
    this.maxOrderBps = BigInt(state.hello.caps.max_order_bps_of_real_reserve);
    this.maxOrdersPerBatch = state.hello.caps.max_orders_per_batch;
  }

  private resolveMarkMap(batch: Batch): Map<string, Mark> {
    const out = new Map<string, Mark>();
    for (const m of batch.marks) out.set(m.mint, m);
    return out;
  }

  private getReserves(
    mint: string,
    state: BotState,
    markMap: Map<string, Mark>,
  ): { vq: bigint; vt: bigint; rq: bigint; rt: bigint; protoBps: bigint; creatorBps: bigint; complete: boolean } | null {
    const coin = this.coins.get(mint);
    const complete = coin?.complete ?? state.curves.get(mint)?.complete ?? false;
    const protoBps = coin?.protoBps ?? this.fallbackProtoBps;
    const creatorBps = coin?.creatorBps ?? this.fallbackCreatorBps;
    const mk = markMap.get(mint);
    if (mk !== undefined) {
      return {
        vq: BigInt(mk.virtual_quote_reserves),
        vt: BigInt(mk.virtual_token_reserves),
        rq: BigInt(mk.real_quote_reserves),
        rt: BigInt(mk.real_token_reserves),
        protoBps,
        creatorBps,
        complete,
      };
    }
    const c: Curve | undefined = state.curves.get(mint);
    if (c === undefined) return null;
    return {
      vq: c.virtual_quote_reserves,
      vt: c.virtual_token_reserves,
      rq: c.real_quote_reserves,
      rt: c.real_token_reserves,
      protoBps,
      creatorBps,
      complete: c.complete,
    };
  }

  private ingestFills(fills: readonly Fill[], state: BotState): void {
    for (const f of fills) {
      const meta = this.pendingMeta.get(f.client_id);
      this.pendingMeta.delete(f.client_id);

      const coin = this.coins.get(f.mint);
      if (f.status !== 'filled') continue;

      if (f.side === 'buy') {
        const spent = BigInt(f.quote_lamports);
        let pos = this.posMap.get(f.mint);
        if (pos === undefined) {
          const prevHist = this.closedMap.get(f.mint);
          pos = {
            mint: f.mint,
            entrySlot: f.slot,
            peakSlot: f.slot,
            lastBuySlot: f.slot,
            buyFills: 0,
            boughtLamports: 0n,
            peakNetValue: 0n,
            peakUnitVal: 0n,
            peakRq: coin?.rq ?? 0n,
            harvest48Done: false,
            harvest68Done: false,
            harvest77Done: false,
            isPacing: meta?.kind === 'pacing',
            reentries: prevHist ? prevHist.reentries + (meta?.kind === 'reentry' ? 1 : 0) : 0,
          };
          this.posMap.set(f.mint, pos);
        }
        pos.buyFills += 1;
        pos.boughtLamports += spent;
        pos.lastBuySlot = f.slot;
        if (meta?.kind === 'pacing' && pos.buyFills === 1) pos.isPacing = true;
      } else {
        const heldNow = state.positions.get(f.mint);
        const pos = this.posMap.get(f.mint);
        if (heldNow === undefined || heldNow.token_amount === 0n) {
          if (pos !== undefined) {
            if (pos.boughtLamports >= MIN_ROUND_TRIP_BUY) {
              this.qualifiedMints.add(f.mint);
            }
            if (pos.isPacing) {
              this.pacedMints.add(f.mint);
            } else {
              const gradeA = pos.boughtLamports >= LAMPORTS_PER_SOL && pos.peakRq >= SOL_48;
              this.closedMap.set(f.mint, {
                closedSlot: f.slot,
                peakRq: coin?.peakRq ?? pos.peakRq,
                wasGradeA: gradeA,
                reentries: pos.reentries,
              });
            }
            this.posMap.delete(f.mint);
          }
        } else if (pos !== undefined) {
          const soldTok = BigInt(f.token_amount);
          const beforeTok = heldNow.token_amount + soldTok;
          if (beforeTok > 0n && pos.peakNetValue > 0n) {
            pos.peakNetValue = (pos.peakNetValue * heldNow.token_amount) / beforeTok;
          }
          if (meta?.kind === 'harvest1') pos.harvest48Done = true;
          if (meta?.kind === 'harvest2') pos.harvest68Done = true;
          if (meta?.kind === 'harvest3') pos.harvest77Done = true;
        }
      }
    }
  }

  private ingestEvents(batch: Batch, state: BotState): void {
    if (this.firstSlot === null) this.firstSlot = batch.slot;
    for (const e of batch.events) {
      if (e.block_time !== null) {
        if (this.firstBlockTime === null) this.firstBlockTime = e.block_time;
        this.latestBlockTime = e.block_time;
      }
      if (e.event === 'CreateEvent') {
        const cBps = BigInt(e.creator_fee_bps);
        this.coins.set(e.mint, {
          mint: e.mint,
          createSlot: e.slot,
          creator: e.creator,
          vq: BigInt(e.virtual_quote_reserves),
          vt: BigInt(e.virtual_token_reserves),
          rq: 0n,
          rt: BigInt(e.real_token_reserves),
          peakRq: 0n,
          lastSlot: e.slot,
          protoBps: this.fallbackProtoBps,
          creatorBps: cBps > 0n ? cBps : this.fallbackCreatorBps,
          slot0Net: 0n,
          s1to3Net: 0n,
          sellCount: 0,
          sellVol: 0n,
          balances: new Map(),
          totalHeld: 0n,
          recentTrades: [],
          complete: false,
          pruned: false,
        });
      } else if (e.event === 'TradeEvent') {
        let c = this.coins.get(e.mint);
        if (c === undefined) {
          c = {
            mint: e.mint,
            createSlot: e.slot,
            creator: e.creator,
            vq: BigInt(e.virtual_quote_reserves),
            vt: BigInt(e.virtual_token_reserves),
            rq: BigInt(e.real_quote_reserves),
            rt: BigInt(e.real_token_reserves),
            peakRq: 0n,
            lastSlot: e.slot,
            protoBps: this.fallbackProtoBps,
            creatorBps: this.fallbackCreatorBps,
            slot0Net: 0n,
            s1to3Net: 0n,
            sellCount: 0,
            sellVol: 0n,
            balances: new Map(),
            totalHeld: 0n,
            recentTrades: [],
            complete: false,
            pruned: false,
          };
          this.coins.set(e.mint, c);
        }
        const q = BigInt(e.quote_amount);
        const tok = BigInt(e.token_amount);
        c.vq = BigInt(e.virtual_quote_reserves);
        c.vt = BigInt(e.virtual_token_reserves);
        c.rq = BigInt(e.real_quote_reserves);
        c.rt = BigInt(e.real_token_reserves);
        if (c.rq > c.peakRq) c.peakRq = c.rq;
        c.lastSlot = e.slot;
        const fb = BigInt(e.fee_basis_points);
        if (fb > 0n) c.protoBps = fb;
        c.creatorBps = BigInt(e.creator_fee_basis_points);

        if (!c.pruned) {
          if (!e.is_buy) {
            c.sellCount += 1;
            c.sellVol += q;
          }
          const prevBal = c.balances.get(e.user) ?? 0n;
          if (e.is_buy) {
            c.balances.set(e.user, prevBal + tok);
            c.totalHeld += tok;
          } else {
            const sub = tok < prevBal ? tok : prevBal;
            const nextBal = prevBal - sub;
            c.totalHeld -= sub;
            if (nextBal === 0n) c.balances.delete(e.user);
            else c.balances.set(e.user, nextBal);
          }

          const dt = e.slot - c.createSlot;
          if (dt === 0) c.slot0Net += e.is_buy ? q : -q;
          else if (dt >= 1 && dt <= 3) c.s1to3Net += e.is_buy ? q : -q;

          c.recentTrades.push({
            slot: e.slot,
            user: e.user,
            signedQuote: e.is_buy ? q : -q,
            isBuy: e.is_buy,
          });
          if (c.recentTrades.length > 96 && c.recentTrades[0]!.slot < batch.slot - 35) {
            let cut = 0;
            const limit = batch.slot - 35;
            while (cut < c.recentTrades.length && c.recentTrades[cut]!.slot < limit) cut++;
            if (cut > 0) c.recentTrades.splice(0, cut);
          }
        }
      } else if (e.event === 'CompleteEvent') {
        const c = this.coins.get(e.mint);
        if (c !== undefined) {
          c.complete = true;
          c.balances.clear();
          c.recentTrades = [];
          c.pruned = true;
        }
      }
    }

    if (batch.seq % 400 === 0) {
      for (const c of this.coins.values()) {
        if (c.pruned || c.complete) continue;
        if (state.positions.has(c.mint)) continue;
        let hasPending = false;
        for (const p of state.pending.values()) {
          if (p.order.mint === c.mint) {
            hasPending = true;
            break;
          }
        }
        if (hasPending) continue;
        if (batch.slot - c.lastSlot > 1800 && c.peakRq < SOL_24) {
          c.balances.clear();
          c.recentTrades = [];
          c.pruned = true;
        }
      }
    }
  }

  private flowStats(c: CoinTelemetry, curSlot: number): { net10: bigint; buyers30: number } {
    let net10 = 0n;
    const buyers = new Set<string>();
    const s10 = curSlot - 10;
    const s30 = curSlot - 30;
    for (let i = c.recentTrades.length - 1; i >= 0; i--) {
      const t = c.recentTrades[i]!;
      if (t.slot < s30) break;
      if (t.isBuy) buyers.add(t.user);
      if (t.slot >= s10) net10 += t.signedQuote;
    }
    return { net10, buyers30: buyers.size };
  }

  private concentrationOk(c: CoinTelemetry, maxTop1: number, maxTop3: number, maxCreator: number): boolean {
    if (c.totalHeld <= 0n || c.balances.size === 0) return false;
    const tot = Number(c.totalHeld);
    if (tot <= 0) return false;
    const creatorBal = c.balances.get(c.creator) ?? 0n;
    if (Number(creatorBal) / tot > maxCreator) return false;
    let b1 = 0n;
    let b2 = 0n;
    let b3 = 0n;
    for (const v of c.balances.values()) {
      if (v >= b1) {
        b3 = b2;
        b2 = b1;
        b1 = v;
      } else if (v >= b2) {
        b3 = b2;
        b2 = v;
      } else if (v > b3) {
        b3 = v;
      }
    }
    if (Number(b1) / tot > maxTop1) return false;
    if (Number(b1 + b2 + b3) / tot > maxTop3) return false;
    return true;
  }

  onBatch(state: BotState, batch: Batch): OrderInput[] {
    this.ingestFills(batch.fills, state);
    this.ingestEvents(batch, state);

    const markMap = this.resolveMarkMap(batch);
    const out: OrderInput[] = [];

    const pendingBuyByMint = new Map<string, number>();
    const pendingBuyLamportsByMint = new Map<string, bigint>();
    const pendingSellByMint = new Map<string, number>();
    let totalPendingBuyLamports = 0n;

    for (const p of state.pending.values()) {
      if (p.order.side === 'buy') {
        const q = BigInt(p.order.quote_lamports);
        pendingBuyByMint.set(p.order.mint, (pendingBuyByMint.get(p.order.mint) ?? 0) + 1);
        pendingBuyLamportsByMint.set(p.order.mint, (pendingBuyLamportsByMint.get(p.order.mint) ?? 0n) + q);
        totalPendingBuyLamports += q;
      } else {
        pendingSellByMint.set(p.order.mint, (pendingSellByMint.get(p.order.mint) ?? 0) + 1);
      }
    }

    let equityNow = state.cash;
    let totalPosCost = 0n;
    for (const [mint, h] of state.positions) {
      totalPosCost += h.cost_lamports;
      const r = this.getReserves(mint, state, markMap);
      if (r !== null) {
        equityNow += liquidationValue(h.token_amount, r.vq, r.vt, r.rq, r.protoBps, r.creatorBps, this.txFee);
      }
    }
    if (equityNow > this.peakEquity) this.peakEquity = equityNow;
    const ddBps = this.peakEquity > 0n ? ((this.peakEquity - equityNow) * BPS) / this.peakEquity : 0n;
    const ddScaleRisk = ddBps >= 1800n ? 38n : ddBps >= 1200n ? 58n : ddBps >= 800n ? 78n : 100n;
    const ddScaleWin = ddBps >= 2600n ? 82n : ddBps >= 1800n ? 92n : 100n;

    const freeCashRaw = state.freeCashLamports();
    let spendableCash = freeCashRaw - (equityNow * 3n) / 100n - this.txFee * 4n;
    if (spendableCash < 0n) spendableCash = 0n;

    const midTier = equityNow >= SOL_16;
    const highTier = equityNow >= SOL_24;
    const baseBreakoutPct = highTier ? 64n : midTier ? 60n : 48n;
    const baseConfirmedPct = highTier ? 32n : midTier ? 28n : 24n;
    const baseProbePct = midTier ? 12n : 10n;
    const baseEntryPct = midTier ? 11n : 10n;
    const baseTotalPct = midTier ? 88n : 82n;

    const maxBreakoutPosCost = (equityNow * baseBreakoutPct * ddScaleWin) / 10_000n;
    const maxConfirmedPosCost = (equityNow * baseConfirmedPct * ddScaleWin) / 10_000n;
    const maxProbePosCost = (equityNow * baseProbePct * ddScaleRisk) / 10_000n;
    const maxLowSellPosCost = (equityNow * 24n * ddScaleRisk) / 10_000n;
    const maxEntryTarget = (equityNow * baseEntryPct * ddScaleRisk) / 10_000n;
    const maxTotalExp = (equityNow * baseTotalPct * ddScaleWin) / 10_000n;
    let currentTotalExp = totalPosCost + totalPendingBuyLamports;

    const heldMints = [...state.positions.keys()].sort(cmpStr);

    // 1. Exits & Partial Harvests on open positions
    for (const mint of heldMints) {
      if (out.length >= this.maxOrdersPerBatch) break;
      if ((pendingSellByMint.get(mint) ?? 0) > 0) continue;
      const holding = state.positions.get(mint)!;
      if (holding.token_amount <= 0n) continue;
      const r = this.getReserves(mint, state, markMap);
      if (r === null || r.complete) continue;

      let pos = this.posMap.get(mint);
      if (pos === undefined) {
        pos = {
          mint,
          entrySlot: batch.slot,
          peakSlot: batch.slot,
          lastBuySlot: batch.slot,
          buyFills: 1,
          boughtLamports: holding.cost_lamports,
          peakNetValue: 0n,
          peakUnitVal: 0n,
          peakRq: r.rq,
          harvest48Done: false,
          harvest68Done: false,
          harvest77Done: false,
          isPacing: false,
          reentries: 0,
        };
        this.posMap.set(mint, pos);
      }

      const markVal = liquidationValue(holding.token_amount, r.vq, r.vt, r.rq, r.protoBps, r.creatorBps, this.txFee);
      const unitVal = (markVal * LAMPORTS_PER_SOL) / holding.token_amount;
      if (unitVal > pos.peakUnitVal) {
        pos.peakUnitVal = unitVal;
        pos.peakSlot = batch.slot;
      }
      if (markVal > pos.peakNetValue) {
        pos.peakNetValue = markVal;
      }
      if (r.rq > pos.peakRq) {
        pos.peakRq = r.rq;
        pos.peakSlot = batch.slot;
      }

      let sellTokens = 0n;
      let sellKind: PendingMeta['kind'] = 'exit';

      if (pos.isPacing && batch.slot - pos.entrySlot >= 4) {
        sellTokens = holding.token_amount;
      } else if (!pos.isPacing) {
        const coin = this.coins.get(mint);
        const mktPeakRq = coin?.peakRq ?? pos.peakRq;
        const isBreakout = mktPeakRq >= SOL_48;
        const inSolidProfit = markVal * 100n >= holding.cost_lamports * 115n;
        const nearHighWinner = mktPeakRq >= SOL_36 && unitVal * 100n >= pos.peakUnitVal * 77n;
        const unitTrailBps = mktPeakRq >= SOL_55 ? 3850n : 4100n;
        const unitFloor = (pos.peakUnitVal * (BPS - unitTrailBps)) / BPS;
        const stallLimit =
          mktPeakRq >= SOL_55 ? 700 : nearHighWinner ? 380 : isBreakout || inSolidProfit ? 210 : 110;
        const deadBounce = mktPeakRq < SOL_54 && batch.slot - pos.peakSlot >= 165 && unitVal * 100n < pos.peakUnitVal * 78n;
        const stalled = batch.slot - pos.peakSlot >= stallLimit || deadBounce;
        const hardStop = mktPeakRq < SOL_60 && markVal * 100n < holding.cost_lamports * 64n;

        if ((pos.peakUnitVal > 0n && unitVal < unitFloor) || hardStop || stalled) {
          sellTokens = holding.token_amount;
          sellKind = 'exit';
        } else if (!pos.harvest48Done && r.rq >= SOL_54) {
          sellTokens = (holding.token_amount * 25n) / 100n;
          sellKind = 'harvest1';
        } else if (!pos.harvest68Done && r.rq >= SOL_70) {
          sellTokens = (holding.token_amount * 54n) / 100n;
          sellKind = 'harvest2';
        }
      }

      if (sellTokens > 0n) {
        const safeTok = safeSellAmount(sellTokens, r.vq, r.vt, r.rq, r.protoBps, r.creatorBps, this.txFee);
        if (safeTok > 0n && state.cash > this.txFee) {
          const cid = state.clientId();
          out.push({
            side: 'sell',
            mint,
            token_amount: safeTok,
            max_slippage_bps: SELL_SLIPPAGE_BPS,
            client_id: cid,
          });
          this.pendingMeta.set(cid, { mint, side: 'sell', kind: sellKind, spendLamports: 0n, tokens: safeTok });
          pendingSellByMint.set(mint, 1);
        }
      }
    }

    // 2. Pipelined Pyramiding on confirmed winners (never pyramid after harvest or >= 58 SOL)
    for (const mint of heldMints) {
      if (out.length >= this.maxOrdersPerBatch) break;
      if ((pendingSellByMint.get(mint) ?? 0) > 0) continue;
      const holding = state.positions.get(mint)!;
      const pos = this.posMap.get(mint);
      if (pos === undefined || pos.isPacing) continue;
      if (pos.harvest48Done || pos.harvest68Done) continue;
      if (pos.buyFills >= 48) continue;

      const r = this.getReserves(mint, state, markMap);
      const maxPyrRq = midTier ? SOL_55 : SOL_52;
      if (r === null || r.complete || r.rq >= maxPyrRq) continue;

      const coin = this.coins.get(mint);
      const mktRq = coin?.rq ?? r.rq;
      const markVal = liquidationValue(holding.token_amount, r.vq, r.vt, r.rq, r.protoBps, r.creatorBps, this.txFee);
      const unitVal = (markVal * LAMPORTS_PER_SOL) / holding.token_amount;
      const confirmedProfit = markVal * 100n >= holding.cost_lamports * 108n && mktRq >= SOL_28;
      const breakoutProfit = markVal * 100n >= holding.cost_lamports * 112n && mktRq >= SOL_43;
      const isWinner = pos.buyFills >= 2 && markVal * 100n >= holding.cost_lamports * 104n;
      const maxPendingBuys = isWinner ? 2 : 1;
      const curPendBuys = pendingBuyByMint.get(mint) ?? 0;
      if (curPendBuys >= maxPendingBuys) continue;
      if (pos.buyFills >= 3 && markVal * 100n < holding.cost_lamports * 105n) continue;
      if (pos.peakUnitVal > 0n && unitVal * 100n < pos.peakUnitVal * 84n) continue;

      let twoWayOk = false;
      let richTwoWay = false;
      if (coin !== undefined) {
        const { net10 } = this.flowStats(coin, batch.slot);
        if (net10 <= 0n && !breakoutProfit) continue;
        const cleanDist = this.concentrationOk(coin, 0.16, 0.42, 0.08);
        twoWayOk = (coin.sellCount >= 3 && coin.sellVol >= 1_000_000_000n) || cleanDist;
        richTwoWay =
          (coin.sellCount >= 5 && coin.sellVol >= SOL_2 && coin.balances.size >= 32) ||
          (cleanDist && coin.balances.size >= 30);
      }

      let posCap = maxProbePosCost;
      if (breakoutProfit && richTwoWay) posCap = maxBreakoutPosCost;
      else if (confirmedProfit) posCap = twoWayOk ? maxConfirmedPosCost : maxLowSellPosCost;

      const mintCommitted = holding.cost_lamports + (pendingBuyLamportsByMint.get(mint) ?? 0n);
      const roomMint = posCap - mintCommitted;
      const roomTotal = maxTotalExp - currentTotalExp;
      const safeBps = markMap.has(mint)
        ? 995n
        : this.pacedMints.has(mint) || this.closedMap.has(mint)
          ? 750n
          : 995n;
      const batchCap = (r.rq * safeBps * this.maxOrderBps) / (1000n * BPS);
      let spend = batchCap;
      if (spend > roomMint) spend = roomMint;
      if (spend > roomTotal) spend = roomTotal;
      if (spend > spendableCash) spend = spendableCash;
      if (spend < 15_000_000n) continue;

      const estTokens = quoteBuyTokens(spend, r.vq, r.vt, r.rt, r.protoBps, r.creatorBps);
      if (estTokens <= 0n) continue;

      const cid = state.clientId();
      out.push({
        side: 'buy',
        mint,
        quote_lamports: spend,
        max_slippage_bps: BUY_SLIPPAGE_BPS,
        client_id: cid,
      });
      this.pendingMeta.set(cid, { mint, side: 'buy', kind: 'pyramid', spendLamports: spend, tokens: 0n });
      spendableCash -= spend + this.txFee;
      currentTotalExp += spend;
      pendingBuyByMint.set(mint, curPendBuys + 1);
      pendingBuyLamportsByMint.set(mint, (pendingBuyLamportsByMint.get(mint) ?? 0n) + spend);
    }

    // Count committed open positions cleanly
    const committedSet = new Set<string>(state.positions.keys());
    for (const [m, cnt] of pendingBuyByMint) if (cnt > 0) committedSet.add(m);
    let openSlots = this.maxPositions - committedSet.size;

    // 3. New Entries
    if (openSlots > 0 && out.length < this.maxOrdersPerBatch && spendableCash > 15_000_000n && currentTotalExp < maxTotalExp) {
      const candidates: Array<{ mint: string; score: bigint; kind: 'entry' | 'reentry' }> = [];
      const activeCoins = [...this.coins.keys()].sort(cmpStr);

      for (const mint of activeCoins) {
        if (committedSet.has(mint)) continue;
        const c = this.coins.get(mint)!;
        if (c.complete || c.pruned) continue;
        if (batch.slot - c.lastSlot > 12) continue;
        if (this.closedMap.has(mint)) continue;

        const { net10, buyers30 } = this.flowStats(c, batch.slot);
        if (c.slot0Net > SOL_32) continue;
        if (c.rq < SOL_22 || c.rq > SOL_35) continue;
        if (c.s1to3Net > MAX_SNIPER_E3 || c.s1to3Net < MIN_S13_NET) continue;

        const momentumEarly =
          c.rq < SOL_24 &&
          c.rq - c.slot0Net >= SOL_4_8 &&
          c.rq * 100n >= c.peakRq * 95n &&
          c.balances.size >= 30 &&
          buyers30 >= 11 &&
          net10 >= SOL_2_5 &&
          this.concentrationOk(c, 0.20, 0.46, 0.08);

        const momentumMain =
          c.rq >= SOL_24 &&
          c.rq - c.slot0Net >= SOL_4_8 &&
          c.rq * 100n >= c.peakRq * 95n &&
          c.balances.size >= 28 &&
          buyers30 >= 9 &&
          net10 >= MIN_NET10_ENTRY &&
          this.concentrationOk(c, 0.265, 0.55, 0.12);

        const cleanAccum =
          c.rq >= SOL_30 &&
          c.rq * 100n >= c.peakRq * 96n &&
          c.s1to3Net >= 0n &&
          c.sellCount <= 1 &&
          c.balances.size >= 28 &&
          net10 >= MIN_NET10_ACCUM &&
          this.concentrationOk(c, 0.135, 0.32, 0.08);

        if (!momentumEarly && !momentumMain && !cleanAccum) continue;

        candidates.push({ mint, score: net10 + BigInt(buyers30) * 50_000_000n, kind: 'entry' });
      }

      candidates.sort((a, b) => (a.score > b.score ? -1 : a.score < b.score ? 1 : cmpStr(a.mint, b.mint)));

      for (const cand of candidates) {
        if (openSlots <= 0 || out.length >= this.maxOrdersPerBatch) break;
        const r = this.getReserves(cand.mint, state, markMap);
        if (r === null || r.complete) continue;
        const safeBps = markMap.has(cand.mint)
          ? 995n
          : this.pacedMints.has(cand.mint) || this.closedMap.has(cand.mint)
            ? 750n
            : 995n;
        const batchCap = (r.rq * safeBps * this.maxOrderBps) / (1000n * BPS);
        let spend = batchCap;
        if (spend > maxEntryTarget) spend = maxEntryTarget;
        if (spend > maxTotalExp - currentTotalExp) spend = maxTotalExp - currentTotalExp;
        if (spend > spendableCash) spend = spendableCash;
        if (spend < MIN_ROUND_TRIP_BUY) continue;

        const estTokens = quoteBuyTokens(spend, r.vq, r.vt, r.rt, r.protoBps, r.creatorBps);
        if (estTokens <= 0n) continue;

        const cid = state.clientId();
        out.push({
          side: 'buy',
          mint: cand.mint,
          quote_lamports: spend,
          max_slippage_bps: BUY_SLIPPAGE_BPS,
          client_id: cid,
        });
        this.pendingMeta.set(cid, { mint: cand.mint, side: 'buy', kind: cand.kind, spendLamports: spend, tokens: 0n });
        committedSet.add(cand.mint);
        openSlots -= 1;
        spendableCash -= spend + this.txFee;
        currentTotalExp += spend;
      }
    }

    // 4. Late-6h Pacing Guardrail (>= 24 distinct round-trip mints >= 0.01 SOL)
    const elapsedSec =
      this.firstBlockTime !== null && this.latestBlockTime !== null
        ? this.latestBlockTime - this.firstBlockTime
        : this.firstSlot !== null
          ? Math.floor((batch.slot - this.firstSlot) * 0.4)
          : 0;

    if (
      elapsedSec >= 11_400 &&
      this.qualifiedMints.size < 25 &&
      openSlots > 0 &&
      out.length < this.maxOrdersPerBatch &&
      spendableCash >= 25_000_000n &&
      currentTotalExp < maxTotalExp
    ) {
      const urgent = elapsedSec >= 16_200 && this.qualifiedMints.size < 23;
      const minHolders = urgent ? 5 : 10;
      const maxRqPacing = urgent ? 22n * LAMPORTS_PER_SOL : 20n * LAMPORTS_PER_SOL;
      const minNet10 = urgent ? 0n : 30_000_000n;
      const pacingCands: Array<{ mint: string; net10: bigint }> = [];
      for (const mint of [...this.coins.keys()].sort(cmpStr)) {
        if (committedSet.has(mint) || this.qualifiedMints.has(mint) || this.pacedMints.has(mint) || this.closedMap.has(mint)) continue;
        const c = this.coins.get(mint)!;
        if (c.complete || c.pruned) continue;
        if (batch.slot - c.lastSlot > (urgent ? 30 : 12)) continue;
        if (c.rq < 1_650_000_000n || c.rq > maxRqPacing) continue;
        if (!urgent && c.s1to3Net > 1_200_000_000n) continue;
        if (c.balances.size < minHolders) continue;
        const { net10 } = this.flowStats(c, batch.slot);
        if (net10 < minNet10 || net10 >= 1_000_000_000n) continue;
        if (!urgent && !this.concentrationOk(c, 0.35, 0.72, 0.25)) continue;
        pacingCands.push({ mint, net10 });
      }
      pacingCands.sort((a, b) => (a.net10 > b.net10 ? -1 : a.net10 < b.net10 ? 1 : cmpStr(a.mint, b.mint)));

      let pacedThisBatch = 0;
      const maxPerBatchPacing = urgent ? 2 : 1;
      for (const cand of pacingCands) {
        if (openSlots <= 0 || out.length >= this.maxOrdersPerBatch || pacedThisBatch >= maxPerBatchPacing) break;
        const r = this.getReserves(cand.mint, state, markMap);
        if (r === null || r.complete) continue;
        const batchCap = (r.rq * 980n * this.maxOrderBps) / (1000n * BPS);
        const spend = 15_000_000n;
        if (spend > batchCap) continue;
        if (spend > spendableCash) break;

        const estTokens = quoteBuyTokens(spend, r.vq, r.vt, r.rt, r.protoBps, r.creatorBps);
        if (estTokens <= 0n) continue;

        const cid = state.clientId();
        out.push({
          side: 'buy',
          mint: cand.mint,
          quote_lamports: spend,
          max_slippage_bps: PACING_SLIPPAGE_BPS,
          client_id: cid,
        });
        this.pendingMeta.set(cid, { mint: cand.mint, side: 'buy', kind: 'pacing', spendLamports: spend, tokens: 0n });
        this.pacedMints.add(cand.mint);
        committedSet.add(cand.mint);
        openSlots -= 1;
        pacedThisBatch += 1;
        spendableCash -= spend + this.txFee;
        currentTotalExp += spend;
      }
    }

    return out;
  }
}

const strategy = new PumpSniperStrategy();

await runBot({
  onHello(state) {
    strategy.onHello(state);
  },
  onBatch(state, batch) {
    return strategy.onBatch(state, batch);
  },
});
