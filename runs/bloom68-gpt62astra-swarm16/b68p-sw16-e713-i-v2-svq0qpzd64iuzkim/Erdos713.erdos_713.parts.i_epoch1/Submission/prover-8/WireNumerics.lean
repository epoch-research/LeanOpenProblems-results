import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Numerical certificates for unrestricted four-star rerouting

Only scalar (real) inequalities appear here. `Box` can contain casts of finite
cardinalities. `Q` is a common loss factor, not the record density `K`.
The link threshold is available BEFORE any matching or atom lower bound.
The atom and mean floors are the scales supplied by a four-matching count;
no inference of matching existence from numerical data alone is made.
-/
noncomputable section
open Filter Real
namespace Erdos713.WireNumerics

/-- Shore sizes, maximum degrees on those shores, and total retained arm mass. -/
structure Box where
  U : ℝ
  V : ℝ
  dx : ℝ
  dy : ℝ
  P : ℝ
  pos : 0 < U ∧ 0 < V ∧ 0 < dx ∧ 0 < dy ∧ 0 < P

def Box.link (B : Box) (Q : ℝ) := B.P / (Q * (B.U * B.V))
def Box.mass (B : Box) (Q : ℝ) := B.P^4 / (Q * (B.U * B.V)^3)
def Box.meanX (B : Box) (Q : ℝ) := B.mass Q / (B.U * B.dx^4)
def Box.meanY (B : Box) (Q : ℝ) := B.mass Q / (B.V * B.dy^4)

/-- On the global branch the total retained 3-arm count is of order `n*d³`. -/
structure Balanced (B : Box) (n Q d : ℝ) : Prop where
  U : B.U ≤ n
  V : B.V ≤ n
  dx : B.dx ≤ Q*d
  dy : B.dy ≤ Q*d
  P : n*d^3 ≤ Q*B.P

/-- On the high-rank rectangle, `U` is the neighborhood of the chosen hub.
The opposite shore has size at most `Q*d²/t` and degree at most `Q*t`.
In particular this admits a nonconstant ratio of upper and lower band widths. -/
structure Localized (B : Box) (Q d t : ℝ) : Prop where
  U : B.U ≤ Q*d
  V : B.V ≤ Q*d^2/t
  dx : B.dx ≤ Q*d
  dy : B.dy ≤ Q*t
  P : d^3*t ≤ Q*B.P

/-- Explicit, density-sensitive floors. -/
structure Floors (B : Box) (Q h m x y : ℝ) : Prop where
  link : h ≤ B.link Q
  mass : m ≤ B.mass Q
  meanX : x ≤ B.meanX Q
  meanY : y ≤ B.meanY Q

private lemma logMono {n x y : ℝ} (hn : 1 < n) (hx : 0 < x) (h : x ≤ y) : Real.logb n x ≤ Real.logb n y :=
  Real.logb_le_logb_of_le hn hx h

-- `linarith` is used only on linear forms in the base-n logarithms.
local macro "collect_logs" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (disch := first | assumption | positivity) only [Box.meanX, Box.meanY, Box.link,
    Box.mass, Real.logb_div, Real.logb_mul, Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos,
    Real.logb_self_eq_one, Real.logb_one, Nat.cast_ofNat, mul_one] $[$loc]?)
local macro "log_goal" hn:term : tactic => `(tactic| (
  apply (Real.logb_le_logb $hn (by positivity) (by positivity)).mp
  collect_logs))

/-- Exact balanced scales. Notice the `K⁸` in BOTH mean floors. -/
theorem balanced_floors {n Q K d : ℝ} (B : Box) (hn : 1 < n)
    (hQ : 0 < Q) (hK : 0 < K) (hd : d = K*sqrt n) (H : Balanced B n Q d) :
    Floors B Q (n^(0.5:ℝ)*K^3/Q^2) (n^4*K^12/Q^5) (n*K^8/Q^9) (n*K^8/Q^9) := by
  obtain ⟨u,v,x,y,p⟩ := B.pos
  have n0 : 0 < n := zero_lt_one.trans hn
  have d0 : 0 < d := hd ▸ by positivity
  have ld := congrArg (Real.logb n) hd
  rw [Real.sqrt_eq_rpow] at ld
  have h1 := logMono hn u H.U
  have h2 := logMono hn v H.V
  have h3 := logMono hn x H.dx
  have h4 := logMono hn y H.dy
  have h5 := logMono hn (by positivity) H.P
  collect_logs at ld h1 h2 h3 h4 h5
  constructor <;> simp only [Box.meanX,Box.meanY,Box.mass,Box.link] <;>
    log_goal hn <;> linarith only [ld,h1,h2,h3,h4,h5]

/-- Exact local scales, without yet bounding K, t or the loss factor. -/
theorem local_floors {n Q d t : ℝ} (B : Box) (hn : 1 < n)
    (hQ : 0 < Q) (hd : 0 < d) (ht : 0 < t) (H : Localized B Q d t) :
    Floors B Q (t^2/Q^4) (d^3*t^7/Q^11) (t^7/(d^2*Q^16)) (d*t^4/Q^16) := by
  obtain ⟨u,v,x,y,p⟩ := B.pos
  have h1 := logMono hn u H.U
  have h2 := logMono hn v H.V
  have h3 := logMono hn x H.dx
  have h4 := logMono hn y H.dy
  have h5 := logMono hn (by positivity) H.P
  collect_logs at h1 h2 h3 h4 h5
  constructor <;> simp only [Box.meanX,Box.meanY,Box.mass,Box.link] <;>
    log_goal hn <;> linarith only [h1,h2,h3,h4,h5]


/-- Numeric input to center/small-leaf collision counting on ONE shore.
The extra factor Q allows original states below `average/Q` to be trimmed.
The .011 exponent is internal; .01 survives summing the center and 4 leaf slots. -/
structure Side (n Q avg Δ r : ℝ) : Prop where
  center : n^(0.011:ℝ) * (2*r)^4 * Q ≤ avg
  small : n^(0.011:ℝ) * (Δ * (16*n^(0.02:ℝ))^3) * Q ≤ avg

theorem Side.mono {n Q a a' Δ r : ℝ} (h : Side n Q a Δ r) (ha : a ≤ a') :
    Side n Q a' Δ r := ⟨h.center.trans ha, h.small.trans ha⟩

/-- The two rich-link tests apply before constructing atoms. The two side tests
use the average floors. x,y are exponents (not quantities). -/
structure Cert (B : Box) (n Q r s x y : ℝ) : Prop where
  matchX : 4*r*n^(0.15:ℝ) ≤ B.link Q
  matchY : 4*s*n^(0.15:ℝ) ≤ B.link Q
  avgX : n^x ≤ B.meanX Q
  avgY : n^y ≤ B.meanY Q
  sideX : Side n Q (B.meanX Q) B.dx r
  sideY : Side n Q (B.meanY Q) B.dy s

def globalRank (n K : ℝ) := n^(0.247:ℝ) * K^2

/-- Loss allowance, also absorbing a fixed positive lower bound on K (take
`Q ≥ 1/c` for `K ≥ c`). Only the LOCAL collision/upper-excision argument
may require an upper bound on K. -/
structure Budget (n Q K ε : ℝ) : Prop where
  base : 1 < n
  large : 16 ≤ Q
  loss : Q ≤ n^ε
  density : 1 ≤ Q*K

private structure Logs (n Q K ε : ℝ) : Prop where
  two : logb n 2 ≤ logb n Q
  four : logb n 4 ≤ logb n Q
  sixteen : logb n 16 ≤ logb n Q
  loss : logb n Q ≤ ε
  density : 0 ≤ logb n Q + logb n K

private theorem Budget.logs {n Q K ε : ℝ} (b : Budget n Q K ε) (hK : 0 < K) : Logs n Q K ε := by
  obtain ⟨hn,h16,hq,hk⟩ := b
  have hQ : 0 < Q := by linarith
  have n0 : 0 < n := zero_lt_one.trans hn
  refine ⟨logMono hn (by norm_num) (by linarith),logMono hn (by norm_num) (by linarith),
    logMono hn (by norm_num) h16,(logb_le_iff_le_rpow hn hQ).mpr hq,?_⟩
  have h := logMono hn zero_lt_one hk
  collect_logs at h
  exact h

/-- Uniform finite global theorem; `K` can grow without bound. The tight center
comparison is `.988 + .011 + 14 log_n Q ≤ 1`, NOT a .013 gain. -/
theorem balanced_cert {n Q K d : ℝ} (B : Box) (hK : 0 < K)
    (hd : d = K*sqrt n) (b : Budget n Q K 0.00005) (H : Balanced B n Q d) :
    Cert B n Q (globalRank n K) (globalRank n K) 0.999 0.999 := by
  obtain ⟨l2,l4,l16,lQ,lk⟩ := b.logs hK
  obtain ⟨hn,h16,_,_⟩ := b
  have n0 : 0 < n := zero_lt_one.trans hn
  have hQ : 0 < Q := by linarith
  have hd0 : 0 < d := hd ▸ by positivity
  have ld := congrArg (Real.logb n) hd
  rw [Real.sqrt_eq_rpow] at ld
  collect_logs at ld
  have F := balanced_floors B hn hQ hK hd H
  have rich : 4 * globalRank n K * n^(0.15:ℝ) ≤ n^(0.5:ℝ)*K^3/Q^2 := by
    unfold globalRank; log_goal hn; linarith only [l4,lQ,lk]
  have avg : n^(0.999:ℝ) ≤ n*K^8/Q^9 := by log_goal hn; linarith only [lQ,lk]
  have side {z : ℝ} (hz : 0 < z) (h : z ≤ Q*d) : Side n Q (n*K^8/Q^9) z (globalRank n K) := by
    have lz := logMono hn hz h
    collect_logs at lz
    constructor
    · unfold globalRank; log_goal hn; linarith only [l2,lQ]
    · log_goal hn; linarith only [ld,lz,l16,lQ,lk]
  obtain ⟨_,_,x,y,_⟩ := B.pos
  exact ⟨rich.trans F.link,rich.trans F.link,avg.trans F.meanX,avg.trans F.meanY,
    (side x H.dx).mono F.meanX,(side y H.dy).mono F.meanY⟩

/-- Uniform local theorem; permits a loss `Q` as large as n^.001. The
correlated lower t bound already suffices for the post-excision estimates:
no UPPER bound on t or K is required HERE. -/
theorem local_cert {n Q K d t : ℝ} (B : Box) (hK : 0 < K)
    (hd : d = K*sqrt n) (b : Budget n Q K 0.001) (ht : n^(0.246:ℝ)*K^2 ≤ t)
    (H : Localized B Q d t) : Cert B n Q (n^(0.15:ℝ)) (n^(0.30:ℝ)) 0.69 1.458 := by
  obtain ⟨l2,l4,l16,lQ,lk⟩ := b.logs hK
  obtain ⟨hn,h16,_,_⟩ := b
  have n0 : 0 < n := zero_lt_one.trans hn
  have hQ : 0 < Q := by linarith
  have d0 : 0 < d := hd ▸ by positivity
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ld := congrArg (Real.logb n) hd
  rw [Real.sqrt_eq_rpow] at ld
  have lw := logMono hn (by positivity) ht
  obtain ⟨_,_,x,y,_⟩ := B.pos
  have lx := logMono hn x H.dx
  have ly := logMono hn y H.dy
  collect_logs at ld lw lx ly
  have F := local_floors B hn hQ d0 t0 H
  refine ⟨le_trans ?_ F.link, le_trans ?_ F.link, le_trans ?_ F.meanX, le_trans ?_ F.meanY,
    Side.mono ?_ F.meanX, Side.mono ?_ F.meanY⟩
  all_goals try constructor
  all_goals log_goal hn; linarith only [l2,l4,l16,lQ,lk,ld,lw,lx,ly]

/-- Matching slack against the SUM of the two (doubled) rank caps, for every
single retained link with h edges. In particular the 28 pairs in 8 iid draws
cost at most `28/n^.15` after division by h. -/
theorem Cert.rich_link {B : Box} {n Q r s x y h : ℝ} (c : Cert B n Q r s x y)
    (hh : B.link Q ≤ h) : n^(0.15:ℝ)*(2*r+2*s) ≤ h := by
  nlinarith only [c.matchX,c.matchY,hh]

/-- Push the abstract mean floors through an actual total atom count `E` and
positive numbers `X,Y` of possible star states on the two shores. -/
theorem Box.actual_means (B : Box) {Q E X Y : ℝ} (hQ : 0 < Q)
    (hE : B.mass Q ≤ E) (x0 : 0 < X) (y0 : 0 < Y)
    (hx : X ≤ B.U*B.dx^4) (hy : Y ≤ B.V*B.dy^4) :
    B.meanX Q ≤ E/X ∧ B.meanY Q ≤ E/Y := by
  obtain ⟨u,v,x,y,p⟩ := B.pos
  have hm : 0 ≤ B.mass Q := by unfold Box.mass; positivity
  exact ⟨(div_le_div_of_nonneg_left hm x0 hx).trans (div_le_div_of_nonneg_right hE x0.le),
    (div_le_div_of_nonneg_left hm y0 hy).trans (div_le_div_of_nonneg_right hE y0.le)⟩

/-- The actual natural threshold passed to `WireFlex.exists_flexible`. -/
def flexCut (n : ℝ) : ℕ := ⌊n^(0.02:ℝ)⌋₊

/-- The generic four-slot load after summing contributions from small links
and flexible links. Here `D` is the original star degree, not an average.
Both classes can occur at one star (in different links). -/
def loadCap (n Δ r D : ℝ) := (2*r)^4 + 4*(Δ*(16*(flexCut n:ℝ))^3 + D/((flexCut n:ℝ)-3))

theorem flex_den {n : ℝ} (hn : 1 < n) (hc : 16 ≤ n^(0.001:ℝ)) :
    n^(0.011:ℝ) ≤ (flexCut n : ℝ)-3 := by
  have n0 := zero_lt_one.trans hn
  have h₁ : 16 ≤ n^(0.011:ℝ) := hc.trans (rpow_le_rpow_of_exponent_le hn.le (by norm_num))
  have h₂ : 2 ≤ n^(0.009:ℝ) := (show (2:ℝ) ≤ 16 by norm_num).trans
    (hc.trans (rpow_le_rpow_of_exponent_le hn.le (by norm_num)))
  have hmul := mul_le_mul_of_nonneg_left h₂ (rpow_nonneg n0.le (0.011:ℝ))
  rw [← rpow_add n0,show (0.011:ℝ)+0.009 = 0.02 by norm_num] at hmul
  have floor := Nat.sub_one_lt_floor (n^(0.02:ℝ))
  unfold flexCut
  linarith only [h₁,hmul,floor]

/-- Real power saving for the original-degree bin endgame (including the 4
slots and the possible center). If an actual per-label multiplicity is bounded
by `loadCap`, THIS gives the `η=.01` inequality with no unspecified constant. -/
theorem Side.load_le {n Q a Δ r D : ℝ} (h : Side n Q a Δ r) (hn : 1 < n)
    (hc : 16 ≤ n^(0.001:ℝ)) (hQ : 0 < Q) (hΔ : 0 ≤ Δ) (hD : 0 ≤ D)
    (hret : a ≤ D*Q) : loadCap n Δ r D ≤ D * n^(-(0.01:ℝ)) := by
  have n0 := zero_lt_one.trans hn
  have s0 : 0 < n^(0.011:ℝ) := by positivity
  have hf := flex_den hn hc
  have den := s0.trans_le hf
  have lcenter := le_of_mul_le_mul_right (h.center.trans hret) hQ
  have lsmall := le_of_mul_le_mul_right (h.small.trans hret) hQ
  have floor : (flexCut n : ℝ) ≤ n^(0.02:ℝ) := Nat.floor_le (by positivity)
  have low : n^(0.011:ℝ) * (Δ*(16*(flexCut n:ℝ))^3) ≤ D := by
    apply le_trans _ lsmall
    gcongr
  have high : n^(0.011:ℝ) * (D/((flexCut n:ℝ)-3)) ≤ D := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ den).mpr ((mul_le_mul_of_nonneg_right hf hD).trans_eq (mul_comm _ _))
  have total : n^(0.011:ℝ)*loadCap n Δ r D ≤ 9*D := by
    unfold loadCap
    nlinarith only [lcenter,low,high]
  have cn : 9 * n^(0.01:ℝ) ≤ n^(0.011:ℝ) := by
    have := mul_le_mul_of_nonneg_right (show 9 ≤ n^(0.001:ℝ) by linarith) (rpow_nonneg n0.le (0.01:ℝ))
    rwa [← rpow_add n0,show (0.001:ℝ)+0.01 = 0.011 by norm_num] at this
  have cap0 : 0 ≤ loadCap n Δ r D := by unfold loadCap; positivity
  rw [rpow_neg n0.le,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [total,mul_le_mul_of_nonneg_right cn cap0]

/-- A numerical adapter for the LOCAL EXCISION bound, not an assumption that
excision succeeds. `C` is the coefficient in the hereditary rectangle bound,
`Δ,T` the two degree envelopes, `m` an edge upper bound. At `a=1/2` and the
stated t-window the TWO explicit loss terms in `local_rank_excision_band`
are together at most `n^(-.01)` times the pre-excision arm scale `d³t/Q`.
The first two conclusions are the side tests required by that theorem. -/
theorem local_excision_numbers {n Q K d t Δ T C m : ℝ} (hK : 0 < K)
    (hd : d = K*sqrt n) (b : Budget n Q K 0.001)
    (ht : n^(0.246:ℝ)*K^2 ≤ t) (ht' : t ≤ n^(0.265:ℝ)) (hK' : K ≤ n^(0.01:ℝ))
    (hΔ : 0 < Δ) (hΔ' : Δ ≤ Q*d) (hT : 0 < T) (hT' : T ≤ Q*t)
    (hC : 0 < C) (hC' : C ≤ Q*K) (hm : 0 < m) (hm' : m ≤ Q*d^2) :
    C*T^(1/2:ℝ) < n^(0.15:ℝ) ∧ T*Δ/n^(0.30:ℝ) ≤ Δ ∧
    n^(0.01:ℝ)*((m/t)*T^3 + C*Δ^3*(T*Δ/n^(0.30:ℝ))^(1/2:ℝ)) ≤ d^3*t/Q := by
  obtain ⟨l2,_,_,lQ,_⟩ := b.logs hK
  obtain ⟨hn,h16,_,_⟩ := b
  have n0 := zero_lt_one.trans hn
  have hQ : 0 < Q := by linarith
  have d0 : 0 < d := hd ▸ by positivity
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ld := congrArg (Real.logb n) hd
  rw [Real.sqrt_eq_rpow] at ld
  have k1 := logMono hn hK hK'
  have w0 := logMono hn (by positivity) ht
  have w1 := logMono hn t0 ht'
  have lc := logMono hn hC hC'
  have lΔ := logMono hn hΔ hΔ'
  have lT := logMono hn hT hT'
  have lm := logMono hn hm hm'
  collect_logs at ld k1 w0 w1 lc lΔ lT lm
  refine ⟨?_,?_,?_⟩
  · apply (logb_lt_logb_iff hn (by positivity) (by positivity)).mp
    collect_logs; linarith only [lc,lT,w1,k1,lQ]
  · log_goal hn; linarith only [lT,w1,lQ]
  · have e₁ : 2*n^(0.01:ℝ)*((m/t)*T^3) ≤ d^3*t/Q := by
      log_goal hn
      -- For small K the lower budget `1 ≤ Q*K` matters in the Y-error.
      have lk := logMono hn zero_lt_one (show 1 ≤ Q*K from ‹1 ≤ Q*K›)
      collect_logs at lk
      linarith only [ld,l2,lm,lT,w1,lQ,lk]
    have e₂ : 2*n^(0.01:ℝ)*(C*Δ^3*(T*Δ/n^(0.30:ℝ))^(1/2:ℝ)) ≤ d^3*t/Q := by
      log_goal hn; linarith only [ld,l2,lc,lT,lΔ,w0,k1,lQ]
    linarith only [e₁,e₂]

/-- Implement both state-load bounds at actual counts, not just at the formal
mean floors. The trim inequalities refer to the ORIGINAL degrees `DX,DY`. -/
theorem Cert.actual_loads {B : Box} {n Q r s x y E X Y DX DY : ℝ}
    (c : Cert B n Q r s x y) (hn : 1 < n) (hc : 16 ≤ n^(0.001:ℝ)) (hQ : 0 < Q)
    (hE : B.mass Q ≤ E) (x0 : 0 < X) (y0 : 0 < Y)
    (hx : X ≤ B.U*B.dx^4) (hy : Y ≤ B.V*B.dy^4)
    (dX0 : 0 ≤ DX) (dY0 : 0 ≤ DY) (htX : E/X ≤ DX*Q) (htY : E/Y ≤ DY*Q) :
    loadCap n B.dx r DX ≤ DX * n^(-(0.01:ℝ)) ∧
    loadCap n B.dy s DY ≤ DY * n^(-(0.01:ℝ)) := by
  obtain ⟨_,_,lx,ly,_⟩ := B.pos
  obtain ⟨ax,ay⟩ := B.actual_means hQ hE x0 y0 hx hy
  exact ⟨c.sideX.load_le hn hc hQ lx.le dX0 (ax.trans htX),
    c.sideY.load_le hn hc hQ ly.le dY0 (ay.trans htY)⟩

/-- Fixed multiplicative and polylogarithmic losses can all be placed in Q.
Here `c` is the fixed lower bound on K, `C` a common upper constant, and
`j` any fixed log power. For constant losses take `j=0`. -/
def allowance (c C : ℝ) (j : ℕ) (n : ℕ) : ℝ :=
  max 16 (max c⁻¹ C) * (max 1 (Real.log n))^j

/-- Uniform in K, not just for one chosen sequence of records. -/
theorem eventually_budget {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (C : ℝ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℝ, c ≤ K → Budget n (allowance c C j n) K ε := by
  let A := max (16:ℝ) (max c⁻¹ C)
  have h16 : 16 ≤ A := le_max_left ..
  have hA : 0 < A := by linarith
  have hlim := (isLittleO_log_rpow_rpow_atTop (j:ℝ) hε).bound (c := A⁻¹) (by positivity)
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnat.eventually hlim, (tendsto_log_atTop.comp hnat).eventually_ge_atTop 1,
    hnat.eventually (eventually_gt_atTop 1)] with n hbound hlog hn
  change 1 ≤ Real.log n at hlog
  change 1 < (n:ℝ) at hn
  have n0 := zero_lt_one.trans hn
  have hp : 0 ≤ Real.log n ^ j := pow_nonneg (by linarith) _
  change ‖Real.log (n:ℝ) ^ (j:ℝ)‖ ≤ A⁻¹ * ‖(n:ℝ)^ε‖ at hbound
  rw [rpow_natCast,Real.norm_of_nonneg hp,Real.norm_of_nonneg (rpow_nonneg n0.le ε)] at hbound
  have hQA : A ≤ allowance c C j n := le_mul_of_one_le_right hA.le (one_le_pow₀ (le_max_left ..))
  intro K hK
  refine ⟨hn,h16.trans hQA,?_,?_⟩
  · change A * (max 1 (Real.log n))^j ≤ (n:ℝ)^ε
    rw [max_eq_right hlog]
    simpa [← mul_assoc,hA.ne'] using mul_le_mul_of_nonneg_left hbound hA.le
  · have hAQ := (le_max_left c⁻¹ C).trans ((le_max_right 16 _).trans hQA)
    calc 1 = c⁻¹*c := (inv_mul_cancel₀ hc.ne').symm
         _ ≤ allowance c C j n * K := mul_le_mul hAQ hK hc.le (hA.le.trans hQA)

theorem Budget.weaken {n Q K ε ε' : ℝ} (h : Budget n Q K ε) (he : ε ≤ ε') :
    Budget n Q K ε' := {h with loss := h.loss.trans (rpow_le_rpow_of_exponent_le h.base.le he)}

/-- The order threshold depends only on `c,C,j`, BEFORE the choice of K, d,
rectangle, rank band, or link. The local upper window (t≤n^.265,K≤n^.01)
is needed only to produce the arm mass via `local_excision_numbers`. -/
theorem eventually_certificates {c : ℝ} (hc : 0 < c) (C : ℝ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, let Q := allowance c C j n
      ∀ (K d : ℝ) (B : Box), c ≤ K → d = K*sqrt n →
      (Balanced B n Q d → Cert B n Q (globalRank n K) (globalRank n K) 0.999 0.999) ∧
      (∀ t : ℝ, (n:ℝ)^(0.246:ℝ)*K^2 ≤ t → Localized B Q d t →
        Cert B n Q ((n:ℝ)^(0.15:ℝ)) ((n:ℝ)^(0.30:ℝ)) 0.69 1.458) := by
  filter_upwards [eventually_budget hc (ε := 0.00005) (by norm_num) C j] with n h
  dsimp only
  intro K d B hK hd
  exact ⟨balanced_cert B (hc.trans_le hK) hd (h K hK), fun _ ht =>
    local_cert B (hc.trans_le hK) hd ((h K hK).weaken (by norm_num)) ht⟩

/-- A band meeting the global high threshold pays for a multiplicative width
`Q * n^.0005` and still satisfies the lower endpoint of the local window. -/
theorem band_lower {n K Q t : ℝ} (hK : 0 < K) (b : Budget n Q K 0.0005)
    (ht : 0 < t) (hit : globalRank n K ≤ Q*n^(0.0005:ℝ)*t) : n^(0.246:ℝ)*K^2 ≤ t := by
  have hq := (b.logs hK).loss
  obtain ⟨hn,h16,_,_⟩ := b
  have n0 := zero_lt_one.trans hn
  have q0 : 0 < Q := by linarith
  unfold globalRank at hit
  have l := logMono hn (by positivity) hit
  collect_logs at l
  log_goal hn; linarith only [hq,l]

/-- Obtain BOTH upper-window tests from the hereditary rank-band rectangle,
not from an a priori global bound on K. A band has minimum B-degree t, so
t≤U and tV≤m. This lemma is the scalar use of the capped rectangle. -/
theorem band_window {n K Q d t U V m : ℝ} (hK : 0 < K) (b : Budget n Q K 0.0005)
    (hd : d = K*sqrt n) (ht : n^(0.246:ℝ)*K^2 ≤ t) (u : 0 < U) (v : 0 < V)
    (htu : t ≤ U) (hu : U ≤ Q*d) (hm : d^2 ≤ Q*m) (hv : t*V ≤ m)
    (hcap : m ≤ Q*K*max U V * sqrt (min U V)) :
    U ≤ V ∧ K ≤ n^(0.01:ℝ) ∧ t ≤ n^(0.265:ℝ) := by
  have lq := (b.logs hK).loss
  obtain ⟨hn,h16,_,_⟩ := b
  have n0 := zero_lt_one.trans hn
  have q0 : 0 < Q := by linarith
  have d0 : 0 < d := hd ▸ by positivity
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) hv
  have ld := congrArg (Real.logb n) hd
  rw [Real.sqrt_eq_rpow] at ld
  have lt := logMono hn (by positivity) ht
  have lu := logMono hn u hu
  have ltu := logMono hn t0 htu
  have lmass := logMono hn (by positivity) hm
  have lv := logMono hn (by positivity) hv
  collect_logs at ld lt lu ltu lmass lv
  have huv : U ≤ V := by
    by_contra! h
    rw [max_eq_left h.le,min_eq_right h.le,sqrt_eq_rpow] at hcap
    have lc := logMono hn m0 hcap
    collect_logs at lc
    linarith only [logMono hn v h.le,lt,ld,ltu,lu,lc,lq,lmass]
  rw [max_eq_right huv,min_eq_left huv,sqrt_eq_rpow] at hcap
  have lc := logMono hn m0 hcap
  collect_logs at lc
  refine ⟨huv,?_,?_⟩ <;> log_goal hn <;> linarith only [lc,lv,lt,lu,lq,ld]

/-- The standard preliminary `P₀ ≳ t m²/d` and `m ≳ d²` estimates give the
arm-scale hypothesis for excision with explicit losses. `A` may absorb all
fixed constants and polylogs from choosing the high band. -/
theorem raw_local_mass {d t m A P₀ : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (hm' : d^2 ≤ A*m) (hr : t*m^2 ≤ A*d*P₀) : d^3*t ≤ A^3*P₀ := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg d) hm' 2) ht
  have h' := mul_le_mul_of_nonneg_left hr (sq_nonneg A)
  apply le_of_mul_le_mul_right (a := d) _ hd
  nlinarith only [h,h']

/-- The exact partition upper inequality plus a relative error bound retains
at least half the scale. Combined with `local_excision_numbers`, this is a
lower bound on the count of STRICT low-rank arms on the local branch. -/
theorem survives_excision {n Q d t raw low err : ℝ} (hn : 2 ≤ n^(0.01:ℝ))
    (hQ : 0 < Q) (he : 0 ≤ err) (hraw : d^3*t ≤ Q*raw) (hp : raw ≤ low+err)
    (hl : n^(0.01:ℝ)*err ≤ d^3*t/Q) : d^3*t ≤ (2*Q)*low := by
  have h₁ := mul_le_mul_of_nonneg_right hn he
  have h₂ := (le_div_iff₀ hQ).mp (h₁.trans hl)
  have h₃ := mul_le_mul_of_nonneg_left hp hQ.le
  nlinarith only [h₂,h₃,hraw]

/-- Convert a pure `a` scale to `K*sqrt n`. -/
theorem pure_scale {n a : ℝ} (hn : 0 < n) : n^a = n^(a-1/2)*sqrt n := by
  rw [sqrt_eq_rpow,← rpow_add hn,sub_add_cancel]

/-- The pure-a rectangle cap on a subshore of size z≤n implies the record
cap with K=n^(a−1/2), EVEN for z=0 or a=1/2. Thus f239 does not require a
second family of near and far exponent choices for the arithmetic. -/
theorem pure_cap {n a z : ℝ} (ha : 1/2 ≤ a) (hz : 0 ≤ z) (hzn : z ≤ n) :
    z^a ≤ n^(a-1/2)*sqrt z := by
  rw [sqrt_eq_rpow]
  calc
    z^a = z^(a-1/2) * z^(1/2:ℝ) := by
      rw [← rpow_add_of_nonneg hz (sub_nonneg.mpr ha) (by norm_num : (0:ℝ) ≤ 1/2),sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow hz hzn (sub_nonneg.mpr ha)) (by positivity)

theorem pure_rank {n a : ℝ} (hn : 0 < n) : globalRank n (n^(a-1/2)) = n^(2*a-0.753) := by
  unfold globalRank
  rw [← rpow_mul_natCast hn.le,← rpow_add hn]
  congr 1; push_cast; ring

/-- Eliminate the square in a hereditary rectangle cap (allows empty shores). -/
theorem unsquare_cap {m C U V : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h : m^2 ≤ C^2*(max U V)^2*min U V) : m ≤ C*max U V*sqrt (min U V) := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  simpa only [mul_pow,sq_sqrt (le_min hu hv)] using h

private theorem dense_with_backtrack {U V Δ T z m : ℝ} (hu : 0 < U) (hv : 0 < V)
    (hd : Δ ≤ z) (hT : T ≤ z) (hm : 4*(U*V)*z ≤ m^2) : 2*(U*V)*(Δ+T-1) ≤ m^2 := by
  have h := mul_le_mul_of_nonneg_left (show Δ+T-1 ≤ 2*z by linarith) (show 0 ≤ 2*(U*V) by positivity)
  linarith only [h,hm]

/-- Supply the density test and the precise split mass S=m³/(4UV) for the
global `dense_low_or_dyadic_split`. No degree lower bound. -/
theorem global_split_inputs {n K Q d U V Δ T m : ℝ} (hK : 0 < K) (b : Budget n Q K 0.00005)
    (hd : d = K*sqrt n) (u : 0 < U) (v : 0 < V) (hu : U ≤ n) (hv : V ≤ n)
    (hΔ : Δ ≤ Q*d) (hT : T ≤ Q*d) (hm : n*d ≤ Q*m) :
    2*(U*V)*(Δ+T-1) ≤ m^2 ∧ n*d^3/(4*Q^3) ≤ m^3/(4*(U*V)) := by
  obtain ⟨_,l4,_,lq,lk⟩ := b.logs hK
  obtain ⟨hn,h16,_,_⟩ := b
  have n0 := zero_lt_one.trans hn
  have q0 : 0 < Q := by linarith
  have d0 : 0 < d := hd ▸ by positivity
  have m0 : 0 < m := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hm) q0.le
  have ld := congrArg (Real.logb n) hd
  rw [sqrt_eq_rpow] at ld
  have lu := logMono hn u hu
  have lv := logMono hn v hv
  have lm := logMono hn (by positivity) hm
  collect_logs at ld lu lv lm
  exact ⟨dense_with_backtrack u v hΔ hT (by log_goal hn; linarith only [lu,lv,ld,l4,lq,lk,lm]),
    by log_goal hn; linarith only [lu,lv,lm]⟩

/-- Substitute the root payment from `HeavyBand` and the previous split mass.
Use L = n.log2 + 1. The band has W actual edges. -/
theorem paid_band_mass {n Q d U Δ L W S : ℝ} (hn : 0 < n) (hQ : 0 < Q) (hd : 0 < d)
    (hU : U ≤ n) (hΔ : Δ ≤ Q*d) (Δ0 : 0 ≤ Δ) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hS : n*d^3/(4*Q^3) ≤ S) (hpaid : S ≤ 2*U*Δ*L*W) : d^2 ≤ (8*Q^4*L)*W := by
  have h : n*d^3/(4*Q^3) ≤ 2*n*(Q*d)*L*W := (hS.trans hpaid).trans (by gcongr)
  have h' := (div_le_iff₀ (show 0 < 4*Q^3 by positivity)).mp h
  apply le_of_mul_le_mul_right (a := n*d) _ (by positivity)
  nlinarith only [h']

/-- Entropy from the *actual* dyadic band count in `HeavyBand` is polylogarithmic. -/
theorem dyadic_loss (n : ℕ) : 1+(n.log2:ℝ) ≤ (1+(Real.log 2)⁻¹)*max 1 (Real.log n) := by
  have h := Real.log2_le_logb n
  rw [Real.logb,div_eq_mul_inv] at h
  have hp : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have h' := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (Real.log n)) hp
  linarith only [h,h',le_max_left (1:ℝ) (Real.log n)]

/-- Local density test for `arms_cubic_of_dense`, AND its resulting raw scale.
Here Q may already include the band-payment loss. V≤m/t is `right_size`.
The first conclusion lets the caller use m³≤2UV·raw; the second translates
it to d³t≤2Q³·raw. This is prior to rank excision. -/
theorem local_split_inputs {n K Q d t U V Δ T m : ℝ} (hK : 0 < K) (b : Budget n Q K 0.001)
    (hd : d = K*sqrt n) (ht : n^(0.246:ℝ)*K^2 ≤ t) (u : 0 < U) (v : 0 < V) (m0 : 0 < m)
    (htu : t ≤ U) (hu : U ≤ Q*d) (hv : V ≤ m/t) (hΔ : Δ ≤ Q*d) (hT : T ≤ Q*t)
    (hm : d^2 ≤ Q*m) : 2*(U*V)*(Δ+T-1) ≤ m^2 ∧ d^3*t/(2*Q^3) ≤ m^3/(2*(U*V)) := by
  obtain ⟨_,l4,_,lq,lk⟩ := b.logs hK
  obtain ⟨hn,h16,_,_⟩ := b
  have n0 := zero_lt_one.trans hn
  have q0 : 0 < Q := by linarith
  have d0 : 0 < d := hd ▸ by positivity
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have lw := logMono hn (by positivity) ht
  have lu := logMono hn u hu
  have lv := logMono hn v hv
  have lm := logMono hn (by positivity) hm
  collect_logs at lw lu lv lm
  have hx : Δ ≤ Q^2*d := hΔ.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by decide)) d0.le)
  have hy : T ≤ Q^2*d := hT.trans ((mul_le_mul_of_nonneg_left (htu.trans hu) q0.le).trans_eq (by ring))
  refine ⟨dense_with_backtrack u v hx hy ?_,?_⟩
  · log_goal hn; linarith only [lu,lv,lm,lw,lq,l4,lk]
  · log_goal hn; linarith only [lu,lv,lm]

end Erdos713.WireNumerics
