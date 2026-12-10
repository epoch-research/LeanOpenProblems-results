import Submission.Proof.BillWallsPhysical

/-! # A usable growing-scale obstruction, including the ordinary coefficient
Fixed-degree thresholds do not by themselves justify choosing a power of `n`.
Here the polynomial coefficient of the *full* ordinary captured count is
paid explicitly at one power scale. All exponents below are absolute. -/
namespace BillWalls
noncomputable section
open Audit104 Audit104.SpanWall HeightCalibrate HeightCalibrate.Reading Finset Module Filter
open scoped Classical Topology
universe u i j t

def ordinaryRate (n k : ℕ) : ℝ := ((StaticPayoff.degreeConstant*(8*k.sqrt+1)^StaticPayoff.degreeExponent:ℕ):ℝ)*(n:ℝ)^(-StaticPayoff.sigma)

/-- In particular `ordinaryRate n k < P.captured` is a finite
contradiction test. No evaluation of a gigantic rank coefficient needed. -/
theorem AtDensity.saving {F : Type u} {I : Type i} {E : Type j} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] {P : Prices} {B N : ℕ} {f : ℕ → ℝ} (s : AtDensity.{u,i,j} B f P N)
    {T : Slots I E} {A : Finset E} {R : Reading I E F} (O : Calibrated B T A R) (g : R.Good T A) (hB : 0 < B)
    (hn : N ≤ T.pins.card) (mix : (O.frame g).UniformMixed ℂ f) (jet : StaticPayoff.Jet (O.ordinary g))
    (sync : Synced R (used T O.keep) jet.pinVel) {k : ℕ} (hk : P.start ≤ k) (kn : k ≤ T.pins.card)
    {ι : Type t} [Fintype ι] (b : Basis ι (RatFunc ℂ) F) (small : ((basisDiv b).degree:ℝ) ≤ P.seedCoeff*k.sqrt*O.J) :
    P.captured ≤ ordinaryRate T.pins.card k := by
  obtain ⟨r,_,_,walls⟩ := s.matched_walls O g hB hn mix jet sync
  obtain ⟨S,_,large,_,p,q,hp,hq,dp,dq,_,count⟩ := walls hk kn b small
  have cap := StaticPayoff.captured_count (layout (O.ordinary g) r) jet p q hp hq dp dq
  have eq : (O.ordinary g).pins.card = (O.frame g).n := card_image_of_injOn (g.mono O.keep_sub).pins
  have price := StaticPayoff.fullPrice_poly (8*k.sqrt)
  have power := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) (O.ordinary g).pins.card)
    (Nat.cast_le.mpr (eq ▸ width O g)) (show 0 ≤ 2-StaticPayoff.sigma by linarith only [StaticPayoff.sigma_le_half])
  have h := large.trans ((Nat.cast_le.mpr count).trans (cap.trans (mul_le_mul (Nat.cast_le.mpr price) power
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))))
  have npos := P.start_pos.trans_le (hk.trans kn)
  have hnz := (pow_pos (Nat.cast_pos.mpr npos : 0 < (T.pins.card:ℝ)) 2).ne'
  simpa only [ordinaryRate,mul_div_cancel_right₀ _ hnz] using StaticPayoff.relative_of_count npos h

/-- Exponent of the wall degree (not its square). We take `k` to be an
exact integer square to avoid any mispricing of nested floors. -/
def gamma : ℝ := StaticPayoff.sigma/(2*((StaticPayoff.degreeExponent:ℝ)+1))
def batchScale (n : ℕ) := ⌊(n:ℝ)^gamma⌋₊ ^ 2

theorem gamma_pos : 0 < gamma := div_pos StaticPayoff.sigma_pos (by positivity)

private theorem gamma_budgets : 2*gamma ≤ 1 ∧ gamma*StaticPayoff.degreeExponent ≤ StaticPayoff.sigma/2 := by
  generalize h : (StaticPayoff.degreeExponent:ℝ) = p
  have hp : 0 ≤ p := h ▸ Nat.cast_nonneg _
  unfold gamma; rw [h]; have hd : 0 < 2*(p+1) := by linarith
  constructor
  · rw [mul_div_assoc',div_le_iff₀ hd]; linarith only [StaticPayoff.sigma_le_half,hp]
  · rw [div_mul_eq_mul_div,div_le_iff₀ hd]; linarith only [StaticPayoff.sigma_pos]

private theorem price_bound (A p n m : ℕ) {δ σ : ℝ} (hn : 1 ≤ (n:ℝ)) (hd : 0 ≤ δ)
    (hm : (m:ℝ) ≤ (n:ℝ)^δ) (budget : δ*p ≤ σ/2) :
    ((A*(8*m+1)^p:ℕ):ℝ)*(n:ℝ)^(-σ) ≤ ((A:ℝ)*9^p)*(n:ℝ)^(-(σ/2)) := by
  have np : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have sz : 8*(m:ℝ)+1 ≤ 9*(n:ℝ)^δ := by linarith only [hm,Real.one_le_rpow hn hd]
  push_cast
  calc
    _ ≤ ((A:ℝ)*(9*(n:ℝ)^δ)^p)*(n:ℝ)^(-σ) := by gcongr
    _ = ((A:ℝ)*9^p)*(n:ℝ)^(δ*p-σ) := by rw [mul_pow,← Real.rpow_mul_natCast np.le,Real.rpow_sub np,Real.rpow_neg np.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [budget])) (by positivity)

/-- Fixed positive power savings dominate *any* fixed price. -/
theorem eventually_price (A : ℝ) {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) : ∃ N : ℕ, ∀ n ≥ N, A*(n:ℝ)^(-δ) < c := by
  have h := (tendsto_rpow_neg_atTop hd).comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ ↦ A*(n:ℝ)^(-δ)) atTop (𝓝 0) := by simpa using h.const_mul A
  exact eventually_atTop.mp (h'.eventually_lt_const hc)

theorem power_window (P : Prices) : ∃ M : ℕ, ∀ n ≥ M, P.start ≤ batchScale n ∧ batchScale n ≤ n ∧
    (n:ℝ)^gamma/2 ≤ (batchScale n).sqrt ∧ ordinaryRate n (batchScale n) < P.captured := by
  obtain ⟨H,price⟩ := eventually_price ((StaticPayoff.degreeConstant:ℝ)*9^StaticPayoff.degreeExponent)
    (half_pos StaticPayoff.sigma_pos) P.captured_pos
  obtain ⟨U,size⟩ := eventually_atTop.mp (((tendsto_rpow_atTop gamma_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (P.start:ℝ) 2))
  refine ⟨max 1 (max H U),?_⟩; intro n hn
  have npos : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr ((le_max_left ..).trans hn)
  have big := size n ((le_max_right H U).trans ((le_max_right ..).trans hn))
  change max (P.start:ℝ) 2 ≤ (n:ℝ)^gamma at big
  let m := ⌊(n:ℝ)^gamma⌋₊
  have flo : (m:ℝ) ≤ (n:ℝ)^gamma := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have st : P.start ≤ m := Nat.le_floor ((le_max_left ..).trans big)
  refine ⟨st.trans (Nat.le_self_pow (by decide) m),?_,?_,?_⟩
  · have b : (m:ℝ)^2 ≤ n := (pow_le_pow_left₀ (Nat.cast_nonneg _) flo 2).trans (by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      exact (Real.rpow_le_rpow_of_exponent_le npos (by simpa [mul_comm] using gamma_budgets.1)).trans_eq (Real.rpow_one _))
    exact_mod_cast b
  · rw [batchScale,Nat.sqrt_eq']; linarith only [Nat.lt_floor_add_one ((n:ℝ)^gamma),(show (2:ℝ) ≤ (n:ℝ)^gamma from (le_max_right ..).trans big)]
  · unfold ordinaryRate; rw [batchScale,Nat.sqrt_eq']
    exact (price_bound _ _ _ m npos gamma_pos.le flo gamma_budgets.2).trans_lt (price _ ((le_max_left H U).trans ((le_max_right ..).trans hn)))

/-- Explicit matched density contradiction against any upper envelope below
`(seedCoeff/2) n^γ J`, on the SAME field and clock. Fixed overheads are
allowed at any smaller exponent, not at cost one for every field. -/
theorem AtDensity.power_obstruction {P : Prices} {N B : ℕ} {f : ℕ → ℝ} (s : AtDensity.{u,i,j} B f P N) (hB : 0 < B) :
    ∃ M : ℕ, ∀ {F : Type u} {I : Type i} {E : Type j} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] {T : Slots I E} {A : Finset E} {R : Reading I E F}
    (O : Calibrated B T A R) (g : R.Good T A), M ≤ T.pins.card → (O.frame g).UniformMixed ℂ f →
    ∀ jet : StaticPayoff.Jet (O.ordinary g), Synced R (used T O.keep) jet.pinVel →
    ∀ {ι : Type t} [Fintype ι] (b : Basis ι (RatFunc ℂ) F), P.seedCoeff/2*(T.pins.card:ℝ)^gamma*O.J < ((basisDiv b).degree:ℝ) := by
  obtain ⟨M,win⟩ := power_window P
  refine ⟨max N M,?_⟩; intro F I E _ _ _ _ _ T A R O g hn mix jet sync ι _ b
  obtain ⟨hk,kn,hs,cheap⟩ := win T.pins.card ((le_max_right ..).trans hn)
  by_contra! small
  apply not_le_of_gt cheap (s.saving O g hB ((le_max_left ..).trans hn) mix jet sync hk kn b (small.trans ?_))
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs P.seed_pos.le) O.positive.le
  linarith only [h]

end
end BillWalls
