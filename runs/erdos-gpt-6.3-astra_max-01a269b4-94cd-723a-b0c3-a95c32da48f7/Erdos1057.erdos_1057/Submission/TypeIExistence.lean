import Submission.StockLabels

/-! # Unconditional Type I weights

All sufficiently large scales admit nonnegative weights with smooth
predecessors satisfying both Type I estimates. The additional Type II
estimate would have to hold for the *same* weights used in Type I.
-/

namespace Erdos1057
open Filter Finset
open scoped Topology

private theorem stock_real (A B J : ℕ) (S T : Finset ℕ) :
    ∃ w : ℕ → ℝ, (∀ z, 0 ≤ w z) ∧ ∀ z, (w z:ℂ) =
      shiftWeight A B (stockWeight S) (divisorLabel J (stockWeight T)) z := by
  let f (S : Finset ℕ) (x : ℕ) : ℝ := if x ∈ S then (x:ℝ)/S.card else 0
  let g (b : ℕ) : ℝ := ∑ e ∈ Ico 1 (J+1), if e ∣ b then f T e else 0
  refine ⟨fun z => ∑ a ∈ Ico 1 (A+1), ∑ b ∈ Ico 1 (B+1),
    if a*b+1=z then f S a * g b else 0,?_,?_⟩
  · intro z
    dsimp only [g,f]
    positivity
  · intro z
    simp [f,g,stockWeight,shiftWeight,divisorLabel,apply_ite]

/-- The support, upper bound and Type I properties, independent of the
choice of the Vaughan cutoff inside Type II. -/
def TypeIWeight (a l n : ℕ) (w : ℕ → ℝ) : Prop :=
  let X := n^(20*l)
  (∀ z ∈ Ioc (X/4) X, 10000 * w z * Real.log X ≤ (n:ℝ)) ∧
  (∀ z ∈ Ioc (X/4) X, 0 < w z → ∀ q ∈ (z-1).primeFactors, q ≤ n^a) ∧
  ∀ c : ArithmeticFunction ℝ, (∀ i, |c i| ≤ 1 + Real.log i) →
    (∀ i, (n^l)^2 < i → c i = 0) →
    1000 * |convError X w c ArithmeticFunction.log| ≤ (X : ℝ) ∧
    1000 * |convError X w c ArithmeticFunction.zeta| ≤ (X : ℝ)

set_option exponentiation.threshold 1024 in
/-- Uniform implication; does not use the Type II assumption. -/
theorem typeI_of_labels (a l k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ P C (v : FactorLabels ((n^l)^2) (n^(20*l)) (n^a) P k C)
      (w : ℕ → ℝ), P^1000 ≤ n → P^100 * (n*v.A*v.J + (n^l)^2) ≤ n^(20*l) →
      (∀ z, (w z:ℂ) = v.weight z) → TypeIWeight a l n w := by
  filter_upwards [divisor_small (20*l) ((2*k+2)*2), divisor_small (20*l) 1]
    with n hdiv ht
  intro P C v w hp hAJ hw
  have ht' : ∀ d : ℕ, d ≤ (n^l)^2 → d.divisors.card ≤ n := fun d hd => by
    simpa using ht d (hd.trans v.hDX)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact weight_cap v hp (hdiv _ ((Nat.sub_le z 1).trans (mem_Ioc.mp hz).2)) (hw z)
  · intro z hz hwz
    refine v.smooth (mem_Ioc.mp hz).2 ?_
    rw [← hw]
    exact_mod_cast hwz.ne'
  · intro c hc hs
    obtain ⟨h₁,h₂⟩ := (v.data n ht').typeI hw c hc hs
    have hv := v.data_loss n ht' hAJ
    constructor <;> linarith only [h₁,h₂,hv]

/-- Existence without a primality, smooth-shift or distribution hypothesis. -/
theorem typeI_weight_exists {l : ℕ} (hl : 1 ≤ l) :
    ∀ᶠ n in atTop, ∃ w : ℕ → ℝ, (∀ z, 0 ≤ w z) ∧ TypeIWeight 5 l n w := by
  filter_upwards [factor_labels_exist hl, typeI_of_labels 5 l 0] with n hv h
  obtain ⟨P,C,v,hp,hAJ,S,T,hf,hu⟩ := hv
  obtain ⟨w,hpos,hw⟩ := stock_real v.A v.B v.J S T
  refine ⟨w,hpos,h P C v w hp hAJ ?_⟩
  intro z
  rw [hw, FactorLabels.weight,hf,hu]

theorem carmichael_of_typeII_weight {a : ℕ} (ha : 1000000 ≤ a)
    (h : ∀ M : ℕ, ∃ l : ℕ, M ≤ l ∧ ∀ᶠ n : ℕ in atTop, ∃ w : ℕ → ℝ,
      TypeIWeight a l n w ∧ TypeII (n^l) (n^(20*l)) w) :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
  apply carmichael_of_smooth_shifts ha
  intro M
  obtain ⟨l,hl,hw⟩ := h (M+1)
  refine ⟨20*l,by omega,?_⟩
  filter_upwards [hw,smooth_of_sieve_weight_at (a := a) (l := l)
    (by omega : 4 ≤ 20*l) (by omega)] with n hh hs
  obtain ⟨w,⟨hm, hp, hI⟩, hII⟩ := hh
  exact hs ⟨w,hm,hp,hI,hII⟩

end Erdos1057
