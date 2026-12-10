import Submission.FrameRectGood

/-! # Tuple/trace API on the same finite label set as f356 `FlatCycleMix`

`moment4` and `rectangle` have the bodies of f356, and `tupleRatio` uses precisely
the `univ.lcm` period of f191/f201. No Fourier or trace theorem is needed here. -/

noncomputable section
namespace Erdos773.FrameRectGood
open Finset FrameLag
open scoped BigOperators
variable {α : Type*}

def rectangle (h : α → ℤ) (v : Fin 4 → α) := h (v 0) + h (v 3) = h (v 1) + h (v 2)

def allGood (F : α → ℕ) (B : ℕ) (v : Fin 4 → α) :=
  ∀ i j : Fin 4, i < j → (F (v i)).gcd (F (v j)) ≤ B

theorem allGood_iff (F : α → ℕ) (B : ℕ) (v : Fin 4 → α) :
    allGood F B v ↔ good4 F B (v 0) (v 1) (v 2) (v 3) := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), ⟨h 0 2 (by decide), h 1 2 (by decide)⟩,
      h 0 3 (by decide), h 1 3 (by decide), h 2 3 (by decide)⟩
  · rintro ⟨h₀₁, ⟨h₀₂,h₁₂⟩, h₀₃, h₁₃, h₂₃⟩ i j hij
    fin_cases i <;> fin_cases j <;> first | assumption | exact absurd hij (by decide)

theorem not_allGood_iff (F : α → ℕ) (B : ℕ) (v : Fin 4 → α) :
    ¬ allGood F B v ↔ ∃ i j : Fin 4, i < j ∧ B < (F (v i)).gcd (F (v j)) := by
  simp [allGood]

/-- The table sampling factor on f201's *common grid*. -/
def tupleRatio (s : α → ℕ) (v : Fin 4 → α) : ℝ :=
  ((∏ j, s (v j) : ℕ) : ℝ) / ((univ.lcm (s ∘ v) : ℕ) : ℝ)

theorem univ_lcm_four (s : Fin 4 → ℕ) : univ.lcm s = lcm4 (s 0) (s 1) (s 2) (s 3) := by
  rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp [lcm4, lcm_eq_nat_lcm, Nat.lcm_assoc]

theorem tupleRatio_eq (s : α → ℕ) (v : Fin 4 → α) :
    tupleRatio s v = ratio4 (s (v 0)) (s (v 1)) (s (v 2)) (s (v 3)) := by
  simp only [tupleRatio, univ_lcm_four, Fin.prod_univ_four, Nat.cast_mul, ratio4, Function.comp_apply]

/-- Definitionally f356 `FlatCycleMix.moment4`, including its choice of decidability. -/
def moment4 (X : Finset α) (p : α → ℝ) (P : (Fin 4 → α) → Prop) (G : (Fin 4 → α) → ℝ) : ℝ := by
  classical exact ∑ v : Fin 4 → ↥X, if P (fun j ↦ (v j : α)) then (∏ j, p (v j)) * G (fun j ↦ (v j : α)) else 0

private theorem fourSum {V : Type*} [AddCommMonoid V] (X : Finset α) (f : α → α → α → α → V) :
    (∑ v : Fin 4 → ↥X, f (v 0) (v 1) (v 2) (v 3)) =
      ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ X, f a b c d := by
  let e : (↥X × ↥X × ↥X × ↥X) ≃ (Fin 4 → ↥X) :=
    { toFun := fun x ↦ ![x.1,x.2.1,x.2.2.1,x.2.2.2], invFun := fun v ↦ (v 0,v 1,v 2,v 3)
      left_inv := fun _ ↦ rfl, right_inv := fun v ↦ by funext j; fin_cases j <;> rfl }
  rw [← e.sum_comp (fun v ↦ f (v 0) (v 1) (v 2) (v 3))]
  simp only [Fintype.sum_prod_type]
  change (∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ d : ↥X, f a b c d) = _
  simp_rw [← sum_coe_sort (s := X)]

/-- No restriction to distinct rows or lags and no renormalization on good tuples. -/
theorem fourMass_eq_moment4 (X : Finset α) (m : α → ℝ) (h : α → ℤ) (F s : α → ℕ) (B : ℕ) :
    fourMass X m h F s B = moment4 X m (fun v ↦ rectangle h v ∧ allGood F B v) (tupleRatio s) := by
  classical
  unfold moment4
  simp only [rectangle, allGood_iff, tupleRatio_eq, Fin.prod_univ_four]
  symm
  exact fourSum X (fun x y z t ↦ if h x + h t = h y + h z ∧ good4 F B x y z t then
    m x*m y*m z*m t*ratio4 (s x) (s y) (s z) (s t) else 0)

/-- An injective change of physical labels transports the *whole* weighted observable.
For example a half-frame chart can reindex triples; no fiber cardinal factor appears. -/
theorem fourMass_image {β : Type*} [DecidableEq β] (X : Finset α) (f : α → β) (hi : Set.InjOn f X)
    (m : β → ℝ) (h : β → ℤ) (F s : β → ℕ) (B : ℕ) :
    fourMass (X.image f) m h F s B = fourMass X (m ∘ f) (h ∘ f) (F ∘ f) (s ∘ f) B := by
  simp only [fourMass, sum_image hi, Function.comp_apply, good4]

/-- In particular a globally positive extension of `s` can be used for a DFT instance. -/
theorem fourMass_congr (X : Finset α) {m m' : α → ℝ} {h h' : α → ℤ} {F F' s s' : α → ℕ} (B : ℕ)
    (hm : Set.EqOn m m' X) (hh : Set.EqOn h h' X) (hF : Set.EqOn F F' X) (hs : Set.EqOn s s' X) :
    fourMass X m h F s B = fourMass X m' h' F' s' B := by
  unfold fourMass
  refine sum_congr rfl (fun a ha ↦ sum_congr rfl (fun b hb ↦ sum_congr rfl (fun c hc ↦ sum_congr rfl (fun d hd ↦ ?_))))
  simp only [good4, hm ha, hm hb, hm hc, hm hd, hh ha, hh hb, hh hc, hh hd,
    hF ha, hF hb, hF hc, hF hd, hs ha, hs hb, hs hc, hs hd]

variable {U : Finset Row} {A : Row → Finset ℤ} {p : Row → ℝ} {q : Row → ℤ → ℝ}
variable {H M B P : ℕ} {Kbox Crow K H₀ D N T : ℝ}

/-- Direct `hJgood` input to f356; the lag signs and physical triple labels are unchanged. -/
theorem frame_good_moment_le (S : Sieve U p H M B Kbox Crow) (L : Conditional U A q K H₀)
    (i : Fin 3) (hK : 0 < K) (hH : 0 < H₀) (hD : 0 < D) (scale : D*H₀=N)
    (lengths : ∀ u ∈ U, D ≤ K*(mag i u) ∧ (mag i u:ℝ) ≤ K*H₀)
    (hd : ∀ u ∈ U, 0 < mag i u ∧ mag i u ≤ P) (hs : ∀ u ∈ U, 0 < period i u ∧ period i u ≤ P)
    (divcap : ∀ n : ℕ, n ≤ P^4 → (n.divisors.card:ℝ) ≤ T) :
    moment4 (triplesOf U A) (joint p q) (fun v ↦ rectangle (lag i) v ∧ allGood (FrameBox.key ∘ row) B v)
      (tupleRatio (period i ∘ row)) ≤ 27*K^8 * (T * (9*Kbox^2*Crow*T^3))^3 / N := by
  rw [← fourMass_eq_moment4]
  apply (le_div_iff₀ (scale ▸ mul_pos hD hH)).mpr
  rw [mul_comm]
  exact frame_good_rectangle_le S L i hK hH hD scale lengths hd hs divcap

end Erdos773.FrameRectGood
