import Submission.E66Counts
import Submission.E66Chernoff

/-! Chernoff on the *single* countable product from which the eventual sample is taken. -/
noncomputable section
open MeasureTheory ProbabilityTheory E66Product E66Chernoff Finset Real
namespace E66Certificate

/-- Independent, not necessarily identically distributed Bernoulli selectors on all keys. -/
abbrev keyLaw (p : ℕ → unitInterval) : Measure Coins :=
  Measure.infinitePi fun j ↦ bernoulliMeasure true false (p j)

lemma keyLaw_iIndepBit (p : ℕ → unitInterval) : iIndepFun (keyBit (ι := ℕ)) (keyLaw p) :=
  iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ (b.toNat : ℝ)) fun _ ↦ measurable_from_top

lemma keyLaw_integral_bit (p : ℕ → unitInterval) (j : ℕ) :
    (∫ ω, keyBit j ω ∂keyLaw p) = (p j : ℝ) := by
  let f (b : Bool) : ℝ := b.toNat
  calc
    _ = ∫ b, f b ∂(keyLaw p).map (fun ω ↦ ω j) :=
      (integral_map (measurable_pi_apply j).aemeasurable
        (measurable_from_top (f := f)).aestronglyMeasurable).symm
    _ = _ := by rw [Measure.infinitePi_map_eval]; simp [integral_bernoulliMeasure, f]

lemma keyLaw_integral_query (p : ℕ → unitInterval) {u v : ℕ} (huv : u ≠ v) :
    (∫ ω, keyQuery u v ω ∂keyLaw p) = (p u : ℝ) * (p v : ℝ) := by
  unfold keyQuery
  rw [((keyLaw_iIndepBit p).indepFun huv).integral_fun_mul_eq_mul_integral
      (measurable_keyBit _).aestronglyMeasurable (measurable_keyBit _).aestronglyMeasurable,
    keyLaw_integral_bit, keyLaw_integral_bit]

lemma keyLaw_iIndepQuery {ι : Type*} (p : ℕ → unitInterval) (u v : ι → ℕ)
    (hK : Pairwise (fun a b ↦ Disjoint ({u a, v a} : Finset ℕ) {u b, v b})) :
    iIndepFun (fun a ↦ keyQuery (u a) (v a)) (keyLaw p) := by
  apply iIndepFun_infinitePi_of_dependsOn _ (fun a ↦ (({u a, v a} : Finset ℕ) : Set ℕ))
    (fun _ _ h ↦ disjoint_coe.mpr (hK h)) (fun _ ↦ measurable_keyQuery _ _)
  intro a x y hxy
  simp only [keyQuery, keyBit, hxy (u a) (by simp), hxy (v a) (by simp)]

/-- Chernoff deviation for the good part for a *single* target. -/
lemma measure_good_tail (h : Host) (P : Parts h) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (keyLaw h.bias).real {ω | ε * h.mass n (P.good n) ≤ |score h n (P.good n) ω - h.mass n (P.good n)|} ≤
      2 * exp (-(ε^2 * h.mass n (P.good n) / 3)) := by
  let s := P.good n
  let X (a : s) := keyQuery (h.key a) (h.key (n-a))
  have hi : iIndepFun X (keyLaw h.bias) := keyLaw_iIndepQuery h.bias _ _
    fun a b hab ↦ P.match_good n a.property b.property (Subtype.val_injective.ne hab)
  have hm (a : s) : AEMeasurable (X a) (keyLaw h.bias) := (measurable_keyQuery _ _).aemeasurable
  have hb (a : s) : ∀ᵐ ω ∂keyLaw h.bias, X a ω ∈ Set.Icc 0 1 :=
    Filter.Eventually.of_forall (keyQuery_mem_Icc _ _)
  have hM : meanSum (keyLaw h.bias) univ X = h.mass n s := by
    simp only [meanSum, X, keyLaw_integral_query _ (P.good_noLoop n _ (Subtype.property _)),
      Host.mass]
    exact sum_coe_sort s (fun a ↦ (h.bias (h.key a) : ℝ) * (h.bias (h.key (n-a)) : ℝ))
  have hS (ω : Coins) : ∑ a, X a ω = score h n s ω :=
    sum_coe_sort s (fun a ↦ keyQuery (h.key a) (h.key (n-a)) ω)
  simpa only [hM, hS, mul_one] using
    measure_abs_sub_mean_le (I := univ) hi hm (fun a _ ↦ hb a) zero_lt_one hε hε'

/-- A profile is a set rather than a multiset: disjointness of good supports guarantees that
no query is lost by taking the image of the edge map. -/
lemma edge_injOn_good (h : Host) (P : Parts h) (n : ℕ) :
    (P.good n : Set ℕ).InjOn (h.edge n) := by
  intro a ha b hb hab
  by_contra ne
  have hd := disjoint_left.mp (P.match_good n ha hb ne)
  have he : h.key a = h.key b := congrArg Prod.fst hab
  exact hd (a := h.key a) (by simp [Host.support]) (by simp [Host.support, he])

end E66Certificate
