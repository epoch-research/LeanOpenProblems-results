import Submission.Proof.Transverse57
import Submission.Proof.DivisorBox57
import Submission.Proof.SquareExpansion57
import Submission.Proof.ProductBudget57

/-! # A two-axis sieve at a nonzero product digit

Both axes consist of actual rough integers. Their containing intervals, and
therefore the moments of the weights, need not have the same origin. We use
the modular hyperbola estimate at the prime being charged, not at the entire
period of the original word.
-/
namespace Erdos970.Research.Sheet57
open Finset Real Filter
noncomputable section

/-- Sieve condition on one literal multiplicative factor. -/
def RoughAt (Q : ℕ) (i : ℤ) := ∀ p ∈ Nat.primesLE Q, ¬ (p : ℤ) ∣ i

/-- Price a numerical nonzero digit without assuming injectivity of the
integer product map. This is an upper bound on ordered pairs. -/
theorem sifted_product_fibre {Q x q : ℕ} [Fact q.Prime] {c : ZMod q} (hc : c ≠ 0)
    (hq : Q^2 < q) (hx : x ≤ q) {a b : ℤ} {A B : Finset ℤ}
    (hA : A ⊆ Ico a (a+x)) (hB : B ⊆ Ico b (b+x))
    (ha : ∀ u ∈ A, RoughAt Q u) (hb : ∀ v ∈ B, RoughAt Q v) :
    (productCount A B q c : ℝ) * (G Q)^4 ≤
      ((x:ℝ)*G Q + 64*(Q:ℝ)^2)^2/(q:ℝ) +
      (3:ℝ)^(1/4:ℝ) * (q:ℝ)^(3/4:ℝ) * (2+log q)^2 * (8*(Q:ℝ))^4 := by
  classical
  let I := Ico a (a+x)
  let J := Ico b (b+x)
  let E := (A ×ˢ B).filter (fun z => ((z.1*z.2 : ℤ) : ZMod q) = c)
  let V := (I ×ˢ J).filter (fun z => ((z.1*z.2 : ℤ) : ZMod q) = c)
  have hEV : E ⊆ V := by
    intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hA hu,hB hv⟩,he⟩
  let w := weight Q
  have hsum : (productCount A B q c : ℝ) * (G Q)^4 ≤ bilinearHits q c I J w w := calc
    _ = ∑ _z ∈ E, (G Q)^4 := by simp only [sum_const,nsmul_eq_mul]; rfl
    _ = ∑ z ∈ E, w z.1 * w z.2 := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hz).1
      change (G Q)^4 = weight Q z.1 * weight Q z.2
      rw [weight_of_rough (ha _ hu), weight_of_rough (hb _ hv)]
      unfold G; ring
    _ ≤ ∑ z ∈ V, w z.1 * w z.2 := sum_le_sum_of_subset_of_nonneg hEV
      fun z _ _ => mul_nonneg (weight_nonneg Q _) (weight_nonneg Q _)
    _ = _ := rfl
  obtain ⟨F, hw, hF⟩ := weight_expansion Q
  have hh := bilinearHits_le_of_divisor_expansions hc a b hx hx hq hq (weight_nonneg Q)
    (weight_nonneg Q) hw hw
  apply hsum.trans (hh.trans (add_le_add ?_ ?_))
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
    rw [sq]
    exact mul_le_mul (weight_sum_le Q a x) (weight_sum_le Q b x)
      (sum_nonneg fun _ _ => weight_nonneg _ _) ((sum_nonneg fun _ _ => weight_nonneg _ _).trans (weight_sum_le Q a x))
  · have hF₀ : 0 ≤ ∑ d ∈ Icc 1 (Q^2), |F d| := sum_nonneg fun _ _ => abs_nonneg _
    rw [mul_assoc (_ * _ * _) _ _, ← sq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_left₀ hF₀ hF 2).trans_eq (by ring)

/-- At a purchased transverse prime, the entire pair hit set on the
presieved axes costs a single debit, including its completion error. -/
theorem pairHits_le_productPrimeDebit {R q : ℕ} (hR : 1 ≤ log (R:ℝ))
    (hq : q.Prime) (hQ : R^2 < q) (hx : X R ≤ q) {h a b : ℤ} (hh : ¬(q:ℤ) ∣ h)
    {A B : Finset ℤ} (hA : A ⊆ Ico a (a + X R)) (hB : B ⊆ Ico b (b + X R))
    (hu : ∀ u ∈ A, RoughAt R u) (hv : ∀ v ∈ B, RoughAt R v) :
    ((pairHits A B h q).card : ℝ) ≤ productPrimeDebit R q := by
  let : Fact q.Prime := ⟨hq⟩
  have hR0 : 0 < R := by by_contra! he; simp [Nat.le_zero.mp he] at hR; linarith
  have hG : 0 < G R := (log_pos (by exact_mod_cast (show 1 < R + 1 by omega))).trans_le (Glog hR0)
  rw [pairHits_card_eq_productCount]
  apply (le_div_iff₀ (pow_pos hG 4)).mpr
  exact sifted_product_fibre (neg_ne_zero.mpr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd h q).mp hh))
    hQ hx hA hB hu hv

end
end Erdos970.Research.Sheet57
