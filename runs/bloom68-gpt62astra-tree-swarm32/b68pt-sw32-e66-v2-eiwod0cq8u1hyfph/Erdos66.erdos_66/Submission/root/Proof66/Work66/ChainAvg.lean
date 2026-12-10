import FormalConjecturesUtil

/-!
# Finite positive transfer kernels with a global tag

An element's tag is fixed through a chain of constrained digits. Pointwise
control of the sum over compatible tags of the product of modular root counts
is enough: the potentially huge choice of internal carry paths is summed at
its exact weight instead of paid for in the error estimate.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.SlotGuard

open scoped BigOperators Classical
noncomputable section

variable {I J B K : Type*} [Fintype I] [Fintype J] [Fintype B] [DecidableEq I]
variable [CommSemiring K]

/-- `inc` specifies each slot's incoming carry from the initial carry `c` and
the vector of outgoing carries of the word. No restriction on `inc` is needed:
the ordinary predecessor rule and the empty list of slots are included. -/
def pathSum (inc : B → (I → B) → I → B) (A : J → B → K) (M : I → J → B → B → K) : K :=
  ∑ j, ∑ c, ∑ z : I → B, A j c * ∏ s, M s j (inc c z s) (z s)

/-- A single slot weight with root-independent guard coefficients `G,H`. -/
def guardKernel (R : I → J → B → B → K) (G H : I → B → K) : I → J → B → B → K :=
  fun s j c d => ∑ v, R s j c v * G s v * H s d

theorem pathSum_guard (inc : B → (I → B) → I → B) (A : B → K)
    (R : I → J → B → B → K) (G H : I → B → K) :
    pathSum inc (fun _ => A) (guardKernel R G H) =
      ∑ c, ∑ z : I → B, ∑ v : I → B,
        (A c * (∏ s, H s (z s)) * ∏ s, G s (v s)) *
        ∑ j, ∏ s, R s j (inc c z s) (v s) := by
  unfold pathSum guardKernel
  have h (j : J) (c : B) (z : I → B) :
      A c * (∏ s, ∑ v, R s j (inc c z s) v * G s v * H s (z s)) =
        ∑ v : I → B,
          (A c * (∏ s, H s (z s)) * ∏ s, G s (v s)) * ∏ s, R s j (inc c z s) (v s) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    simp only [Finset.prod_mul_distrib]; ring
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.sum_comm]

private theorem weightSum_eq (A : B → K) (G H : I → B → K) (U : K) :
    (∑ c, ∑ z : I → B, ∑ v : I → B, (A c * (∏ s, H s (z s)) * ∏ s, G s (v s)) * U) =
       (∑ c, A c) * (∏ s, ∑ b, H s b) * (∏ s, ∑ b, G s b) * U := by
  have hv (c : B) (z : I → B) :
      (∑ v : I → B, (A c * (∏ s, H s (z s)) * ∏ s, G s (v s)) * U) =
       ((A c * (∏ s, H s (z s))) * (∏ s, ∑ b, G s b)) * U := by
    rw [Fintype.prod_sum G, Finset.mul_sum, Finset.sum_mul]
  have hz (c : B) :
      (∑ z : I → B, ((A c * (∏ s, H s (z s))) * (∏ s, ∑ b, G s b)) * U) =
        ((A c * (∏ s, ∑ b, H s b)) * (∏ s, ∑ b, G s b)) * U := by
    rw [Fintype.prod_sum H, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [hv,hz,←Finset.sum_mul]

variable [Preorder K] [AddLeftMono K] [MulLeftMono K]

section RealOrder

variable (inc : B → (I → B) → I → B)

omit [Fintype I] [Fintype J] [DecidableEq I] in
private theorem guardKernel_nnreal_aux {R : I → J → B → B → ℝ} {G H : I → B → ℝ}
    (hr : ∀ s j c d, 0 ≤ R s j c d) (hg : ∀ s d, 0 ≤ G s d) (hh : ∀ s d, 0 ≤ H s d)
    (s : I) (j : J) (c d : B) : 0 ≤ guardKernel R G H s j c d :=
  Finset.sum_nonneg fun _v _ => mul_nonneg (mul_nonneg (hr ..) (hg ..)) (hh ..)

private theorem pathSum_mono_real {A A' : J → B → ℝ} {M M' : I → J → B → B → ℝ}
    (ha0 : ∀ j c, 0≤A j c) (hm0 : ∀ s j c d, 0≤M s j c d)
    (ha : ∀ j c, A j c ≤ A' j c) (hm : ∀ s j c d, M s j c d ≤ M' s j c d) :
    pathSum inc A M ≤ pathSum inc A' M' := by
  unfold pathSum
  apply Finset.sum_le_sum; intro j _
  apply Finset.sum_le_sum; intro c _
  apply Finset.sum_le_sum; intro z _
  exact mul_le_mul (ha j c) (Finset.prod_le_prod (fun _ _ => hm0 ..) fun _ _ => hm ..)
    (Finset.prod_nonneg fun _ _ => hm0 ..) ((ha0 ..).trans (ha ..))

/-- Real-valued upper mass bound, allowing the threshold and errors to live in ℝ. -/
theorem pathSum_le_real (A : J → B → ℝ) (M : I → J → B → B → ℝ)
    (a : B → ℝ) (G H : I → B → ℝ) (R : I → J → B → B → ℝ) (U : ℝ)
    (hA0 : ∀ j c, 0≤A j c) (hM0 : ∀ s j c d, 0≤M s j c d)
    (ha0 : ∀ c, 0 ≤ a c) (hG0 : ∀ s d, 0 ≤ G s d) (hH0 : ∀ s d, 0 ≤ H s d)
    (ha : ∀ j c, A j c ≤ a c)
    (hm : ∀ s j c d, M s j c d ≤ guardKernel R G H s j c d)
    (hR : ∀ (c : B) (z v : I → B), (∑ j, ∏ s, R s j (inc c z s) (v s)) ≤ U) :
    pathSum inc A M ≤ (∑ c, a c) * (∏ s, ∑ b, H s b) * (∏ s, ∑ b, G s b) * U := by
  refine (pathSum_mono_real inc hA0 hM0 ha hm).trans ?_
  rw [pathSum_guard, ←weightSum_eq]
  apply Finset.sum_le_sum; intro c _
  apply Finset.sum_le_sum; intro z _
  apply Finset.sum_le_sum; intro v _
  exact mul_le_mul_of_nonneg_left (hR c z v) <|
    mul_nonneg (mul_nonneg (ha0 c) (Finset.prod_nonneg fun _ _ => hH0 ..))
      (Finset.prod_nonneg fun _ _ => hG0 ..)

/-- Real-valued lower mass bound; `L` itself need not be nonnegative. -/
theorem le_pathSum_real (A : J → B → ℝ) (M : I → J → B → B → ℝ)
    (a : B → ℝ) (G H : I → B → ℝ) (R : I → J → B → B → ℝ) (L : ℝ)
    (ha0 : ∀ c, 0 ≤ a c) (hG0 : ∀ s d, 0 ≤ G s d) (hH0 : ∀ s d, 0 ≤ H s d)
    (hR0 : ∀ s j c d, 0 ≤ R s j c d)
    (ha : ∀ j c, a c ≤ A j c)
    (hm : ∀ s j c d, guardKernel R G H s j c d ≤ M s j c d)
    (hR : ∀ (c : B) (z v : I → B), L ≤ ∑ j, ∏ s, R s j (inc c z s) (v s)) :
    (∑ c, a c) * (∏ s, ∑ b, H s b) * (∏ s, ∑ b, G s b) * L ≤ pathSum inc A M := by
  refine le_trans ?_ <| pathSum_mono_real inc (fun _ => ha0) (guardKernel_nnreal_aux hR0 hG0 hH0) ha hm
  rw [pathSum_guard, ←weightSum_eq]
  apply Finset.sum_le_sum; intro c _
  apply Finset.sum_le_sum; intro z _
  apply Finset.sum_le_sum; intro v _
  exact mul_le_mul_of_nonneg_left (hR c z v) <|
    mul_nonneg (mul_nonneg (ha0 c) (Finset.prod_nonneg fun _ _ => hH0 ..))
      (Finset.prod_nonneg fun _ _ => hG0 ..)

end RealOrder

end
end Erdos66.SlotGuard
