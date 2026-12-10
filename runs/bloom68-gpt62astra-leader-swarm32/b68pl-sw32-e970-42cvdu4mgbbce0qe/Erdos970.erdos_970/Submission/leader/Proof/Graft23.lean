import Submission.Proof.F23
import Submission.Proof.W23
import Submission.Proof.HostFreeze29
import Submission.Proof.Eshelf23

/-! Actual high-coordinate signed CRT discrepancy after the gcd/Möbius truncation,
including its realization by the finite frozen sums. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Graft23
open Finset Real Masked23
open HostFreeze29 (Palette Arm Orth Clean rawLambda shellBlock block_rawLambda)
noncomputable section

theorem lambda_eq (S : Finset ℕ) (m : ℕ) : lambda S m = rawLambda S m := rfl

/-- The published interval error is naturally bounded on *all* integer moduli,
including the harmless zero slot of `GcdLayers29.truncate`. -/
theorem clipped_all (a : ℤ) (H : ℕ) (drop : ℤ) (q : ℕ) (b : ℤ) :
    |clippedErr a H drop q b| ≤ 2 := by
  rcases q with _ | q
  · have hs : (((Ico a (a+H)).filter (fun x ↦ Int.ModEq (0:ℕ) x b)).erase drop) ⊆ {b} := by
      intro x hx
      have he := (mem_filter.1 (mem_erase.1 hx).2).2
      simpa [Int.ModEq] using he
    have hn := card_le_card hs
    rw [card_singleton] at hn
    simp only [clippedErr,Nat.cast_zero,div_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    exact_mod_cast hn.trans (by decide : 1≤2)
  · exact clipped_two _ _ _ _ _ (Nat.succ_pos _)

def high (S : Finset ℕ) (X R m : ℕ) := if X < m ∧ m≤R then lambda S m else 0

private theorem high_sum {M : Type*} [AddCommMonoid M] (X R : ℕ) (f : ℕ → M) :
    (∑ n ∈ Icc 1 R, if X<n ∧ n≤R then f n else 0) = ∑ n ∈ Ioc X R, f n := by
  rw [←sum_filter]
  refine sum_congr ?_ (fun _ _ ↦ rfl)
  ext n; simp only [mem_filter,mem_Icc,mem_Ioc]; omega

theorem eq_rect (a : ℤ) (H : ℕ) (drop b : ℤ) (S T : Finset ℕ) (X R : ℕ) :
    raw a H drop b S T (largePairs X R) = ∑ m∈Icc 1 R, ∑ e∈Icc 1 R,
      high S X R m * high T X R e * clippedErr a H drop (m.lcm e) b := by
  rw [raw,largePairs_eq,sum_product]
  symm
  have hi (m e : ℕ) : high S X R m * high T X R e * clippedErr a H drop (m.lcm e) b =
      if X < m ∧ m≤R then (if X<e ∧ e≤R then lambda S m * lambda T e * clippedErr a H drop (m.lcm e) b else 0) else 0 := by
    unfold high; split_ifs <;> simp_all
  simp_rw [hi]
  simp only [←ite_sum_zero, high_sum]

def size (X R : ℕ) (C : ℝ) := C * (1+log (1+log R)) * (1+log ((R:ℝ)/X))

def fee (X R K : ℕ) (C : ℝ) : ℝ := 8 * (size X R C)^2 * (R:ℝ)^2 / K

def kept (R K : ℕ) (A B F : ℕ → ℝ) : ℝ :=
  ∑ g∈Icc 1 (min R K), ∑ r∈Icc 1 (min R K), GcdLayers29.block R g r A B F

private theorem cut_sum (R K : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ g∈Icc 1 R, ∑ r∈Icc 1 R, if g≤K ∧ r≤K then f g r else 0) =
      ∑ g∈Icc 1 (min R K), ∑ r∈Icc 1 (min R K), f g r := by
  have he : (Icc 1 R).filter (·≤K) = Icc 1 (min R K) := by ext n; simp [and_assoc]
  rw [←he,sum_filter]; simp_rw [sum_filter,ite_sum_zero]
  refine sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ ?_))
  split_ifs <;> simp_all

/-- Both coefficients here are the actual monomial coefficients of the original
restricted square; no AP error or arithmetic coefficient hypothesis remains. -/
theorem abs_raw_kept : ∃ C > (0:ℝ), ∀ {S T : Finset ℕ} {X R K : ℕ},
    S⊆Icc 1 R → T⊆Icc 1 R → 0<X → X≤R → 0<K → ∀ (a : ℤ) (H : ℕ) (drop b : ℤ),
    |raw a H drop b S T (largePairs X R) - kept R K (high S X R) (high T X R) (fun q ↦ clippedErr a H drop q b)| ≤ fee X R K C := by
  obtain ⟨C,hC,hbound⟩ := boundary_lambda
  refine ⟨C,hC,fun {S T X R K} hS hT hX hXR hK a H drop b ↦ ?_⟩
  have h1 : 0 ≤ log (1+log R) := log_nonneg (by linarith [log_natCast_nonneg R])
  have hX' : (0:ℝ)<X := by exact_mod_cast hX
  have h2 : 0 ≤ log ((R:ℝ)/X) := log_nonneg ((one_le_div hX').2 (by exact_mod_cast hXR))
  have hc : 0 ≤ size X R C := by unfold size; positivity
  have hi {D} (hD : D⊆Icc 1 R) (m : ℕ) : |high D X R m| ≤ size X R C := by
    unfold high; split_ifs with hm
    · exact hbound hD hX m (mem_Icc.2 ⟨hm.1.le,hm.2⟩)
    · simpa using hc
  have ht := GcdLayers29.truncate (R:=R) hK hc hc (by norm_num : 0≤(2:ℝ))
    (high S X R) (high T X R) (fun q ↦ clippedErr a H drop q b)
    (fun m _ ↦ hi hS m) (fun m _ ↦ hi hT m) (fun q ↦ clipped_all a H drop q b)
  rw [←eq_rect,cut_sum] at ht
  exact ht.trans_eq (by unfold fee; ring)

def frozen (C : Palette) (A B : Arm) (R K J L : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ g∈Icc 1 (min R K), ∑ r∈Icc 1 (min R K),
    ∑ j∈Icc 1 J, ∑ k∈Icc 1 L, shellBlock C A B R g r j k F

theorem kept_eq_frozen (C : Palette) (A B : Arm) (S T : Finset ℕ) (X R K J L : ℕ)
    (hS : ∀ d, Squarefree d → (d ∈ S ↔ Orth C A d)) (hT : ∀ d, Squarefree d → (d∈T ↔ Orth C B d))
    (hA : A.mLo=X ∧ A.mHi=R) (hB : B.mLo=X ∧ B.mHi=R)
    (hJ : A.dHi/(A.mLo+1)≤J) (hL : B.dHi/(B.mLo+1)≤L)
    (ca : ∀g∈Icc 1 K, ∀r∈Icc 1 K, ∀j∈Icc 1 J, Clean C A (j*(g*r)))
    (cb : ∀g∈Icc 1 K, ∀r∈Icc 1 K, ∀k∈Icc 1 L, Clean C B (k*(g*r))) (F : ℕ → ℝ) :
    kept R K (high S X R) (high T X R) F = frozen C A B R K J L F := by
  have hs := Icc_subset_Icc_right (a:=1) (min_le_right R K)
  apply sum_congr rfl; intro g hg
  apply sum_congr rfl; intro r hr
  change GcdLayers29.block R g r (fun m ↦ if X < m ∧ m≤R then rawLambda S m else 0) (fun m ↦ if X < m ∧ m≤R then rawLambda T m else 0) F = _
  simpa only [hA.1,hA.2,hB.1,hB.2] using block_rawLambda C A B S T hS hT R J L
    (mem_Icc.1 hg).1 (mem_Icc.1 hr).1 hJ hL (ca g (hs hg) r (hs hr)) (cb g (hs hg) r (hs hr)) F

#print axioms clipped_all
#print axioms abs_raw_kept
#print axioms kept_eq_frozen
end
end Erdos970.Graft23
