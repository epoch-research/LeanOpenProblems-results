import Submission.Proof.FollowLocalEnvelope

/-!
# Whole-divisor binary estimate on physical oriented sides

`E ⊆ S.offDiag` is a pair-linear list of oriented sides; `site ij` is the
actual mark for that side. No uniform bound on the number of places is used.
`M` bounds the number of nonzero turns at *one* place, not a sum of separate
placewise asymptotic errors. `binary_estimate_all` uses the entire curve.
-/

namespace Audit104.FollowLocal
open Audit104.Height Finset
open scoped Classical
noncomputable section
variable {k F I : Type*} [Field k] [Field F] [Algebra k F]
variable (P : Place k F) (S : Finset I) (pin : I → Point F) (A : ℕ) (β : ℝ)

def tolerance (p : Point F) := ⌊β * (depth P p : ℝ)⌋₊

def Active (i : I) : Prop := Usable P S pin A (tolerance P β (pin i)) i

def edgeError (i j : I) (h : Point F) : ℝ :=
  residual P (Active P S pin A β i) (Active P S pin A β j) (pin i) (pin j) h

private def ownerCost (i j : I) : ℝ := 4*β*(depth P (pin i) : ℝ) +
  if Active P S pin A β i ∧ ¬ NativeClean P (tolerance P β (pin i)) (pin i) (pin j)
    then 6*(depth P (pin i) : ℝ) else 0

private theorem owner_nonneg (hβ : 0 ≤ β) (i j : I) : 0 ≤ ownerCost P S pin A β i j := by
  unfold ownerCost; split <;> positivity

private theorem off_depth {i : I} (sep : Separated S pin) (hA : 0 < A) (hAn : A ≤ S.card)
    (hβ : 0 < β) (hd : 0 < depth P (pin i)) (hu : ¬ Active P S pin A β i) :
    2 * (depth P (pin i) : ℝ) ≤ 2 / (β * (A : ℝ)^2) * (envelope P S pin : ℝ) := by
  have he := unusable_envelope P S pin sep hAn hd hu
  have he' : (A : ℝ)^2 * ((tolerance P β (pin i) : ℝ) + 1) ≤ (envelope P S pin : ℝ) := by exact_mod_cast he
  have ht := Nat.lt_floor_add_one (β * (depth P (pin i) : ℝ))
  have hpos : 0 < β*(A : ℝ)^2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  unfold tolerance at he'
  nlinarith only [he', mul_le_mul_of_nonneg_left ht.le (sq_nonneg (A : ℝ))]

private theorem charge_dom {i j : I} {h : Point F} (sep : Separated S pin)
    (hA : 0 < A) (hAn : A ≤ S.card) (hβ : 0 < β) (hhalf : β < 1/2)
    (hp : Bar (pin i) h) (hq : Bar (pin j) h) (hdom : depth P (pin j) ≤ depth P (pin i)) :
    edgeError P S pin A β i j h ≤ ownerCost P S pin A β i j + ownerCost P S pin A β j i +
      (if turn P (pin i) (pin j) h ≠ 0 then 2 / (β * (A : ℝ)^2) * envelope P S pin else 0) := by
  let U := Active P S pin A β
  let C := 2 / (β * (A : ℝ)^2) * (envelope P S pin : ℝ)
  let t := fun m ↦ tolerance P β (pin m)
  let d := fun m ↦ depth P (pin m)
  let K := turn P (pin i) (pin j) h
  let L := ownerCost P S pin A β
  change (residual P (U i) (U j) (pin i) (pin j) h : ℝ) ≤ L i j + L j i + (if K ≠ 0 then C else 0)
  have hn (l m : I) : 0 ≤ L l m := owner_nonneg P S pin A β hβ.le l m
  have hC : 0 ≤ (if K ≠ 0 then C else 0) := by dsimp [C]; split <;> positivity
  have hbase (l m : I) : 4*β*(d l : ℝ) ≤ L l m := by
    unfold L ownerCost; dsimp only [d]; split <;> linarith [Nat.cast_nonneg (α := ℝ) (depth P (pin l))]
  have hdirty (l m : I) (hl : U l) (hm : ¬ NativeClean P (t l) (pin l) (pin m)) :
      6*(d l : ℝ) ≤ L l m := by
    unfold L ownerCost; rw [if_pos ⟨hl,hm⟩]; dsimp only [d]; exact le_add_of_nonneg_left (by positivity)
  have hsmall (l : I) (hl : 0 < d l) : t l < d l := by
    have h' : 2 * t l < d l := small_floor hl hβ.le hhalf; omega
  have h6 : (residual P (U i) (U j) (pin i) (pin j) h : ℝ) ≤ 6*(d i : ℝ) := by
    exact_mod_cast residual_dirty P (U i) (U j) hp hq hdom
  by_cases hd : 0 < d i
  · by_cases hi : U i
    · by_cases hc : NativeClean P (t i) (pin i) (pin j)
      · have h4 : (residual P (U i) (U j) (pin i) (pin j) h : ℝ) ≤ 4*(t i : ℝ) := by
          exact_mod_cast residual_clean P hi (U j) hp hq hc (hsmall i hd)
        have ht : (t i : ℝ) ≤ β*(d i : ℝ) := Nat.floor_le (mul_nonneg hβ.le (Nat.cast_nonneg _))
        linarith [hbase i j, hn j i]
      · linarith [hdirty i j hi hc, hn j i]
    · have hk : ((if K = 0 then 0 else 2*(d i : ℤ) : ℤ) : ℝ) ≤ (if K ≠ 0 then C else 0) := by
        by_cases hz : K = 0
        · simp [hz]
        · simp only [if_neg hz, if_pos hz, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
          exact off_depth P S pin A β sep hA hAn hβ hd hi
      have hq' : ((if U j then (mass P (pin j) : ℤ) else 0) : ℝ) ≤ L j i := by
        by_cases hj : U j
        · have ht := hsmall j hj.positive
          have hc : ¬ NativeClean P (t j) (pin j) (pin i) :=
            fun he ↦ (ht.trans_le hdom).not_ge (clean_depth P he)
          have hm : (mass P (pin j) : ℝ) ≤ 2*(d j : ℝ) := by exact_mod_cast mass_le P (pin j)
          simp only [if_pos hj, Int.cast_natCast]; linarith [hdirty j i hj hc, Nat.cast_nonneg (α := ℝ) (d j)]
        · simpa [hj] using hn j i
      have he : (residual P (U i) (U j) (pin i) (pin j) h : ℝ) ≤
          ((if K = 0 then 0 else 2*(d i : ℤ) : ℤ) : ℝ) + ((if U j then (mass P (pin j) : ℤ) else 0) : ℝ) := by
        exact_mod_cast residual_off P hi (U j) hp hq hdom
      linarith [hn i j]
  · have hz : d i = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero] at h6
    linarith [hn i j, hn j i]

/-- Sum the charges of *one* physical owner over its potential neighbors. -/
private theorem row_bound {i : I} (hi : i ∈ S) :
    ∑ j ∈ S, ownerCost P S pin A β i j ≤ (4*β*S.card + 12*(A : ℝ)) * depth P (pin i) := by
  unfold ownerCost; rw [sum_add_distrib]; simp only [sum_const, nsmul_eq_mul]
  by_cases hu : Active P S pin A β i
  · simp only [hu, true_and, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero]
    have hh := dirty_count P S pin hi hu
    have hh' : ((dirtyPartners P S pin (tolerance P β (pin i)) i).card : ℝ) ≤ 2*(A : ℝ) := by exact_mod_cast hh
    unfold dirtyPartners at hh'
    nlinarith only [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α := ℝ) (depth P (pin i)))]
  · simp only [hu, false_and, if_false, sum_const_zero, add_zero]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (Nat.cast_nonneg (α := ℝ) (depth P (pin i)))]

variable (E : Finset (I × I)) (site : I × I → Point F)

def mixedEdges := E.filter fun ij ↦ turn P (pin ij.1) (pin ij.2) (site ij) ≠ 0

def errorSum := ∑ ij ∈ E, edgeError P S pin A β ij.1 ij.2 (site ij)

/-- Exact finite version at a single place; the envelope is charged only to
nonzero turns. The lesser-endpoint price is accounted for even at unmixed sides. -/
theorem errorSum_le (sep : Separated S pin) (hE : E ⊆ S.offDiag)
    (hA : 0 < A) (hAn : A ≤ S.card) (hβ : 0 < β) (hhalf : β < 1/2)
    (bars : ∀ ij ∈ E, Bar (pin ij.1) (site ij) ∧ Bar (pin ij.2) (site ij)) :
    errorSum P S pin A β E site ≤ (8*β*S.card + 24*(A : ℝ)) * poleBudget P S pin +
      (mixedEdges P pin E site).card * (2 / (β*(A : ℝ)^2) * envelope P S pin) := by
  let L := ownerCost P S pin A β
  let C := 2 / (β*(A : ℝ)^2) * (envelope P S pin : ℝ)
  let c := 4*β*S.card + 12*(A : ℝ)
  have hcharge (ij : I × I) (hij : ij ∈ E) : edgeError P S pin A β ij.1 ij.2 (site ij) ≤
      L ij.1 ij.2 + L ij.2 ij.1 + (if turn P (pin ij.1) (pin ij.2) (site ij) ≠ 0 then C else 0) := by
    obtain ⟨hp,hq⟩ := bars ij hij
    rcases le_total (depth P (pin ij.2)) (depth P (pin ij.1)) with hd | hd
    · exact charge_dom P S pin A β sep hA hAn hβ hhalf hp hq hd
    · have he := charge_dom P S pin A β sep hA hAn hβ hhalf hq hp hd
      unfold edgeError at he ⊢
      rw [residual_reverse P _ _ hp hq, turn_reverse P hp hq] at he
      simpa only [neg_ne_zero, add_comm (L ij.1 ij.2) (L ij.2 ij.1), L, C] using he
  have hs : E ⊆ S ×ˢ S := fun _ he ↦ mem_product.mpr ⟨(mem_offDiag.mp (hE he)).1, (mem_offDiag.mp (hE he)).2.1⟩
  have hrow : ∑ i ∈ S, ∑ j ∈ S, L i j ≤ c * poleBudget P S pin := by
    simp only [poleBudget, Nat.cast_sum, mul_sum]
    exact sum_le_sum fun i hi ↦ row_bound P S pin A β hi
  have hl : ∑ ij ∈ E, L ij.1 ij.2 ≤ c * poleBudget P S pin := by
    apply (sum_le_sum_of_subset_of_nonneg hs (fun ij _ _ ↦ owner_nonneg P S pin A β hβ.le ij.1 ij.2)).trans
    simpa only [sum_product] using hrow
  have hr : ∑ ij ∈ E, L ij.2 ij.1 ≤ c * poleBudget P S pin := by
    apply (sum_le_sum_of_subset_of_nonneg hs (fun ij _ _ ↦ owner_nonneg P S pin A β hβ.le ij.2 ij.1)).trans
    rw [sum_product_right]; exact hrow
  have he := sum_le_sum hcharge
  simp only [sum_add_distrib, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero] at he
  change errorSum P S pin A β E site ≤ _ at he
  unfold mixedEdges; dsimp [c] at hl hr; dsimp [C] at he; linarith

section Curve
variable (k) [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- Finite-place quantitative form of Branches §1 (3). -/
theorem binary_estimate (V : Finset (Place k F)) (sep : Separated S pin) (hE : E ⊆ S.offDiag)
    (hA : 0 < A) (hAn : A ≤ S.card) (hβ : 0 < β) (hhalf : β < 1/2)
    (bars : ∀ ij ∈ E, Bar (pin ij.1) (site ij) ∧ Bar (pin ij.2) (site ij))
    (M : ℕ) (mix : ∀ v ∈ V, (mixedEdges v pin E site).card ≤ M) :
    ∑ v ∈ V, errorSum v S pin A β E site ≤
      (8*β*S.card + 24*(A : ℝ) + 6*M*S.card/(β*(A : ℝ)^2)) * weight k S pin := by
  let c := 8*β*S.card + 24*(A : ℝ)
  let m := M*(2 / (β*(A : ℝ)^2))
  have hn : 0 ≤ c := by dsimp [c]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have he : ∑ v ∈ V, errorSum v S pin A β E site ≤
      ∑ v ∈ V, (c * (poleBudget v S pin : ℝ) + m * (envelope v S pin : ℝ)) := by
    apply sum_le_sum; intro v hv
    apply (errorSum_le v S pin A β E site sep hE hA hAn hβ hhalf bars).trans
    unfold m; rw [mul_assoc (M : ℝ) (2 / (β*(A : ℝ)^2)) _]
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mix v hv)) (by positivity)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum] at he
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr (sum_poleBudget k S pin V)) hn
  have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr (sum_envelope k S pin sep V)) hm
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h₂
  apply he.trans ((add_le_add h₁ h₂).trans_eq ?_)
  dsimp [m,c]; ring

/-- No unpriced tail of places. The common support of the coordinate poles
already contains the support of the residual, including phantom prices. -/
theorem binary_estimate_all (sep : Separated S pin) (hE : E ⊆ S.offDiag)
    (hA : 0 < A) (hAn : A ≤ S.card) (hβ : 0 < β) (hhalf : β < 1/2)
    (bars : ∀ ij ∈ E, Bar (pin ij.1) (site ij) ∧ Bar (pin ij.2) (site ij))
    (M : ℕ) (mix : ∀ v : Place k F, (mixedEdges v pin E site).card ≤ M) :
    ∑ᶠ v : Place k F, errorSum v S pin A β E site ≤
      (8*β*S.card + 24*(A : ℝ) + 6*M*S.card/(β*(A : ℝ)^2)) * weight k S pin := by
  let coords := S.image (fun i ↦ (pin i).x) ∪ S.image (fun i ↦ (pin i).y)
  obtain ⟨V, hV, _⟩ := exists_common_support k coords ∅
  rw [finsum_eq_sum_of_support_subset _ (s := V) ?_]
  · exact binary_estimate k S pin A β E site V sep hE hA hAn hβ hhalf bars M fun v _ ↦ mix v
  · intro v hv
    by_contra hout
    have hz (f : F) (hf : f ∈ coords) : v.pole f = 0 := by
      by_contra hn; exact hout (hV f hf hn)
    have hd (i : I) (hi : i ∈ S) : depth v (pin i) = 0 := by
      rw [depth, hz _ (mem_union_left _ (mem_image_of_mem _ hi)), hz _ (mem_union_right _ (mem_image_of_mem _ hi)), max_self]
    apply hv
    apply sum_eq_zero; intro ij hij
    obtain ⟨hp,hq⟩ := bars ij hij
    obtain ⟨hl,hr,_⟩ := mem_offDiag.mp (hE hij)
    have hb := residual_dirty v (Active v S pin A β ij.1) (Active v S pin A β ij.2) hp hq (by rw [hd _ hr, hd _ hl])
    rw [hd _ hl, Nat.cast_zero, mul_zero] at hb
    have hn := abs_nonneg (turn v (pin ij.1) (pin ij.2) (site ij) -
      (posted v (Active v S pin A β ij.1) (pin ij.1) (site ij) - posted v (Active v S pin A β ij.2) (pin ij.2) (site ij)))
    unfold edgeError; rw [le_antisymm hb hn, Int.cast_zero]

end Curve
end
end Audit104.FollowLocal
