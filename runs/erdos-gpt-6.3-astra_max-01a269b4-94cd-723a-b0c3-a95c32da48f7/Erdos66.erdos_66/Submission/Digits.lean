import Submission.PeriodTree
import Submission.Products

/-! Dependence of a residue condition on the preceding priority levels. -/
namespace Erdos66.Book
open Finset
noncomputable section

variable {B : Book} {I : Finset ℕ} {a b i : ℕ} {x y : ℤ}

lemma Same.refl (B : Book) (I : Finset ℕ) (x : ℤ) : B.Same I x x := fun _ _ ↦ rfl
lemma Same.symm (h : B.Same I x y) : B.Same I y x := fun i hi ↦ (h i hi).symm
lemma Same.trans {z : ℤ} (h : B.Same I x y) (h' : B.Same I y z) : B.Same I x z :=
  fun i hi ↦ (h i hi).trans (h' i hi)
lemma Same.sub_right (h : B.Same I x y) (n : ℤ) : B.Same I (n-x) (n-y) := by
  intro i hi; rw [Int.cast_sub, Int.cast_sub, h i hi]
lemma Same.sdiff (h : B.Same I x y) {z t : ℤ} (k : B.Same I z t) : B.Same I (x-z) (y-t) := by
  intro i hi; rw [Int.cast_sub, Int.cast_sub, h i hi, k i hi]
lemma Same.node (h : B.Same (B.inputs a i) x y) : B.node a i x = B.node a i y := by
  simp only [Book.node, (B.same_iff _ _ _).mp h]
lemma Same.shiftAt (h : B.Same (B.inputs a i) x y) (τ : Table) :
    B.shiftAt τ a i x = B.shiftAt τ a i y := by simp only [Book.shiftAt, h.node]
lemma Same.digit (h : B.Same (B.inputs a i) x y) (τ : Table)
    (he : (x:ZMod (B.D i)) = (y:ZMod (B.D i))) : B.digit τ a i x = B.digit τ a i y := by
  simp only [Book.digit, h.shiftAt τ, he]
lemma Same.tag (h : B.Same (B.inputs a i) x y) (τ u : Table)
    (he : (x:ZMod (B.D i)) = (y:ZMod (B.D i))) : B.tag τ u a i x = B.tag τ u a i y := by
  simp only [Book.tag, h.digit τ he, urn, he]
lemma low_eq (B : Book) (a : ℕ) (x y : ℤ) :
    B.low a x = B.low a y ↔ B.Same (range (B.lo a)) x y := by
  have h : 0 < (B.C a:ℤ) := by exact_mod_cast B.C_pos a
  rw [B.same_iff]
  change (x % (B.C a:ℤ)).toNat = (y % (B.C a:ℤ)).toNat ↔ x % (B.C a:ℤ) = y % (B.C a:ℤ)
  have := Int.emod_nonneg x h.ne'
  have := Int.emod_nonneg y h.ne'
  omega

lemma inputs_sub (B : Book) (a i : ℕ) : B.inputs a i ⊆ B.active a :=
  (filter_subset _ _).trans (B.live_sub a)
lemma inputs_mono (sub : B.live a ⊆ I) (i : ℕ) : B.inputs a i ⊆ B.pred I i :=
  filter_subset_filter _ sub
lemma Aligned.inputs_left (h : B.Aligned a b) (i : ℕ) :
    B.inputs a i ⊆ B.pred (B.common a b) i := by
  have := h.left
  apply inputs_mono
  simp only [live, common, subset_iff, mem_Ico]; omega
lemma Aligned.inputs_right (h : B.Aligned a b) (i : ℕ) :
    B.inputs b i ⊆ B.pred (B.common a b) i := by
  have := h.right
  apply inputs_mono
  simp only [live, common, subset_iff, mem_Ico]; omega
lemma Aligned.common_left (h : B.Aligned a b) : B.common a b ⊆ B.active a :=
  Ico_subset_Ico_left h.lo
lemma Aligned.common_right (h : B.Aligned a b) : B.common a b ⊆ B.active b :=
  Ico_subset_Ico_right h.hi

lemma tag_mem (B : Book) {τ : Table} (u : Table) (h : B.passes τ a i x) :
    B.tag τ u a i x ∈ B.tagSet a i :=
  mem_product.mpr ⟨mem_image_of_mem _ h, mem_range.mpr (Nat.mod_lt _ (B.pos _))⟩

lemma pair_joint {q : Params} (h : B.Window q a b) {τ : Table} {n : ℤ} (hx : B.pair τ a b n x) :
    B.joint τ a b n x := by
  intro i hi
  exact ⟨hx.1 i (Ico_subset_Ico_left h.lower hi), hx.2 i (Ico_subset_Ico_right h.upper hi)⟩

lemma node_mem (B : Book) {a i : ℕ} (hi : i ∈ B.live a) (x : ℤ) : B.node a i x ∈ B.nodes a := by
  refine mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨_, mem_range.mpr ?_, rfl⟩⟩
  have := B.moduli_pos (B.inputs a i)
  have hh := Int.emod_lt_of_pos x (Int.natCast_pos.mpr this)
  omega
lemma urn_mem (B : Book) {a i : ℕ} (hi : i ∈ B.active a) (x : ℤ) : B.urn a i x ∈ B.urns a :=
  mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨_, mem_range.mpr (ZMod.val_lt _), rfl⟩⟩

end
end Erdos66.Book
