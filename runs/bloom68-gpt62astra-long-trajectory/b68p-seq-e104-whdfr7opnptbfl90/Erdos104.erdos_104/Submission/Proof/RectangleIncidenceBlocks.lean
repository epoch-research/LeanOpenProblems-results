import Submission.Proof.RectangleIncidenceSparse
import Mathlib.Data.Finset.Sort

/-! # Ordered scalar blocks, allowing data to coincide with cut values -/
namespace Audit104.RectangleIncidence
noncomputable section
open Finset
open scoped Classical

structure Blocks (Y : Finset ℝ) (s m : ℕ) where
  cut : Fin s → ℝ
  cell : ℝ → ℕ
  cap : ∀ j, (Y.filter fun y ↦ cell y = j).card ≤ m
  sep : ∀ x ∈ Y, ∀ y ∈ Y, (∀ j, cut j ≤ x ↔ cut j ≤ y) → cell x = cell y

/-- Slice the increasing list into packets of at most `m`, each detected by
a comparison against the first entry of a packet. Empty slots are harmless. -/
def orderedBlocks (Y : Finset ℝ) (s m : ℕ) (hm : 0 < m) (hy : Y.card ≤ s*m) : Blocks Y s m := by
  let e := Y.orderIsoOfFin rfl
  let idx (y : ℝ) := if h : y ∈ Y then (e.symm ⟨y,h⟩).val else 0
  let addr (y : ℝ) := idx y / m
  let c (j : Fin s) : ℝ := if h : j.val*m < Y.card then e ⟨j.val*m,h⟩ else 0
  have ix (y) (h : y ∈ Y) : idx y = (e.symm ⟨y,h⟩).val := dif_pos h
  have lt (y) (h : y ∈ Y) : idx y < Y.card := (ix y h).symm ▸ (e.symm ⟨y,h⟩).isLt
  have cuts (j : Fin s) (h : j.val*m < Y.card) (y) (hy : y ∈ Y) : c j ≤ y ↔ j.val*m ≤ idx y := by
    rw [show c j = e ⟨j.val*m,h⟩ from dif_pos h,ix _ hy]
    change e ⟨j.val*m,h⟩ ≤ (⟨y,hy⟩ : Y) ↔ (⟨j.val*m,h⟩ : Fin Y.card) ≤ e.symm ⟨y,hy⟩
    exact e.le_symm_apply.symm
  refine ⟨c,addr,fun j ↦ ?_,fun x hx y hy' sep ↦ ?_⟩
  · let T := Y.filter fun y ↦ addr y=j
    suffices T.card ≤ (range m).card by simpa using this
    apply card_le_card_of_injOn (fun y ↦ idx y % m) (fun y _ ↦ mem_range.mpr (Nat.mod_lt _ hm))
    intro x hx y hY hxy
    obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx; obtain ⟨hy₀,hy₁⟩ := mem_filter.mp hY
    have eq : idx x = idx y := by
      rw [← Nat.mod_add_div (idx x) m,← Nat.mod_add_div (idx y) m]; exact congrArg₂ (·+·) hxy (congrArg (m*·) (hx₁.trans hy₁.symm))
    have := e.symm.injective (Fin.ext ((ix x hx₀).symm.trans (eq.trans (ix y hy₀))))
    exact congrArg Subtype.val this
  · have dir (u v) (hu : u ∈ Y) (hv : v ∈ Y) (H : ∀ j, c j ≤ u → c j ≤ v) : addr u ≤ addr v := by
      let j : Fin s := ⟨addr u,(Nat.div_lt_iff_lt_mul hm).mpr ((lt u hu).trans_le hy)⟩
      have hj : j.val*m ≤ idx u := Nat.div_mul_le_self _ _
      have hj' := hj.trans_lt (lt u hu)
      exact (Nat.le_div_iff_mul_le hm).mpr ((cuts j hj' v hv).mp (H j ((cuts j hj' u hu).mpr hj)))
    exact le_antisymm (dir x y hx hy' fun j ↦ (sep j).mp) (dir y x hy' hx fun j ↦ (sep j).mpr)

def Blocks.box {Y s m} (B : Blocks Y s m) (p : ℝ × ℝ) := (B.cell p.1,B.cell p.2)

theorem Blocks.box_cap {Y s m} (B : Blocks Y s m) {Q : Finset (ℝ × ℝ)} (hQ : Q ⊆ Y ×ˢ Y) (j : ℕ × ℕ) :
    (Q.filter fun q ↦ B.box q = j).card ≤ m^2 := by
  let W i := Y.filter fun y ↦ B.cell y=i
  have sub : (Q.filter fun q ↦ B.box q = j) ⊆ W j.1 ×ˢ W j.2 := by
    rintro q h; obtain ⟨hq,hb⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (hQ hq)).1,congrArg Prod.fst hb⟩,
      mem_filter.mpr ⟨(mem_product.mp (hQ hq)).2,congrArg Prod.snd hb⟩⟩
  exact (card_le_card sub).trans (by rw [card_product,sq]; exact Nat.mul_le_mul (B.cap _) (B.cap _))

end
end Audit104.RectangleIncidence
