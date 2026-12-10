import Submission.PrimeCell

/-! # Row and mask identities for translated parabola digit blocks -/

namespace Erdos66.PrimeCell

open Finset

variable {p : ℕ} [Fact p.Prime] {C : Type*}

/-- Set the hue and digit parities while keeping the underlying graph fixed. -/
def setMask (D : Data p Unit) (k : C × Fin 2 × Fin 2) : Data p C :=
  ⟨D.a,D.dx,D.dy,k.1,k.2.1,k.2.2⟩

/-- Set only the hue and leave the parity constraints unchanged. -/
def recolor (D : Data p Unit) (k : C) : Data p C := setMask D (k,D.px,D.py)

/-- Compute the unique mask under which an integer is eligible, when it
belongs to the underlying graph without masks. -/
def maskAt (H : ZMod p → C) (D : Data p Unit) (z : ℕ) : C × Fin 2 × Fin 2 :=
  (H (recover D z/D.a), ⟨z%p%2, Nat.mod_lt _ (by decide)⟩, ⟨z/p%2, Nat.mod_lt _ (by decide)⟩)

/-- The entire unmasked translated graph in the two-digit interval. -/
def graph (D : Data p Unit) : Finset ℕ := univ.image (code D)

lemma code_recover {D : Data p Unit} {z : ℕ} (hz : z ∈ graph D) : code D (recover D z) = z := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  rw [recover_code]

lemma mem_graph {D : Data p Unit} {z : ℕ} : z ∈ graph D ↔ code D (recover D z) = z := by
  constructor
  · exact code_recover
  · exact fun h ↦ mem_image.mpr ⟨_,mem_univ _,h⟩

lemma cell_mask_eq [DecidableEq C] (H : ZMod p → C) (D : Data p Unit) (k : C × Fin 2 × Fin 2) :
    cell H (setMask D k) = (graph D).filter (fun z ↦ maskAt H D z = k) := by
  ext z
  rw [mem_cell, mem_filter, mem_graph]
  constructor
  · rintro ⟨h,hc,hx,hy⟩
    change code D (recover D z)=z at h
    change ((recover D z + D.dx).val % 2) = k.2.1 at hx
    change ((recover D z ^ 2/D.a + D.dy).val % 2) = k.2.2 at hy
    refine ⟨h, Prod.ext hc (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
    · exact ((congrArg (fun i ↦ i%p%2) h).symm.trans (by simpa [code_low] using hx))
    · exact ((congrArg (fun i ↦ i/p%2) h).symm.trans (by simpa [code_high] using hy))
  · rintro ⟨h,hk⟩
    cases hk
    refine ⟨h,rfl,?_,?_⟩
    · change (recover D z + D.dx).val % 2 = z%p%2
      exact (by simpa [code_low] using congrArg (fun i ↦ i%p%2) h)
    · change (recover D z ^ 2/D.a + D.dy).val % 2 = z/p%2
      exact (by simpa [code_high] using congrArg (fun i ↦ i/p%2) h)

/-- All ordinary representations without any color/parity checks at all. -/
def allPairs (D E : Data p Unit) (n : ℕ) (c e : Fin 2) : Finset (ℕ × ℕ) :=
  ((graph D ×ˢ graph E).filter (fun ij ↦ ij.1+ij.2+(c:ℕ)=n+p^2*(e:ℕ)))

lemma pairs_setMask_eq [DecidableEq C] (H : ZMod p → C) (D E : Data p Unit)
    (k k' : C × Fin 2 × Fin 2) (n : ℕ) (c e : Fin 2) :
    pairs H (setMask D k) (setMask E k') n c e =
        (allPairs D E n c e).filter (fun ij ↦ (maskAt H D ij.1,maskAt H E ij.2) = (k,k')) := by
  ext ij
  simp only [pairs,cell_mask_eq,allPairs,mem_filter,mem_product,Prod.mk.injEq]
  tauto

/-- Summing out all two independent masks exactly restores the unmasked
integer representation count. -/
lemma sum_pair_masks [Fintype C] [DecidableEq C] (H : ZMod p → C) (D E : Data p Unit)
    (n : ℕ) (c e : Fin 2) :
    ∑ k : (C × Fin 2 × Fin 2) × (C × Fin 2 × Fin 2),
      (pairs H (setMask D k.1) (setMask E k.2) n c e).card = (allPairs D E n c e).card := by
  simp_rw [pairs_setMask_eq]
  exact sum_card_fiberwise_eq_card_filter .. |>.trans (by simp)

/-- A signature row with both parities fixed, retaining neither hue check. -/
noncomputable def rawRow (D E : Data p Unit) (n : ℕ) (c e : Fin 2) : Finset (ℕ × ℕ) :=
  pairs (fun _ ↦ ()) D E n c e

def pointColor (H : ZMod p → C) (D E : Data p Unit) (ij : ℕ × ℕ) : C × C :=
  (H (recover D ij.1/D.a), H (recover E ij.2/E.a))

lemma recolor_cell_eq [DecidableEq C] (H : ZMod p → C) (D : Data p Unit) (k : C) :
    cell H (recolor D k) = (cell (fun _ ↦ ()) D).filter (fun z ↦ H (recover D z / D.a)=k) := by
  ext z
  simp only [mem_filter, mem_cell, Ok, recolor, setMask]
  tauto

lemma pairs_recolor_eq_filter [DecidableEq C] (H : ZMod p → C) (D E : Data p Unit) (k l : C)
    (n : ℕ) (c e : Fin 2) : pairs H (recolor D k) (recolor E l) n c e =
    (rawRow D E n c e).filter (fun ij ↦ pointColor H D E ij=(k,l)) := by
  ext ij
  simp only [rawRow,pairs,recolor_cell_eq,pointColor,mem_filter,mem_product,Prod.mk.injEq]
  tauto

lemma rawRow_le_two {D E : Data p Unit} (hp : p%2=1)
    (ha : D.a ≠ 0) (hb : E.a ≠ 0) (hs : D.a+E.a ≠ 0) (n : ℕ) (c e : Fin 2) :
    (rawRow D E n c e).card ≤ 2 := card_le_two hp ha hb hs n c e

end Erdos66.PrimeCell
