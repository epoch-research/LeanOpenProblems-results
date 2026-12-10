import Submission.Proof.FiberSweepAll

/-! Subdivide a compact roster in consecutive groups in *its own* monotone
parameter. Padding is strictly separated even at the closed endpoints. -/
namespace Research104.WindowMovie
noncomputable section
open Finset
open scoped Classical
set_option linter.unusedSimpArgs false

structure Chunks (lo hi : ℝ) (M : Finset ℝ) (B W : ℕ) where
  keys : Finset ℕ
  count : keys.card≤B
  l : keys → ℝ
  r : keys → ℝ
  marks : keys → Finset ℝ
  inside : ∀ j,lo<l j ∧ l j<r j ∧ r j<hi
  interior : ∀ j,∀ ⦃x⦄,x∈marks j → x∈Set.Ioo (l j) (r j)
  covers : ∀ x∈M,∃ j,x∈marks j
  width : ∀ j,(marks j).card≤W
  sep : ∀ i j,i≠j → r i<l j ∨ r j<l i

/-- Empty windows do not require a dummy occupied subinterval. -/
theorem chop (lo hi : ℝ) (M : Finset ℝ) (inside : ∀ x∈M,x∈Set.Ioo lo hi) {B W : ℕ} (wp : 0<W)
    (size : M.card≤B*W) : Nonempty (Chunks lo hi M B W) := by
  let rank (x : M) := ((M.orderIsoOfFin rfl).symm x).val
  let key (x : M) := rank x / W
  let keys := (univ : Finset M).image key
  let S (j : keys) := univ.filter (fun x : M ↦ key x=j.val)
  have non (j) : (S j).Nonempty := by obtain ⟨x,m,e⟩ := mem_image.mp j.property; exact ⟨x,mem_filter.mpr ⟨m,e⟩⟩
  let M' (j : keys) := (S j).image Subtype.val
  have mo (j) : (M' j).Nonempty := (non j).image _
  let a (j) := (M' j).min' (mo j); let b (j) := (M' j).max' (mo j)
  have sub (j) : M' j⊆M := image_subset_iff.mpr (fun x _ ↦ x.property)
  have ab (j) : a j≤b j := min'_le _ _ (max'_mem ..)
  have gap (i j : keys) (lt : i.val<j.val) : b i<a j := by
    obtain ⟨x,hx,ex⟩ := mem_image.mp (show b i∈M' i from max'_mem ..)
    obtain ⟨y,hy,ey⟩ := mem_image.mp (show a j∈M' j from min'_mem ..)
    rw [←ex,←ey]; change x<y; apply (M.orderIsoOfFin rfl).symm.lt_iff_lt.mp
    change rank x<rank y; apply lt_of_not_ge; intro e
    have ineq := Nat.div_le_div_right (c := W) e
    change key y≤key x at ineq; rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at ineq; omega
  let room (j : keys) := min (a j-lo) (hi-b j)
  have rp (j) : 0<room j := lt_min (sub_pos.mpr (inside _ (sub _ (min'_mem ..))).1) (sub_pos.mpr (inside _ (sub _ (max'_mem ..))).2)
  obtain ⟨d,dp,rd⟩ := PacketBlock.common_small room rp
  let dist (ij : keys×keys) := if ij.1.val < ij.2.val then (a ij.2-b ij.1)/2 else 1
  have dd (ij) : 0<dist ij := by
    dsimp only [dist]; split
    · rename_i h; exact div_pos (sub_pos.mpr (gap ij.1 ij.2 h)) (by norm_num)
    · norm_num
  obtain ⟨e,ep,se⟩ := PacketBlock.common_small dist dd
  let δ := min d e; have pos : 0<δ := lt_min dp ep
  refine ⟨⟨keys,?_,fun j ↦ a j-δ,fun j ↦ b j+δ,M',?_,?_,?_,?_,?_⟩⟩
  · apply (card_le_card (t := range B) ?_).trans_eq (card_range _)
    intro k h; obtain ⟨x,_,rfl⟩ := mem_image.mp h; exact mem_range.mpr ((Nat.div_lt_iff_lt_mul wp).mpr ((Fin.isLt ((M.orderIsoOfFin rfl).symm x)).trans_le size))
  · intro j; have h := (min_le_left d e).trans_lt (rd j); have h1 := h.trans_le (min_le_left ..); have h2 := h.trans_le (min_le_right ..)
    dsimp only [δ,room] at *; exact ⟨by linarith,by linarith [ab j],by linarith⟩
  · intro j x hx; exact ⟨(sub_lt_self _ pos).trans_le (min'_le _ _ hx),(le_max' _ _ hx).trans_lt (lt_add_of_pos_right _ pos)⟩
  · intro x hx; let y : M := ⟨x,hx⟩; exact ⟨⟨key y,mem_image_of_mem _ (mem_univ y)⟩,mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
  · intro j; apply card_image_le.trans; rw [←card_range W]; apply card_le_card_of_injOn (fun x : M ↦ rank x % W) (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ wp))
    intro x hx y hy e; apply (M.orderIsoOfFin rfl).symm.injective; apply Fin.ext
    change rank x=rank y; have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm; dsimp only [key] at eq; change rank x % W = rank y % W at e; rw [←Nat.div_add_mod (rank x) W,←Nat.div_add_mod (rank y) W,eq,e]
  · intro i j ne; have less (i j : keys) (lt : i.val<j.val) : b i+δ<a j-δ := by
      have h := (min_le_right d e).trans_lt (se (i,j)); simp only [dist,lt,if_true] at h; dsimp [δ]; linarith
    exact (lt_or_gt_of_ne (fun eq ↦ ne (Subtype.ext eq))).elim (fun lt ↦ Or.inl (less i j lt)) (fun lt ↦ Or.inr (less j i lt))

/-- Common domain signature for a component's compact subwindows. -/
structure Paths (J : Type*) where
  lo : J → ℝ
  hi : J → ℝ
  ord : ∀ j,lo j<hi j
  x : ∀ j, Set.Icc (lo j) (hi j) → ℂ
  cont : ∀ j, Continuous (x j)
  inj : Function.Injective (fun w : Σ j, Set.Icc (lo j) (hi j) ↦ x w.1 w.2)
  marks : J → Finset ℝ
  interior : ∀ j,∀ ⦃z⦄,z∈marks j → z∈Set.Ioo (lo j) (hi j)

end
end Research104.WindowMovie
