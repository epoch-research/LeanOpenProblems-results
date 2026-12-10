import Submission.E101.Weld.TileSource

/-! # A finite bank complete on every specified physical halo tile

Cell-relative locations in the limiting code may equal 1. Use physical
floor addresses, not the index of the flag cell, including on boundaries.
-/
namespace E101.Weld
open Finset Process
open scoped Classical
noncomputable section

private theorem cell_range {p u : ℤ} {s : ℕ} (hs : 0 < s) {l : ℝ} (hl : l ∈ Set.Icc (0:ℝ) 1)
    (h : ⌊((p:ℝ)+l)/s⌋ = u) : p ∈ Icc (u*s-1) ((u+1)*s) := by
  have pos : (0:ℝ) < s := Nat.cast_pos.mpr hs
  obtain ⟨lo,hi⟩ := Int.floor_eq_iff.mp h
  have a := (le_div_iff₀ pos).mp lo; have b := (div_lt_iff₀ pos).mp hi
  apply mem_Icc.mpr; constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;> linarith [hl.1,hl.2]

private theorem finite_rows (x : Code) {s : ℕ} (hs : 0 < s) (u : Weld.Tile) :
    {p : Cell | x.live p = true ∧ addr s (x.pos p) = u}.Finite := by
  apply ((Set.finite_Icc (u.1*(s:ℤ)-1) ((u.1+1)*s)).prod (Set.finite_Icc (u.2*(s:ℤ)-1) ((u.2+1)*s))).subset
  intro p hp
  exact ⟨mem_Icc.mp (cell_range hs ((x.1 p).2.1.1).property (congrArg Prod.fst hp.2)),
    mem_Icc.mp (cell_range hs ((x.1 p).2.1.2).property (congrArg Prod.snd hp.2))⟩

/-- The anonymous crop is not a capped approximant: it has the actual
representative names, straight wires, incidence and exact half-open physical
tile counts on the whole requested finite set. `loc` is the pointwise
conclusion of `ae_locallyFinite_reps` from the strip first moments. -/
theorem complete_crop {x : Code} {δ : ℝ} (valid : Valid δ x) (pos : 0 < δ)
    (loc : ∀ M : ℝ, {i : Flag | isRep x i ∧ |x.off i| < M}.Finite)
    (A : ℝ) {s : ℕ} (hs : 0 < s) (H : Finset Weld.Tile) :
    ∃ D : Patch Flag Cell, D.pos = x.pos ∧ D.vel = x.vel ∧ D.off = x.off ∧
      D.role = Prod.snd ∧ (∀ p j, D.slot p j = repOf x (p,j)) ∧
      (∀ d : ℕ, 4 ≤ (d:ℝ)*δ → D.PortGap d) ∧ (∀ i ∈ D.bank, isRep x i) ∧
      ∀ u ∈ H, (D.rows s u : Set Cell) = {p | x.live p = true ∧ addr s (x.pos p) = u} ∧
        (D.wires A s u : Set Flag) = {i | isRep x i ∧ |x.off i + x.vel i*((u.1:ℝ)*s)-(u.2:ℝ)*s| ≤ A*s} := by
  let rows u := (finite_rows x hs u).toFinset
  let wires (u : Weld.Tile) := (finite_offset_list x loc ((u.1:ℝ)*s) ((u.2:ℝ)*s) (A*s)).toFinset
  let P := H.biUnion rows
  have live (p) (hp : p ∈ P) : x.live p = true := by
    obtain ⟨u,_,hr⟩ := mem_biUnion.mp hp; exact ((Set.Finite.mem_toFinset _).mp hr).1
  let B := H.biUnion wires ∪ P.biUnion (fun p => univ.image (fun j => repOf x (p,j)))
  have hits (p) (hp : p ∈ P) (j : Role) : repOf x (p,j) ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ (mem_univ _)⟩)
  have names (i) (hi : i ∈ B) : isRep x i := by
    rcases mem_union.mp hi with a | a
    · obtain ⟨u,_,hr⟩ := mem_biUnion.mp a; exact ((Set.Finite.mem_toFinset _).mp hr).1
    · obtain ⟨p,hp,hr⟩ := mem_biUnion.mp a; obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact valid.nameLaw.isRep_repOf (live p hp)
  let D := fromCode valid pos P B live hits
  refine ⟨D,rfl,rfl,rfl,rfl,fun _ _ => rfl,fromCode_gap valid pos P B live names hits,names,?_⟩
  intro u hu; constructor
  · ext p; constructor
    · intro hp; obtain ⟨h,e⟩ := mem_filter.mp hp; exact ⟨live p h,e⟩
    · intro hp; exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,hu,(Set.Finite.mem_toFinset _).mpr hp⟩,hp.2⟩
  · ext i; constructor
    · intro hi; obtain ⟨h,e⟩ := mem_filter.mp hi; exact ⟨names i h,e⟩
    · intro hi; exact mem_filter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨u,hu,(Set.Finite.mem_toFinset _).mpr hi⟩),hi.2⟩

end
end E101.Weld
