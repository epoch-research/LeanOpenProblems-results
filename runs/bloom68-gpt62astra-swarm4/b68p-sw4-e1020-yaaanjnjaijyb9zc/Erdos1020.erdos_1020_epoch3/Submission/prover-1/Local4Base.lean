import Submission.FrameLabels

/-! # The labelled rank-four local problem

Only the nineteen labels occur in the hypotheses below. In particular the leading row
is an optional *numerical hypothesis*, not a claim about arbitrary pairs of families.
-/
namespace Erdos1020.Local4
open Finset
abbrev V := Fin 19
abbrev B := Fin 4
abbrev Edge := Finset V
abbrev Fam := Finset Edge
abbrev block := FrameLabels.Four.block
abbrev arm := FrameLabels.Four.arm
abbrev hole := FrameLabels.Four.hole
abbrev centers := FrameLabels.Four.centers
abbrev width := FrameLabels.Four.width
abbrev layer (r : ℕ) : Fam := (univ : Edge).powersetCard r
abbrev mass (s : ℕ) (F : Fam) := ∑ e ∈ F, Width.weight s 4 (width e)
abbrev Goal (s : ℕ) (A R : Fam) : Prop :=
  (3*s+3).choose 4 * mass s A ≤ ((4*s+3).choose 3 - (3*s+3).choose 3) * mass s (layer 4 \ R)

def Shifts (E : Fam) (before : V → V → Prop) : Prop :=
  ∀ e ∈ E, ∀ x ∈ e, ∀ y ∉ e, before y x → insert y (e.erase x) ∈ E

/-- Left shifts **inside an ordinary block**. No interleaving or hole-order
comparison is imposed by the basic admissibility predicate. -/
def Within (y x : V) : Prop := x.val < 16 ∧ y < x ∧ y.val / 4 = x.val / 4

structure Admissible (A R : Fam) : Prop where
  short : ∀ e ∈ A, e.card = 3
  full : ∀ e ∈ R, e.card = 4
  shadow : ∀ e ∈ A, ∀ x ∉ e, insert x e ∈ R
  withinShort : Shifts A Within
  withinFull : Shifts R Within
  hasBlock : ∀ i, block i ∈ R
  hasArm : ∀ i, insert (arm i) hole ∈ R
  edgeArm : ∀ e ∈ R, Disjoint e hole → ∃ x ∈ e, insert x hole ∈ R
  noFive : ∀ l : List Edge, l.length = 5 → (∀ e ∈ l, e ∈ A ∪ R) → ¬ l.Pairwise Disjoint

def Priority (y x : V) : Prop := y ∈ hole ∪ centers ∧ x ∉ hole ∪ centers

/-- Additional all-ones data. No comparison is made using the numerical order on
labels from distinct blocks. -/
structure OneArm (A R : Fam) : Prop where
  beforeShort : Shifts A Priority
  beforeFull : Shifts R Priority
  away : ∀ e ∈ A ∪ R, Disjoint e hole → ¬ Disjoint e centers
  nonarm : ∀ x ∉ hole ∪ centers, insert x hole ∉ R

abbrev a3 (A : Fam) := (A.filter (fun e ↦ width e = 3)).card
abbrev h4 (R : Fam) := ((layer 4 \ R).filter (fun e ↦ width e = 4)).card
abbrev Leading (A R : Fam) := 67 * a3 A ≤ 108 * h4 R

theorem Admissible.noHole {A R} (h : Admissible A R) : hole ∉ A := by
  intro ha
  apply h.noFive [hole,block 0,block 1,block 2,block 3] rfl _ (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro e (rfl|rfl|rfl|rfl|rfl)
  · exact mem_union_left _ ha
  all_goals exact mem_union_right _ (h.hasBlock _)

/-- Direct adapter from the previously formalized minimum-gap panel. -/
theorem ofPanel {A R : Fam} (p : FrameLabels.Four.Panel A R) : Admissible A R where
  short _ he := p.short he
  full _ he := p.full he
  shadow e he x hx := p.nested (Finset.mem_upShadow_iff.mpr ⟨e,he,x,hx,rfl⟩)
  withinShort e he x hx y hy hb := p.shiftShort e he x hx y hy (.inl ⟨hb.2.2,hb.2.1⟩)
  withinFull e he x hx y hy hb := p.shiftFull e he x hx y hy (.inl ⟨hb.2.2,hb.2.1⟩)
  hasBlock := p.hasBlock
  hasArm := p.hasArm
  edgeArm e he _ := by obtain ⟨x,hx,hh⟩ := p.hitsLink e (mem_union_right _ he); exact ⟨x,hx,hh.2⟩
  noFive _ := p.noPartition (by decide)

theorem oneArm_ofPanel {A R : Fam} (p : FrameLabels.Four.Panel A R)
    (hc : FrameLabels.Four.Canonical R) : OneArm A R where
  beforeShort e he x hx y hy hp := p.shiftShort e he x hx y hy (p.before_of_canonical hc hp.1 hp.2)
  beforeFull e he x hx y hy hp := p.shiftFull e he x hx y hy (p.before_of_canonical hc hp.1 hp.2)
  away _ he _ hd := by obtain ⟨_,hx,hy⟩ := p.hits_center hc he; exact disjoint_left.mp hd hx hy
  nonarm x hx h := by
    rcases FrameLabels.label_cases (r:=4) (m:=4) x with ⟨a,rfl⟩ | ⟨i,a,rfl⟩
    · exact hx (mem_union_left _ (mem_map_of_mem _ (mem_univ _)))
    · have he := hc i _ (mem_map_of_mem _ (mem_univ a)) h
      exact hx (mem_union_right _ (FrameLabels.mem_centers.mpr ⟨i,he.symm⟩))

end Erdos1020.Local4
