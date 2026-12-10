import Submission.W6Table

/-! From local patches with disjoint labels to the shared-frame incidence pattern. -/
namespace Erdos713.W6Table
open Finset Function
open scoped Classical
set_option linter.unusedSectionVars false

variable {U V X Y D : Type*} {R : U → V → Prop} {t : Finset (X × Y × D)}

abbrev prX (x : X) : Unit ⊕ X ⊕ Y ⊕ D := .inr (.inl x)
abbrev prY (y : Y) : Unit ⊕ X ⊕ Y ⊕ D := .inr (.inr (.inl y))
abbrev prD (d : D) : Unit ⊕ X ⊕ Y ⊕ D := .inr (.inr (.inr d))

/-- A table on the links of three lines in a bipartite relation. The maps
from tagged role types insist on disjointness even if both sides of the
bipartite graph are originally the same vertex set. -/
structure Frame (R : U → V → Prop) (t : Finset (X × Y × D)) where
  pt : Unit ⊕ X ⊕ Y ⊕ D ↪ U
  ln : Fin 3 ⊕ (↥t) ↪ V
  origin_axes : ∀ i, R (pt (.inl ())) (ln (.inl i))
  row_axis : ∀ x, R (pt (prX x)) (ln (.inl 0))
  col_axis : ∀ y, R (pt (prY y)) (ln (.inl 1))
  dir_axis : ∀ d, R (pt (prD d)) (ln (.inl 2))
  flags : ∀ z : ↥t, R (pt (prX z.1.1)) (ln (.inr z)) ∧
    R (pt (prY z.1.2.1)) (ln (.inr z)) ∧ R (pt (prD z.1.2.2)) (ln (.inr z))

namespace Arrangement

def roles (a : Arrangement t) : Fin 10 → X ⊕ Y ⊕ D :=
  ![.inl (a.row 0), .inl (a.row 1), .inl (a.row 2),
    .inr (.inl (a.col 0)), .inr (.inl (a.col 1)), .inr (.inl (a.col 2)),
    .inr (.inr a.dir₁), .inr (.inr a.dir₂), .inr (.inr a.term₁), .inr (.inr a.term₂)]

def entries (a : Arrangement t) : Fin 6 → ↥t :=
  ![⟨_,a.entry₀₁⟩,⟨_,a.entry₁₀⟩,⟨_,a.entry₁₂⟩,⟨_,a.entry₂₁⟩,⟨_,a.entry₀₀⟩,⟨_,a.entry₂₂⟩]

private def rIdx : Fin 6 → Fin 3 := ![0,1,1,2,0,2]
private def cIdx : Fin 6 → Fin 3 := ![1,0,2,1,0,2]
@[simp] lemma entries_row (a : Arrangement t) (j) : (a.entries j).1.1 = a.row (rIdx j) := by
  fin_cases j <;> rfl
@[simp] lemma entries_col (a : Arrangement t) (j) : (a.entries j).1.2.1 = a.col (cIdx j) := by
  fin_cases j <;> rfl
lemma entries_inj (a : Arrangement t) : Injective a.entries := by
  intro i j h
  have hr := a.row_injective (show a.row (rIdx i) = a.row (rIdx j) by
    simpa only [entries_row] using congrArg (fun z : ↥t ↦ z.1.1) h)
  have hc := a.col_injective (show a.col (cIdx i) = a.col (cIdx j) by
    simpa only [entries_col] using congrArg (fun z : ↥t ↦ z.1.2.1) h)
  have unique (i j : Fin 6) : rIdx i = rIdx j → cIdx i = cIdx j → i = j := by decide +revert
  exact unique i j hr hc

def DirEnds (i j : Fin 10) : Prop := (i=8 ∧ j=9) ∨ (i=9 ∧ j=8)
lemma roles_eq (a : Arrangement t) (i j) (h : a.roles i = a.roles j) : i = j ∨ DirEnds i j := by
  have h1 := a.dir_ne; have h2 := a.dir₁_ne_term₁; have h3 := a.dir₁_ne_term₂
  have h4 := a.dir₂_ne_term₁; have h5 := a.dir₂_ne_term₂
  fin_cases i <;> fin_cases j <;>
    simp [roles,DirEnds,a.row_injective.eq_iff,a.col_injective.eq_iff, h1,h2,h3,h4,h5,
      Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5] at h ⊢

private def used (a : Arrangement t) : X ⊕ Y ⊕ D → Prop :=
  Sum.elim (· ∈ a.rows) (Sum.elim (· ∈ a.cols) (· ∈ a.dirs))
private lemma roles_used (a : Arrangement t) (i) : a.used (a.roles i) := by
  have hx (i) : a.row i ∈ a.rows := mem_image_of_mem _ (mem_univ i)
  have hy (i) : a.col i ∈ a.cols := mem_image_of_mem _ (mem_univ i)
  fin_cases i <;> simp [used,roles,hx,hy,dirs]
lemma roles_ne {a b : Arrangement t} (hab : Separated a b) (i j) : a.roles i ≠ b.roles j := by
  intro h
  have ha := a.roles_used i; have hb := b.roles_used j
  rw [h] at ha
  generalize he : b.roles j = z at ha hb
  cases z with
  | inl x => exact Finset.disjoint_left.mp hab.1 ha hb
  | inr v => cases v with
    | inl y => exact Finset.disjoint_left.mp hab.2.1 ha hb
    | inr d => exact Finset.disjoint_left.mp hab.2.2 ha hb
lemma entries_ne {a b : Arrangement t} (hab : Separated a b) (i j) : a.entries i ≠ b.entries j := by
  intro eq
  have hr (z : Arrangement t) (k) : (z.entries k).1.1 ∈ z.rows := by
    rw [entries_row]; exact mem_image_of_mem _ (mem_univ _)
  exact Finset.disjoint_left.mp hab.1 (hr a i) (eq ▸ hr b j)
end Arrangement

abbrev Pt (m : ℕ) := Unit ⊕ Fin m × Fin 10
abbrev Ln (m : ℕ) := Fin 3 ⊕ Fin m × Fin 6

def axIdx : Fin 10 → Fin 3 := ![0,0,0,1,1,1,2,2,2,2]
def firstPt : Fin 6 → Fin 10 := ![0,1,1,2,0,2]
def secondPt : Fin 6 → Fin 10 := ![4,3,5,4,3,5]
def thirdPt : Fin 6 → Fin 10 := ![6,6,7,7,8,9]

def CoreInc {m} : Pt m → Ln m → Prop
| .inl _, .inl _ => True
| .inl _, .inr _ => False
| .inr (_,i), .inl j => j = axIdx i
| .inr (r,i), .inr (s,j) => r = s ∧ (i = firstPt j ∨ i = secondPt j ∨ i = thirdPt j)

structure Model (m : ℕ) (R : U → V → Prop) where
  point : Pt m → U
  line : Ln m ↪ V
  onlyEnds : ∀ p q, point p = point q → p = q ∨
    ∃ r i j, Arrangement.DirEnds i j ∧ p = .inr (r,i) ∧ q = .inr (r,j)
  map_inc : ∀ p l, CoreInc p l → R (point p) (line l)

private lemma localAxis (f : Frame R t) (a : Arrangement t) (i) :
    R (f.pt (.inr (a.roles i))) (f.ln (.inl (axIdx i))) := by
  fin_cases i <;> first | exact f.row_axis _ | exact f.col_axis _ | exact f.dir_axis _
private lemma slotOne (a : Arrangement t) (j) :
    .inr (a.roles (firstPt j)) = (prX (Y:=Y) (D:=D) (a.entries j).1.1) := by
  fin_cases j <;> rfl
private lemma slotTwo (a : Arrangement t) (j) :
    .inr (a.roles (secondPt j)) = (prY (X:=X) (D:=D) (a.entries j).1.2.1) := by
  fin_cases j <;> rfl
private lemma slotThree (a : Arrangement t) (j) :
    .inr (a.roles (thirdPt j)) = (prD (X:=X) (Y:=Y) (a.entries j).1.2.2) := by
  fin_cases j <;> rfl

noncomputable def modelOfSeq {m : ℕ} (f : Frame R t) (A : Fin m → Arrangement t)
    (hA : Pairwise fun i j ↦ (A i).Separated (A j)) : Model m R := by
  classical
  let p : Pt m → U := fun u ↦ f.pt (u.map id fun z ↦ (A z.1).roles z.2)
  let l : Ln m → V := fun u ↦ f.ln (u.map id fun z ↦ (A z.1).entries z.2)
  have injₗ : Injective l := by
    apply f.ln.injective.comp
    change Injective (Sum.map id (fun z : Fin m × Fin 6 ↦ (A z.1).entries z.2))
    refine Sum.map_injective.mpr ⟨injective_id,?_⟩
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    by_cases h : i=j
    · cases h; exact Prod.ext rfl ((A i).entries_inj eq)
    · exact False.elim ((Arrangement.entries_ne (hA h) a b) eq)
  refine ⟨p, ⟨l,injₗ⟩, ?_, ?_⟩
  · rintro (u | ⟨i,a⟩) (v | ⟨j,b⟩) h <;> have h := f.pt.injective h
    · exact Or.inl rfl
    · contradiction
    · contradiction
    · change Sum.inr (α:=Unit) _ = Sum.inr _ at h
      replace h := Sum.inr.inj h
      by_cases e : i=j
      · cases e
        obtain rfl | h := (A i).roles_eq a b h
        · exact Or.inl rfl
        · exact Or.inr ⟨i,a,b,h,rfl,rfl⟩
      · exact False.elim ((Arrangement.roles_ne (hA e) a b) h)
  · intro u v h
    rcases u with u | ⟨r,i⟩ <;> rcases v with j | ⟨s,j⟩
    · exact f.origin_axes j
    · exact False.elim h
    · cases h; exact localAxis f (A r) i
    · obtain ⟨rfl,h|h|h⟩ := h <;> cases h
      · change R (f.pt (.inr _)) (f.ln (.inr _)); rw [slotOne]; exact (f.flags _).1
      · change R (f.pt (.inr _)) (f.ln (.inr _)); rw [slotTwo]; exact (f.flags _).2.1
      · change R (f.pt (.inr _)) (f.ln (.inr _)); rw [slotThree]; exact (f.flags _).2.2

/-- Convert a `W6Table.exists_pack` output into a shared-frame model. -/
theorem model_of_list {m : ℕ} (f : Frame R t) (P : List (Arrangement t))
    (h : P.length = m) (hs : P.Pairwise Arrangement.Separated) : Nonempty (Model m R) := by
  subst m
  refine ⟨modelOfSeq f P.get fun {i j} hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with h|h
  · exact List.pairwise_iff_get.mp hs i j h
  · obtain ⟨h1,h2,h3⟩ := List.pairwise_iff_get.mp hs j i h
    exact ⟨h1.symm,h2.symm,h3.symm⟩

end Erdos713.W6Table
