import Submission.Research.FanoChart

/-!
# A local anti-Fano witness in a chart

The point roles are `a,b,c,d,X,Y,z` and the line roles are
`AB,CD,AC,BD,AD,BC,XY,Xz`, in that order. `Chart.antiWitness` realizes the
*exact* incidence table on these roles; in particular it realizes all the
required edges by a pair of injections. No global existence of joins or meets
is needed: the only extra incidences assumed are those for `BC`, `z`, and `Xz`.
-/

open Function

namespace Erdos713.FanoChart

universe uP uL
variable {P : Type uP} {L : Type uL} {q : ℕ}

namespace AntiWitness

/-- The point indices on each of the eight lines of the pattern. -/
def endpoints : Fin 8 → Finset (Fin 7) :=
  ![{0, 1, 4}, {2, 3, 4}, {0, 2, 5}, {1, 3, 5}, {0, 3, 6}, {1, 2, 6}, {4, 5}, {4, 6}]

def Edge (i : Fin 7) (j : Fin 8) : Prop := i ∈ endpoints j

instance (i : Fin 7) (j : Fin 8) : Decidable (Edge i j) :=
  inferInstanceAs (Decidable (i ∈ endpoints j))

/-- A labelled occurrence, with no extra incidences between the two images. -/
structure Occurrence (I : P → L → Prop) where
  pts : Fin 7 ↪ P
  lines : Fin 8 ↪ L
  incident_iff (i : Fin 7) (j : Fin 8) : I (pts i) (lines j) ↔ Edge i j

theorem Occurrence.incident {I : P → L → Prop} (F : Occurrence I) {i j} (e : Edge i j) :
    I (F.pts i) (F.lines j) := (F.incident_iff i j).2 e

private theorem rows_separate :
    ∀ i i' : Fin 7, (∀ j, Edge i j ↔ Edge i' j) → i = i' := by decide

private theorem cols_separate :
    ∀ j j' : Fin 8, (∀ i, Edge i j ↔ Edge i j') → j = j' := by decide

/-- Rows, and likewise columns, have distinct incidence signatures. Thus an
exact table already gives embeddings, without separate pairwise inequalities. -/
def Occurrence.ofTable {I : P → L → Prop} (p : Fin 7 → P) (l : Fin 8 → L)
    (H : ∀ i j, I (p i) (l j) ↔ Edge i j) : Occurrence I where
  pts := ⟨p, by
    intro i i' e
    apply rows_separate
    intro j
    rw [← H i j, ← H i' j, e]⟩
  lines := ⟨l, by
    intro j j' e
    apply cols_separate
    intro i
    rw [← H i j, ← H i j', e]⟩
  incident_iff := H

end AntiWitness

namespace Geometry

variable (G : Geometry P L q)

/-- Two distinct points determine their join, whenever it exists. -/
theorem join_unique {p r : P} {l m : L} (hne : p ≠ r)
    (hpl : G.I p l) (hrl : G.I r l) (hpm : G.I p m) (hrm : G.I r m) : l = m :=
  (G.linear' hpl hpm hrl hrm).resolve_left hne

/-- Two distinct lines determine their meet, whenever it exists. -/
theorem meet_unique {l m : L} {p r : P} (hne : l ≠ m)
    (hpl : G.I p l) (hpm : G.I p m) (hrl : G.I r l) (hrm : G.I r m) : p = r :=
  (G.linear' hpl hpm hrl hrm).resolve_right hne

end Geometry

namespace Chart

variable {G : Geometry P L q} (C : Chart G)

abbrev Cell := {p : P // C.valid p}

/-- Recover the horizon as the join of two different chart directions. -/
theorem eq_h_of_on_dirs {i j : Fin 3} (hne : i ≠ j) {l : L}
    (hi : G.I (C.x i) l) (hj : G.I (C.x j) l) : l = C.h :=
  G.join_unique (C.x.injective.ne hne) hi hj (C.incident i) (C.incident j)

/-- Recover a ray as the join of its cell and direction. -/
theorem eq_ray_of_on_dir (p : C.Cell) (i : Fin 3) {l : L}
    (hp : G.I p.val l) (hi : G.I (C.x i) l) : l = C.ray p i :=
  G.join_unique (C.point_ne_dir p i) hp hi (C.on_ray p i) (C.dir_ray p i)

/-- Recover a direction from two distinct rays with that direction
(e.g. `X` from `AB,CD`, or `Y` from `AC,BD`). -/
theorem eq_dir_of_on_rays (a b : C.Cell) (i : Fin 3) (hne : C.ray a i ≠ C.ray b i)
    {p : P} (ha : G.I p (C.ray a i)) (hb : G.I p (C.ray b i)) : p = C.x i :=
  G.meet_unique hne ha hb (C.dir_ray a i) (C.dir_ray b i)

/-- Recover a direction from a ray and the horizon (in particular `W = x 2`
from `AD,h`, even though `W` is not a point role of the witness). -/
theorem eq_dir_of_on_ray_on_h (a : C.Cell) (i : Fin 3) {p : P}
    (ha : G.I p (C.ray a i)) (hh : G.I p C.h) : p = C.x i :=
  G.meet_unique (C.ray_ne_h a i) ha hh (C.dir_ray a i) (C.incident i)

theorem cell_on_ray_iff (p r : C.Cell) (i : Fin 3) :
    G.I p.val (C.ray r i) ↔ C.ray p i = C.ray r i :=
  ⟨fun h ↦ (C.eq_ray_of_on_dir p i h (C.dir_ray r i)).symm, fun h ↦ h ▸ C.on_ray p i⟩

theorem dir_on_ray_iff (p : C.Cell) (i j : Fin 3) : G.I (C.x i) (C.ray p j) ↔ i = j :=
  ⟨fun h ↦ C.x.injective (C.eq_dir_of_on_ray_on_h p j h (C.incident i)),
    fun h ↦ h ▸ C.dir_ray p j⟩

theorem two_ray_inj (i j : Fin 3) (hij : i ≠ j) :
    Injective (fun p : C.Cell ↦ (C.ray p i, C.ray p j)) := by
  intro p r he
  obtain ⟨hi, hj⟩ := Prod.mk.inj he
  exact Subtype.ext (G.meet_unique ((C.ray_inj p).ne hij) (C.on_ray p i) (C.on_ray p j)
    (hi ▸ C.on_ray r i) (hj ▸ C.on_ray r j))

/-- The six ray comparisons on an ordered rectangle; no distinctness is assumed. -/
structure AntiRectangle (a b c d : C.Cell) : Prop where
  row_ab : C.ray a 0 = C.ray b 0
  row_cd : C.ray c 0 = C.ray d 0
  col_ac : C.ray a 1 = C.ray c 1
  col_bd : C.ray b 1 = C.ray d 1
  sym_ad : C.ray a 2 = C.ray d 2
  sym_ne : C.ray b 2 ≠ C.ray c 2

namespace AntiRectangle

variable {C} {a b c d : C.Cell} (R : C.AntiRectangle a b c d)
include R

theorem row_ne : C.ray a 0 ≠ C.ray c 0 := by
  intro e
  have hac : a = c := C.two_ray_inj 0 1 (by decide) (Prod.ext e R.col_ac)
  have hbd : b = d := C.two_ray_inj 0 1 (by decide)
    (Prod.ext (R.row_ab.symm.trans (e.trans R.row_cd)) R.col_bd)
  exact R.sym_ne (by simpa only [hbd, ← hac] using R.sym_ad.symm)

theorem col_ne : C.ray a 1 ≠ C.ray b 1 := by
  intro e
  have hab : a = b := C.two_ray_inj 0 1 (by decide) (Prod.ext R.row_ab e)
  have hcd : c = d := C.two_ray_inj 0 1 (by decide)
    (Prod.ext R.row_cd (R.col_ac.symm.trans (e.trans R.col_bd)))
  exact R.sym_ne (by simpa only [← hab, hcd] using R.sym_ad)

/-- A join of the off-diagonal corners cannot contain any chart direction. -/
theorem dir_not_on_BC {t : L} (bt : G.I b.val t) (ct : G.I c.val t) (k : Fin 3) :
    ¬ G.I (C.x k) t := by
  intro ht
  have e := (C.eq_ray_of_on_dir b k bt ht).symm.trans (C.eq_ray_of_on_dir c k ct ht)
  fin_cases k
  · exact R.row_ne (R.row_ab.trans e)
  · exact R.col_ne (R.col_ac.trans e.symm)
  · exact R.sym_ne e

end AntiRectangle

/-- Point labelling used by `antiWitness`. -/
def antiPoints (a b c d : C.Cell) (z : P) : Fin 7 → P :=
  ![a.val, b.val, c.val, d.val, C.x 0, C.x 1, z]

/-- Line labelling used by `antiWitness`. -/
noncomputable def antiLines (a b c : C.Cell) (t u : L) : Fin 8 → L :=
  ![C.ray a 0, C.ray c 0, C.ray a 1, C.ray b 1, C.ray a 2, t, C.h, u]

variable {a b c d : C.Cell} {t u : L} {z : P}

/-- The local incidence computation. The off-diagonal inequality excludes
`W = x 2` from `BC`; this is what prevents `z` from lying on the horizon. -/
theorem antiWitness_table (R : C.AntiRectangle a b c d)
    (bt : G.I b.val t) (ct : G.I c.val t) (zt : G.I z t) (zAD : G.I z (C.ray a 2))
    (zu : G.I z u) (Xu : G.I (C.x 0) u) (i : Fin 7) (j : Fin 8) :
    G.I (C.antiPoints a b c d z i) (C.antiLines a b c t u j) ↔ AntiWitness.Edge i j := by
  -- Distinct rows and columns also separate the other corners from AD.
  have hab₂ : C.ray a 2 ≠ C.ray b 2 := fun e ↦ R.col_ne <|
    congrArg (C.ray · 1) (C.two_ray_inj 0 2 (by decide) (Prod.ext R.row_ab e))
  have hac₂ : C.ray a 2 ≠ C.ray c 2 := fun e ↦ R.row_ne <|
    congrArg (C.ray · 0) (C.two_ray_inj 1 2 (by decide) (Prod.ext R.col_ac e))
  have noDir := R.dir_not_on_BC bt ct
  have eq_on_t {p r : C.Cell} {k : Fin 3} (hp : G.I p.val t) (hr : G.I r.val t)
      (e : C.ray p k = C.ray r k) : p = r := by
    apply Subtype.ext
    exact G.meet_unique (fun ht : t = C.ray p k ↦ noDir k (ht ▸ C.dir_ray p k))
      hp (C.on_ray p k) hr (e ▸ C.on_ray r k)
  have a_off_t : ¬ G.I a.val t := fun hat ↦ R.col_ne <|
    congrArg (C.ray · 1) (eq_on_t hat bt R.row_ab)
  have d_off_t : ¬ G.I d.val t := fun hdt ↦ R.sym_ne <|
    congrArg (C.ray · 2) ((eq_on_t bt hdt R.col_bd).trans (eq_on_t ct hdt R.row_cd).symm)
  -- The intersections of AD with the row/column sides are already a or d,
  -- neither of which is on BC, so none of these sides contains z.
  have z_side (p : C.Cell) (hp : ¬ G.I p.val t) (e : C.ray a 2 = C.ray p 2)
      (k : Fin 3) (hk : k ≠ 2) : ¬ G.I z (C.ray p k) := by
    intro hz
    have h := G.meet_unique ((C.ray_inj p).ne hk) hz (e ▸ zAD) (C.on_ray p k) (C.on_ray p 2)
    exact hp (h ▸ zt)
  have zAB := z_side a a_off_t rfl 0 (by decide)
  have zCD : ¬ G.I z (C.ray c 0) := R.row_cd ▸ z_side d d_off_t R.sym_ad 0 (by decide)
  have zAC := z_side a a_off_t rfl 1 (by decide)
  have zBD : ¬ G.I z (C.ray b 1) := R.col_bd ▸ z_side d d_off_t R.sym_ad 1 (by decide)
  have zh : ¬ G.I z C.h := fun hh ↦ noDir 2 (C.eq_dir_of_on_ray_on_h a 2 zAD hh ▸ zt)
  -- The join Xz cannot contain a corner (its row would contain z) or Y.
  have off_u (p : C.Cell) (hz : ¬ G.I z (C.ray p 0)) : ¬ G.I p.val u :=
    fun hp ↦ hz (C.eq_ray_of_on_dir p 0 hp Xu ▸ zu)
  have au := off_u a zAB
  have bu := off_u b (R.row_ab ▸ zAB)
  have cu := off_u c zCD
  have du := off_u d (R.row_cd ▸ zCD)
  have Yu : ¬ G.I (C.x 1) u := fun hy ↦
    zh (C.eq_h_of_on_dirs (by decide : (0 : Fin 3) ≠ 1) Xu hy ▸ zu)
  -- Each remaining test is either one of the facts above or a comparison
  -- of the known row, column or symbol coordinates.
  fin_cases i <;> fin_cases j <;>
    first | refine iff_of_true ?_ (by decide) | refine iff_of_false ?_ (by decide)
  all_goals first
    | assumption
    | exact C.incident _
    | exact noDir _
    | exact a.property.1 | exact b.property.1 | exact c.property.1 | exact d.property.1
    | exact (C.dir_on_ray_iff _ _ _).2 rfl
    | apply mt (C.dir_on_ray_iff _ _ _).1
      decide
    | apply (C.cell_on_ray_iff _ _ _).2
      simp only [← R.row_ab, ← R.row_cd, ← R.col_ac, ← R.col_bd, ← R.sym_ad]
    | apply mt (C.cell_on_ray_iff _ _ _).1
      try simp only [← R.row_ab, ← R.row_cd, ← R.col_ac, ← R.col_bd]
      first | exact R.row_ne | exact R.row_ne.symm | exact R.col_ne | exact R.col_ne.symm
            | exact hab₂.symm | exact hac₂.symm

/-- The local anti-Fano embedding. Both role maps are definitionally the given
tuples (`antiPoints`, `antiLines`); neither injection is obtained by choice. -/
noncomputable def antiWitness (R : C.AntiRectangle a b c d)
    (bt : G.I b.val t) (ct : G.I c.val t) (zt : G.I z t) (zAD : G.I z (C.ray a 2))
    (zu : G.I z u) (Xu : G.I (C.x 0) u) : AntiWitness.Occurrence G.I :=
  AntiWitness.Occurrence.ofTable _ _ (C.antiWitness_table R bt ct zt zAD zu Xu)

/-- Existential form with the six ray hypotheses unbundled and both labellings
specified, for callers that only need a local occurrence. -/
theorem exists_antiWitness
    (row_ab : C.ray a 0 = C.ray b 0) (row_cd : C.ray c 0 = C.ray d 0)
    (col_ac : C.ray a 1 = C.ray c 1) (col_bd : C.ray b 1 = C.ray d 1)
    (sym_ad : C.ray a 2 = C.ray d 2) (sym_ne : C.ray b 2 ≠ C.ray c 2)
    (bt : G.I b.val t) (ct : G.I c.val t) (zt : G.I z t) (zAD : G.I z (C.ray a 2))
    (zu : G.I z u) (Xu : G.I (C.x 0) u) :
    ∃ F : AntiWitness.Occurrence G.I,
      ⇑F.pts = C.antiPoints a b c d z ∧ ⇑F.lines = C.antiLines a b c t u :=
  ⟨C.antiWitness ⟨row_ab, row_cd, col_ac, col_bd, sym_ad, sym_ne⟩ bt ct zt zAD zu Xu, rfl, rfl⟩

end Chart
end Erdos713.FanoChart
