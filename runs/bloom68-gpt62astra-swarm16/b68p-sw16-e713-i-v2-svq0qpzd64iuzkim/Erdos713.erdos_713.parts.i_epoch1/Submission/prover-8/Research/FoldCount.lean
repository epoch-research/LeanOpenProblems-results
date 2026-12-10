import Submission.Research.AntiWitness

/-!
# Counting folded anti-Fano assignments

The two role maps are embeddings separately; a *fold* is an equality across the
maps when the point and line types coincide. Incidence is still oriented.

Four point roles (a frame) suffice to recover an assignment by joins and meets.
For each fixed fold `pts i = lines j` we exhibit a frame containing `i` and a
different point role on `j`. Thus the code for this fold consists of three
vertices (including the shared vertex) and one point-on-line port.
-/

open Function

namespace Erdos713.FanoChart

namespace AntiWitness

variable {P L : Type*} {I : P → L → Prop}

/-- A positive, labelled anti-Fano assignment. No condition is imposed on nonedges. -/
@[ext] structure PositiveAssignment (I : P → L → Prop) where
  pts : Fin 7 ↪ P
  lines : Fin 8 ↪ L
  incident {i j} : Edge i j → I (pts i) (lines j)

noncomputable instance [Fintype P] [Fintype L] (I : P → L → Prop) :
    Fintype (PositiveAssignment I) := by
  classical
  exact Fintype.ofInjective (fun F : PositiveAssignment I ↦ (F.pts, F.lines))
    fun _ _ h ↦ PositiveAssignment.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- Forget the nonedge conditions without changing the role maps. -/
def Occurrence.toPositive (F : Occurrence I) : PositiveAssignment I where
  pts := F.pts
  lines := F.lines
  incident := F.incident

theorem Occurrence.toPositive_injective (I : P → L → Prop) :
    Injective (Occurrence.toPositive (I := I)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simpa only [Occurrence.toPositive, PositiveAssignment.mk.injEq, Occurrence.mk.injEq] using h

noncomputable instance [Fintype P] [Fintype L] (I : P → L → Prop) : Fintype (Occurrence I) :=
  Fintype.ofInjective _ (Occurrence.toPositive_injective I)

end AntiWitness

open AntiWitness

namespace FoldCount

/-- Frame zero is the four corners. Each of the other frames recovers those
corners in one round of joins followed by meets. -/
private def frame : Fin 4 → Fin 4 → Fin 7 :=
  ![![0, 1, 2, 3], ![0, 1, 5, 6], ![0, 2, 4, 6], ![0, 3, 4, 5]]

private abbrev Joined (v : Fin 4 → Fin 7) (j : Fin 8) : Prop :=
  ∃ a b, v a ≠ v b ∧ Edge (v a) j ∧ Edge (v b) j

private abbrev Recovered (v : Fin 4 → Fin 7) (i : Fin 7) : Prop :=
  (∃ a, v a = i) ∨ ∃ j l, j ≠ l ∧ Edge i j ∧ Edge i l ∧ Joined v j ∧ Joined v l

private theorem recover_corners : ∀ k a, Recovered (frame k) (frame 0 a) := by decide

private theorem recover_points : ∀ i, Recovered (frame 0) i := by decide

private theorem line_has_pair : ∀ j, ∃ a b, a ≠ b ∧ Edge a j ∧ Edge b j := by decide

/-- Kernel-checked cover of the 56 possible folds. Slot `s` will be the shared
vertex, and slot `t` can be specified by a port on the shared line. -/
private theorem covering_frame : ∀ (i : Fin 7) (j : Fin 8), ∃ k s t : Fin 4,
    frame k s = i ∧ s ≠ t ∧ Edge (frame k t) j := by decide

private theorem remaining_slots : ∀ s t : Fin 4, s ≠ t → ∃ a b : Fin 4,
    ∀ u : Fin 4, u = s ∨ u = t ∨ u = a ∨ u = b := by decide

variable {P L : Type*} {q : ℕ} {G : Geometry P L q}

private theorem same_line {F H : PositiveAssignment G.I} {i r j} (hne : i ≠ r)
    (hi : F.pts i = H.pts i) (hr : F.pts r = H.pts r) (ei : Edge i j) (er : Edge r j) :
    F.lines j = H.lines j :=
  G.join_unique (F.pts.injective.ne hne) (F.incident ei) (F.incident er)
    (hi ▸ H.incident ei) (hr ▸ H.incident er)

private theorem same_point {F H : PositiveAssignment G.I} {i j l} (hne : j ≠ l)
    (hj : F.lines j = H.lines j) (hl : F.lines l = H.lines l) (ej : Edge i j) (el : Edge i l) :
    F.pts i = H.pts i :=
  G.meet_unique (F.lines.injective.ne hne) (F.incident ej) (F.incident el)
    (hj ▸ H.incident ej) (hl ▸ H.incident el)

private theorem agree_recovered {F H : PositiveAssignment G.I} {v : Fin 4 → Fin 7}
    (hv : ∀ a, F.pts (v a) = H.pts (v a)) {i} (hr : Recovered v i) : F.pts i = H.pts i := by
  have lines_agree {j} (h : Joined v j) : F.lines j = H.lines j := by
    obtain ⟨a, b, hab, ha, hb⟩ := h
    exact same_line hab (hv a) (hv b) ha hb
  rcases hr with ⟨a, rfl⟩ | ⟨j, l, hne, ej, el, hj, hl⟩
  · exact hv a
  · exact same_point hne (lines_agree hj) (lines_agree hl) ej el

private theorem eq_of_frame {F H : PositiveAssignment G.I} (k : Fin 4)
    (hf : ∀ a, F.pts (frame k a) = H.pts (frame k a)) : F = H := by
  have hc (a) := agree_recovered hf (recover_corners k a)
  have hp (i) := agree_recovered hc (recover_points i)
  apply PositiveAssignment.ext (DFunLike.ext _ _ hp)
  apply DFunLike.ext
  intro j
  obtain ⟨a, b, hne, ha, hb⟩ := line_has_pair j
  exact same_line hne (hp a) (hp b) ha hb

private theorem eq_of_port {u w : P} {l m : L} (hl : l = m)
    {hu : G.I u l} {hw : G.I w m} (h : G.lport l ⟨u, hu⟩ = G.lport m ⟨w, hw⟩) : u = w := by
  subst m
  exact congrArg Subtype.val ((G.lport l).injective h)

open scoped Classical in
/-- With a fixed collision pair, three vertices and a port label determine the
whole assignment. This version does not need a relation between `card P` and `q`. -/
theorem fixed_collision_bound [Fintype P] (G : Geometry P P q) (i : Fin 7) (j : Fin 8) :
    Fintype.card {F : PositiveAssignment G.I // F.pts i = F.lines j} ≤ Fintype.card P ^ 3 * q := by
  classical
  obtain ⟨k, s, t, hs, hst, ht⟩ := covering_frame i j
  obtain ⟨a, b, hab⟩ := remaining_slots s t hst
  let T := {F : PositiveAssignment G.I // F.pts i = F.lines j}
  let encode (F : T) : P × P × P × Fin q :=
    (F.val.lines j, F.val.pts (frame k a), F.val.pts (frame k b),
      G.lport (F.val.lines j) ⟨F.val.pts (frame k t), F.val.incident ht⟩)
  have inj : Injective encode := by
    intro F H he
    simp only [encode, Prod.mk.injEq] at he
    obtain ⟨hj, ha, hb, hport⟩ := he
    apply Subtype.ext <| eq_of_frame k ?_
    intro u
    rcases hab u with rfl | rfl | rfl | rfl
    · rw [hs]
      exact F.property.trans (hj.trans H.property.symm)
    · exact eq_of_port hj hport
    · exact ha
    · exact hb
  calc
    _ ≤ Fintype.card (P × P × P × Fin q) := Fintype.card_le_of_injective encode inj
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin]; ring

end FoldCount

open scoped Classical

variable {P : Type*} [Fintype P] {q : ℕ} (G : Geometry P P q)

/-- At most `56 * q^7` labelled positive assignments identify a point role with a
line role. No symmetry or diagonal restriction is assumed of the incidence relation. -/
theorem positive_collision_bound (hP : Fintype.card P = q ^ 2) :
    Fintype.card {F : PositiveAssignment G.I // ∃ i j, F.pts i = F.lines j} ≤ 56 * q ^ 7 := by
  let T := {F : PositiveAssignment G.I // ∃ i j, F.pts i = F.lines j}
  let B (c : Fin 7 × Fin 8) := {F : PositiveAssignment G.I // F.pts c.1 = F.lines c.2}
  let forget (z : Σ c, B c) : T := ⟨z.2.val, z.1.1, z.1.2, z.2.property⟩
  have onto : Surjective forget := by
    rintro ⟨F, i, j, h⟩
    exact ⟨⟨(i, j), F, h⟩, rfl⟩
  calc
    _ ≤ Fintype.card (Σ c, B c) := Fintype.card_le_of_surjective forget onto
    _ = ∑ c, Fintype.card (B c) := Fintype.card_sigma
    _ ≤ ∑ _c : Fin 7 × Fin 8, (Fintype.card P ^ 3 * q) :=
      Finset.sum_le_sum fun c _ ↦ FoldCount.fixed_collision_bound G c.1 c.2
    _ = 56 * q ^ 7 := by simp [hP]; ring

/-- The same bound for the exact, labelled occurrences used by `Chart.antiWitness`.
The argument also works at `q = 0`, so no positivity hypothesis is required. -/
theorem occurrence_collision_bound (hP : Fintype.card P = q ^ 2) :
    Fintype.card {F : Occurrence G.I // ∃ i j, F.pts i = F.lines j} ≤ 56 * q ^ 7 := by
  let forget (F : {F : Occurrence G.I // ∃ i j, F.pts i = F.lines j}) :
      {H : PositiveAssignment G.I // ∃ i j, H.pts i = H.lines j} := ⟨F.val.toPositive, F.property⟩
  have inj : Injective forget := fun _ _ h ↦
    Subtype.ext (Occurrence.toPositive_injective G.I (congrArg Subtype.val h))
  exact (Fintype.card_le_of_injective forget inj).trans (positive_collision_bound G hP)

end Erdos713.FanoChart
