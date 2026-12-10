import Submission.Wire713.Mid.PlaneSeed
import Submission.Wire713.Mid.PlaneChart

/-! # From a three-anchor seed to a partial Latin chart -/

open Finset SimpleGraph

namespace Mid713

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The common center is the only possible intersection of the two neighborhoods. -/
private theorem erased_pencils_disjoint {l a b : V}
    (hc : Fintype.card (G.commonNeighbors a b) ≤ 1) (ha : G.Adj l a) (hb : G.Adj l b) :
    Disjoint ((G.neighborFinset a).erase l) ((G.neighborFinset b).erase l) := by
  have : Subsingleton (G.commonNeighbors a b) := Fintype.card_le_one_iff_subsingleton.mp hc
  refine disjoint_left.mpr ?_
  intro w hwa hwb
  let w' : G.commonNeighbors a b := ⟨w,
    (G.mem_neighborFinset a w).mp (mem_of_mem_erase hwa),
    (G.mem_neighborFinset b w).mp (mem_of_mem_erase hwb)⟩
  let l' : G.commonNeighbors a b := ⟨l, ha.symm, hb.symm⟩
  exact ne_of_mem_erase hwa (congrArg Subtype.val (Subsingleton.elim w' l'))

/-- A nonmissing partner has a common neighbor with the anchor. If the partner is
outside the center's neighborhood, this witness survives erasing the center. -/
private theorem exists_pencil_coord {l a p : V} (hl : ¬ G.Adj l p) (hp : p ∉ planeMissing G a) :
    ∃ r : (G.neighborFinset a).erase l, G.Adj p (r : V) := by
  have hcard : Fintype.card (G.commonNeighbors a p) ≠ 0 := fun h => hp ((mem_planeMissing G).mpr h)
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)
  obtain ⟨haw, hpw⟩ := G.mem_commonNeighbors.mp w.property
  exact ⟨⟨w, mem_erase.mpr ⟨G.ne_of_adj_of_not_adj hpw.symm hl,
    (G.mem_neighborFinset a _).mpr haw⟩⟩, hpw⟩

/-- The three erased anchor neighborhoods are the pencils. Removing the roots,
center neighborhood, pencils, and missing partners leaves coordinatizable points. -/
theorem chart_of_planeSeed {ε : ℝ} {l x y z : V}
    (hc : ∀ ⦃v w : V⦄, v ≠ w → Fintype.card (G.commonNeighbors v w) ≤ 1)
    (s : PlaneSeed G ε l x y z) :
    ∃ R C D P : Finset V, Nonempty (PlaneChart G l x y z R C D P) ∧
      R.card ≤ G.degree x ∧ C.card ≤ G.degree y ∧ D.card ≤ G.degree z ∧
      Fintype.card V ≤ P.card + 4 + G.degree l + G.degree x + G.degree y + G.degree z +
        (planeMissing G x).card + (planeMissing G y).card + (planeMissing G z).card := by
  let pencil (a : V) := (G.neighborFinset a).erase l
  let roots : Finset V := {l, x, y, z}
  let lines := pencil x ∪ pencil y ∪ pencil z
  let missing := planeMissing G x ∪ (planeMissing G y ∪ planeMissing G z)
  let excluded := roots ∪ (G.neighborFinset l ∪ (lines ∪ missing))
  let P := excludedᶜ
  have hsep : Disjoint P excluded := disjoint_compl_left
  obtain ⟨hRoots, hCenter, hLines, hX, hY, hZ⟩ :
      Disjoint P roots ∧ Disjoint P (G.neighborFinset l) ∧ Disjoint P lines ∧
      Disjoint P (planeMissing G x) ∧ Disjoint P (planeMissing G y) ∧
      Disjoint P (planeMissing G z) := by
    simpa only [excluded, missing, disjoint_union_right] using hsep
  have roots_lines : Disjoint roots lines := by
    simp [roots, lines, pencil, ← G.adj_comm x y, ← G.adj_comm x z, ← G.adj_comm y z,
      s.nonadj_xy, s.nonadj_xz, s.nonadj_yz]
  have hRC := erased_pencils_disjoint G s.codeg_xy.le s.adj_x s.adj_y
  have hRD := erased_pencils_disjoint G s.codeg_xz.le s.adj_x s.adj_z
  have hCD := erased_pencils_disjoint G s.codeg_yz.le s.adj_y s.adj_z

  have coords (a : V) (ha : Disjoint P (planeMissing G a)) (p : P) :
      ∃ r : pencil a, G.Adj (p : V) (r : V) :=
    exists_pencil_coord G (fun h => disjoint_left.mp hCenter p.property
      ((G.mem_neighborFinset l _).mpr h)) (disjoint_left.mp ha p.property)
  choose row hrow using coords x hX
  choose col hcol using coords y hY
  choose symb hsym using coords z hZ
  have pencil_adj (a : V) (r : pencil a) : G.Adj a (r : V) :=
    (G.mem_neighborFinset a _).mp (mem_of_mem_erase r.property)
  have pencil_le (a : V) : (pencil a).card ≤ G.degree a := card_erase_le
  refine ⟨pencil x, pencil y, pencil z, P, ⟨{
    row := row, col := col, sym := symb
    roots_nodup := by simp [s.adj_x.ne, s.adj_y.ne, s.adj_z.ne, s.ne_xy, s.ne_xz, s.ne_yz]
    roots_out := disjoint_union_right.mpr ⟨hRoots.symm, roots_lines⟩
    points_out := hLines
    disj_RC := hRC, disj_RD := hRD, disj_CD := hCD
    adj_lx := s.adj_x, adj_ly := s.adj_y, adj_lz := s.adj_z
    adj_xR := pencil_adj x, adj_yC := pencil_adj y, adj_zD := pencil_adj z
    adj_row := hrow, adj_col := hcol, adj_sym := hsym
    inj_rc := coordPair_injective_of_codegree hc hRC row col hrow hcol
    inj_rs := coordPair_injective_of_codegree hc hRD row symb hrow hsym
    inj_cs := coordPair_injective_of_codegree hc hCD col symb hcol hsym
  }⟩, pencil_le x, pencil_le y, pencil_le z, ?_⟩

  -- Each removed set is charged only its own size, even if the sets overlap.
  have union_bound {A B : Finset V} {a b : ℕ} (hA : A.card ≤ a) (hB : B.card ≤ b) :
      (A ∪ B).card ≤ a + b := (card_union_le A B).trans (Nat.add_le_add hA hB)
  have hroots : roots.card ≤ 4 := card_le_four
  have hlines : lines.card ≤ G.degree x + G.degree y + G.degree z :=
    union_bound (union_bound (pencil_le x) (pencil_le y)) (pencil_le z)
  have hmiss : missing.card ≤ (planeMissing G x).card +
      ((planeMissing G y).card + (planeMissing G z).card) := union_bound le_rfl (card_union_le ..)
  have hbad := union_bound hroots (union_bound (G.card_neighborFinset_eq_degree l).le
    (union_bound hlines hmiss))
  calc
    Fintype.card V = P.card + excluded.card := (card_compl_add_card excluded).symm
    _ ≤ _ := by simpa only [Nat.add_assoc] using Nat.add_le_add_left hbad P.card

end Mid713
