import Submission.EG.Traces

/-! Ports of an even-degree graph, in two coordinate systems. A port is specified either
by a vertex, a consecutive pair of neighbors and a bit, or by an edge and an endpoint bit. -/

namespace EG.Orient

variable {W : Finset ℕ} {E : Edges}

/-- The consecutive pairs at each vertex, indexed starting at zero. -/
abbrev half (W : Finset ℕ) (E : Edges) (v : W) := (nbr W E v).card / 2
abbrev Block (W : Finset ℕ) (E : Edges) := Σ v : W, Fin (half W E v)

private theorem card_eq (he : EvenDeg W E) (v : W) :
    (nbr W E v).card = half W E v * 2 := by
  obtain ⟨k, hk⟩ := he v v.property
  unfold half
  omega

private noncomputable def pairEquiv (he : EvenDeg W E) (v : W) :
    Fin (half W E v) × Bool ≃ nbr W E v :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans
    ((nbr W E v).orderIsoOfFin (card_eq he v)).toEquiv

/-- Label of the opposite endpoint of the edge in this port. -/
noncomputable def label (he : EvenDeg W E) (b : Block W E) (c : Bool) : ℕ :=
  (pairEquiv he b.1 (b.2, c)).val

/-- Cyclic successor of a pair, within the same vertex. -/
def nextBlock (W : Finset ℕ) (E : Edges) : Equiv.Perm (Block W E) :=
  Equiv.sigmaCongrRight fun v : W => finRotate (half W E v)

theorem nextBlock_vertex (b : Block W E) : (nextBlock W E b).1 = b.1 := rfl

def Last (b : Block W E) : Prop := b.2.val + 1 = half W E b.1

private theorem lt_rotate {n : ℕ} (i : Fin n) (h : i.val + 1 ≠ n) : i < finRotate n i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    apply (lt_finRotate_iff_ne_last i).2
    rintro rfl
    exact h rfl

/-- Every choice of label in a non-final block precedes every choice in the next. -/
theorem label_lt_next (he : EvenDeg W E) (b : Block W E) (h : ¬Last b) (c d : Bool) :
    label he b c < label he (nextBlock W E b) d := by
  rcases b with ⟨v, i⟩
  let iso := (nbr W E v).orderIsoOfFin (card_eq he v)
  change (iso (finProdFinEquiv (i, finTwoEquiv.symm c))).val <
    (iso (finProdFinEquiv (finRotate _ i, finTwoEquiv.symm d))).val
  apply iso.strictMono
  change (finTwoEquiv.symm c).val + 2 * i.val <
    (finTwoEquiv.symm d).val + 2 * (finRotate _ i).val
  have hi : i.val < (finRotate _ i).val := lt_rotate i h
  have hc := (finTwoEquiv.symm c).isLt
  omega

/-- There is at most one final pair per vertex (including vertices with no pairs). -/
theorem eq_of_last {b b' : Block W E} (h : Last b) (h' : Last b') (hv : b.1 = b'.1) :
    b = b' := by
  rcases b with ⟨v, i⟩
  rcases b' with ⟨v', j⟩
  change v = v' at hv
  subst v'
  have hi : i.val + 1 = half W E v := h
  have hj : j.val + 1 = half W E v := h'
  have : i = j := Fin.ext (by omega)
  rw [this]

/- Conversion between vertex-neighbor ports and edge-endpoint ports. -/

private abbrev Dir (W : Finset ℕ) (E : Edges) := Σ v : W, ↥(nbr W E v)

private def tip (e : Edge) : Bool → ℕ
  | false => e.1
  | true => e.2

private theorem tip_mem (hE : On W E) (e : E) (c : Bool) : tip e.val c ∈ W := by
  have h := hE e e.property
  cases c
  · exact h.1
  · exact h.2.1

private theorem edge_tips (hE : On W E) (e : E) (c : Bool) :
    edge (tip e.val c) (tip e.val (!c)) = e.val := by
  have h := (hE e e.property).2.2.le
  cases c <;> simp [tip, edge, min_eq_left h, min_eq_right h, max_eq_left h, max_eq_right h]

private theorem side_tips (hE : On W E) (e : E) (c : Bool) :
    decide (tip e.val (!c) < tip e.val c) = c := by
  have h := (hE e e.property).2.2
  cases c <;> simp [tip, h, h.not_gt]

private theorem tip_edge (v u : ℕ) : tip (edge v u) (decide (u < v)) = v := by
  by_cases h : u < v
  · simp [edge, tip, h, max_eq_left h.le]
  · simp [edge, tip, h, min_eq_left (le_of_not_gt h)]

private theorem other_tip_edge (v u : ℕ) : tip (edge v u) (!decide (u < v)) = u := by
  by_cases h : u < v
  · simp [edge, tip, h, min_eq_right h.le]
  · simp [edge, tip, h, max_eq_right (le_of_not_gt h)]

private def toDir (hE : On W E) (q : ↥E × Bool) : Dir W E :=
  ⟨⟨tip q.1.val q.2, tip_mem hE ..⟩,
   ⟨tip q.1.val (!q.2), Finset.mem_filter.mpr
      ⟨tip_mem hE .., (congrArg (· ∈ E) (edge_tips hE q.1 q.2)).mpr q.1.property⟩⟩⟩

private def toEdgePort (x : Dir W E) : ↥E × Bool :=
  (⟨edge x.1.val x.2.val, (Finset.mem_filter.mp x.2.property).2⟩, decide (x.2.val < x.1.val))

private theorem dir_ext {x y : Dir W E} (hv : x.1.val = y.1.val) (hu : x.2.val = y.2.val) :
    x = y := by
  rcases x with ⟨⟨v, hv₁⟩, ⟨u, hu₁⟩⟩
  rcases y with ⟨⟨v', hv₂⟩, ⟨u', hu₂⟩⟩
  change v = v' at hv
  change u = u' at hu
  subst v'
  subst u'
  rfl

private def dirEquiv (hE : On W E) : Dir W E ≃ ↥E × Bool where
  toFun := toEdgePort
  invFun := toDir hE
  left_inv x := dir_ext (tip_edge x.1 x.2) (other_tip_edge x.1 x.2)
  right_inv q := Prod.ext (Subtype.ext (edge_tips hE q.1 q.2)) (side_tips hE q.1 q.2)

/-- The two descriptions of all incidences of the graph. -/
noncomputable def flags (hE : On W E) (he : EvenDeg W E) : Block W E × Bool ≃ ↥E × Bool :=
  ((Equiv.sigmaProdDistrib (fun v : W => Fin (half W E v)) Bool).trans
    (Equiv.sigmaCongrRight (pairEquiv he))).trans (dirEquiv hE)

theorem flag_edge (hE : On W E) (he : EvenDeg W E) (b : Block W E) (c : Bool) :
    (flags hE he (b, c)).1.val = edge b.1.val (label he b c) := rfl

/-- Distinct ports with the same edge see its endpoints in opposite orders. -/
theorem flag_cross (hE : On W E) (he : EvenDeg W E) {b b' : Block W E} {c c' : Bool}
    (h : (flags hE he (b, c)).1 = (flags hE he (b', c')).1) (hne : (b, c) ≠ (b', c')) :
    b.1.val = label he b' c' ∧ label he b c = b'.1.val := by
  let f := flags hE he
  have hside : (f (b, c)).2 = !(f (b', c')).2 := Bool.eq_not_of_ne fun heq =>
    hne (f.injective (Prod.ext h heq))
  have h₁ (a : Block W E) (d : Bool) : tip (f (a, d)).1.val (f (a, d)).2 = a.1.val :=
    tip_edge ..
  have h₂ (a : Block W E) (d : Bool) : tip (f (a, d)).1.val (!(f (a, d)).2) = label he a d :=
    other_tip_edge ..
  change (f (b, c)).1 = (f (b', c')).1 at h
  constructor
  · rw [← h₁ b c, h, hside, h₂]
  · rw [← h₂ b c, h, hside, Bool.not_not, h₁]

end EG.Orient
