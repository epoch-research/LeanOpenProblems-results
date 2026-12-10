import Submission.OrderDesign
import Submission.CapTemplate

/-!
# Forcing the Fano line

The first six blocks of `N` are the sides of a quadrangle. Linearity makes
these six incidence lists exact among the seven point roles. The remaining
three blocks are the pairs `EF, FG, GE`: their joins either give an ordinary
copy of `N`, or coincide and complete the ordered Fano labelling.
-/

namespace Cap713.OrderDesign

open Finset Function
noncomputable section

variable {n : ℕ} {X : SimpleGraph (Fin n)} {q : Quad n}

private abbrev OnSide (p : Fin 7) (s : Fin 6) := p ∈ block (s.castAdd 3)
private abbrev OnJoin (p : Fin 7) (e : Fin 3) := p ∈ block (e.natAdd 6)

private theorem point_at_branch (X : SimpleGraph (Fin n)) (q : Quad n) (a : Fin 4) :
    point X q (a.castAdd 3) = q a := by fin_cases a <;> rfl

private theorem point_at_diagonal (X : SimpleGraph (Fin n)) (q : Quad n) (d : Fin 3) :
    point X q (d.natAdd 4) = diagonal X q d := by fin_cases d <;> rfl

private theorem side_members : ∀ (p : Fin 7) (s : Fin 6), OnSide p s →
    p = (ends s).1.castAdd 3 ∨ p = (ends s).2.castAdd 3 ∨
    ∃ d : Fin 3, p = d.natAdd 4 ∧ (s = (opposite d).1 ∨ s = (opposite d).2) := by decide

private theorem side_inc (h : Base X q) {p : Fin 7} {s : Fin 6} (hp : OnSide p s) :
    X.Adj (point X q p) (side X q s) := by
  rcases side_members p s hp with rfl | rfl | ⟨d, rfl, hs⟩
  · rw [point_at_branch]; exact (h.sideAdj s).1
  · rw [point_at_branch]; exact (h.sideAdj s).2
  · rw [point_at_diagonal]
    rcases hs with rfl | rfl
    · exact (h.diagAdj d).1
    · exact (h.diagAdj d).2

/-- For a point role outside a side `s`, some branch on `s` shares a
    *different* side `t` with that role. -/
private theorem other_side : ∀ (p : Fin 7) (s : Fin 6), ¬ OnSide p s →
    ∃ (a : Fin 4) (t : Fin 6), p ≠ a.castAdd 3 ∧ s ≠ t ∧
      OnSide p t ∧ OnSide (a.castAdd 3) s ∧ OnSide (a.castAdd 3) t := by decide

private theorem separating_side : ∀ p r : Fin 7, p ≠ r →
    ∃ s : Fin 6, OnSide p s ∧ ¬ OnSide r s := by decide

/-- To rule out extra side incidences for `p`, it suffices to distinguish its
    label from the other branch labels: `s` and `t` cannot share two points. -/
private theorem side_only_of_sep (h : Base X q) (hl : OrderFrame.Linear X) {p : Fin 7}
    (sep : ∀ a : Fin 4, p ≠ a.castAdd 3 → point X q p ≠ point X q (a.castAdd 3))
    {s : Fin 6} (hps : X.Adj (point X q p) (side X q s)) : OnSide p s := by
  by_contra hp
  obtain ⟨a, t, hpa, hst, hpt, has, hat⟩ := other_side p s hp
  exact h.sides.ne hst (hl hps (side_inc h hpt) (side_inc h has) (side_inc h hat) (sep a hpa))

/-- Apply the exclusion first to branches (injective by `Base`), then to all
    roles: a separating side now distinguishes each role from any other branch. -/
private theorem side_only (h : Base X q) (hl : OrderFrame.Linear X) {p : Fin 7} {s : Fin 6}
    (hps : X.Adj (point X q p) (side X q s)) : OnSide p s := by
  have branch_only {a : Fin 4} {t : Fin 6} :
      X.Adj (point X q (a.castAdd 3)) (side X q t) → OnSide (a.castAdd 3) t :=
    side_only_of_sep h hl fun b hab => by
      simp only [point_at_branch]
      exact h.branches.ne fun e => hab (congrArg (Fin.castAdd 3) e)
  apply side_only_of_sep h hl _ hps
  intro a hpa he
  obtain ⟨t, hpt, hat⟩ := separating_side p (a.castAdd 3) hpa
  exact hat (branch_only (he ▸ side_inc h hpt))

private theorem force_point_inj (h : Base X q) (hl : OrderFrame.Linear X) :
    Injective (point X q) := by
  intro p r he
  by_contra hpr
  obtain ⟨s, hp, hr⟩ := separating_side p r hpr
  exact hr (side_only h hl (he ▸ side_inc h hp))

/-- Endpoints in the `EF, FG, GE` order of the last three blocks of `N`. -/
private def joinEnds : Fin 3 → Fin 3 × Fin 3 := ![(0,1), (1,2), (2,0)]

private def diagJoin (X : SimpleGraph (Fin n)) (q : Quad n) (e : Fin 3) : Fin n :=
  join X (diagonal X q (joinEnds e).1) (diagonal X q (joinEnds e).2)

private theorem diagJoin_adj (h : Ready X q) (e : Fin 3) :
    X.Adj (diagonal X q (joinEnds e).1) (diagJoin X q e) ∧
    X.Adj (diagonal X q (joinEnds e).2) (diagJoin X q e) :=
  join_spec X (h.meets _ _ ((by decide : ∀ e : Fin 3, (joinEnds e).1 ≠ (joinEnds e).2) e))

private theorem join_inc (h : Ready X q) {p : Fin 7} {e : Fin 3} (hp : OnJoin p e) :
    X.Adj (point X q p) (diagJoin X q e) := by
  have ends_of_join : ∀ (p : Fin 7) (e : Fin 3), OnJoin p e →
      p = (joinEnds e).1.natAdd 4 ∨ p = (joinEnds e).2.natAdd 4 := by decide
  rcases ends_of_join p e hp with rfl | rfl <;> rw [point_at_diagonal]
  · exact (diagJoin_adj h e).1
  · exact (diagJoin_adj h e).2

private theorem side_ne_join (h : Ready X q) (hl : OrderFrame.Linear X) (s : Fin 6) (e : Fin 3) :
    side X q s ≠ diagJoin X q e := by
  have outside : ∀ (s : Fin 6) (e : Fin 3), ∃ p : Fin 7, OnJoin p e ∧ ¬ OnSide p s := by decide
  obtain ⟨p, hp, hs⟩ := outside s e
  intro he
  exact hs (side_only h.toBase hl (he ▸ join_inc h hp))

/-- Two equal diagonal joins cover all three diagonals. Each prescribed
    pair consists of distinct points, so its join must be that same line. -/
private theorem join_alternative (h : Ready X q) (hl : OrderFrame.Linear X) :
    Injective (diagJoin X q) ∨ ∀ e, diagJoin X q e = diagJoin X q 0 := by
  by_cases hi : Injective (diagJoin X q)
  · exact Or.inl hi
  · right
    simp only [Injective, not_forall] at hi
    obtain ⟨a, b, hab, hne⟩ := hi
    have cover : ∀ (a b e : Fin 3), a ≠ b → ∀ p, OnJoin p e → OnJoin p a ∨ OnJoin p b := by decide
    have common {p : Fin 7} {e : Fin 3} (hp : OnJoin p e) : X.Adj (point X q p) (diagJoin X q a) := by
      rcases cover a b e hne p hp with ha | hb
      · exact join_inc h ha
      · exact hab ▸ join_inc h hb
    have two : ∀ e : Fin 3, ∃ p r : Fin 7, p ≠ r ∧ OnJoin p e ∧ OnJoin r e := by decide
    have same (e : Fin 3) : diagJoin X q e = diagJoin X q a := by
      obtain ⟨p, r, hpr, hp, hr⟩ := two e
      exact hl (join_inc h hp) (common hp) (join_inc h hr) (common hr)
        ((force_point_inj h.toBase hl).ne hpr)
    exact fun e => (same e).trans (same 0).symm

private def allLines (X : SimpleGraph (Fin n)) (q : Quad n) : Fin 9 → Fin n :=
  Fin.append (side X q) (diagJoin X q)

private theorem block_inc (h : Ready X q) (p : Fin 7) :
    ∀ L : Fin 9, p ∈ block L → X.Adj (point X q p) (allLines X q L) :=
  Fin.addCases (m := 6) (n := 3)
    (fun s hp => by simpa only [allLines, Fin.append_left] using side_inc h.toBase (s := s) hp)
    (fun e hp => by simpa only [allLines, Fin.append_right] using join_inc h (e := e) hp)

/-- In the distinct case even the folded labelling into `Fin n` is injective:
    every line has a prescribed neighbor, and no two point labels are adjacent. -/
private def distinctCopy (h : Ready X q) (hl : OrderFrame.Linear X) (hi : Injective (diagJoin X q)) :
    N.Copy X := by
  refine ⟨⟨Sum.elim (point X q) (allLines X q), ?_⟩, ?_⟩
  · rintro (p|L) (r|K) hN
    · exact False.elim hN
    · exact block_inc h p K hN
    · exact (block_inc h r L hN).symm
    · exact False.elim hN
  · change Injective (Sum.elim (point X q) (allLines X q))
    refine Sum.elim_injective.mpr ⟨force_point_inj h.toBase hl,
      Fin.append_injective_iff.mpr ⟨h.sides, hi, side_ne_join h hl⟩, ?_⟩
    intro p L he
    have inhabited_block : ∀ L : Fin 9, ∃ r, r ∈ block L := by decide
    obtain ⟨r, hr⟩ := inhabited_block L
    exact h.nonadj r p (he ▸ block_inc h r L hr)

private def fanoLines (X : SimpleGraph (Fin n)) (q : Quad n) : Fin 7 → Fin n :=
  Fin.snoc (side X q) (diagJoin X q 0)

private theorem ready_fanoOK (h : Ready X q) (hl : OrderFrame.Linear X) (hf : N.Free X) :
    OrderFrame.FanoOK X (point X q) (fanoLines X q) := by
  rcases join_alternative h hl with hi | he
  · exact (hf ⟨distinctCopy h hl hi⟩).elim
  · refine {
      point_inj := force_point_inj h.toBase hl
      line_inj := Fin.snoc_injective_of_injective h.sides ?_
      r0 := ⟨(h.sideAdj 0).1, (h.sideAdj 0).2, (h.diagAdj 0).1⟩
      r1 := ⟨(h.sideAdj 1).1, (h.sideAdj 1).2, (h.diagAdj 0).2⟩
      c0 := ⟨(h.sideAdj 2).1, (h.sideAdj 2).2, (h.diagAdj 1).1⟩
      c1 := ⟨(h.sideAdj 3).1, (h.sideAdj 3).2, (h.diagAdj 1).2⟩
      s0 := ⟨(h.sideAdj 4).1, (h.sideAdj 4).2, (h.diagAdj 2).1⟩
      s1 := ⟨(h.sideAdj 5).1, (h.sideAdj 5).2, (h.diagAdj 2).2⟩
      diag := ⟨(diagJoin_adj h 0).1, (diagJoin_adj h 0).2, ?_⟩ }
    · rintro ⟨s, hs⟩
      exact side_ne_join h hl s 0 hs
    · change X.Adj (diagonal X q 2) (diagJoin X q 0)
      rw [← he 1]
      exact (diagJoin_adj h 1).2

/-- A ready tuple determines ordered Fano labels in an `N`-free linear graph.
    The first four point labels recover the original tuple, with no loss in the count. -/
theorem card_readies_le_fano {n : ℕ} (X : SimpleGraph (Fin n)) (hl : OrderFrame.Linear X)
    (hf : N.Free X) : (readies X).card ≤ (OrderFrame.fanoQuadrangles X).card := by
  classical
  refine card_le_card_of_injOn (fun q => (point X q, fanoLines X q)) ?_ ?_
  · intro q hq
    apply OrderFrame.mem_fanoQuadrangles.mpr
    exact ready_fanoOK (mem_filter.mp hq).2 hl hf
  · intro q _ r _ he
    have hp : point X q = point X r := congrArg Prod.fst he
    funext a
    simpa only [point_at_branch] using congrFun hp (a.castAdd 3)

end
end Cap713.OrderDesign
