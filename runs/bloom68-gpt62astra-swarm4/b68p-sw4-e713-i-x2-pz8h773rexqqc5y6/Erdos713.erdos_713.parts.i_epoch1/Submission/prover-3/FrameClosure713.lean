import Submission.FrameStage713
import Submission.NonFano713

/-!
# Closing the diagonal line of a good quadrangle

The point and line labels below all take values in the **same** vertex type.
The index tables only encode prescribed flags. In particular, there is no
assumption that a nonflag of the split pattern maps to a nonedge.
-/

namespace Erdos713.Stage

open FrameInter NonFano
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {q : Quad V}

namespace Closure

-- Indices in exactly the order used by `corner`, `side`, and `diag`.
private def ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1), (2,3), (0,2), (1,3), (0,3), (1,2)]
private def opp : Fin 3 → Fin 6 × Fin 6 := ![(0,1), (2,3), (4,5)]
private def other : Fin 2 → Fin 3 := ![1,2]

private abbrev onSide (k : Fin 4) (s : Fin 6) := k = (ends s).1 ∨ k = (ends s).2
private abbrev onOpp (u : Fin 3) (s : Fin 6) := s = (opp u).1 ∨ s = (opp u).2
private abbrev onExit (u : Fin 3) (e : Fin 2) := u = 0 ∨ u = other e

private def exit (G : SimpleGraph V) (q : Quad V) (e : Fin 2) : V :=
  join G (diag G q 0) (diag G q (other e))

private theorem corner_adj (hc : cgood G q) (k : Fin 4) (s : Fin 6) (h : onSide k s) :
    G.Adj (corner q k) (side G q s) := by
  have hj : side G q s = join G (corner q (ends s).1) (corner q (ends s).2) := by
    fin_cases s <;> rfl
  have hn : (ends s).1 ≠ (ends s).2 := by fin_cases s <;> decide
  have ha := (hc _ _ hn).2.2.join_adj
  rw [hj]
  rcases h with rfl | rfl
  · exact ha.1
  · exact ha.2

private theorem diag_adj (hs : sgood G q) (u : Fin 3) (s : Fin 6) (h : onOpp u s) :
    G.Adj (diag G q u) (side G q s) := by
  have hj : diag G q u = join G (side G q (opp u).1) (side G q (opp u).2) := by
    fin_cases u <;> rfl
  have hn : (opp u).1 ≠ (opp u).2 := by fin_cases u <;> decide
  have ha := (hs _ _ hn).2.2.join_adj
  rw [hj]
  rcases h with rfl | rfl
  · exact ha.1.symm
  · exact ha.2.symm

private theorem exit_adj (hd : dgood G q) (u : Fin 3) (e : Fin 2) (h : onExit u e) :
    G.Adj (diag G q u) (exit G q e) := by
  have hn : 0 ≠ other e := by fin_cases e <;> decide
  have ha := (hd _ _ hn).2.2.join_adj
  rcases h with rfl | rfl
  · exact ha.1
  · exact ha.2

private theorem inj_of_good {I : Type*} {f : I → V} (h : ∀ i j, i ≠ j → good G (f i) (f j)) :
    Function.Injective f := fun i j he => by_contra fun hn => (h i j hn).1 he

private theorem nonadj_of_good {I : Type*} {f : I → V} (h : ∀ i j, i ≠ j → good G (f i) (f j))
    (i j : I) : ¬ G.Adj (f i) (f j) := by
  rcases eq_or_ne i j with rfl | hn
  · exact G.irrefl
  · exact (h i j hn).2.1

private abbrev Points := Fin 4 ⊕ Fin 3
private abbrev Base := Points ⊕ Fin 6
private abbrev cornerSlot (k : Fin 4) : Base := .inl (.inl k)
private abbrev diagSlot (u : Fin 3) : Base := .inl (.inr u)
private abbrev sideSlot (s : Fin 6) : Base := .inr s

private def pt (G : SimpleGraph V) (q : Quad V) : Points → V := Sum.elim (corner q) (diag G q)
private def base (G : SimpleGraph V) (q : Quad V) : Base → V := Sum.elim (pt G q) (side G q)

private theorem pt_inj (hc : cgood G q) (hd : dgood G q) (hcd : cdgood G q) :
    Function.Injective (pt G q) :=
  (inj_of_good hc).sumElim (inj_of_good hd) (fun k u => (hcd k u).1)

private theorem pt_nonadj (hc : cgood G q) (hd : dgood G q) (hcd : cdgood G q) :
    ∀ p p', ¬ G.Adj (pt G q p) (pt G q p')
  | .inl i, .inl j => nonadj_of_good hc i j
  | .inr i, .inr j => nonadj_of_good hd i j
  | .inl k, .inr u => (hcd k u).2.1
  | .inr u, .inl k => fun h => (hcd k u).2.1 h.symm

/-- Each side has an incident corner, so it cannot be any of the seven
pairwise nonadjacent point labels, including that incident corner itself. -/
private theorem base_inj (hc : cgood G q) (hs : sgood G q) (hd : dgood G q) (hcd : cdgood G q) :
    Function.Injective (base G q) := by
  apply (pt_inj hc hd hcd).sumElim (inj_of_good hs)
  intro p s he
  exact pt_nonadj hc hd hcd (.inl (ends s).1) p
    (he.symm ▸ corner_adj hc (ends s).1 s (Or.inl rfl))

/-- For a side `s` take its first corner. One direction `u` on exit `e` has a
*different* designated side `t` through that corner. This is just the index
geometry of the quadrangle, independent of the graph. -/
private theorem other_side : ∀ (s : Fin 6) (e : Fin 2), ∃ (u : Fin 3) (t : Fin 6),
    onExit u e ∧ onSide (ends s).1 t ∧ onOpp u t ∧ s ≠ t := by decide

/-- If the exit equaled `s`, then `s` and `t` would both be common neighbors
of the chosen corner and `u`, contradicting their unique common neighbor. -/
private theorem side_ne_exit (hc : cgood G q) (hs : sgood G q) (hd : dgood G q) (hcd : cdgood G q)
    (s : Fin 6) (e : Fin 2) : side G q s ≠ exit G q e := by
  obtain ⟨u, t, heu, hct, hut, hst⟩ := other_side s e
  intro he
  exact (hs s t hst).1 <| (hcd (ends s).1 u).2.2.eq_of_adj
    (corner_adj hc _ _ (Or.inl rfl)) (he.symm ▸ exit_adj hd u e heu)
    (corner_adj hc _ _ hct) (diag_adj hs u t hut)

private theorem base_ne_exit (hc : cgood G q) (hs : sgood G q) (hd : dgood G q) (hcd : cdgood G q) :
    ∀ b e, base G q b ≠ exit G q e
  | .inl p, e => by
    intro he
    change pt G q p = exit G q e at he
    exact pt_nonadj hc hd hcd (.inr 0) p (he.symm ▸ exit_adj hd 0 e (Or.inl rfl))
  | .inr s, e => side_ne_exit hc hs hd hcd s e

private def baseOrder : List Base :=
  [cornerSlot 0, cornerSlot 1, cornerSlot 2, cornerSlot 3,
   sideSlot 0, sideSlot 1, sideSlot 2, sideSlot 3, sideSlot 4, sideSlot 5,
   diagSlot 0, diagSlot 1, diagSlot 2]

private theorem distinct (hc : cgood G q) (hs : sgood G q) (hd : dgood G q) (hcd : cdgood G q) :
    (frameVertices G q).Nodup := by
  change ((baseOrder.map (base G q)).concat (exit G q 0)).Nodup
  refine (List.nodup_concat ..).mpr ⟨?_, List.Nodup.map (base_inj hc hs hd hcd) (by decide)⟩
  intro hm
  obtain ⟨b, _, he⟩ := List.mem_map.mp hm
  exact base_ne_exit hc hs hd hcd b 0 he

private abbrev Role := Base ⊕ Fin 2

/-- The indexing uses the constructors of the actual forbidden graph `P`.
Its `E,F,G` are `X,Y,Z` and its two additional lines are `XY,XZ`. -/
private def slot : NonFano.Label → Role
  | .inl .A => .inl (cornerSlot 0)
  | .inl .B => .inl (cornerSlot 1)
  | .inl .C => .inl (cornerSlot 2)
  | .inl .D => .inl (cornerSlot 3)
  | .inl .E => .inl (diagSlot 0)
  | .inl .F => .inl (diagSlot 1)
  | .inl .G => .inl (diagSlot 2)
  | .inr .AB => .inl (sideSlot 0)
  | .inr .CD => .inl (sideSlot 1)
  | .inr .AC => .inl (sideSlot 2)
  | .inr .BD => .inl (sideSlot 3)
  | .inr .AD => .inl (sideSlot 4)
  | .inr .BC => .inl (sideSlot 5)
  | .inr .EF => .inr 0
  | .inr .EG => .inr 1

private theorem slot_inj : Function.Injective slot := by unfold Function.Injective; decide

private def realize (G : SimpleGraph V) (q : Quad V) : Role → V := Sum.elim (base G q) (exit G q)

private theorem flag_adj (hc : cgood G q) (hs : sgood G q) (hd : dgood G q)
    (p : Point) (l : Line) (h : NonFano.flag p l = true) :
    G.Adj (realize G q (slot (.inl p))) (realize G q (slot (.inr l))) := by
  cases p <;> cases l <;>
    dsimp only [realize, slot, base, pt, Sum.elim, cornerSlot, diagSlot, sideSlot] <;> first
    | exact (Bool.false_ne_true h).elim
    | exact corner_adj hc _ _ (by decide)
    | exact diag_adj hs _ _ (by decide)
    | exact exit_adj hd _ _ (by decide)

private theorem exit_inj (h : exit G q 0 ≠ exit G q 1) : Function.Injective (exit G q) := by
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h he).elim | exact (h he.symm).elim

end Closure

open Closure in
/-- If the two diagonal exits are different, all 15 labels give an actual
injective, not necessarily induced, copy of the canonical split Fano graph. -/
def splitCopy_of_good (G : SimpleGraph V) (q : Quad V) (hc : cgood G q)
    (hs : sgood G q) (hd : dgood G q) (hcd : cdgood G q)
    (hsplit : (labels G q).l ≠ join G (labels G q).X (labels G q).Z) : NonFano.P.Copy G where
  toHom := ⟨realize G q ∘ slot, by
    rintro (i | l) (j | k) h
    · exact False.elim h
    · exact flag_adj hc hs hd i k h
    · exact (flag_adj hc hs hd j l h).symm
    · exact False.elim h⟩
  injective' := ((base_inj hc hs hd hcd).sumElim (exit_inj (G := G) (q := q) hsplit)
    (base_ne_exit hc hs hd hcd)).comp slot_inj

/-- In a `P`-free graph the unique `XY` and `XZ` joins coincide. -/
theorem exits_eq_of_good (G : SimpleGraph V) (hP : NonFano.P.Free G) (q : Quad V)
    (hc : cgood G q) (hs : sgood G q) (hd : dgood G q) (hcd : cdgood G q) :
    (labels G q).l = join G (labels G q).X (labels G q).Z := by
  by_contra hsplit
  exact hP ⟨splitCopy_of_good G q hc hs hd hcd hsplit⟩

/-- Deterministic closure of a quadrangle passing the four families of join
tests. No finiteness, bipartition, general position, or global codegree bound
on the ordinary host is needed. -/
theorem clean_of_good (G : SimpleGraph V) (hP : NonFano.P.Free G) (q : Quad V)
    (hc : cgood G q) (hs : sgood G q) (hd : dgood G q) (hcd : cdgood G q) : CleanFrame G q := by
  have cc (i j : Fin 4) (hne : i ≠ j := by decide) := (hc i j hne).2.2
  have ss (i j : Fin 6) (hne : i ≠ j := by decide) := (hs i j hne).2.2
  have dd (i j : Fin 3) (hne : i ≠ j := by decide) := (hd i j hne).2.2
  have cd (k : Fin 4) (u : Fin 3) := (hcd k u).2.2
  refine ⟨Closure.distinct hc hs hd hcd, ⟨cc 0 1, cc 2 3, cc 0 2, cc 1 3, cc 0 3, cc 1 2⟩,
    ⟨ss 0 1, ss 2 3, ss 4 5⟩, dd 0 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exits_eq_of_good G hP q hc hs hd hcd]
    exact (dd 0 2).join_adj.2
  · exact ⟨ss 0 2, ss 0 4, ss 2 4, cd 0 0, cd 0 1, cd 0 2⟩
  · exact ⟨ss 0 3, ss 0 5, ss 3 5, cd 1 0, cd 1 1, cd 1 2⟩
  · exact ⟨ss 1 2, ss 1 5, ss 2 5, cd 2 0, cd 2 1, cd 2 2⟩
  · exact ⟨ss 1 3, ss 1 4, ss 3 4, cd 3 0, cd 3 1, cd 3 2⟩

end
end Erdos713.Stage
