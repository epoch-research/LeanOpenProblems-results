import Submission.Route713.BinaryQuadrangle
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The affine lower construction for the family `{C₄, B}`

The vertices are all pairs of field elements. We use the symmetric incidence
relation `On` for edges and discard loops. All containment is ordinary
(uncolored and not necessarily induced) simple-graph containment.
-/

namespace Route713.Affine

open SimpleGraph

/-- The loop-deleted affine polarity graph: `(x,y) ~ (a,b)` precisely if
`(x,y) ≠ (a,b)` and `y + b = a*x`. -/
def graph (F : Type*) [Field F] : SimpleGraph (F × F) where
  Adj p q := p ≠ q ∧ On p q
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {F : Type*} [Field F]

@[simp] theorem graph_adj {p q : F × F} :
    (graph F).Adj p q ↔ p ≠ q ∧ p.2 + q.2 = q.1 * p.1 := Iff.rfl

instance [DecidableEq F] : DecidableRel (graph F).Adj :=
  fun p q => decidable_of_iff _ (graph_adj (p := p) (q := q)).symm

/-- A graph copy of `B` realizes all its point–line incidences, even though
the host has only one vertex type; the polarity supplies the interpretation. -/
theorem nonFano_free (F : Type*) [Field F] [CharP F 2] : NonFano.B.Free (graph F) := by
  intro h
  obtain ⟨P, L, hP, hL, _, hI⟩ := NonFano.isContained_iff.mp h
  exact not_realizable_nonFano P L hP hL (fun p l hpl => (hI p l hpl).2)

/-- Distinct vertices have at most one common neighbor, over any field. -/
theorem common_neighbor_unique {p q l m : F × F} (hpq : p ≠ q)
    (hpl : (graph F).Adj p l) (hql : (graph F).Adj q l)
    (hpm : (graph F).Adj p m) (hqm : (graph F).Adj q m) : l = m :=
  line_unique hpq hpl.2 hql.2 hpm.2 hqm.2

/-- No ordinary four-cycle, not just no induced four-cycle. -/
theorem c4_free (F : Type*) [Field F] : (cycleGraph 4).Free (graph F) := by
  rintro ⟨f⟩
  apply f.injective.ne (by decide : (1 : Fin 4) ≠ 3)
  apply common_neighbor_unique (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
  all_goals apply f.toHom.map_rel'; decide

/-- Alternative standard presentation of the four-cycle. -/
theorem k22_free (F : Type*) [Field F] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (graph F) := by
  rintro ⟨f⟩
  apply f.injective.ne (by decide : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inr 1)
  apply common_neighbor_unique
    (f.injective.ne (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ .inl 1))
  all_goals apply f.toHom.map_rel'; simp [completeBipartiteGraph]

@[simp] theorem card_vertices (F : Type*) [Fintype F] :
    Fintype.card (F × F) = Fintype.card F ^ 2 := by rw [Fintype.card_prod, sq]

section CharTwo
variable [CharP F 2]

/-- The deleted loops are precisely the `q` labels with first coordinate zero. -/
@[simp] theorem on_self_iff (p : F × F) : On p p ↔ p.1 = 0 := by
  rw [On, CharTwo.add_self_eq_zero, eq_comm, mul_eq_zero, or_self]

theorem eq_iff_fsts_zero {p q : F × F} (h : On p q) :
    p = q ↔ p.1 = 0 ∧ q.1 = 0 := by
  constructor
  · rintro rfl
    exact ⟨(on_self_iff p).mp h, (on_self_iff p).mp h⟩
  · rintro ⟨hp, hq⟩
    apply Prod.ext (hp.trans hq.symm)
    exact CharTwo.add_eq_zero.mp (by simpa [On, hp, hq] using h)

/-- From `(x,y)` and a chosen neighbor's first coordinate `a`, the neighbor is
`(a,a*x-y)`. This defines a dart unless both first coordinates are zero. -/
def dartOfTriple (x a y : F) (h : (x, a) ≠ (0, 0)) : (graph F).Dart where
  toProd := ((x, y), (a, a*x-y))
  adj := by
    have hi : On (x, y) (a, a*x-y) := by dsimp [On]; ring
    refine ⟨?_, hi⟩
    intro he
    obtain ⟨hx, ha⟩ := (eq_iff_fsts_zero hi).mp he
    exact h (Prod.ext hx ha)

/-- An explicit parametrization of every oriented edge, no multiplicities. -/
def dartEquiv (F : Type*) [Field F] [CharP F 2] :
    (graph F).Dart ≃ F × {s : F × F // s ≠ (0, 0)} where
  toFun d := (d.fst.2, ⟨(d.fst.1, d.snd.1),
    fun he => d.adj.1 ((eq_iff_fsts_zero d.adj.2).mpr (Prod.mk.inj he))⟩)
  invFun t := dartOfTriple t.2.1.1 t.2.1.2 t.1 t.2.2
  left_inv d := by
    apply Dart.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · rfl
    · change d.snd.1 * d.fst.1 - d.fst.2 = d.snd.2
      have h : d.fst.2 + d.snd.2 = d.snd.1 * d.fst.1 := d.adj.2
      linear_combination -h
  right_inv _ := rfl

/-- Handshaking in a subtraction-safe exact form. -/
theorem twice_card_edges (F : Type*) [Field F] [CharP F 2] [Fintype F] [DecidableEq F] :
    2 * (graph F).edgeFinset.card = Fintype.card F ^ 3 - Fintype.card F := by
  rw [← (graph F).dart_card_eq_twice_card_edges, Fintype.card_congr (dartEquiv F),
    Fintype.card_prod, Fintype.card_subtype_compl (fun z : F × F => z = (0, 0))]
  simp [Fintype.card_prod, Nat.mul_sub, pow_succ, mul_assoc]

theorem card_edges (F : Type*) [Field F] [CharP F 2] [Fintype F] [DecidableEq F] :
    (graph F).edgeFinset.card = (Fintype.card F ^ 3 - Fintype.card F) / 2 := by
  have := twice_card_edges F
  omega

end CharTwo

open scoped Classical in
/-- At every positive binary field exponent there is a graph on the standard
`Fin (q²)` vertex type simultaneously avoiding the two tests, with the exact
lower-construction edge count. No extremal upper bound is asserted. -/
theorem exists_peak (r : ℕ) (hr : 0 < r) :
    ∃ G : SimpleGraph (Fin ((2 ^ r) ^ 2)), (cycleGraph 4).Free G ∧ NonFano.B.Free G ∧
      G.edgeFinset.card = ((2 ^ r) ^ 3 - 2 ^ r) / 2 := by
  let F := GaloisField 2 r
  let : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 2 ^ r := Nat.card_eq_fintype_card.symm.trans
    (GaloisField.card 2 r hr.ne')
  have hV : Fintype.card (F × F) = (2 ^ r) ^ 2 := (card_vertices F).trans (congrArg (· ^ 2) hq)
  let e := (graph F).overFinIso hV
  refine ⟨(graph F).overFin hV, fun h => c4_free F (h.trans ⟨e.symm.toCopy⟩),
    fun h => nonFano_free F (h.trans ⟨e.symm.toCopy⟩), e.card_edgeFinset_eq.symm.trans ?_⟩
  rw [card_edges, hq]

end Route713.Affine
