import Submission.Basic

/-!
# Consistency of finite signed constraints

Equality constraints arising from short walks are subdivided once, so that both
kinds of constraints become ordinary two-coloring constraints.  A parity-preserving
expansion of walks then transfers a small odd obstruction to the original graph.
-/

namespace Erdos74Proof

open SimpleGraph

/-- A finite graph without an odd closed walk of length at most twice its order
is two-colorable.  Simple paths from a root in each component give the bound. -/
theorem colorable_two_of_not_shortOdd {X : Type*} [Fintype X]
    (Q : SimpleGraph X) (hQ : ¬ ShortOdd Q (2 * Fintype.card X)) :
    Q.Colorable 2 := by
  classical
  apply colorable_iff_forall_connectedComponent.mpr
  intro c
  let : Fintype c := Fintype.ofFinite c
  obtain ⟨r, hr⟩ := c.nonempty_supp
  let root : c := ⟨r, hr⟩
  let p (x : c) : c.toSimpleGraph.Path root x :=
    (c.connected_toSimpleGraph root x).some.toPath
  have hp (x : c) : (p x).val.length < Fintype.card X := by
    exact (p x).property.length_lt.trans_le
      (Fintype.card_le_of_injective (fun x : c => (x : X)) Subtype.val_injective)
  refine ⟨Coloring.mk (fun x => ⟨(p x).val.length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro x y hxy heq
  have heq' : (p x).val.length % 2 = (p y).val.length % 2 :=
    congrArg Fin.val heq
  apply hQ
  refine ⟨c.toSimpleGraph_hom root,
    ((((p x).val.concat hxy).append (p y).val.reverse).map c.toSimpleGraph_hom), ?_, ?_⟩
  · rw [Walk.length_map, Walk.length_append, Walk.length_concat,
      Walk.length_reverse, Nat.odd_iff]
    omega
  · rw [Walk.length_map, Walk.length_append, Walk.length_concat,
      Walk.length_reverse]
    have hx := hp x
    have hy := hp y
    omega

namespace SignedConstraints

/-- The parity identity along a walk in a properly two-labeled graph. -/
private theorem walk_parity {V : Type*} {P : SimpleGraph V} (σ : V → Fin 2)
    (hσ : ∀ ⦃u v⦄, P.Adj u v → σ u ≠ σ v)
    {u v : V} (p : P.Walk u v) :
    (p.length + (σ u).val + (σ v).val) % 2 = 0 := by
  induction p with
  | nil => simp only [Walk.length_nil]; omega
  | @cons u v w huv p ih =>
    have huv' : (σ u).val ≠ (σ v).val := fun h => hσ huv (Fin.ext h)
    have hu := (σ u).isLt
    have hv := (σ v).isLt
    simp only [Walk.length_cons]
    omega

/-- Expand the edges of an auxiliary graph into bounded walks.  The vertex
potential accounts for a parity change on each auxiliary edge. -/
private theorem expand_walk {X V : Type*} {Q : SimpleGraph X} {G : SimpleGraph V}
    (f : X → V) (s : X → ℕ) (d : ℕ)
    (hedge : ∀ ⦃x y⦄, Q.Adj x y → ∃ p : G.Walk (f x) (f y),
      p.length ≤ d ∧ (p.length + s x + s y) % 2 = 1)
    {x y : X} (w : Q.Walk x y) :
    ∃ p : G.Walk (f x) (f y), p.length ≤ w.length * d ∧
      (p.length + s x + s y) % 2 = w.length % 2 := by
  induction w with
  | nil =>
    refine ⟨.nil, by simp, ?_⟩
    simp only [Walk.length_nil]
    omega
  | @cons x y z hxy w ih =>
    obtain ⟨p, hp, hpar⟩ := hedge hxy
    obtain ⟨q, hq, hqpar⟩ := ih
    refine ⟨p.append q, ?_, ?_⟩
    · simp only [Walk.length_append, Walk.length_cons]
      calc
        p.length + q.length ≤ d + w.length * d := Nat.add_le_add hp hq
        _ = (w.length + 1) * d := by ring
    · simp only [Walk.length_append, Walk.length_cons]
      omega

/-- Original terminals, together with one midpoint for each ordered pair. -/
private abbrev Vertex {V : Type*} (W : Finset V) :=
  {v // v ∈ W} ⊕ ({v // v ∈ W} × {v // v ∈ W})

private def graph {V : Type*} (P R : SimpleGraph V) (W : Finset V) (d : ℕ) :
    SimpleGraph (Vertex W) where
  Adj
    | .inl u, .inl v => R.Adj u.val v.val
    | .inl x, .inr (u, v) =>
      (x = u ∨ x = v) ∧ ∃ p : P.Walk u.val v.val, p.length < d
    | .inr (u, v), .inl x =>
      (x = u ∨ x = v) ∧ ∃ p : P.Walk u.val v.val, p.length < d
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | ⟨u, v⟩) (x | ⟨x, y⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | ⟨u, v⟩)
    · exact R.irrefl
    · exact not_false⟩

private def base {V : Type*} {W : Finset V} : Vertex W → V
  | .inl u => u.val
  | .inr (u, _) => u.val

private def potential {V : Type*} {W : Finset V} (σ : V → Fin 2) : Vertex W → ℕ
  | .inl u => (σ u.val).val
  | .inr (u, _) => (σ u.val).val + 1

/-- Each midpoint edge expands either to a constant walk or to the chosen short
walk; an original-original edge expands to its actual edge in `G`. -/
private theorem expand_edge {V : Type*} {G P R : SimpleGraph V} {W : Finset V}
    {d : ℕ} (hd : 2 ≤ d) (σ : V → Fin 2) (hPG : P ≤ G) (hRG : R ≤ G)
    (hPσ : ∀ ⦃u v⦄, P.Adj u v → σ u ≠ σ v)
    (hRσ : ∀ ⦃u v⦄, R.Adj u v → σ u = σ v)
    {x y : Vertex W} (hxy : (graph P R W d).Adj x y) :
    ∃ p : G.Walk (base x) (base y),
      p.length ≤ d ∧ (p.length + potential σ x + potential σ y) % 2 = 1 := by
  rcases x with x | ⟨u, v⟩ <;> rcases y with y | ⟨s, t⟩
  · change R.Adj x.val y.val at hxy
    dsimp only [base, potential]
    refine ⟨.cons (hRG hxy) .nil, ?_, ?_⟩
    · simp only [Walk.length_cons, Walk.length_nil]
      omega
    · simp only [Walk.length_cons, Walk.length_nil, hRσ hxy]
      omega
  · change (x = s ∨ x = t) ∧ (∃ p : P.Walk s.val t.val, p.length < d) at hxy
    obtain ⟨hxs | hxt, p, hp⟩ := hxy
    · subst x
      dsimp only [base, potential]
      refine ⟨.nil, by simp, ?_⟩
      simp only [Walk.length_nil]
      omega
    · subst x
      dsimp only [base, potential]
      refine ⟨p.reverse.mapLe hPG, ?_, ?_⟩
      · simpa only [Walk.length_mapLe, Walk.length_reverse] using hp.le
      · have hpar := walk_parity σ hPσ p
        simp only [Walk.length_mapLe, Walk.length_reverse]
        omega
  · change (y = u ∨ y = v) ∧ (∃ p : P.Walk u.val v.val, p.length < d) at hxy
    obtain ⟨hyu | hyv, p, hp⟩ := hxy
    · subst y
      dsimp only [base, potential]
      refine ⟨.nil, by simp, ?_⟩
      simp only [Walk.length_nil]
      omega
    · subst y
      dsimp only [base, potential]
      refine ⟨p.mapLe hPG, ?_, ?_⟩
      · simpa only [Walk.length_mapLe] using hp.le
      · have hpar := walk_parity σ hPσ p
        simp only [Walk.length_mapLe]
        omega
  · exact hxy.elim

private theorem fin_two_eq_of_ne {a b c : Fin 2} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  have ha' : a.val ≠ c.val := fun h => ha (Fin.ext h)
  have hb' : b.val ≠ c.val := fun h => hb (Fin.ext h)
  apply Fin.ext
  omega

end SignedConstraints

open SignedConstraints in
/-- Finite signed constraints are consistent in the absence of a short odd walk.
Edges of `R` impose inequality; short `P`-walks between terminals impose equality.
No finiteness assumption on the ambient vertex type is needed. -/
theorem signed_constraints {V : Type*}
    (G P R : SimpleGraph V) (W : Finset V) (d : ℕ) (hd : 2 ≤ d)
    (σ : V → Fin 2) (hPG : P ≤ G) (hRG : R ≤ G)
    (hPσ : ∀ ⦃u v⦄, P.Adj u v → σ u ≠ σ v)
    (hRσ : ∀ ⦃u v⦄, R.Adj u v → σ u = σ v)
    (hRW : ∀ ⦃u v⦄, R.Adj u v → u ∈ W ∧ v ∈ W)
    (hshort : ¬ ShortOdd G (2 * (W.card + W.card ^ 2) * d)) :
    ∃ a : V → Fin 2,
      (∀ ⦃u v⦄, R.Adj u v → a u ≠ a v) ∧
      (∀ u ∈ W, ∀ v ∈ W, ∀ p : P.Walk u v, p.length < d → a u = a v) := by
  classical
  let Q := graph P R W d
  have hcard : Fintype.card (Vertex W) = W.card + W.card ^ 2 := by
    simp [Vertex, pow_two]
  have hc : Q.Colorable 2 := by
    apply colorable_two_of_not_shortOdd
    rintro ⟨x, w, hwodd, hwlen⟩
    obtain ⟨p, hplen, hpar⟩ := expand_walk base (potential σ) d
      (fun {_ _} h => expand_edge hd σ hPG hRG hPσ hRσ h) w
    apply hshort
    refine ⟨base x, p, ?_, ?_⟩
    · rw [Nat.odd_iff] at hwodd ⊢
      omega
    · calc
        p.length ≤ w.length * d := hplen
        _ ≤ (2 * Fintype.card (Vertex W)) * d := Nat.mul_le_mul_right d hwlen
        _ = 2 * (W.card + W.card ^ 2) * d := by rw [hcard]
  obtain ⟨c⟩ := hc
  let a : V → Fin 2 := fun v => if hv : v ∈ W then c (.inl ⟨v, hv⟩) else 0
  refine ⟨a, ?_, ?_⟩
  · intro u v huv
    obtain ⟨hu, hv⟩ := hRW huv
    have h : c (.inl ⟨u, hu⟩) ≠ c (.inl ⟨v, hv⟩) := c.valid huv
    simpa only [a, dif_pos hu, dif_pos hv] using h
  · intro u hu v hv p hp
    let u' : {v // v ∈ W} := ⟨u, hu⟩
    let v' : {v // v ∈ W} := ⟨v, hv⟩
    have huc : c (.inl u') ≠ c (.inr (u', v')) :=
      c.valid ⟨Or.inl rfl, p, hp⟩
    have hvc : c (.inl v') ≠ c (.inr (u', v')) :=
      c.valid ⟨Or.inr rfl, p, hp⟩
    have heq := fin_two_eq_of_ne huc hvc
    simpa only [a, dif_pos hu, dif_pos hv] using heq

end Erdos74Proof
