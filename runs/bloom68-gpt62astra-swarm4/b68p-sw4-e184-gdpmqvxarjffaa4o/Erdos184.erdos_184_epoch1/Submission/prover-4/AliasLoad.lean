import Submission.Template

/-! # Loads of the core visits in an aliased template

A ring uses each core color at most once. Globally, each end of a core visit can be
charged to a distinct original boundary edge, oriented from the outside into the core.
-/

namespace EG184.Template
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {P : SimpleGraph V} {K : Finset V} {q : ℕ} {col : V → Fin q} (T : Template P K col)

/-- Arrival and departure at a core position have the same color, not necessarily the same
original vertex. -/
theorem start_color_eq_stop (i : T.Visit) : col (T.start i) = col (T.stop i) := by
  have h : tag K col (T.start i) = tag K col (T.stop i) :=
    (T.hs i.1.1 i.1.2).trans (T.ht i.1.1 i.1.2).symm
  simpa [tag] using h

/-- Within a ring the color of the arrival terminal determines the visit. -/
theorem eq_of_group_color {i j : T.Visit} (hg : T.group i = T.group j)
    (hc : col (T.start i) = col (T.start j)) : i = j := by
  rcases i with ⟨⟨c, a⟩, ha⟩
  rcases j with ⟨⟨d, b⟩, hb⟩
  change c = d at hg
  subst d
  change T.src c a ∈ K at ha
  change T.src c b ∈ K at hb
  change col (T.src c a) = col (T.src c b) at hc
  have h : (T.ring c).v a = (T.ring c).v b := by
    rw [← T.hs c a, ← T.hs c b]
    simp [tag, ha, hb, hc]
  exact Subtype.ext (congrArg (Sigma.mk c) ((T.ring c).v.injective h))

/-- A group contains at most the size of the palette in visits. -/
theorem group_card_le (c : Fin T.n) :
    (Finset.univ.filter (fun i : T.Visit => T.group i = c)).card ≤ q := by
  calc
    _ ≤ (Finset.univ : Finset (Fin q)).card := by
      apply Finset.card_le_card_of_injOn (fun i => col (T.start i)) (fun _ _ => Finset.mem_univ _)
      intro i hi j hj hc
      exact T.eq_of_group_color ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hc
    _ = q := by simp

/-- Distinct visits on the same ring cannot share even one original endpoint. -/
theorem endpoints_disjoint (i j : T.Visit) (hg : T.group i = T.group j) (hne : i ≠ j) :
    Disjoint ({T.start i, T.stop i} : Set ↥K) {T.start j, T.stop j} := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have color (k : T.Visit) (hx : x ∈ ({T.start k, T.stop k} : Set ↥K)) :
      col (T.start k) = col x := by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rfl
    · rw [Set.mem_singleton_iff.mp hx]
      exact T.start_color_eq_stop k
  exact hne (T.eq_of_group_color hg ((color i hi).trans (color j hj).symm))

/-- The original edge incident to a visit, ordered **outside first**. `false` selects
arrival along the preceding wire, `true` departure along the current wire. -/
def boundaryPair : T.Visit × Bool → V × V
  | (i, false) => (T.dst i.1.1 ((T.ring i.1.1).prev i.1.2), T.start i)
  | (i, true) => (T.src i.1.1 ((T.ring i.1.1).next i.1.2), T.stop i)

/-- The incoming and outgoing outside neighbors of one visit are distinct: their tags
occur at the predecessor and successor, different positions on a simple ring. -/
theorem boundary_neighbors_ne (i : T.Visit) :
    (T.boundaryPair (i, false)).1 ≠ (T.boundaryPair (i, true)).1 := by
  intro h
  apply (T.ring i.1.1).prev_ne_next i.1.2
  apply (T.ring i.1.1).v.injective
  exact (T.ht _ _).symm.trans ((congrArg (tag K col) h).trans (T.hs _ _))

/-- Both occurrences are represented in the oriented cut counted by `cross P Kᶜ K`. -/
theorem boundaryPair_mem (a : T.Visit × Bool) :
    T.boundaryPair a ∈ (Kᶜ ×ˢ K).filter (fun e => P.Adj e.1 e.2) := by
  have hk : (T.boundaryPair a).2 ∈ K := by
    rcases a with ⟨i, _ | _⟩
    · exact (T.start i).property
    · exact (T.stop i).property
  have ha : (Outer P K).Adj (T.boundaryPair a).1 (T.boundaryPair a).2 := by
    rcases a with ⟨i, _ | _⟩
    · simpa only [boundaryPair, start, Ring.next_prev] using T.adj i.1.1 ((T.ring i.1.1).prev i.1.2)
    · exact (T.adj i.1.1 i.1.2).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_compl.mpr (ha.2.resolve_right (fun h => h hk)), hk⟩, ha.1⟩

private def preceding : T.Pos ≃ T.Pos := Equiv.sigmaCongrRight fun c => (T.ring c).prev

/-- Index of the wire charged to this end of the visit. -/
private def boundaryPos : T.Visit × Bool → T.Pos
  | (i, false) => T.preceding i.val
  | (i, true) => i.val

private theorem boundaryPos_injective : Function.Injective T.boundaryPos := by
  -- An incoming wire departs from outside; an outgoing wire departs from the core.
  have sep (i j : T.Visit) : T.preceding i.val ≠ j.val := by
    intro h
    have hm := (Finset.mem_product.mp (Finset.mem_filter.mp (T.boundaryPair_mem (i, false))).1).1
    apply Finset.mem_compl.mp hm
    change T.dst (T.preceding i.val).1 (T.preceding i.val).2 ∈ K
    rw [h]
    exact (T.stop j).property
  rintro ⟨i, b⟩ ⟨j, d⟩ h
  cases b <;> cases d
  · exact Prod.ext (Subtype.ext (T.preceding.injective h)) rfl
  · exact (sep i j h).elim
  · exact (sep j i h.symm).elim
  · exact Prod.ext (Subtype.ext h) rfl

private theorem wire_boundaryPos (a : T.Visit × Bool) :
    T.wire (T.boundaryPos a) = s((T.boundaryPair a).1, (T.boundaryPair a).2) := by
  rcases a with ⟨i, _ | _⟩
  · exact congrArg (fun j => s(T.dst i.1.1 ((T.ring i.1.1).prev i.1.2), T.src i.1.1 j))
      ((T.ring i.1.1).next_prev i.1.2)
  · exact Sym2.eq_swap

/-- Every endpoint occurrence consumes a distinct boundary edge, including both ends of a
visit whose two core terminals coincide. -/
theorem boundaryPair_injective : Function.Injective T.boundaryPair := by
  intro a b h
  apply T.boundaryPos_injective
  apply T.inj
  exact (T.wire_boundaryPos a).trans
    ((congrArg (fun p : V × V => s(p.1, p.2)) h).trans (T.wire_boundaryPos b).symm)

/-- Counting both sides of every visit gives the stronger, factor-two boundary bound. -/
theorem two_mul_card_visit_le_cross : 2 * Fintype.card T.Visit ≤ cross P Kᶜ K := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (T.Visit × Bool)))
    T.boundaryPair (fun a _ => T.boundaryPair_mem a) T.boundaryPair_injective.injOn
  simpa only [cross, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm 2] using h

theorem card_visit_le_cross : Fintype.card T.Visit ≤ cross P Kᶜ K := by
  have h := T.two_mul_card_visit_le_cross
  omega

/-- Restrict the boundary injection to the fiber at a fixed core vertex. Since the core
coordinate is fixed there, the outside neighbors already distinguish all occurrences. -/
theorem endpoint_load_le (x : ↥K) :
    (Finset.univ.filter (fun i : T.Visit => T.start i = x)).card +
      (Finset.univ.filter (fun i : T.Visit => T.stop i = x)).card ≤ (Kᶜ.filter (P.Adj x)).card := by
  let S := Finset.univ.filter fun a : T.Visit × Bool => (T.boundaryPair a).2 = (x : V)
  calc
    _ = S.card := by
      simp only [S, Finset.card_filter, Fintype.sum_prod_type_right, Fintype.sum_bool]
      simp only [boundaryPair, Subtype.coe_inj, Nat.add_comm]
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun a => (T.boundaryPair a).1)
      · intro a ha
        have hx := (Finset.mem_filter.mp ha).2
        obtain ⟨hm, hadj⟩ := Finset.mem_filter.mp (T.boundaryPair_mem a)
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm).1, hx ▸ hadj.symm⟩
      · intro a ha b hb he
        exact T.boundaryPair_injective (Prod.ext he
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))

end EG184.Template
