import Submission.OrderDesign

/-!
# Counting joined-and-met ordered quadrangles

Cover the failures of `Base` by products of allowed coordinate sets. A repeated
branch or a missing join fixes two branch coordinates; coincident sides put
three coordinates in a common neighborhood. For a missing opposite meet,
fix the ordered pair of lines first: all four branch coordinates are then in
specified neighborhoods. The products and union bounds allow repetitions, so
none of these estimates require independence, regularity, or positive degrees.
-/

namespace Cap713.OrderDesign

open Finset Function SimpleGraph
noncomputable section

variable {n w : ℕ}

/- A cover with `r` possible roles and a finite set of witnesses per role. -/

private def roleCover {r : ℕ} {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (box : Fin r → ι → Finset α) : Finset α :=
  univ.biUnion fun i ↦ s.biUnion (box i)

private theorem mem_roleCover {r : ℕ} {ι α : Type*} [DecidableEq α]
    {s : Finset ι} {box : Fin r → ι → Finset α} (i : Fin r) {z : ι} {a : α}
    (hz : z ∈ s) (ha : a ∈ box i z) : a ∈ roleCover s box :=
  mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨z, hz, ha⟩⟩

private theorem card_roleCover {r : ℕ} {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (box : Fin r → ι → Finset α) (b : ℕ) (h : ∀ i z, #(box i z) ≤ b) :
    #(roleCover s box) ≤ r * (#s * b) := by
  simpa only [roleCover, card_univ, Fintype.card_fin] using
    card_biUnion_le_card_mul (univ : Finset (Fin r)) (fun i ↦ s.biUnion (box i)) _
      (fun i _ ↦ card_biUnion_le_card_mul s (box i) b (fun z _ ↦ h i z))

/- Finite facts about the six sides and the three opposite pairs. -/

private abbrev OnSide (i : Fin 6) (k : Fin 4) : Prop := k = (ends i).1 ∨ k = (ends i).2

private theorem pair_has_side : ∀ a b : Fin 4, a ≠ b →
    ∃ i : Fin 6, ends i = (a,b) ∨ ends i = (b,a) := by decide

private theorem three_on_two_sides : ∀ i j : Fin 6, i ≠ j →
    ∃ u : Fin 4, ∀ k : Fin 4, k ≠ u → OnSide i k ∨ OnSide j k := by decide

private theorem opposite_covers : ∀ (d : Fin 3) (k : Fin 4),
    OnSide (opposite d).1 k ∨ OnSide (opposite d).2 k := by decide

/- Branch collisions and missing side joins use the same two-coordinate box. -/

private def pairBox (i : Fin 6) (p : Fin n × Fin n) : Finset (Quad n) :=
  Fintype.piFinset fun k ↦ if k = (ends i).1 then {p.1} else if k = (ends i).2 then {p.2} else univ

private theorem mem_pairBox (q : Quad n) (i : Fin 6) :
    q ∈ pairBox i (q (ends i).1, q (ends i).2) := by
  rw [pairBox, Fintype.mem_piFinset]
  intro k
  split_ifs with h h <;> simp [*]

private theorem card_pairBox (i : Fin 6) (p : Fin n × Fin n) : #(pairBox i p) = n ^ 2 := by
  rw [pairBox, Fintype.card_piFinset, Fin.prod_univ_four]
  fin_cases i <;> simp [ends, sq]

variable (X : SimpleGraph (Fin n))

private def pairLoss : Finset (Quad n) := roleCover (univ.diag ∪ missing X) pairBox

private theorem card_pairLoss_le : #(pairLoss X) ≤ 6 * (n ^ 3 + #(missing X) * n ^ 2) := calc
  _ ≤ 6 * (#(univ.diag ∪ missing X) * n ^ 2) :=
    card_roleCover _ pairBox _ (fun i z ↦ (card_pairBox i z).le)
  _ ≤ 6 * ((n + #(missing X)) * n ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (by simpa only [diag_card, card_univ, Fintype.card_fin] using
      card_union_le (univ : Finset (Fin n)).diag (missing X)))
  _ = _ := by ring

private abbrev SideAdj (q : Quad n) (i : Fin 6) : Prop :=
  X.Adj (q (ends i).1) (side X q i) ∧ X.Adj (q (ends i).2) (side X q i)

private theorem incident_of_onSide {q : Quad n} {i : Fin 6} {k : Fin 4}
    (h : SideAdj X q i) (hk : OnSide i k) : X.Adj (q k) (side X q i) := by
  rcases hk with rfl | rfl
  · exact h.1
  · exact h.2

section

variable [DecidableRel X.Adj]

/- A common line for three branches, with the one free coordinate indexed by `u`. -/

private def tripleBox (u : Fin 4) (L : Fin n) : Finset (Quad n) :=
  Fintype.piFinset fun k ↦ if k = u then univ else X.neighborFinset L

private theorem mem_tripleBox {u : Fin 4} {L : Fin n} {q : Quad n}
    (h : ∀ k, k ≠ u → X.Adj (q k) L) : q ∈ tripleBox X u L := by
  rw [tripleBox, Fintype.mem_piFinset]
  intro k
  by_cases hk : k = u
  · simp [hk]
  · simpa only [if_neg hk, mem_neighborFinset] using (h k hk).symm

private theorem card_tripleBox_le (hd : ∀ v, X.degree v ≤ w) (u : Fin 4) (L : Fin n) :
    #(tripleBox X u L) ≤ n * w ^ 3 := by
  rw [tripleBox, Fintype.card_piFinset, Fin.prod_univ_succAbove _ u]
  simpa [Fin.succAbove_ne] using Nat.mul_le_mul_left n (Nat.pow_le_pow_left (hd L) 3)

/- Four specified neighborhoods, one for each endpoint in an opposite pair. -/

private def meetBox (d : Fin 3) (p : Fin n × Fin n) : Finset (Quad n) :=
  Fintype.piFinset fun k ↦ X.neighborFinset (if OnSide (opposite d).1 k then p.1 else p.2)

private theorem mem_meetBox {q : Quad n} (hs : ∀ i, SideAdj X q i) (d : Fin 3) :
    q ∈ meetBox X d (side X q (opposite d).1, side X q (opposite d).2) := by
  rw [meetBox, Fintype.mem_piFinset]
  intro k
  rw [mem_neighborFinset]
  split_ifs with hk
  · exact (incident_of_onSide X (hs _) hk).symm
  · exact (incident_of_onSide X (hs _) ((opposite_covers d k).resolve_left hk)).symm

private theorem card_meetBox_le (hd : ∀ v, X.degree v ≤ w) (d : Fin 3) (p : Fin n × Fin n) :
    #(meetBox X d p) ≤ w ^ 4 := by
  rw [meetBox, Fintype.card_piFinset]
  simpa only [card_univ, Fintype.card_fin, card_neighborFinset_eq_degree] using
    (univ.prod_le_pow_card (fun k : Fin 4 ↦ X.degree (if OnSide (opposite d).1 k then p.1 else p.2))
      w (fun _ _ ↦ hd _))

/- Cover all choices of role and witness for the two incidence failures. -/

private def tripleLoss : Finset (Quad n) := roleCover univ (tripleBox X)

private def meetLoss : Finset (Quad n) := roleCover (missing X) (meetBox X)

private theorem base_of_avoid {q : Quad n} (hp : q ∉ pairLoss X) (ht : q ∉ tripleLoss X)
    (hm : q ∉ meetLoss X) : Base X q := by
  classical
  have hpairs (i : Fin 6) :
      q (ends i).1 ≠ q (ends i).2 ∧ Joins X (q (ends i).1) (q (ends i).2) := by
    have h : (q (ends i).1, q (ends i).2) ∉ univ.diag ∪ missing X := fun hz ↦
      hp (mem_roleCover i hz (mem_pairBox q i))
    simpa [missing, not_or] using h
  have hs (i : Fin 6) : SideAdj X q i := join_spec X (hpairs i).2
  refine ⟨?_, hs, ?_, ?_⟩
  · intro a b hab
    by_contra hne
    obtain ⟨i, hi | hi⟩ := pair_has_side a b hne
    · exact (hpairs i).1 (by simpa only [hi] using hab)
    · exact (hpairs i).1 (by simpa only [hi] using hab.symm)
  · intro i j he
    by_contra hne
    obtain ⟨u, hu⟩ := three_on_two_sides i j hne
    apply ht
    apply mem_roleCover (box := tripleBox X) u (mem_univ (side X q i))
    apply mem_tripleBox X
    intro k hk
    rcases hu k hk with hi | hj
    · exact incident_of_onSide X (hs i) hi
    · rw [he]
      exact incident_of_onSide X (hs j) hj
  · intro d
    have hj : Joins X (side X q (opposite d).1) (side X q (opposite d).2) := by
      by_contra hn
      exact hm (mem_roleCover d (mem_filter.mpr ⟨mem_univ _, hn⟩) (mem_meetBox X hs d))
    exact ⟨(join_spec X hj).1.symm, (join_spec X hj).2.symm⟩

private theorem cover_quads : univ ⊆ bases X ∪ pairLoss X ∪ tripleLoss X ∪ meetLoss X := by
  classical
  intro q _
  by_contra h
  simp only [mem_union, not_or] at h
  obtain ⟨⟨⟨hb, hp⟩, ht⟩, hm⟩ := h
  exact hb (mem_filter.mpr ⟨mem_univ _, base_of_avoid X hp ht hm⟩)

private theorem card_tripleLoss_le (hd : ∀ v, X.degree v ≤ w) :
    #(tripleLoss X) ≤ 4 * (n ^ 2 * w ^ 3) := calc
  _ ≤ 4 * (#(univ : Finset (Fin n)) * (n * w ^ 3)) :=
    card_roleCover _ _ _ (card_tripleBox_le X hd)
  _ = _ := by simp [sq, mul_assoc]

private theorem card_meetLoss_le (hd : ∀ v, X.degree v ≤ w) :
    #(meetLoss X) ≤ 3 * (#(missing X) * w ^ 4) :=
  card_roleCover _ _ _ (card_meetBox_le X hd)

/-- Sharp role counts for the loss in passing from all ordered quadruples to bases.
The four terms charge repeated branches, missing side joins, triples on a line,
and missing opposite meets, respectively. Linearity is not needed: `join_spec`
ensures incidence with the chosen join even if it is not unique. -/
theorem card_bases_bound_sharp (hd : ∀ v, X.degree v ≤ w) :
    n ^ 4 ≤ (bases X).card + 6 * n ^ 3 + 6 * ((missing X).card * n ^ 2) +
      4 * (n ^ 2 * w ^ 3) + 3 * ((missing X).card * w ^ 4) := by
  have hc : n ^ 4 ≤ #(bases X ∪ pairLoss X ∪ tripleLoss X ∪ meetLoss X) := by
    simpa only [Quad, card_univ, Fintype.card_fun, Fintype.card_fin] using card_le_card (cover_quads X)
  have h₁ := card_union_le (bases X) (pairLoss X)
  have h₂ := card_union_le (bases X ∪ pairLoss X) (tripleLoss X)
  have h₃ := card_union_le (bases X ∪ pairLoss X ∪ tripleLoss X) (meetLoss X)
  have hp := card_pairLoss_le X
  have ht := card_tripleLoss_le X hd
  have hm := card_meetLoss_le X hd
  omega

/-- A single-constant bound for linear graphs, using the supplied adjacency decision
procedure to compute degrees. -/
theorem card_bases_bound_of_degree_le (_hlin : OrderFrame.Linear X) (hd : ∀ v, X.degree v ≤ w) :
    n ^ 4 ≤ (bases X).card + 100 * (n ^ 3 + (missing X).card * n ^ 2 +
      n ^ 2 * w ^ 3 + (missing X).card * w ^ 4) := by
  have h := card_bases_bound_sharp X hd
  omega

end

open scoped Classical in
/-- The base bound using classical degrees, without a decidability parameter. -/
theorem card_bases_bound (hlin : OrderFrame.Linear X) (hd : ∀ v, X.degree v ≤ w) :
    n ^ 4 ≤ (bases X).card + 100 * (n ^ 3 + (missing X).card * n ^ 2 +
      n ^ 2 * w ^ 3 + (missing X).card * w ^ 4) :=
  card_bases_bound_of_degree_le X hlin hd

end
end Cap713.OrderDesign
