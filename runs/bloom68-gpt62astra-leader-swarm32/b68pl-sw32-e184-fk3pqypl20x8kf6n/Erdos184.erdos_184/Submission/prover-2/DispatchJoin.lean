import Submission.DispatchCore

/-! # Distributing the witnesses from one invocation of the demand router -/
namespace Erdos184.Dispatch
open SimpleGraph Finset
open scoped Classical
variable {I J K V : Type*}

noncomputable def interior {G : SimpleGraph V} {x y : V} (p : G.Walk x y) : Finset V :=
  p.support.toFinset \ {x,y}

noncomputable def uses [Fintype I] {G : SimpleGraph V} {x y : I → V} (P : ∀ i, G.Walk (x i) (y i)) : Finset (Sym2 V) :=
  univ.biUnion (fun i => (P i).edges.toFinset)

lemma coe_uses [Fintype I] {G : SimpleGraph V} {x y : I → V} (P : ∀ i, G.Walk (x i) (y i)) :
    (uses P : Set (Sym2 V)) = ⋃ i, (P i).edgeSet := by
  ext e; simp [uses, Walk.edgeSet]

lemma edges_disjoint {G : SimpleGraph V} {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
    (h : Disjoint p.edges.toFinset q.edges.toFinset) : Disjoint p.edgeSet q.edgeSet := by
  classical
  apply Set.disjoint_left.mpr
  intro e he ha
  exact Finset.disjoint_left.mp h (List.mem_toFinset.mpr (show e ∈ p.edges from he))
    (List.mem_toFinset.mpr (show e ∈ q.edges from ha))

/-- Result needed from a simultaneous routing pass. `bulk i` is the connector after stick `i`,
`spoke j` joins the two attachments of a portal pair (and may have length zero). -/
structure Combined [Fintype I] [Fintype J] (G : SimpleGraph V) (C : Finset V)
    (s t : I → V) (a b : J → V) (bin : I → K) (avoid : I → Finset V) (D cap : ℕ) where
  bulk : ∀ i, G.Walk (s i) (t i)
  spoke : ∀ j, G.Walk (a j) (b j)
  bulk_path : ∀ i, (bulk i).IsPath
  spoke_path : ∀ j, (spoke j).IsPath
  bulk_short : ∀ i, (bulk i).length ≤ D
  spoke_short : ∀ j, (spoke j).length ≤ D
  bulk_in : ∀ i z, z ∈ (bulk i).support → z ∈ C
  spoke_in : ∀ j z, z ∈ (spoke j).support → z ∈ C
  bulk_disjoint : Pairwise fun i k => Disjoint (bulk i).edgeSet (bulk k).edgeSet
  spoke_disjoint : Pairwise fun j l => Disjoint (spoke j).edgeSet (spoke l).edgeSet
  sep : Disjoint (uses bulk) (uses spoke)
  bulk_avoid : ∀ i, Disjoint (interior (bulk i)) (avoid i)
  bin_sep : ∀ i k, i ≠ k → bin i = bin k → Disjoint (interior (bulk i)) (bulk k).support.toFinset
  incidence_le : ∀ v, ((uses bulk ∪ uses spoke).filter fun e => v ∈ e).card ≤ cap

variable [Fintype I] [Fintype J] {G : SimpleGraph V}

def mergeBin (bin : I → K) : I ⊕ J → K ⊕ J := Sum.elim (.inl ∘ bin) Sum.inr

lemma batch_card_inl (bin : I → K) (i : I) :
    count (fun r : I ⊕ J => mergeBin bin r=mergeBin bin (.inl i)) = count (fun l => bin l=bin i) := by
  rw [count_sum]; simp [mergeBin, Function.comp_def]

lemma batch_card_inr (bin : I → K) (j : J) :
    count (fun r : I ⊕ J => mergeBin bin r=mergeBin bin (.inr j)) = 1 := by
  classical
  rw [count_sum]; simp [mergeBin, Function.comp_def, count]
  have h : (Finset.univ.filter (fun x : J => x = j)) = {j} := by ext x; simp
  convert congrArg Finset.card h using 1 <;> simp

lemma meet_le [Fintype K] (x y : K → V) (v : V) :
    count (fun i => v=x i ∨ v=y i) ≤ count (fun i => x i=v) + count (fun i => y i=v) := by
  classical
  unfold count
  apply le_trans (Finset.card_le_card _) (Finset.card_union_le ..)
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  grind

lemma meet_sum_le (s t : I → V) (a b : J → V) (v : V) :
    count (fun r : I ⊕ J => v = Sum.elim s a r ∨ v = Sum.elim t b r) ≤
      (count (fun i => s i=v) + count (fun i => t i=v)) +
      (count (fun j => a j=v) + count (fun j => b j=v)) := by
  classical
  rw [count_sum]; dsimp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  exact Nat.add_le_add (meet_le s t v) (meet_le a b v)

/-- Splits the router's certificates for a family indexed by `I ⊕ J` into concrete data for
a stick-bin packing and a portal lift. -/
theorem distribute {C : Finset V} {s t : I → V} {a b : J → V} {bin : I → K}
    {avoid : I → Finset V} {D cap : ℕ}
    (P : ∀ r : I ⊕ J, G.Walk (Sum.elim s a r) (Sum.elim t b r))
    (hp : ∀ r, (P r).IsPath ∧ (P r).length < D+1 ∧ ∀ v ∈ (P r).support, v ∈ C)
    (hedge : Pairwise fun r r' => Disjoint (P r).edges.toFinset (P r').edges.toFinset)
    (ha : ∀ i, Disjoint (interior (P (.inl i))) (avoid i))
    (hs : ∀ i k, i ≠ k → bin i=bin k → Disjoint (interior (P (.inl i))) (P (.inl k)).support.toFinset)
    (hinc : ∀ v, ((uses P).filter fun e => v ∈ e).card ≤ cap) :
    Nonempty (Combined G C s t a b bin avoid D cap) := by
  classical
  let bulk := fun i => P (Sum.inl i)
  let spoke := fun j => P (Sum.inr j)
  have heq : uses bulk ∪ uses spoke = uses P := by
    ext e
    simp only [uses, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim (fun ⟨i,hi⟩ => ⟨.inl i, hi⟩) (fun ⟨j,hj⟩ => ⟨.inr j, hj⟩),
      fun h => by rcases h with ⟨i|j, h⟩; exacts [Or.inl ⟨i,h⟩, Or.inr ⟨j,h⟩]⟩
  refine ⟨⟨bulk, spoke, fun i => (hp _).1, fun j => (hp _).1, fun i => Nat.le_of_lt_succ (hp (.inl i)).2.1,
    fun j => Nat.le_of_lt_succ (hp (.inr j)).2.1, fun i => (hp _).2.2, fun j => (hp _).2.2,
    (fun i k h => edges_disjoint (hedge (Sum.inl_injective.ne h))),
    (fun j l h => edges_disjoint (hedge (Sum.inr_injective.ne h))), ?_, ha, hs, ?_⟩⟩
  · refine Finset.disjoint_left.mpr ?_
    intro e hi hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (show e ∈ uses bulk from hi)
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (show e ∈ uses spoke from hj)
    exact Finset.disjoint_left.mp (hedge (Sum.inl_ne_inr : (.inl i : I ⊕ J) ≠ .inr j)) hi hj
  · intro v
    change ((uses bulk ∪ uses spoke).filter _).card ≤ cap
    erw [heq]
    exact hinc v

end Erdos184.Dispatch
