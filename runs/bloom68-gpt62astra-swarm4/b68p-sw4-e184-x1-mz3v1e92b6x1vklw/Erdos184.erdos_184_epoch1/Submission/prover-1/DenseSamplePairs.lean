import Submission.DenseTypes

/-!
# Capped interfaces for dense sampling

We work with oriented pairs. A maximum-cardinality, degree-capped family either has
reached its cardinality limit or every missing edge has a saturated endpoint. Double
counting its incidences also controls the number of edges touching a sampled set.
-/

open SimpleGraph Finset

namespace EGDense.SampleAux

variable {V : Type*}

open Classical in
/-- Incidence load at one vertex in an oriented edge set. -/
noncomputable def load (A : Finset (V × V)) (v : V) : ℕ :=
  (A.filter fun e ↦ e.1 = v ∨ e.2 = v).card

open Classical in
private lemma load_insert {A : Finset (V × V)} {e : V × V} (he : e ∉ A) (v : V) :
    load (insert e A) v = (if e.1 = v ∨ e.2 = v then 1 else 0) + load A v := by
  classical simp only [load, card_filter, sum_insert he]

open Classical in
/-- Sum loads by edges instead of by vertices. This version works on any vertex subset. -/
theorem sum_load (S : Finset V) (A : Finset (V × V)) :
    ∑ v ∈ S, load A v = ∑ e ∈ A, (S.filter fun v ↦ e.1 = v ∨ e.2 = v).card := by
  classical
  simp only [load, card_filter]
  exact sum_comm

theorem total_load [Fintype V] (A : Finset (V × V))
    (hne : ∀ e ∈ A, e.1 ≠ e.2) : ∑ v, load A v = 2 * A.card := by
  classical
  rw [sum_load, Nat.mul_comm]
  apply sum_const_nat
  intro e he
  have h : (univ.filter fun v : V ↦ e.1 = v ∨ e.2 = v) = {e.1, e.2} := by
    ext v
    simp [eq_comm]
  rw [h, card_pair (hne e he)]

/-- A capped family with a certificate for every unchosen edge below truncation. -/
structure Interface (E : Finset (V × V)) (limit cap : ℕ) where
  edges : Finset (V × V)
  sub : edges ⊆ E
  bound : edges.card ≤ limit
  load_le : ∀ v, load edges v ≤ cap
  blocked : edges.card < limit → ∀ e ∈ E, e ∉ edges →
    load edges e.1 = cap ∨ load edges e.2 = cap

/-- Maximize cardinality in the finite collection satisfying both caps. -/
theorem exists_interface (E : Finset (V × V)) (limit cap : ℕ) :
    Nonempty (Interface E limit cap) := by
  classical
  let pool := E.powerset.filter fun A ↦ A.card ≤ limit ∧ ∀ v, load A v ≤ cap
  have hpool : (∅ : Finset (V × V)) ∈ pool := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simp, fun _ ↦ by simp [load]⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image pool card ⟨∅, hpool⟩
  obtain ⟨hsub, hbound, hcap⟩ : A ⊆ E ∧ A.card ≤ limit ∧ ∀ v, load A v ≤ cap := by
    simpa only [pool, mem_filter, mem_powerset] using hA
  refine ⟨⟨A, hsub, hbound, hcap, ?_⟩⟩
  intro hlt e he hout
  by_contra! hunsat
  have hc (v : V) : load (insert e A) v ≤ cap := by
    rw [load_insert hout]
    split_ifs with h
    · rcases h with rfl | rfl
      · have := hcap e.1; omega
      · have := hcap e.2; omega
    · simpa only [zero_add] using hcap v
  have hin : insert e A ∈ pool := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he hsub), by rwa [card_insert_of_notMem hout], hc⟩
  have := hmax (insert e A) hin
  rw [card_insert_of_notMem hout] at this
  omega

/-- Vertices charged for unchosen edges. -/
noncomputable def saturated [Fintype V] {E : Finset (V × V)} {limit cap : ℕ}
    (D : Interface E limit cap) : Finset V := univ.filter fun v ↦ load D.edges v = cap

theorem saturated_budget [Fintype V] {E : Finset (V × V)} {limit cap : ℕ}
    (D : Interface E limit cap) (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    (saturated D).card * cap ≤ 2 * limit := calc
  _ = ∑ v ∈ saturated D, load D.edges v := (sum_const_nat fun _ hv ↦ (mem_filter.mp hv).2).symm
  _ ≤ ∑ v, load D.edges v := sum_le_sum_of_subset (subset_univ _)
  _ = 2 * D.edges.card := total_load _ (fun e he ↦ hne e (D.sub he))
  _ ≤ _ := Nat.mul_le_mul_left _ D.bound

open Classical in
/-- Edges incident to the sample; every other edge is available as a bridge. -/
noncomputable def touched (A : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  A.filter fun e ↦ e.1 ∈ S ∨ e.2 ∈ S

open Classical in
noncomputable def outside (A : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  A.filter fun e ↦ ¬(e.1 ∈ S ∨ e.2 ∈ S)

theorem touched_add_outside (A : Finset (V × V)) (S : Finset V) :
    (touched A S).card + (outside A S).card = A.card := by
  classical exact card_filter_add_card_filter_not ..

theorem touched_le_load (A : Finset (V × V)) (S : Finset V) :
    (touched A S).card ≤ ∑ v ∈ S, load A v := by
  classical
  rw [sum_load, touched, card_filter]
  apply sum_le_sum
  intro e _
  split_ifs with h
  · apply card_pos.mpr
    rcases h with hl | hr
    · exact ⟨e.1, mem_filter.mpr ⟨hl, Or.inl rfl⟩⟩
    · exact ⟨e.2, mem_filter.mpr ⟨hr, Or.inr rfl⟩⟩
  · exact Nat.zero_le _

end EGDense.SampleAux
