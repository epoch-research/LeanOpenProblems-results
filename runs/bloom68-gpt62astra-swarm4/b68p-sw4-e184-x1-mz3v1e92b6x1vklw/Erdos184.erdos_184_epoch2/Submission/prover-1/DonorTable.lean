import Submission.RetireSpec

/-! Finite incidence estimates and maximal doubly capped tables of unordered pairs. -/

namespace Erdos184.DonorSelect
open Finset
open scoped BigOperators Classical

variable {V : Type*}

/-- Number of edges of a table incident with a given vertex. -/
noncomputable def degree (F : Finset (Sym2 V)) (x : V) : ℕ :=
  (F.filter fun e ↦ x ∈ e).card

/-- Double counting incidences, allowing arbitrary subsets and even diagonal pairs. -/
theorem degree_sum_le (F : Finset (Sym2 V)) (s : Finset V) :
    ∑ x ∈ s, degree F x ≤ 2 * F.card := by
  classical
  calc
    _ = ∑ e ∈ F, (s.bipartiteBelow (fun x e ↦ x ∈ e) e).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x e ↦ x ∈ e)
    _ ≤ ∑ _e ∈ F, 2 := by
      apply sum_le_sum; intro e _
      apply (card_le_card (t := e.toFinset) ?_).trans
      · rw [Sym2.card_toFinset]; split <;> decide
      · intro x hx; exact Sym2.mem_toFinset.mpr ((mem_bipartiteBelow _).mp hx).2
    _ = _ := by simp [mul_comm]

/-- A size- and degree-capped table, maximal up to these caps. -/
structure Table (T : Finset (Sym2 V)) (k h : ℕ) where
  edges : Finset (Sym2 V)
  sub : edges ⊆ T
  size : edges.card ≤ k
  bound : ∀ x, degree edges x ≤ h
  covers : ∀ e ∈ T, edges.card < k → (∀ x ∈ e, degree edges x < h) → e ∈ edges

/-- Choose a largest feasible subset; maximality gives the coverage field. -/
noncomputable def capped (T : Finset (Sym2 V)) (k h : ℕ) : Table T k h := by
  classical
  apply Classical.choice
  let choices := T.powerset.filter fun F ↦ F.card ≤ k ∧ ∀ x, degree F x ≤ h
  have mem_choices (F : Finset (Sym2 V)) : F ∈ choices ↔
      F ⊆ T ∧ F.card ≤ k ∧ ∀ x, degree F x ≤ h := by simp [choices]
  obtain ⟨F, hF, hmax⟩ := choices.exists_max_image card
    ⟨∅, (mem_choices _).mpr (by simp [degree])⟩
  obtain ⟨hFT,hk,hd⟩ := (mem_choices _).mp hF
  refine ⟨⟨F, hFT, hk, hd, ?_⟩⟩
  intro e he hsmall hfresh
  by_contra hn
  have hi : insert e F ∈ choices := by
    refine (mem_choices _).mpr ⟨insert_subset he hFT, by simpa [hn] using hsmall, ?_⟩
    intro x
    by_cases hx : x ∈ e
    · have hne : e ∉ F.filter (fun f ↦ x ∈ f) := fun hf ↦ hn (mem_filter.mp hf).1
      simpa [degree, filter_insert, hx, hne] using hfresh x hx
    · simpa [degree, filter_insert, hx] using hd x
  simpa [hn] using hmax (insert e F) hi

/-- Saturated endpoints, and all endpoints of tiny tables, are ineligible for selection.
They remain entirely available for use in the donor pool. -/
noncomputable def bad [Fintype V] (F : Finset (Sym2 V)) (h t : ℕ) : Finset V :=
  univ.filter fun x ↦ h ≤ degree F x ∨ F.card ≤ t ∧ 0 < degree F x

lemma mem_bad [Fintype V] {F : Finset (Sym2 V)} {h t : ℕ} {x : V} :
    x ∈ bad F h t ↔ h ≤ degree F x ∨ F.card ≤ t ∧ 0 < degree F x := by simp [bad]

/-- Uniform bound on the number of disqualified vertices for one table. -/
theorem bad_card_le [Fintype V] (F : Finset (Sym2 V)) {h t : ℕ} (hh : 0 < h)
    (hm : 2 * F.card ≤ h * t) : (bad F h t).card ≤ 2 * t := by
  have hsum (b : ℕ) (hb : ∀ x ∈ bad F h t, b ≤ degree F x) :
      b * (bad F h t).card ≤ 2 * F.card := by
    calc
      _ = ∑ _x ∈ bad F h t, b := by simp [mul_comm]
      _ ≤ _ := (sum_le_sum hb).trans (degree_sum_le F _)
  by_cases ht : F.card ≤ t
  · have hs := hsum 1 fun x hx ↦ by
      rcases mem_bad.mp hx with hs | hs
      · exact hh.trans_le hs
      · exact hs.2
    omega
  · have hs := hsum h fun _ hx ↦ (mem_bad.mp hx).resolve_right fun ht' ↦ ht ht'.1
    have := Nat.le_of_mul_le_mul_left (hs.trans hm) hh
    omega

/-- The edges lost as donors when a subset of vertices is selected. -/
noncomputable def touched (F : Finset (Sym2 V)) (A : Finset V) : Finset (Sym2 V) :=
  A.biUnion fun x ↦ F.filter fun e ↦ x ∈ e

lemma mem_touched {F : Finset (Sym2 V)} {A : Finset V} {e : Sym2 V} :
    e ∈ touched F A ↔ ∃ x ∈ A, e ∈ F ∧ x ∈ e := by simp [touched]

lemma touched_card_le (F : Finset (Sym2 V)) (A : Finset V) :
    (touched F A).card ≤ ∑ x ∈ A, degree F x := card_biUnion_le

/-- A union of tables has no more than the sum of their individual vertex loads. -/
theorem degree_union_le {Q : Type*} [Fintype Q] (pool : Q → Finset (Sym2 V))
    (x : V) {h : ℕ} (hb : ∀ q, degree (pool q) x ≤ h) :
    degree (univ.biUnion pool) x ≤ Fintype.card Q * h := by
  classical
  rw [degree, filter_biUnion, ← card_univ]
  exact card_biUnion_le_card_mul _ _ _ (fun q _ ↦ hb q)

end Erdos184.DonorSelect
