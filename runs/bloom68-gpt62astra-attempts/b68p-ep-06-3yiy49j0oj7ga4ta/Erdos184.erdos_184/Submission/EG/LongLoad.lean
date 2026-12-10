import Submission.EG.DenseDefs

/-! Endpoint incidences counted by `Batch.load`. A disjoint batch hits a
vertex at most once, and all endpoint charges sum to at most twice the calls. -/
namespace EG.Long

private def visits (ps : List (List ℕ)) (x : ℕ) : ℕ :=
  (ps.filter fun p => first p = x ∨ last p = x).length

private lemma visits_cons (p : List ℕ) (ps : List (List ℕ)) (x : ℕ) :
    visits (p :: ps) x = (if first p = x ∨ last p = x then 1 else 0) + visits ps x := by
  by_cases h : first p = x ∨ last p = x <;> simp [visits,h,Nat.add_comm]

private lemma visits_zero {ps : List (List ℕ)} {x : ℕ}
    (h : ∀ p ∈ ps, ¬ (first p = x ∨ last p = x)) : visits ps x = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [visits_cons, if_neg (h p (by simp)), ih (fun q hq => h q (by simp [hq]))];

lemma load_zero {b : Batch} {X : Finset ℕ} (h : ∀ p ∈ b.paths, first p ∈ X ∧ last p ∈ X)
    {x : ℕ} (hx : x ∉ X) : b.load x = 0 := by
  apply visits_zero; intro p hp h'
  exact h'.elim (fun he => hx (he ▸ (h p hp).1)) (fun he => hx (he ▸ (h p hp).2))

private lemma mem_of_hit {p : List ℕ} (hp : p ≠ []) {x : ℕ} (h : first p = x ∨ last p = x) : x ∈ p := by
  rcases h with rfl | rfl
  · cases p with | nil => contradiction | cons a p => simp [first]
  · apply List.mem_of_getLast?
    simp [last, List.getLast?_eq_some_getLast hp]

lemma load_one {b : Batch} (hne : ∀ p ∈ b.paths, p ≠ [])
    (hdis : b.paths.Pairwise (fun p q => Disjoint p.toFinset q.toFinset)) (x : ℕ) : b.load x ≤ 1 := by
  change visits b.paths x ≤ 1
  generalize b.paths = ps at *
  induction ps with
  | nil => simp [visits]
  | cons p ps ih =>
    obtain ⟨hsep,hps⟩ := List.pairwise_cons.mp hdis
    rw [visits_cons]
    by_cases h : first p = x ∨ last p = x
    · have hp := mem_of_hit (hne p (by simp)) h
      rw [if_pos h, visits_zero]
      intro q hq h'; exact Finset.disjoint_left.mp (hsep q hq) (List.mem_toFinset.mpr hp)
        (List.mem_toFinset.mpr (mem_of_hit (hne q (by simp [hq])) h'))
    · rw [if_neg h, zero_add]; exact ih (fun q hq => hne q (by simp [hq])) hps

private lemma sum_visits (T : Finset ℕ) (ps : List (List ℕ)) :
    ∑ x ∈ T, visits ps x ≤ 2*ps.length := by
  induction ps with
  | nil => simp [visits]
  | cons p ps ih =>
    simp_rw [visits_cons]; rw [Finset.sum_add_distrib, ← Finset.card_filter]
    have h : T.filter (fun x => first p = x ∨ last p = x) ⊆ {first p, last p} := by
      intro x hx; rcases (Finset.mem_filter.mp hx).2 with h | h <;> simp [← h]
    have hp := (Finset.card_le_card h).trans (Finset.card_insert_le ..)
    simp only [Finset.card_singleton, List.length_cons] at *; omega

lemma sum_load_le (T : Finset ℕ) (B : Finset Batch) :
    ∑ x ∈ T, batchLoad B x ≤ 2*batchCalls B := by
  unfold batchLoad batchCalls
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => sum_visits T b.paths

end EG.Long
