import Submission.WireRectDefs

/-! # From a hereditary edge bound to the squared rectangle cap

We compare equal shores to the graph induced on their union. A fixed-size-subset
mean bound extends to the whole larger shore by deleting a below-threshold entry.
The cap proved here even allows overlapping shores (hence a factor two for darts).
-/

namespace Erdos713.WireRect

open Finset SimpleGraph
open scoped Classical

section Counts

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

theorem card_e_sum_left (P Q : Finset V) :
    (e G P Q).card = ∑ x ∈ P, (nb G Q x).card := by
  simp only [e, SimpleGraph.interedges_def, nb, Finset.card_filter, sum_product]

theorem card_e_swap (P Q : Finset V) : (e G P Q).card = (e G Q P).card := by
  have := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) P Q

theorem card_e_sum_right (P Q : Finset V) :
    (e G P Q).card = ∑ y ∈ Q, (nb G P y).card := by
  rw [card_e_swap, card_e_sum_left]

/-- For overlapping shores each unoriented induced edge can be counted at most twice. -/
theorem card_e_le_twice_extremal {W : Type*} {L : SimpleGraph W} (hf : L.Free G)
    (A B : Finset V) [DecidableEq V] :
    (e G A B).card ≤ 2 * extremalNumber (A ∪ B).card L := by
  classical
  let U := A ∪ B
  let J := G.induce (↑U : Set V)
  have hJ : L.Free J := fun hc ↦ hf (hc.trans ⟨Copy.induce G _⟩)
  have hedge : J.edgeFinset.card ≤ extremalNumber U.card L := by
    rw [← Fintype.card_coe U]
    exact card_edgeFinset_le_extremalNumber hJ
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hedge)
  rw [J.two_mul_card_edgeFinset]
  apply card_le_card_of_surjOn (fun p : ↥U × ↥U ↦ ((p.1 : V), (p.2 : V)))
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb,hadj⟩ := G.mk_mem_interedges_iff.mp hab
  exact ⟨(⟨a, mem_union_left B ha⟩, ⟨b, mem_union_right A hb⟩),
    mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩

end Counts

/-- If the mean of every `k`-subset is at most `D`, so is the full mean.
At each step choose a `k`-subset, find one small entry in it, and remove that entry. -/
private theorem mean_bound_of_fixed_subsets {V : Type*} (w : V → ℝ) (D : ℝ)
    {k : ℕ} (hk : 0 < k) (B : Finset V) (hkB : k ≤ B.card)
    (h : ∀ T ⊆ B, T.card = k → (∑ x ∈ T, w x) ≤ (T.card : ℝ) * D) :
    (∑ x ∈ B, w x) ≤ (B.card : ℝ) * D := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : B.card = k
    · exact h B Subset.rfl he
    obtain ⟨T, hTB, hT⟩ := exists_subset_card_eq hkB
    have hmean : (∑ x ∈ T, w x) ≤ ∑ _ ∈ T, D := by simpa using h T hTB hT
    obtain ⟨x, hx, hxD⟩ := exists_le_of_sum_le (card_pos.mp (hT ▸ hk)) hmean
    have hxb := hTB hx
    have hc := card_erase_add_one hxb
    have hsmall := ih (B.erase x) (erase_ssubset hxb) (by omega)
      (fun S hS ↦ h S (hS.trans (erase_subset ..)))
    rw [← B.sum_erase_add w hxb, ← hc, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add hsmall hxD

/-- Uniform cap, including all subsets and zero-size shores, from records at every
order up to `n`. `H` is the coefficient of the hereditary `m sqrt m` bound. -/
theorem isCapped_of_hereditary {W : Type*} {L : SimpleGraph W} {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : L.Free G)
    {H : ℝ} (hH : 0 ≤ H)
    (hrec : ∀ m ≤ n, (extremalNumber m L : ℝ) ≤ H * (m : ℝ) * Real.sqrt m)
    (P Q : Finset (Fin n)) : IsCapped G (8 * H) P Q := by
  classical
  have hbal (A T : Finset (Fin n)) (hst : T.card = A.card) :
      ((e G A T).card : ℝ) ≤ (T.card : ℝ) * (8 * H * Real.sqrt A.card) := by
    let U := A ∪ T
    have hUn : U.card ≤ n := by simpa using U.card_le_univ
    have hUs : (U.card : ℝ) ≤ 2 * A.card := by
      exact_mod_cast (show U.card ≤ 2 * A.card by
        have hc := card_union_le A T; dsimp [U]; omega)
    have hroot : Real.sqrt U.card ≤ 2 * Real.sqrt A.card := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [Real.sq_sqrt (Nat.cast_nonneg A.card)]⟩
    calc
      ((e G A T).card : ℝ) ≤ 2 * extremalNumber U.card L := by
        exact_mod_cast card_e_le_twice_extremal G hf A T
      _ ≤ 2 * (H * U.card * Real.sqrt U.card) := by gcongr; exact hrec _ hUn
      _ ≤ 2 * (H * (2 * A.card) * (2 * Real.sqrt A.card)) := by gcongr
      _ = _ := by rw [hst]; ring
  have hor (A B : Finset (Fin n)) (hab : A.card ≤ B.card) :
      ((e G A B).card : ℝ)^2 ≤ (8 * H)^2 * (B.card : ℝ)^2 * A.card := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [e]
    have hsum (S : Finset (Fin n)) :
        (∑ x ∈ S, ((nb G A x).card : ℝ)) = (e G A S).card := by
      exact_mod_cast (card_e_sum_right G A S).symm
    have hm := mean_bound_of_fixed_subsets (fun x ↦ ((nb G A x).card : ℝ))
      (8 * H * Real.sqrt A.card) hA.card_pos B hab (fun T _ ht ↦ by
        rw [hsum]; exact hbal A T ht)
    rw [hsum] at hm
    calc
      ((e G A B).card : ℝ)^2 ≤ ((B.card : ℝ) * (8 * H * Real.sqrt A.card))^2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr hm
      _ = _ := by simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  intro A _ B _
  rcases le_total A.card B.card with hab | hba
  · have h : (A.card : ℝ) ≤ B.card := by exact_mod_cast hab
    simpa only [max_eq_right h, min_eq_left h] using hor A B hab
  · have h : (B.card : ℝ) ≤ A.card := by exact_mod_cast hba
    rw [max_eq_left h, min_eq_right h, card_e_swap]
    exact hor B A hba

end Erdos713.WireRect
