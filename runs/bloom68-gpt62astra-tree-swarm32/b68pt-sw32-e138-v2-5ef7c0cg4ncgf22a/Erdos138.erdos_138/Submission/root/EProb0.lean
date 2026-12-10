import FormalConjecturesUtil

/-! Finite counting probabilities for table choices. -/
namespace Erdos138.Sparse

noncomputable def prob {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact (Finset.univ.filter P).card / (Fintype.card Ω : ℝ)

theorem prob_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    prob P ≤ prob Q := by
  classical
  apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun x _ hp ↦ h x hp))

theorem prob_biUnion {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (P : ι → Ω → Prop) :
    prob (fun x ↦ ∃ i ∈ I, P i x) ≤ ∑ i ∈ I, prob (P i) := by
  classical
  let G i := Finset.univ.filter (P i)
  simp only [prob, ← Finset.sum_div]

  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_cast
  convert (show (I.biUnion G).card ≤ ∑ i ∈ I, (G i).card from Finset.card_biUnion_le) using 2
  · congr 1; ext; simp [G]

theorem prob_zero_of_false {Ω : Type*} [Fintype Ω] : prob (fun _ : Ω ↦ False) = 0 := by
  simp [prob]

open scoped Classical in
theorem half_filter_compl {Ω : Type*} [Fintype Ω] (P : Ω → Prop)
    (h : prob P ≤ 1 / 2) : Fintype.card Ω ≤ 2 * (Finset.univ.filter fun x ↦ ¬ P x).card := by
  classical
  by_cases hem : Fintype.card Ω = 0
  · simp [hem]
  have hp : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hem
  simp only [prob] at h
  have h' := (div_le_iff₀ hp).1 h
  have heq := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) P
  rw [Finset.card_univ] at heq

  have h2 : 2 * (Finset.univ.filter P).card ≤ Fintype.card Ω := by exact_mod_cast (by linarith : 2*(Finset.univ.filter P).card ≤ (Fintype.card Ω : ℝ))
  omega

theorem exists_not_of_prob_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) (h : prob P < 1) : ∃ x, ¬ P x := by
  classical
  by_contra! ha
  have hh : Finset.univ.filter P = Finset.univ := Finset.filter_true_of_mem (fun x _ ↦ ha x)
  simpa [prob, hh, Fintype.card_ne_zero] using h

end Erdos138.Sparse
