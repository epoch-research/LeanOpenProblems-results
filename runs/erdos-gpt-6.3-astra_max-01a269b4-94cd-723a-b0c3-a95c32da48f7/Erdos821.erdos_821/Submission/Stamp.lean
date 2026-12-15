import Submission.Mark

/-! Averaging over injective assignments of marked primes to label slots. -/
noncomputable section
namespace E821.Band
open Finset
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

section
omit [Fintype ι] [DecidableEq ι]

lemma ticket_nn (T : Finset ι) (s : b.Labels ι) (u : ℕ) : 0 ≤ b.ticket T s u := by
  unfold ticket
  split <;> positivity

lemma stamp_nn (T : Finset ι) (s : b.Labels ι) (u : ℕ) : 0 ≤ b.stamp T s u :=
  mul_nonneg (b.ticket_nn T s u) (by positivity)

private lemma ticket_condition (T : Finset ι) (s : b.Labels ι) (u : ℕ) :
    Set.InjOn s T ∧ b.prod T s ∣ u ↔ ∃ e : T ↪ b.marks u, ∀ i : T, (e i).val = s i := by
  constructor
  · rintro ⟨hinj, hd⟩
    have hm (i : T) : s i ∈ b.marks u := (b.marks_mem u _).2 <|
      dvd_trans (dvd_prod_of_mem (fun j => (s j).val) i.property) hd
    refine ⟨⟨fun i => ⟨s i, hm i⟩, ?_⟩, fun _ => rfl⟩
    intro i j h
    exact Subtype.ext (hinj i.property j.property (congrArg Subtype.val h))
  · rintro ⟨e, he⟩
    have hinj : Set.InjOn s T := by
      intro i hi j hj hij
      have h : e ⟨i, hi⟩ = e ⟨j, hj⟩ := Subtype.ext (by rw [he, he]; exact hij)
      exact congrArg Subtype.val (e.injective h)
    refine ⟨hinj, ?_⟩
    let f (i : ι) := (s i).val
    have hf : Set.InjOn f T := fun _ hi _ hj h => hinj hi hj (Subtype.ext h)
    have hp : b.prod T s = ∏ p ∈ T.image f, p := (prod_image (f := id) hf).symm
    rw [hp]
    refine Finset.prod_primes_dvd u ?_ ?_
    · intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact (b.pr (s i)).prime
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      apply (b.marks_mem u (s i)).1
      exact (he ⟨i, hi⟩) ▸ (e ⟨i, hi⟩).property

private lemma ticket_sum (T : Finset ι) (s : b.Labels ι) (u : ℕ) :
    b.ticket T s u = ∑ e : T ↪ b.marks u,
      if ∀ i : T, (e i).val = s i then (b.prod T s : ℝ) else 0 := by
  unfold ticket
  split_ifs with h
  · obtain ⟨e, he⟩ := (b.ticket_condition T s u).1 h
    rw [sum_eq_single_of_mem e (mem_univ _) ?_, if_pos he]
    intro f _ hf
    exact if_neg fun h => hf (Function.Embedding.ext fun i =>
      Subtype.ext ((h i).trans (he i).symm))
  · exact (sum_eq_zero fun e _ => if_neg fun he => h ((b.ticket_condition T s u).2 ⟨e, he⟩)).symm

end

/-- The prime factor on each assigned slot cancels its harmonic weight. -/
private lemma assignment_mean (T : Finset ι) (u : ℕ) (e : T ↪ b.marks u) :
    (b.labels ι).r (fun s => if ∀ i : T, (e i).val = s i then (b.prod T s : ℝ) else 0) =
      (b.L ^ T.card)⁻¹ := by
  let G (i : ι) (p : b.Pr) : ℝ :=
    if hi : i ∈ T then (if (e ⟨i, hi⟩).val = p then p.val else 0) else 0
  have hg (s : b.Labels ι) :
      (if ∀ i : T, (e i).val = s i then (b.prod T s : ℝ) else 0) = ∏ i ∈ T, G i (s i) := by
    rw [Band.prod, Nat.cast_prod, ← prod_attach T (fun i => ((s i).val : ℝ)),
      ← prod_attach T (fun i => G i (s i))]
    simp only [attach_eq_univ, G, dif_pos (Subtype.property _), Fintype.prod_ite_zero]
  rw [funext hg, Links.r_prod b T G, ← inv_pow, ← prod_const]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hp : ((e ⟨i, hi⟩).val.val : ℝ) ≠ 0 := by exact_mod_cast (b.pr _).ne_zero
  simp only [Law.r, G, dif_pos hi, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, law]
  rw [div_mul_eq_mul_div, inv_mul_cancel₀ hp, one_div]

theorem ticket_mean (T : Finset ι) (u : ℕ) :
    (b.labels ι).r (fun s => b.ticket T s u) =
      (((b.marks u).card.descFactorial T.card : ℕ) : ℝ) / b.L^T.card := by
  simp only [ticket_sum]
  rw [Law.r_sum]
  simp only [assignment_mean, sum_const, card_univ, Fintype.card_embedding_eq,
    Fintype.card_coe, nsmul_eq_mul, div_eq_mul_inv]

theorem stamp_mean (T : Finset ι) (u : ℕ) :
    (b.labels ι).r (fun s => b.stamp T s u) = b.mark T.card u := by
  unfold stamp mark
  rw [Law.r_mul', ticket_mean]

end E821.Band
