import Submission.CRT

/-! Resampling label slots and bounding the contributions from interactions and collisions. -/

noncomputable section
namespace E821.Band.Links
open Finset
open scoped Classical

variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Functions of separate label slots have independent expectations. -/
lemma r_prod (A : Finset ι) (F : ι → b.Pr → ℝ) :
    (b.labels ι).r (fun z => ∏ i ∈ A, F i (z i)) = ∏ i ∈ A, b.law.r (F i) := by
  let G (i : ι) (p : b.Pr) := if i ∈ A then F i p else 1
  have hg (z : b.Labels ι) : (∏ i ∈ A, F i (z i)) = ∏ i, G i (z i) := by
    simp only [G, prod_ite_mem, univ_inter]
  simp only [hg, labels, Law.iid, Law.r, Law.pi, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i p => b.law.w p * G i p),
    ← Fintype.prod_ite_mem A (fun i => ∑ p, b.law.w p * F i p)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A <;> simp only [G, hi, if_true, if_false, mul_one, Law.one]

/-- Each fixed slot contributes an inverse probability on that slot's matching event. -/
lemma r_link_one (s : b.Labels ι) (A : Finset ι) : (b.labels ι).r (b.link A s) = 1 := by
  let G (i : ι) (p : b.Pr) : ℝ := if s i = p then b.L * (s i).val else 0
  have hg (z : b.Labels ι) : b.link A s z = ∏ i ∈ Aᶜ, G i (z i) := by
    simp only [G, prod_ite_zero, mem_compl, link, same, Band.prod, Nat.cast_prod,
      prod_mul_distrib, prod_const]
  rw [funext hg, r_prod b Aᶜ G]
  refine prod_eq_one fun i _ => ?_
  have hp : ((s i).val : ℝ) ≠ 0 := by exact_mod_cast (b.pr (s i)).ne_zero
  simp only [Law.r, G, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, law]
  rw [← mul_assoc, div_mul_cancel₀ _ b.Lpos.ne', inv_mul_cancel₀ hp]

private lemma c_ofReal (f : b.Labels ι → ℝ) :
    (b.labels ι).c (fun z => (f z : ℂ)) = ((b.labels ι).r f : ℂ) := by
  simp only [Law.c, Law.r, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Weighting by `link` fixes the slots outside `A` and resamples the remaining ones. -/
lemma c_link (s : b.Labels ι) (A : Finset ι) (f : b.Labels ι → ℂ) :
    (b.labels ι).c (fun z => (b.link A s z : ℂ) * f z) = (b.labels ι).P A f s := by
  have hm : (b.labels ι).c (fun z => (b.link A s z : ℂ)) = 1 := by
    rw [c_ofReal, r_link_one, Complex.ofReal_one]
  have hs (z y : b.Labels ι) : b.same A s (Law.put A z y) ↔ b.same A s z := by
    unfold same
    exact forall_congr' fun i => forall_congr' fun hi => by simp [Law.put, hi]
  have he (z y : b.Labels ι) :
      (b.link A s (Law.put A z y) : ℂ) * f (Law.put A z y) =
        (b.link A s z : ℂ) * f (Law.put A s y) := by
    simp only [link, hs]
    split
    · rename_i hz
      have hput : Law.put A z y = Law.put A s y := by
        funext i
        by_cases hi : i ∈ A
        · simp [Law.put, hi]
        · simp [Law.put, hi, hz i hi]
      rw [hput]
    · simp
  calc
    _ = (b.labels ι).c (fun z => (b.labels ι).c (fun y =>
        (b.link A s (Law.put A z y) : ℂ) * f (Law.put A z y))) :=
      (Law.c_put (fun _ : ι => b.law) A (fun z => (b.link A s z : ℂ) * f z)).symm
    _ = _ := by simp only [he, Law.c_mul, Law.c_mul', hm, one_mul, Law.P]

lemma r_link (s : b.Labels ι) (A : Finset ι) (f : b.Labels ι → ℝ) :
    (b.labels ι).r (fun z => b.link A s z * f z) =
      (b.labels ι).r (fun y => f (Law.put A s y)) := by
  apply Complex.ofReal_injective
  rw [← c_ofReal, ← c_ofReal]
  simpa only [Complex.ofReal_mul, Law.P] using c_link b s A (fun z => (f z : ℂ))

omit [Fintype ι] in
lemma primes_put (s y : b.Labels ι) (A : Finset ι) :
    b.primes (Law.put A s y) A = b.primes y A :=
  image_congr fun _ hi => if_pos hi

omit [Fintype ι] [DecidableEq ι] in
/-- Charging a prime at every occurrence only increases the product over distinct primes. -/
private lemma cardP_le_prod (z : b.Labels ι) (A : Finset ι) (E : Finset b.Pr) :
    (b.cardP (b.primes z A ∩ E) : ℝ) ≤
      ∏ i ∈ A, if z i ∈ E then ((z i).val : ℝ) else 1 := by
  let G (p : b.Pr) : ℕ := if p ∈ E then p.val else 1
  have h : (∏ p ∈ A.image z, G p) ≤ ∏ i ∈ A, G (z i) := by
    refine prod_image_le_of_one_le fun p _ => ?_
    unfold G
    split
    · exact b.prpos p
    · exact le_rfl
  simpa only [G, prod_ite_mem, cardP, primes, Nat.cast_prod, Nat.cast_ite, Nat.cast_one] using
    (Nat.cast_le (α := ℝ)).mpr h

/-- The harmonic weight of each charged prime cancels its value, leaving `1 / L ≤ 1`. -/
private lemma r_charge_le (E : Finset b.Pr) :
    b.law.r (fun p => if p ∈ E then (p.val : ℝ) else 1) ≤ 1 + (E.card : ℝ) := by
  calc
    _ ≤ b.law.r (fun p => 1 + (if p ∈ E then (p.val : ℝ) else 0)) := by
      refine b.law.mono fun p => ?_
      split
      · exact le_add_of_nonneg_left zero_le_one
      · rw [add_zero]
    _ = 1 + ∑ p ∈ E, b.law.w p * p.val := by
      rw [Law.r_add, Law.r_const]
      simp only [Law.r, mul_ite, mul_zero, sum_ite_mem, univ_inter]
    _ ≤ 1 + ∑ _p ∈ E, (1 : ℝ) := by
      refine add_le_add le_rfl (sum_le_sum fun p _ => ?_)
      have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast (b.pr p).ne_zero
      change (p.val : ℝ)⁻¹ / b.L * p.val ≤ 1
      rw [div_mul_eq_mul_div, inv_mul_cancel₀ hp]
      exact div_le_self zero_le_one b.mass
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

theorem r_link_cardP_le (s : b.Labels ι) (A : Finset ι) (E : Finset b.Pr) :
    (b.labels ι).r (fun z => b.link A s z * (b.cardP (b.primes z A ∩ E) : ℝ)) ≤
      (1 + (E.card : ℝ)) ^ A.card := by
  rw [r_link]
  let F (p : b.Pr) := if p ∈ E then (p.val : ℝ) else 1
  calc
    _ ≤ (b.labels ι).r (fun y => ∏ i ∈ A, F (y i)) := by
      refine (b.labels ι).mono fun y => ?_
      rw [primes_put]
      exact cardP_le_prod b y A E
    _ = b.law.r F ^ A.card := by rw [r_prod b A (fun _ => F), prod_const]
    _ ≤ _ := pow_le_pow_left₀ (b.law.nonneg fun p => by split <;> positivity)
      (r_charge_le b E) _

/-- A nonzero pin can only charge primes in `E` at which the residue vanishes. -/
theorem r_link_pin_le (s : b.Labels ι) (A : Finset ι) (E : Finset b.Pr) (x : b.Res) :
    (b.labels ι).r (fun z => b.link A s z * b.pin (b.primes z A ∩ E) x) ≤
      (1 + (Law.zeros (0 : b.Res) E x : ℝ)) ^ A.card := by
  refine le_trans ?_ (r_link_cardP_le b s A (b.hits E x))
  refine (b.labels ι).mono fun z => mul_le_mul_of_nonneg_left ?_ (b.link_nn A s z)
  unfold pin
  split
  · rename_i h
    have he : b.primes z A ∩ b.hits E x = b.primes z A ∩ E := by
      ext p
      simp only [hits, mem_inter, mem_filter]
      exact ⟨fun hp => ⟨hp.1, hp.2.1⟩, fun hp => ⟨hp.1, hp.2, h p (mem_inter.mpr hp)⟩⟩
    rw [he]
  · exact Nat.cast_nonneg _

lemma r_eval (i : ι) (F : b.Pr → ℝ) :
    (b.labels ι).r (fun y => F (y i)) = b.law.r F := by
  simpa only [prod_singleton] using r_prod b {i} (fun _ => F)

private lemma r_mem_le (E : Finset b.Pr) {Y : ℝ} (hY : 0 < Y)
    (hmin : ∀ p ∈ b.P, Y ≤ (p : ℝ)) :
    b.law.r (fun p => if p ∈ E then 1 else 0) ≤ (E.card : ℝ) / Y := by
  simp only [Law.r, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
  calc
    _ ≤ ∑ _p ∈ E, 1 / Y := by
      refine sum_le_sum fun p _ => ?_
      change (p.val : ℝ)⁻¹ / b.L ≤ 1 / Y
      rw [← one_div]
      exact (div_le_self (by positivity) b.mass).trans
        (one_div_le_one_div_of_le hY (hmin _ p.property))
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- Injectivity of the old sample prevents an old changed slot from colliding with an
untouched one. Thus only new labels matching old labels can violate `allowed`. -/
lemma allowed_put (s y : b.Labels ι) (A : Finset ι) (hs : Function.Injective s)
    (hy : ∀ i ∈ A, y i ∉ b.active s) : b.allowed s (Law.put A s y) A := by
  constructor
  · refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, hj⟩ := mem_image.mp hp'
    by_cases h : j ∈ A
    · simp only [Law.put, if_pos h] at hj
      apply hy j h
      rw [hj]
      exact mem_image_of_mem s (mem_univ i)
    · simp only [Law.put, if_neg h] at hj
      rw [hs hj] at h
      exact h hi
  · rw [primes_put]
    refine disjoint_left.mpr fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact hy i hi

/-- Union bound for old/new collisions, with no injectivity restriction on the new sample. -/
theorem collision_le (s : b.Labels ι) (A : Finset ι) {Y : ℝ} (hY : 0 < Y)
    (hmin : ∀ p ∈ b.P, Y ≤ (p : ℝ)) (hs : Function.Injective s) :
    (b.labels ι).r (fun z => if b.allowed s z A then 0 else b.link A s z) ≤
      (Fintype.card ι : ℝ) ^ 2 / Y := by
  let D (z : b.Labels ι) : ℝ := if b.allowed s z A then 0 else 1
  let bad (p : b.Pr) : ℝ := if p ∈ b.active s then 1 else 0
  have hbad (p : b.Pr) : 0 ≤ bad p := by unfold bad; split <;> simp
  calc
    _ = (b.labels ι).r (fun y => D (Law.put A s y)) := by
      rw [← r_link]
      simp only [D, mul_ite, mul_one, mul_zero]
    _ ≤ (b.labels ι).r (fun y => ∑ i ∈ A, bad (y i)) := by
      refine (b.labels ι).mono fun y => ?_
      by_cases h : ∃ i ∈ A, y i ∈ b.active s
      · obtain ⟨i, hi, him⟩ := h
        refine le_trans ?_ (single_le_sum (f := fun j => bad (y j)) (fun j _ => hbad _) hi)
        unfold D bad
        rw [if_pos him]
        split <;> simp
      · have ha := allowed_put b s y A hs (fun i hi him => h ⟨i, hi, him⟩)
        rw [show D (Law.put A s y) = 0 from if_pos ha]
        exact sum_nonneg fun i _ => hbad _
    _ = (A.card : ℝ) * b.law.r bad := by
      rw [Law.r_sum]
      simp only [r_eval b, sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) * (Fintype.card ι / Y) := by
      refine mul_le_mul (Nat.cast_le.mpr (card_le_univ A)) ?_ (b.law.nonneg hbad)
        (Nat.cast_nonneg _)
      have h := r_mem_le b (b.active s) hY hmin
      rw [active, card_image_of_injective _ hs, card_univ] at h
      exact h
    _ = _ := by rw [sq, mul_div_assoc]

end E821.Band.Links
