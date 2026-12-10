import Submission.Graph.Basic

/-!
# Finite independent sampling for simultaneous witnesses

The sample space is the set of colorings of a finite host. `colorMass` is the
product of the one-site masses. `expMoment` computes the exact binomial
exponential moment of a color count on a fixed witness. `exists_coloring` is
a signed Chernoff/union bound: either tail can be requested for each witness,
and the output is a coloring of the original, possibly infinite, ground type.
-/

namespace CyclePartition.Sample

open Finset Real

section Product

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Product probability of an assignment for one-site weights `w`. -/
noncomputable def colorMass (w : κ → ℝ) (c : ι → κ) : ℝ := ∏ x, w (c x)

omit [DecidableEq κ] in
theorem sum_colorMass (w : κ → ℝ) (hw : ∑ j, w j = 1) :
    ∑ c : ι → κ, colorMass w c = 1 := by
  classical
  rw [show (∑ c : ι → κ, colorMass w c) = ∏ _x : ι, ∑ j, w j from
    (Fintype.prod_sum fun (_ : ι) j => w j).symm]
  simp [hw]

/-- Exact exponential moment; there is no sign restriction on `t`. -/
theorem expMoment (w : κ → ℝ) (hw : ∑ j, w j = 1) (A : Finset ι) (j : κ) (t : ℝ) :
    ∑ c : ι → κ, colorMass w c * exp (t * (A.filter (fun x => c x = j)).card) =
      (1 + w j * (exp t - 1)) ^ A.card := by
  classical
  let g := fun (x : ι) (z : κ) => if x ∈ A ∧ z = j then exp t else 1
  have hg (c : ι → κ) : exp (t * (A.filter (fun x => c x = j)).card) = ∏ x, g x (c x) := by
    rw [mul_comm, exp_nat_mul]
    change _ = ∏ x : ι, if x ∈ A ∧ c x = j then exp t else 1
    rw [← prod_filter, prod_const]
    congr 2
    ext x
    simp
  have hs (x : ι) : ∑ z, w z * g x z = if x ∈ A then 1 + w j * (exp t - 1) else 1 := by
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      calc ∑ z, w z * g x z = ∑ z, (w z + if z = j then w z * (exp t - 1) else 0) := by
             apply sum_congr rfl
             intro z _
             by_cases hz : z = j <;> simp [g, hx, hz]
             ring
           _ = _ := by simp [sum_add_distrib, hw]
    · simp [g, hx, hw]
  simp_rw [hg, colorMass, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x z => w z * g x z)]
  simp_rw [hs]
  rw [← prod_filter, prod_const]
  simp

/-- In exponential rather than binomial form, convenient when the witness size
is known only up to an inequality. -/
theorem expMoment_le (w : κ → ℝ) (w0 : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1)
    (A : Finset ι) (j : κ) (t u : ℝ) :
    ∑ c : ι → κ, colorMass w c * exp (t * (A.filter (fun x => c x = j)).card - u) ≤
      exp (A.card * w j * (exp t - 1) - u) := by
  classical
  have hj : w j ≤ 1 := hw ▸ single_le_sum (s := univ) (fun z _ => w0 z) (mem_univ j)
  have h0 : 0 ≤ 1 + w j * (exp t - 1) := by nlinarith [mul_nonneg (w0 j) (exp_pos t).le]
  simp_rw [exp_sub, ← mul_div_assoc]
  rw [← sum_div, expMoment w hw]
  apply div_le_div_of_nonneg_right _ (exp_pos u).le
  rw [mul_assoc, exp_nat_mul]
  exact pow_le_pow_left₀ h0 (by linarith [add_one_le_exp (w j * (exp t - 1))]) _

/-- Finite Chernoff inequality. Its left side is the product mass of a bad
set of assignments, for an arbitrary signed tilt. -/
theorem tailMass_le (w : κ → ℝ) (w0 : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1)
    (A : Finset ι) (j : κ) (t u : ℝ) :
    ∑ c ∈ (univ.filter fun c : ι → κ => u ≤ t * (A.filter (fun x => c x = j)).card),
        colorMass w c ≤ exp (A.card * w j * (exp t - 1) - u) := by
  classical
  apply le_trans _ (expMoment_le w w0 hw A j t u)
  let B := univ.filter fun c : ι → κ => u ≤ t * (A.filter (fun x => c x = j)).card
  have h0 (c : ι → κ) : 0 ≤ colorMass w c := prod_nonneg fun x _ => w0 (c x)
  calc ∑ c ∈ B, colorMass w c ≤ ∑ c ∈ B, colorMass w c *
           exp (t * (A.filter (fun x => c x = j)).card - u) := by
         exact sum_le_sum fun c hc => le_mul_of_one_le_right (h0 c)
           (one_le_exp (sub_nonneg.mpr (mem_filter.mp hc).2))
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ =>
         mul_nonneg (h0 c) (exp_pos _).le

/-- One assignment makes all the signed counts strictly less than the stated
bounds if the sum of the exponential tail bounds is less than one. -/
theorem exists_coloring_fintype {η : Type*} (I : Finset η) (A : η → Finset ι)
    (j : η → κ) (w : κ → ℝ) (w0 : ∀ z, 0 ≤ w z) (hw : ∑ z, w z = 1)
    (t u : η → ℝ)
    (budget : ∑ i ∈ I, exp ((A i).card * w (j i) * (exp (t i) - 1) - u i) < 1) :
    ∃ c : ι → κ, ∀ i ∈ I, t i * ((A i).filter (fun x => c x = j i)).card < u i := by
  classical
  let cost := fun (c : ι → κ) i => exp (t i * ((A i).filter (fun x => c x = j i)).card - u i)
  have htot : (∑ c : ι → κ, colorMass w c * ∑ i ∈ I, cost c i) < 1 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact (sum_le_sum fun i _ => expMoment_le w w0 hw (A i) (j i) (t i) (u i)).trans_lt budget
  by_contra! h
  have hbad (c : ι → κ) : 1 ≤ ∑ i ∈ I, cost c i := by
    obtain ⟨i, hi, hb⟩ := h c
    exact (one_le_exp (sub_nonneg.mpr hb)).trans (single_le_sum (f := cost c) (fun i _ => (exp_pos _).le) hi)
  apply htot.not_ge
  calc 1 = ∑ c : ι → κ, colorMass w c := (sum_colorMass w hw).symm
       _ ≤ _ := sum_le_sum fun c _ => le_mul_of_one_le_right (prod_nonneg fun x _ => w0 (c x)) (hbad c)

end Product

/-- Finset-host version. Witnesses need not be distinct or disjoint. A positive
`tilt` controls an upper tail, a negative `tilt` a lower tail. -/
theorem exists_coloring {α η κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (H : Finset α) (I : Finset η) (A : η → Finset α) (hA : ∀ i ∈ I, A i ⊆ H)
    (j : η → κ) (w : κ → ℝ) (w0 : ∀ z, 0 ≤ w z) (hw : ∑ z, w z = 1)
    (tilt bound : η → ℝ)
    (budget : ∑ i ∈ I, exp ((A i).card * w (j i) * (exp (tilt i) - 1) - bound i) < 1) :
    ∃ c : α → κ, ∀ i ∈ I, tilt i * ((A i).filter (fun x => c x = j i)).card < bound i := by
  classical
  let A' := fun i => (A i).subtype (· ∈ H)
  have ha' {i} (hi : i ∈ I) : (A' i).card = (A i).card := by
    rw [card_subtype, filter_true_of_mem (hA i hi)]
  obtain ⟨c, hc⟩ := exists_coloring_fintype I A' j w w0 hw tilt bound (by
    convert budget using 1
    exact sum_congr rfl fun i hi => by rw [ha' hi])
  let c' := fun x => if hx : x ∈ H then c ⟨x,hx⟩ else Classical.choice ‹Nonempty κ›
  refine ⟨c', fun i hi => ?_⟩
  have heq : ((A' i).filter fun x => c x = j i) =
      (((A i).filter fun x => c' x = j i).subtype (· ∈ H)) := by
    ext x
    simp [A', c', x.property]
  have hsub : ∀ x ∈ (A i).filter (fun x => c' x = j i), x ∈ H :=
    fun x hx => hA i hi (mem_filter.mp hx).1
  simpa only [heq, card_subtype, filter_true_of_mem hsub] using hc i hi

/-- Independently retain each member of `H` with probability `p`.
This is the two-color specialization of `exists_coloring`. -/
theorem exists_subset {α η : Type*} [DecidableEq α]
    (H : Finset α) (I : Finset η) (A : η → Finset α) (hA : ∀ i ∈ I, A i ⊆ H)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (tilt bound : η → ℝ)
    (budget : ∑ i ∈ I, exp ((A i).card * p * (exp (tilt i) - 1) - bound i) < 1) :
    ∃ R ⊆ H, ∀ i ∈ I, tilt i * ((A i ∩ R).card : ℝ) < bound i := by
  classical
  let w : Bool → ℝ := fun b => if b then p else 1 - p
  obtain ⟨c, hc⟩ := exists_coloring H I A hA (fun _ => true) w
    (fun b => by cases b <;> simp [w, hp0, hp1]) (by simp [w])
    tilt bound budget
  refine ⟨H.filter (fun x => c x = true), filter_subset .., fun i hi => ?_⟩
  have heq : A i ∩ H.filter (fun x => c x = true) = (A i).filter (fun x => c x = true) := by
    ext x
    simp only [mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hA i hi h.1, h.2⟩⟩
  simpa only [heq] using hc i hi

/-- The cost exponent of asking for at most a quarter of the mean as a lower
threshold, using tilt `-1`. -/
theorem lowerExponent_le {m p l : ℝ} (hmp : 0 ≤ m * p) (hl : l ≤ m * p / 4) :
    m * p * (exp (-1) - 1) - (-l) ≤ -(m * p) / 4 := by
  linarith only [mul_le_mul_of_nonneg_left exp_neg_one_lt_half.le hmp, hl]

/-- Simultaneous lower counts on `A` and upper counts on `B`. `t > 0` is a
free parameter for the upper bounds; the lower bounds may be any numbers at
most a quarter of their respective means. -/
theorem exists_sandwich {α ι η : Type*} [DecidableEq α]
    (H : Finset α) (I : Finset ι) (J : Finset η) (A : ι → Finset α) (B : η → Finset α)
    (hA : ∀ i ∈ I, A i ⊆ H) (hB : ∀ j ∈ J, B j ⊆ H)
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) (lo : ι → ℝ) (hi : η → ℝ)
    (hlo : ∀ i ∈ I, lo i ≤ (A i).card * p / 4)
    (budget : (∑ i ∈ I, exp (-((A i).card * p) / 4)) +
        (∑ j ∈ J, exp ((B j).card * p * exp t - t * hi j)) < 1) :
    ∃ R ⊆ H, (∀ i ∈ I, lo i ≤ ((A i ∩ R).card : ℝ)) ∧
      ∀ j ∈ J, ((B j ∩ R).card : ℝ) ≤ hi j := by
  classical
  let T : ι ⊕ η → ℝ := Sum.elim (fun _ => -1) (fun _ => t)
  let V : ι ⊕ η → ℝ := Sum.elim (fun i => -lo i) (fun j => t * hi j)
  obtain ⟨R, hR, h⟩ := exists_subset H (I.disjSum J) (Sum.elim A B)
    (fun k hk => by cases k with
                    | inl i => exact hA i (inl_mem_disjSum.mp hk)
                    | inr j => exact hB j (inr_mem_disjSum.mp hk)) hp0 hp1 T V (by
      rw [sum_disjSum]
      apply lt_of_le_of_lt _ budget
      apply add_le_add <;> apply sum_le_sum
      · intro i h
        exact exp_le_exp.mpr (lowerExponent_le (mul_nonneg (Nat.cast_nonneg _) hp0) (hlo i h))
      · intro j _
        exact exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left
          (sub_le_self _ zero_le_one) (mul_nonneg (Nat.cast_nonneg _) hp0)) _))
  refine ⟨R, hR, ?_, ?_⟩
  · intro i hI
    have hh := h (Sum.inl i) (inl_mem_disjSum.mpr hI)
    change -1 * ((A i ∩ R).card : ℝ) < - lo i at hh
    linarith
  · intro j hJ
    exact ((mul_lt_mul_iff_right₀ ht).mp (h (Sum.inr j) (inr_mem_disjSum.mpr hJ))).le

end CyclePartition.Sample
