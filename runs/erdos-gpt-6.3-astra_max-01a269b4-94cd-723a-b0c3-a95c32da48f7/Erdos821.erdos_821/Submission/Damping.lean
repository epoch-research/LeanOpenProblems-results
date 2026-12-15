import Submission.Proj

/-!
# Damping in a product law

Multiplication by one half at each distinguished coordinate value preserves both
exponential degree weights and a small exponential weight for the number of hits
in the support of a Hoeffding component, up to a factor exponential in the sum
of the hit probabilities.
-/

noncomputable section
namespace E821.Law
open Finset
open scoped ComplexConjugate

section OneSlot
variable {α : Type} [Fintype α] (p : Law α)

/-- The squared norm of the constant part plus the weighted squared norm of
its mean-zero complement. -/
private def slotEnergy (t : ℝ) (v : α → ℝ) (f : α → ℂ) : ℝ :=
  ‖p.c f‖ ^ 2 + t * p.r (fun a => v a * ‖f a - p.c f‖ ^ 2)

private lemma ms_centered (f : α → ℂ) :
    p.ms (fun a => f a - p.c f) = p.ms f - ‖p.c f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← dot_self, ← dot_self, Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [dot, map_sub, sub_mul, mul_sub, c_sub, c_mul', c_conj, c_mul, c_const]
  ring

private lemma slotEnergy_one (t : ℝ) (f : α → ℂ) :
    slotEnergy p t (fun _ => 1) f = t * p.ms f + (1 - t) * ‖p.c f‖ ^ 2 := by
  simp only [slotEnergy, one_mul]
  change ‖p.c f‖ ^ 2 + t * p.ms (fun a => f a - p.c f) = _
  rw [ms_centered]
  ring

variable [DecidableEq α]

private def halfAt (z a : α) : ℂ := if a = z then 2⁻¹ else 1
private def bump (z a : α) : ℝ := if a = z then 9 / 8 else 1

private lemma c_halfAt (z : α) (f : α → ℂ) :
    p.c (fun a => halfAt z a * f a) = p.c f - (p.w z : ℂ) * (2⁻¹ * f z) := by
  have h (a : α) : halfAt z a * f a = f a - if a = z then 2⁻¹ * f a else 0 := by
    by_cases ha : a = z <;> simp [halfAt, ha]
    ring
  simp only [h, c, mul_sub, sum_sub_distrib, mul_ite, mul_zero, Fintype.sum_ite_eq']

private lemma ms_halfAt (z : α) (f : α → ℂ) :
    p.ms (fun a => halfAt z a * f a) = p.ms f - p.w z * (3 / 4 * ‖f z‖ ^ 2) := by
  have h (a : α) : ‖halfAt z a * f a‖ ^ 2 =
      ‖f a‖ ^ 2 - if a = z then 3 / 4 * ‖f a‖ ^ 2 else 0 := by
    by_cases ha : a = z <;> simp [halfAt, ha]
    ring
  simp only [ms, r, h, mul_sub, sum_sub_distrib, mul_ite, mul_zero, Fintype.sum_ite_eq']

private lemma slotEnergy_bump (t : ℝ) (z : α) (f : α → ℂ) :
    slotEnergy p t (bump z) f = t * p.ms f + (1 - t) * ‖p.c f‖ ^ 2 +
      t * (p.w z / 8 * ‖f z - p.c f‖ ^ 2) := by
  have h (a : α) (b : ℝ) : bump z a * b = b + if a = z then b / 8 else 0 := by
    by_cases ha : a = z <;> simp [bump, ha]
    ring
  simp only [slotEnergy, h, r_add]
  change ‖p.c f‖ ^ 2 + t * (p.ms (fun a => f a - p.c f) + _) = _
  rw [ms_centered]
  simp only [r, mul_ite, mul_zero, Fintype.sum_ite_eq']
  ring

omit [DecidableEq α] in
/-- Young's inequality for the change in the squared norm of the mean. -/
private lemma mean_change (z : α) (f g : α → ℂ)
    (hc : p.c g = p.c f - (p.w z : ℂ) * (2⁻¹ * f z)) (hg : ‖p.c g‖ ^ 2 ≤ p.ms f) :
    |‖p.c g‖ ^ 2 - ‖p.c f‖ ^ 2| ≤ p.w z * (‖f z‖ ^ 2 / 4 + p.ms f) := by
  have hd : ‖p.c g - p.c f‖ = p.w z * (2⁻¹ * ‖f z‖) := by
    rw [hc, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul, norm_mul, norm_inv,
      Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.pos z)]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ (‖p.c g‖ + ‖p.c f‖) * (p.w z * (2⁻¹ * ‖f z‖)) :=
      mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans_eq hd) (by positivity)
    _ = p.w z * ((‖p.c g‖ + ‖p.c f‖) * ‖f z‖ / 2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (p.pos z)
      nlinarith only [p.cs f, hg, sq_nonneg (‖p.c g‖ - ‖p.c f‖),
        sq_nonneg (‖f z‖ - (‖p.c g‖ + ‖p.c f‖))]

/-- The loss of `3/4` of the squared mass at the distinguished point pays for
both the change of mean and the extra weight on the centered part. -/
private lemma slot_arith {t m n d a b v : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 2)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (ha : 0 ≤ a) (han : a ≤ n)
    (hc : |b - a| ≤ m * (d / 4 + n)) (hv : v ≤ d / 2 + 2 * n) :
    t * (n - m * (3 / 4 * d)) + (1 - t) * b + t * (m / 8 * v) ≤
      Real.exp (10 * m) * (t * n + (1 - t) * a) := by
  have ht0 : 0 ≤ t := by linarith
  have hc' : (1 - t) * (b - a) ≤ t * (m * (d / 4 + n)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith)) hc (abs_nonneg _) ht0
  have hbase : t * n ≤ 2 * (t * n + (1 - t) * a) := by
    nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr han), mul_nonneg (sub_nonneg.mpr ht') ha]
  have hb : 0 ≤ t * n + (1 - t) * a := by
    linarith only [hbase, mul_nonneg ht0 (ha.trans han)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hb)
  linarith only [hc', mul_le_mul_of_nonneg_left hv (show 0 ≤ t * (m / 8) by positivity),
    mul_le_mul_of_nonneg_left hbase hm, mul_nonneg hm hb, mul_nonneg (mul_nonneg ht0 hm) hd]

private lemma slotEnergy_halfAt (z : α) (f : α → ℂ) {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 2) :
    slotEnergy p t (bump z) (fun a => halfAt z a * f a) ≤
      Real.exp (10 * p.w z) * slotEnergy p t (fun _ => 1) f := by
  let g (a : α) := halfAt z a * f a
  have hm : p.ms g = p.ms f - p.w z * (3 / 4 * ‖f z‖ ^ 2) := ms_halfAt p z f
  have hg : ‖p.c g‖ ^ 2 ≤ p.ms f := by
    refine (p.cs g).trans ?_
    rw [hm]
    exact sub_le_self _ (mul_nonneg (p.pos z) (by positivity))
  have hv : ‖g z - p.c g‖ ^ 2 ≤ ‖f z‖ ^ 2 / 2 + 2 * p.ms f := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    have h : ‖g z‖ = ‖f z‖ / 2 := by simp [g, halfAt, div_eq_inv_mul]
    rw [h]
    nlinarith only [hg, sq_nonneg (‖f z‖ / 2 - ‖p.c g‖)]
  rw [slotEnergy_one, slotEnergy_bump, ms_halfAt]
  exact slot_arith ht ht' (p.pos z) (sq_nonneg _) (sq_nonneg _) (p.cs f)
    (mean_change p z f g (c_halfAt p z f) hg) hv

end OneSlot

variable {ι : Type} {X : ι → Type}

section Factors
variable [∀ i, DecidableEq (X i)] (z : ∀ i, X i)

/-- The number of coordinates in `S` at their distinguished value. -/
def zeros (S : Finset ι) (x : ∀ i, X i) : ℕ := #(S.filter fun i => x i = z i)

/-- Halve the function once for each hit of a distinguished value. -/
def damp [Fintype ι] (f : (∀ i, X i) → ℂ) (x : ∀ i, X i) : ℂ :=
  (2 : ℂ) ^ (-(zeros z univ x : ℤ)) * f x

def dampOn (S : Finset ι) (f : (∀ i, X i) → ℂ) (x : ∀ i, X i) : ℂ :=
  (2 : ℂ) ^ (-(zeros z S x : ℤ)) * f x

private def dampAt (i : ι) (f : (∀ i, X i) → ℂ) (x : ∀ i, X i) : ℂ :=
  halfAt (z i) (x i) * f x

@[simp] lemma zeros_empty (x : ∀ i, X i) : zeros z ∅ x = 0 := by simp [zeros]

variable [DecidableEq ι] {i : ι} {S : Finset ι}

lemma zeros_insert (hi : i ∉ S) (x : ∀ i, X i) :
    zeros z (insert i S) x = zeros z S x + if x i = z i then 1 else 0 := by
  rw [zeros, zeros, filter_insert]
  split
  · exact card_insert_of_notMem (notMem_mono (filter_subset _ _) hi)
  · rw [add_zero]

lemma zeros_update (hi : i ∉ S) (x : ∀ i, X i) (a : X i) :
    zeros z S (Function.update x i a) = zeros z S x := by
  apply congrArg Finset.card
  refine filter_congr fun j hj => ?_
  rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

private lemma dampOn_insert (hi : i ∉ S) (f : (∀ i, X i) → ℂ) :
    dampOn z (insert i S) f = dampAt z i (dampOn z S f) := by
  funext x
  simp only [dampOn, dampAt, zpow_neg, zpow_natCast, zeros_insert z hi, halfAt]
  split <;> simp [pow_succ, mul_assoc]

private lemma bump_insert (hi : i ∉ S) (x : ∀ i, X i) :
    (9 / 8 : ℝ) ^ zeros z (insert i S) x = (9 / 8 : ℝ) ^ zeros z S x * bump (z i) (x i) := by
  rw [zeros_insert z hi, pow_add, bump]
  split <;> simp

end Factors

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] (q : ∀ i, Law (X i))

section Coordinate

/-- A single coordinate under the product law has its given law. -/
private lemma r_marginal (i : ι) (F : X i → ℝ) :
    (pi q).r (fun x => F (x i)) = (q i).r F := by
  let G (j : ι) (a : X j) : ℝ := if h : j = i then F (h ▸ a) else 1
  have h (x : ∀ j, X j) : ∏ j, G j (x j) = F (x i) := by
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · simp [G]
    · intro j _ hji
      simp [G, hji]
  calc
    _ = ∑ x : (∀ j, X j), ∏ j, (q j).w (x j) * G j (x j) := by
      simp only [prod_mul_distrib, h, r, pi]
    _ = _ := by
      rw [← Fintype.prod_sum (fun j a => (q j).w a * G j a),
        prod_eq_single_of_mem i (mem_univ _)]
      · simp [G, r]
      · intro j _ hji
        simp [G, hji, (q j).one]

private lemma c_marginal (i : ι) (f : X i → ℂ) :
    (pi q).c (fun x => f (x i)) = (q i).c f := by
  apply Complex.ext
  · simpa only [r, c, Complex.re_sum, Complex.re_ofReal_mul] using
      r_marginal q i (fun a => (f a).re)
  · simpa only [r, c, Complex.im_sum, Complex.im_ofReal_mul] using
      r_marginal q i (fun a => (f a).im)

omit [Fintype ι] [∀ i, Fintype (X i)] in
private lemma put_singleton_eq_update (i : ι) (x y : ∀ i, X i) :
    put {i} x y = Function.update x i (y i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [put]
  · simp [put, h]

private lemma r_update (i : ι) (F : (∀ i, X i) → ℝ) :
    (pi q).r (fun x => (q i).r (fun a => F (Function.update x i a))) = (pi q).r F := by
  refine Eq.trans ?_ (r_put q {i} F)
  congr 1
  funext x
  simp only [put_singleton_eq_update]
  exact (r_marginal q i (fun a => F (Function.update x i a))).symm

private lemma P_singleton_apply (i : ι) (f : (∀ i, X i) → ℂ) (x : ∀ i, X i) :
    (pi q).P {i} f x = (q i).c (fun a => f (Function.update x i a)) := by
  simp only [P, put_singleton_eq_update]
  exact c_marginal q i (fun a => f (Function.update x i a))

/-- Integrating the one-slot energy gives the weighted costs of the projection
onto constants in that slot and its complementary projection. -/
private lemma pair_r (i : ι) (t : ℝ) (w : (∀ i, X i) → ℝ)
    (hw : ∀ x a, w (Function.update x i a) = w x) (v : X i → ℝ) (f : (∀ i, X i) → ℂ) :
    (pi q).r (fun x => w x * ‖(pi q).P {i} f x‖ ^ 2) +
      t * (pi q).r (fun x => w x * v (x i) * ‖(f - (pi q).P {i} f) x‖ ^ 2) =
    (pi q).r (fun x => w x * slotEnergy (q i) t v (fun a => f (Function.update x i a))) := by
  rw [← r_mul, ← r_add, ← r_update q i]
  congr 1
  funext x
  simp only [Pi.sub_apply, hw, P_singleton_apply, Function.update_idem, Function.update_self,
    slotEnergy, mul_assoc, r_add, r_const, r_mul]
  ring

/-- Before deciding whether `i` is excited, the two components have a common
alternating projection involving only other coordinates. -/
private lemma part_pair_r {i : ι} {E : Finset ι} (hi : i ∉ E) (t : ℝ) (w : (∀ i, X i) → ℝ)
    (hw : ∀ x a, w (Function.update x i a) = w x) (v : X i → ℝ) (f : (∀ i, X i) → ℂ) :
    (pi q).r (fun x => w x * ‖(pi q).part E f x‖ ^ 2) +
      t * (pi q).r (fun x => w x * v (x i) * ‖(pi q).part (insert i E) f x‖ ^ 2) =
    (pi q).r (fun x => w x * slotEnergy (q i) t v
      (fun a => (pi q).altP E (insert i E)ᶜ f (Function.update x i a))) := by
  have h : insert i (insert i E)ᶜ = Eᶜ := by
    rw [compl_insert, insert_erase (mem_compl.mpr hi)]
  rw [← pair_r q i t w hw v, P_altP, singleton_union, ← altP_insert _ hi, h, part, part]

end Coordinate

variable [∀ i, DecidableEq (X i)] (z : ∀ i, X i)

/-- The common projection commutes with damping in `i`. -/
private lemma altP_dampAt {i : ι} {E : Finset ι} (hi : i ∉ E)
    (f : (∀ i, X i) → ℂ) (x : ∀ i, X i) :
    (pi q).altP E (insert i E)ᶜ (dampAt z i f) x =
      halfAt (z i) (x i) * (pi q).altP E (insert i E)ᶜ f x := by
  rw [altP_apply, altP_apply, mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hj : i ∉ (insert i E)ᶜ ∪ J := by simp [notMem_mono (mem_powerset.mp hJ) hi]
  have hp (y : ∀ i, X i) : put ((insert i E)ᶜ ∪ J) x y i = x i := if_neg hj
  simp only [P, dampAt, hp, c_mul]
  rw [mul_left_comm]

/-- One step, for a pair `E`, `insert i E` and any nonnegative weight `w`
independent of the slot being damped. -/
private lemma dampAt_pair_le {i : ι} {E : Finset ι} (hi : i ∉ E)
    {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 2) (w : (∀ i, X i) → ℝ)
    (hw : ∀ x a, w (Function.update x i a) = w x) (hw' : ∀ x, 0 ≤ w x)
    (f : (∀ i, X i) → ℂ) :
    (pi q).r (fun x => w x * ‖(pi q).part E (dampAt z i f) x‖ ^ 2) +
      t * (pi q).r (fun x => w x * bump (z i) (x i) *
        ‖(pi q).part (insert i E) (dampAt z i f) x‖ ^ 2) ≤
    Real.exp (10 * (q i).w (z i)) *
      ((pi q).r (fun x => w x * ‖(pi q).part E f x‖ ^ 2) +
        t * (pi q).r (fun x => w x * ‖(pi q).part (insert i E) f x‖ ^ 2)) := by
  have h := part_pair_r q hi t w hw (fun _ => 1) f
  simp only [mul_one] at h
  rw [h, part_pair_r q hi t w hw (bump (z i)), ← r_mul]
  refine (pi q).mono fun x => ?_
  rw [mul_left_comm (Real.exp _) (w x)]
  apply mul_le_mul_of_nonneg_left _ (hw' x)
  simp only [altP_dampAt q z hi, Function.update_self]
  exact slotEnergy_halfAt (q i) (z i)
    (fun a => (pi q).altP E (insert i E)ᶜ f (Function.update x i a)) ht ht'

/-- Charge the full degree weight throughout, but count hits only on slots
already damped. -/
def term (t : ℝ) (S : Finset ι) (f : (∀ i, X i) → ℂ) (E : Finset ι) : ℝ :=
  t ^ E.card * (pi q).r
    (fun x => (9 / 8 : ℝ) ^ zeros z (S ∩ E) x * ‖(pi q).part E f x‖ ^ 2)

private lemma term_pair_le {i : ι} {S E : Finset ι} (hiS : i ∉ S) (hiE : i ∉ E)
    {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 2) (f : (∀ i, X i) → ℂ) :
    term q z t (insert i S) (dampAt z i f) E +
      term q z t (insert i S) (dampAt z i f) (insert i E) ≤
    Real.exp (10 * (q i).w (z i)) * (term q z t S f E + term q z t S f (insert i E)) := by
  have hi : i ∉ S ∩ E := notMem_mono inter_subset_left hiS
  simp only [term, card_insert_of_notMem hiE, pow_succ, insert_inter_of_notMem hiE,
    inter_insert_of_notMem hiS, ← insert_inter_distrib, bump_insert z hi,
    mul_assoc (t ^ E.card) t, ← mul_add]
  rw [mul_left_comm (Real.exp _) (t ^ E.card)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith : 0 ≤ t) _)
  exact dampAt_pair_le q z hiE ht ht' (fun x => (9 / 8 : ℝ) ^ zeros z (S ∩ E) x)
    (fun x a => by rw [zeros_update z hi]) (fun _ => by positivity) f

private lemma sum_pairs (i : ι) (g : Finset ι → ℝ) :
    ∑ E : Finset ι, g E = ∑ E ∈ (univ.erase i).powerset, (g E + g (insert i E)) := by
  rw [sum_add_distrib, ← sum_powerset_insert (notMem_erase i univ), insert_erase (mem_univ _),
    powerset_univ]

private lemma sum_term_step {i : ι} {S : Finset ι} (hi : i ∉ S)
    {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 2) (f : (∀ i, X i) → ℂ) :
    ∑ E : Finset ι, term q z t (insert i S) (dampAt z i f) E ≤
      Real.exp (10 * (q i).w (z i)) * ∑ E : Finset ι, term q z t S f E := by
  rw [sum_pairs i, sum_pairs i (term q z t S f), mul_sum]
  refine sum_le_sum fun E hE => ?_
  exact term_pair_le q z hi (notMem_mono (mem_powerset.mp hE) (notMem_erase _ _)) ht ht' f

lemma dampOn_weighted_le (S : Finset ι) (f : (∀ i, X i) → ℂ)
    {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 2) :
    ∑ E : Finset ι, term q z t S (dampOn z S f) E ≤
      Real.exp (10 * ∑ i ∈ S, (q i).w (z i)) *
        ∑ E : Finset ι, t ^ E.card * (pi q).ms ((pi q).part E f) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : dampOn z ∅ f = f := by funext x; simp [dampOn]
    simp [term, h, ms]
  | @insert i S hi ih =>
    rw [dampOn_insert z hi]
    refine (sum_term_step q z hi ht ht' (dampOn z S f)).trans ?_
    rw [sum_insert hi, mul_add, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

/-- Joint degree and zero-count estimate for the damped Hoeffding components. -/
theorem sum_part_damp_weighted (f : (∀ i, X i) → ℂ) {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 2) :
    ∑ E : Finset ι, t ^ E.card * (pi q).r
      (fun x => (9 / 8 : ℝ) ^ zeros z E x * ‖(pi q).part E (damp z f) x‖ ^ 2) ≤
      Real.exp (10 * ∑ i, (q i).w (z i)) *
        ∑ E : Finset ι, t ^ E.card * (pi q).ms ((pi q).part E f) := by
  simpa only [term, univ_inter, show dampOn z univ f = damp z f from rfl] using
    dampOn_weighted_le q z univ f ht ht'

/-- A small exponential moment of the number of hits among excited coordinates. -/
theorem sum_part_damp_zeros (f : (∀ i, X i) → ℂ) :
    ∑ E : Finset ι, (pi q).r
      (fun x => (9 / 8 : ℝ) ^ zeros z E x * ‖(pi q).part E (damp z f) x‖ ^ 2) ≤
      Real.exp (10 * ∑ i, (q i).w (z i)) * (pi q).ms f := by
  simpa only [one_pow, one_mul, sum_ms_part] using
    sum_part_damp_weighted q z f (t := 1) (by norm_num) (by norm_num)

/-- Damping is bounded for exponential degree weights, in particular for both
`t = 2` and `t = 1/2`. -/
theorem sum_part_damp_degree (f : (∀ i, X i) → ℂ) {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 2) :
    ∑ E : Finset ι, t ^ E.card * (pi q).ms ((pi q).part E (damp z f)) ≤
      Real.exp (10 * ∑ i, (q i).w (z i)) *
        ∑ E : Finset ι, t ^ E.card * (pi q).ms ((pi q).part E f) := by
  refine le_trans ?_ (sum_part_damp_weighted q z f ht ht')
  refine sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
  exact (pi q).mono fun x => le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))

end E821.Law
