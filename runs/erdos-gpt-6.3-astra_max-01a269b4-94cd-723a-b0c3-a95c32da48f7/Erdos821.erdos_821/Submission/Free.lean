import Submission.Graph

/-! Lifting the uniform label bound to free correlations in residue space. -/

noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate

variable (b : Band)

/-- Fourier coefficients for the uniform law on the whole residue group. -/
private def residueCoeff (f : b.Res → ℂ) (χ : AddChar b.Res ℂ) := b.q.dot χ f

private lemma residue_inversion (f : b.Res → ℂ) (y : b.Res) :
    ∑ χ : AddChar b.Res ℂ, χ y * b.residueCoeff f χ = f y := by
  simp only [residueCoeff, Law.dot, ← Law.c_mul, ← Law.c_sum, ← mul_assoc,
    ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sum_mul, ← sub_eq_add_neg,
    AddChar.sum_apply_eq_ite, sub_eq_zero, b.q_card]
  simp [Law.c, b.q_w, ite_mul, mul_ite, (b.cardP_pos _).ne']

/-- Translation is diagonal in the character basis. -/
private lemma free_fourier (δ : b.Res) (f g : b.Res → ℂ) :
    b.free δ f g = ∑ χ : AddChar b.Res ℂ,
      χ δ * (conj (b.residueCoeff f χ) * b.residueCoeff g χ) := by
  conv_lhs => simp only [free, ← b.residue_inversion g, mul_sum, Law.c_sum]
  refine sum_congr rfl fun χ _ => ?_
  change _ = χ δ * (conj (b.q.c fun x => conj (χ x) * f x) * b.residueCoeff g χ)
  rw [← Law.c_conj, ← Law.c_mul', ← Law.c_mul]
  congr 1
  funext x
  rw [AddChar.map_add_eq_mul, map_mul, starRingEnd_self_apply]
  ac_rfl

private lemma residue_parseval (f : b.Res → ℂ) :
    ∑ χ, ‖b.residueCoeff f χ‖ ^ 2 = b.q.ms f := by
  apply Complex.ofReal_injective
  rw [← Law.dot_self]
  simpa only [free, Law.dot, add_zero, AddChar.map_zero_eq_one, one_mul,
    Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow] using (b.free_fourier 0 f f).symm

/-- On integer translations, only the value of the character at `1` matters. -/
private def charFreq (χ : AddChar b.Res ℂ) : ℝ := (χ 1).arg / (2 * Real.pi)

private lemma char_nat (χ : AddChar b.Res ℂ) (d : ℕ) :
    χ (d : b.Res) = e (b.charFreq χ * d) := by
  have he : e (b.charFreq χ) = χ 1 := by
    rw [e, Real.fourierChar_apply, charFreq, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    simpa only [χ.norm_apply, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (χ 1)
  rw [mul_comm, e_nat_mul, he, ← AddChar.map_nsmul_eq_pow, nsmul_one]

/-- Translation preserves the orthogonality of distinct projection supports. -/
private lemma free_parts (δ : b.Res) (f g : b.Res → ℂ) :
    b.free δ f g = ∑ E, b.free δ (b.q.part E f) (b.q.part E g) := by
  calc
    _ = ∑ E, ∑ D, b.free δ (b.q.part E f) (b.q.part D g) := by
      conv_lhs => rw [b.q.eq_sum_part f, b.q.eq_sum_part g]
      simp only [free, Finset.sum_apply, map_sum, sum_mul, Law.c_sum]
      simp only [mul_sum, Law.c_sum]
    _ = _ := by
      refine sum_congr rfl fun E hE => ?_
      rw [sum_eq_single_of_mem E hE]
      exact fun D _ hD => Pins.free_part_eq_zero b δ f g hD.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def profileCoeff (l : ℕ) (f : b.Labels ι → b.Res → ℂ) (E : Finset b.Pr)
    (χ : AddChar b.Res ℂ) (s : b.Labels ι) := b.residueCoeff (b.profile l f s E) χ

private lemma profileCoeff_bad (l : ℕ) (f : b.Labels ι → b.Res → ℂ) (E : Finset b.Pr)
    (χ : AddChar b.Res ℂ) (s : b.Labels ι) (hs : ¬ b.generic l s) :
    b.profileCoeff l f E χ s = 0 := by
  simp [profileCoeff, residueCoeff, Law.dot, profile, b.cut_bad _ hs, Law.part_apply, Law.P]

private lemma applyEdges_sum {κ : Type} [Fintype κ] (l m B h : ℕ) (θ t : ℝ)
    (F : κ → b.Labels ι → b.Labels ι → Finset ι → ℕ → ℂ) :
    b.applyEdges l m B h θ t (b.join l) (fun s z A d => ∑ j, F j s z A d) =
      ∑ j, b.applyEdges l m B h θ t (b.join l) (F j) := by
  simp only [applyEdges, block, ← Law.c_sum, ← expect_sum_comm]
  refine congrArg (b.labels ι).c (funext fun s => ?_)
  refine congrArg (b.labels ι).c (funext fun z => ?_)
  refine expect_congr rfl fun T _ => expect_congr rfl fun U _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  simp only [mul_sum]
  rw [sum_comm]

/-- Each character of a projected profile just changes the modulation parameter. -/
private lemma loose_fourier (l m B h : ℕ) (θ t : ℝ) (f g : b.Labels ι → b.Res → ℂ) :
    b.applyEdges l m B h θ t (b.join l) (b.loose l f g) =
      ∑ E, ∑ χ, b.applyEdges l m B h (θ + b.charFreq χ) t (b.join l)
        (b.simple (b.profileCoeff l f E χ) (b.profileCoeff l g E χ)) := by
  have hsplit : b.loose l f g = fun s z A (d : ℕ) => ∑ E, ∑ χ, e (b.charFreq χ * d) *
      b.simple (b.profileCoeff l f E χ) (b.profileCoeff l g E χ) s z A d := by
    funext s z A d
    rw [loose, b.free_parts]
    simp only [b.free_fourier, b.char_nat, simple, profileCoeff, profile]
  have hamp (χ : AddChar b.Res ℂ) (s : b.Labels ι) (T I : Finset ι) (w : ℕ) :
      b.amp B h (θ + b.charFreq χ) t s T I w =
        b.amp B h θ t s T I w * e (b.charFreq χ * b.move h T I s w) := by
    rw [amp, amp, add_mul, e_add]
    ac_rfl
  simp only [hsplit, b.applyEdges_sum]
  simp only [applyEdges, hamp, mul_assoc]

private def profileCost (l : ℕ) (u : ℝ) (f : b.Labels ι → b.Res → ℂ) :=
  ∑ E : Finset b.Pr, ∑ χ, u ^ E.card * (b.labels ι).ms (b.profileCoeff l f E χ)

/-- Sum the label costs by Parseval, then cancel the label density against the
loss from resetting the active primes. -/
private lemma profileCost_le (l : ℕ) (f : b.Labels ι → b.Res → ℂ) {u : ℝ}
    (hu : 1 / 2 ≤ u) (hu' : u ≤ 2) (hN : 1 ≤ 2 * u ^ Fintype.card ι) :
    b.L ^ Fintype.card ι * b.profileCost l u f ≤ 2 * Real.exp (10 * b.L) * b.energy u f := by
  have hu₀ : 0 ≤ u := by linarith
  have hcost : b.profileCost l u f =
      (b.labels ι).r (fun s => ∑ E : Finset b.Pr, u ^ E.card * b.q.ms (b.profile l f s E)) := by
    simp only [profileCost, ← mul_sum, Law.ms, ← Law.r_sum, ← Law.r_mul, profileCoeff,
      b.residue_parseval]
  rw [hcost, Law.r, energy]
  conv_lhs => rw [mul_sum]
  conv_rhs => rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hw : ∑ E : Finset b.Pr, u ^ E.card * b.q.ms (b.profile l f s E) ≤
      2 * Real.exp (10 * b.L) * b.prod univ s * b.levels u (f s) := by
    refine le_trans ?_ (b.profile_weighted_le l f s hu hu' hN)
    refine sum_le_sum fun E _ => ?_
    rw [Law.ms, ← Law.r_mul]
    refine b.q.mono fun x => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    unfold dent
    exact le_mul_of_one_le_right (pow_nonneg hu₀ _) (one_le_pow₀ (by norm_num))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw ((b.labels ι).pos s))
    (pow_nonneg b.Lpos.le _)).trans_eq ?_
  rw [b.iid_W]
  field_simp [b.Lpos.ne', (b.prod_pos univ s).ne']

/-- A support of size `n` can be charged at both endpoints since `(u * v) ^ n ≥ 1`. -/
private lemma free_young {z : ℂ} {A D C u v : ℝ} (n : ℕ) (hC : 0 ≤ C)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 1 ≤ u * v) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hz : ‖z‖ ^ 2 ≤ C ^ 2 * A * D) :
    ‖z‖ ≤ C * (u ^ n * A + v ^ n * D) := by
  have hsq : ‖z‖ ^ 2 ≤ (C * (u ^ n * A)) * (C * (v ^ n * D)) := by
    calc
      _ ≤ C ^ 2 * A * D := hz
      _ ≤ (u * v) ^ n * (C ^ 2 * A * D) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ huv)
      _ = _ := by rw [mul_pow, sq]; ac_rfl
  rw [mul_add]
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans
    (two_mul_le_add_of_sq_le_mul (by positivity) (by positivity) hsq)

/-- A simple label estimate uniform in the modulation lifts to the free residue
pairing, with reciprocal or larger weights on matching projection supports. -/
theorem loose_bound (l m B h : ℕ) (θ t : ℝ) (f g : b.Labels ι → b.Res → ℂ)
    {C u v : ℝ} (hC : 0 ≤ C) (hu : 1 / 2 ≤ u) (hu' : u ≤ 2) (hv : 1 / 2 ≤ v) (hv' : v ≤ 2)
    (huv : 1 ≤ u * v) (hNu : 1 ≤ 2 * u ^ Fintype.card ι) (hNv : 1 ≤ 2 * v ^ Fintype.card ι)
    (hs : ∀ (θ' : ℝ) (a c : b.Labels ι → ℂ),
      (∀ s, ¬ b.generic l s → a s = 0) → (∀ s, ¬ b.generic l s → c s = 0) →
      ‖b.applyEdges l m B h θ' t (b.join l) (b.simple a c)‖ ^ 2 ≤
        C ^ 2 * (b.labels ι).ms a * (b.labels ι).ms c) :
    b.L ^ Fintype.card ι * ‖b.applyEdges l m B h θ t (b.join l) (b.loose l f g)‖ ≤
      2 * Real.exp (10 * b.L) * C * (b.energy u f + b.energy v g) := by
  have hu₀ : 0 ≤ u := by linarith
  have hv₀ : 0 ≤ v := by linarith
  rw [b.loose_fourier]
  calc
    _ ≤ b.L ^ Fintype.card ι * (C * (b.profileCost l u f + b.profileCost l v g)) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg b.Lpos.le _)
      rw [profileCost, profileCost, ← sum_add_distrib, mul_sum]
      refine norm_sum_le_of_le _ fun E _ => ?_
      rw [← sum_add_distrib, mul_sum]
      refine norm_sum_le_of_le _ fun χ _ => ?_
      exact free_young E.card hC hu₀ hv₀ huv ((b.labels ι).ms_nonneg _) ((b.labels ι).ms_nonneg _)
        (hs (θ + b.charFreq χ) _ _ (b.profileCoeff_bad l f E χ) (b.profileCoeff_bad l g E χ))
    _ = C * (b.L ^ Fintype.card ι * b.profileCost l u f +
        b.L ^ Fintype.card ι * b.profileCost l v g) := by rw [mul_left_comm, mul_add]
    _ ≤ _ := by
      rw [mul_comm (2 * Real.exp (10 * b.L)) C, mul_assoc C, mul_add (2 * Real.exp (10 * b.L))]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (b.profileCost_le l f hu hu' hNu) (b.profileCost_le l g hv hv' hNv)) hC

end E821.Band
