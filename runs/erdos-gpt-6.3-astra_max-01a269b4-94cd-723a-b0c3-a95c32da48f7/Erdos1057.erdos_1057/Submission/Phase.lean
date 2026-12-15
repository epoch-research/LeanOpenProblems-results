import Submission.Weights

/-!
# Characters close to a constant phase

Near phases multiply when their specified conductor factors are coprime to
one another and to the base level. Large character sums give near phases
by projecting onto the direction of the sum.
-/

namespace Erdos1057

open Finset DirichletCharacter

variable {P : Finset ℕ} {L f g D : ℕ} {e e' e₁ e₂ : ℝ}

lemma NearPhase.one (_hL : 0 < L) (hP : ∀ p ∈ P, p.Coprime L) : NearPhase P L 1 0 := by
  have hP' : ∀ p ∈ P, p.Coprime (L * 1) := by simpa only [mul_one] using hP
  refine ⟨hP', 1, one_dvd _, 1, norm_one, ?_⟩
  rw [zero_mul]
  refine le_of_eq (sum_eq_zero fun p hp ↦ ?_)
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr (hP' p hp)), sub_self, norm_zero]

lemma NearPhase.mono (h : NearPhase P L f e) (hee' : e ≤ e') : NearPhase P L f e' := by
  obtain ⟨hP, χ, hχ, z, hz, hs⟩ := h
  exact ⟨hP, χ, hχ, z, hz, hs.trans (mul_le_mul_of_nonneg_right hee' (by positivity))⟩

lemma NearPhase.large (_hL : 0 < L) (_hf : 0 < f) (h : NearPhase P L f (1 / 2)) :
    ∃ χ : DirichletCharacter ℂ (L * f), f ∣ χ.conductor ∧
      (P.card : ℝ) / 2 ≤ ‖∑ p ∈ P, χ p‖ := by
  obtain ⟨_, χ, hχ, z, hz, hs⟩ := h
  refine ⟨χ, hχ, ?_⟩
  have ht : ‖∑ _p ∈ P, z‖ - ‖∑ p ∈ P, χ p‖ ≤ (1 / 2 : ℝ) * P.card := by
    refine (norm_sub_norm_le ..).trans ?_
    rw [norm_sub_rev, ← sum_sub_distrib]
    exact (norm_sum_le ..).trans hs
  rw [sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast, hz, mul_one] at ht
  linarith

/-- Lifting preserves the value at every integer coprime to the new level. -/
private lemma phase_changeLevel {m q p : ℕ} (hm : m ∣ q) (χ : DirichletCharacter ℂ m)
    (hp : p.Coprime q) : changeLevel hm χ p = χ p :=
  (χ.changeLevel_eq_cast_of_dvd hm (ZMod.unitOfCoprime p hp)).trans
    (congrArg χ (ZMod.cast_natCast hm p))

/-- A conductor factor coprime to the other level cannot be lost under multiplication. -/
private lemma phase_dvd_conductor_mul {m n q d : ℕ} [NeZero q] (hm : m ∣ q) (hn : n ∣ q)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hd : d ∣ χ.conductor) (hcop : d.Coprime n) :
    d ∣ (changeLevel hm χ * changeLevel hn ψ).conductor := by
  have hc := conductor_mul_dvd_lcm_conductor (changeLevel hm χ * changeLevel hn ψ)
    (changeLevel hn ψ)⁻¹
  rw [mul_inv_cancel_right, conductor_inv, conductor_changeLevel, conductor_changeLevel] at hc
  apply hcop.dvd_of_dvd_mul_right
  exact (hd.trans hc).trans ((Nat.lcm_dvd_mul ..).trans
    (Nat.mul_dvd_mul_left _ ψ.conductor_dvd_level))

lemma NearPhase.mul (hL : 0 < L) (hf : 0 < f) (hg : 0 < g)
    (hfL : f.Coprime L) (hgL : g.Coprime L) (hfg : f.Coprime g)
    (h₁ : NearPhase P L f e₁) (h₂ : NearPhase P L g e₂) :
    NearPhase P L (f * g) (e₁ + e₂) := by
  obtain ⟨hPf, χ, hχ, z, hz, hs⟩ := h₁
  obtain ⟨hPg, ψ, hψ, w, hw, ht⟩ := h₂
  have : NeZero (L * (f * g)) := ⟨by positivity⟩
  have hP (p : ℕ) (hp : p ∈ P) : p.Coprime (L * (f * g)) := by
    obtain ⟨hpL, hpf⟩ := Nat.coprime_mul_iff_right.mp (hPf p hp)
    exact hpL.mul_right (hpf.mul_right (Nat.coprime_mul_iff_right.mp (hPg p hp)).2)
  have hm := Nat.mul_dvd_mul_left L (Nat.dvd_mul_right f g)
  have hn := Nat.mul_dvd_mul_left L (Nat.dvd_mul_left g f)
  refine ⟨hP, changeLevel hm χ * changeLevel hn ψ, hfg.mul_dvd_of_dvd_of_dvd ?_ ?_,
    z * w, by rw [norm_mul, hz, hw, one_mul], ?_⟩
  · exact phase_dvd_conductor_mul hm hn χ ψ hχ (hfL.mul_right hfg)
  · rw [mul_comm (changeLevel hm χ)]
    exact phase_dvd_conductor_mul hn hm ψ χ hψ (hgL.mul_right hfg.symm)
  · rw [add_mul]
    refine le_trans ?_ (add_le_add hs ht)
    rw [← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    rw [MulChar.mul_apply, phase_changeLevel hm χ (hP p hp), phase_changeLevel hn ψ (hP p hp)]
    calc
      _ = ‖(χ p - z) * ψ p + z * (ψ p - w)‖ := by rw [sub_mul, mul_sub, sub_add_sub_cancel]
      _ ≤ ‖(χ p - z) * ψ p‖ + ‖z * (ψ p - w)‖ := norm_add_le ..
      _ ≤ _ := by
        rw [norm_mul, norm_mul, hz, one_mul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)) le_rfl

/-- Projecting unit vectors onto the direction of their sum gives an exact
identity for the sum of squared distances. Cauchy–Schwarz gives the mean distance. -/
private lemma phase_close_of_large (a : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ = 1)
    (he : 0 < e) (he' : e ≤ 1)
    (h : (1 - e ^ 2 / 2) * P.card < ‖∑ p ∈ P, a p‖) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∑ p ∈ P, ‖a p - z‖ ≤ e * P.card := by
  let s := ∑ p ∈ P, a p
  change (1 - e ^ 2 / 2) * P.card < ‖s‖ at h
  have h0 : 0 < ‖s‖ := by
    have he2 : 0 ≤ 1 - e ^ 2 / 2 := by nlinarith
    exact lt_of_le_of_lt (mul_nonneg he2 (Nat.cast_nonneg _)) h
  let z := NormedSpace.normalize s
  have hz : ‖z‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp h0)
  have hi : inner ℝ s z = ‖s‖ := by
    dsimp only [z, NormedSpace.normalize]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ h0.ne']
  have hsq : ∑ p ∈ P, ‖a p - z‖ ^ 2 ≤ e ^ 2 * P.card := by
    calc
      _ = ∑ p ∈ P, (2 - 2 * inner ℝ (a p) z) := by
        refine sum_congr rfl fun p hp ↦ ?_
        rw [norm_sub_sq_real, ha p hp, hz]
        ring
      _ = 2 * P.card - 2 * ‖s‖ := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_inner, hi,
          mul_comm _ (2 : ℝ)]
      _ ≤ _ := by linarith only [h]
  refine ⟨z, hz, le_of_sq_le_sq ?_ (by positivity)⟩
  calc
    _ ≤ (P.card : ℝ) * ∑ p ∈ P, ‖a p - z‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (P.card : ℝ) * (e ^ 2 * P.card) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- The part of the conductor supported on `D` is nontrivial if `χ` does not
factor through `L`. Restrict to the corresponding level without changing the sum. -/
lemma nearPhase_of_large (hL : 0 < L) (hD : 0 < D) (hLD : L.Coprime D)
    (hP : ∀ p ∈ P, p.Coprime (L * D)) (he : 0 < e) (he' : e ≤ 1)
    (χ : DirichletCharacter ℂ (L * D)) (hχ : ¬χ.FactorsThrough L)
    (hlarge : (1 - e ^ 2 / 2) * P.card < ‖∑ p ∈ P, χ p‖) :
    ∃ f : ℕ, 1 < f ∧ f ∣ D ∧ NearPhase P L f e := by
  have : NeZero (L * D) := ⟨by positivity⟩
  let f := Nat.gcd χ.conductor D
  have hfD : f ∣ D := Nat.gcd_dvd_right ..
  have hd := Nat.mul_dvd_mul_left L hfD
  have hc : χ.conductor ∣ L * f := calc
    χ.conductor = Nat.gcd χ.conductor L * f :=
      ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hLD).mpr χ.conductor_dvd_level).symm
    _ ∣ _ := mul_dvd_mul_right (Nat.gcd_dvd_right ..) f
  have hF : χ.FactorsThrough (L * f) := (χ.mem_conductorSet_iff_conductor_dvd hd).mpr hc
  have hf : 1 < f := by
    refine Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨(Nat.pos_of_dvd_of_pos hfD hD).ne', ?_⟩
    intro h1
    rw [h1, mul_one] at hF
    exact hχ hF
  obtain ⟨h, ψ, hψ⟩ := hF
  have hPf (p : ℕ) (hp : p ∈ P) : p.Coprime (L * f) := (hP p hp).of_dvd_right hd
  refine ⟨f, hf, hfD, hPf, ψ, ?_, ?_⟩
  · rw [← ψ.conductor_changeLevel h, ← hψ]
    exact Nat.gcd_dvd_left ..
  · have hsum : ∑ p ∈ P, χ p = ∑ p ∈ P, ψ p := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [hψ, phase_changeLevel h ψ (hP p hp)]
    rw [hsum] at hlarge
    exact phase_close_of_large (fun p : ℕ ↦ ψ p)
      (fun p hp ↦ ψ.unit_norm_eq_one (ZMod.unitOfCoprime p (hPf p hp))) he he' hlarge

end Erdos1057
