import Submission.HNSix.SmoothingVolume

/-! Finite Hilbert Gram inequalities for the circle test. The pointwise lemma
uses no integration. The weighted lemma needs only finite linearity and positivity
on bounded tests, not measurability of the vector family. -/
noncomputable section
namespace HNSix.Spherical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x "," y "⟫" => inner ℝ x y

/-- Cauchy–Schwarz for pairing a fixed vector with a finite sum, with the
full Gram matrix retained. No equal-norm or orthogonality assumptions. -/
theorem finite_gram {ι : Type*} (s : Finset ι) (b : E) (u : ι → E) :
    (∑ i ∈ s, ⟪b,u i⟫)^2 ≤ ‖b‖^2 * ∑ j ∈ s, ∑ i ∈ s, ⟪u j,u i⟫ := by
  let v := ∑ i ∈ s, u i
  have h := abs_real_inner_le_norm b v
  have h' := sq_le_sq.mpr (h.trans (le_abs_self _))
  have H : ⟪b,v⟫^2 ≤ ‖b‖^2 * ⟪v,v⟫ := by
    rw [real_inner_self_eq_norm_sq, ← mul_pow]; exact h'
  rw [Finset.sum_comm]
  simpa only [v, sum_inner, inner_sum] using H

/-- A positive, mass-one weight kills off-diagonal entries. If the common
pairing is `m` on its support, the cost is only the diagonal `n*d`. -/
theorem weighted_gram (Λ : LocalVolume) {n : ℕ} (b : E) (u : Fin n → ℝ → E)
    {w : ℝ → ℝ} (bw : BoxFn w) (hw : ∀ t, 0 ≤ w t) (hmass : Λ.L w = 1)
    {m d : ℝ} (hm : ∀ t, w t ≠ 0 → ∀ i, ⟪b,u i t⟫ = m)
    (hb : ∀ i j, BoxFn (fun t => w t * ⟪u i t,u j t⟫))
    (hgram : ∀ i j, Λ.L (fun t => w t * ⟪u i t,u j t⟫) = if i=j then d else 0) :
    ((n : ℝ)*m)^2 ≤ ‖b‖^2 * (n*d) := by
  classical
  let F (t : ℝ) := ∑ i, ∑ j, w t * ⟪u i t,u j t⟫
  have hrow i := BoxFn.sum Finset.univ (fun j t => w t * ⟪u i t,u j t⟫) (fun j _ => hb i j)
  have bF : BoxFn F := BoxFn.sum _ _ (fun i _ => hrow i)
  have hF : Λ.L F = n*d := by
    simp only [F, Λ.sum _ _ (fun i _ => hrow i), fun i => Λ.sum Finset.univ
      (fun j t => w t * ⟪u i t,u j t⟫) (fun j _ => hb i j), hgram]; simp
  have H := Λ.mono (BoxFn.smul (((n:ℝ)*m)^2) bw) (BoxFn.smul (‖b‖^2) bF) (fun t => by
    by_cases h : w t = 0
    · simp [F,h]
    · have hh := mul_le_mul_of_nonneg_right (finite_gram Finset.univ b (fun i => u i t)) (hw t)
      simpa only [hm t h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        F, ← Finset.mul_sum, mul_left_comm (w t), mul_comm (w t), mul_assoc] using hh)
  simpa only [Λ.smul _ bw,hmass,mul_one,Λ.smul _ bF,hF] using H

/-- Arbitrarily large finite tests force the common pairing to be zero. -/
theorem eq_zero_of_gram_bounds {m K : ℝ} (h : ∀ n : ℕ, ((n : ℝ)*m)^2 ≤ K*n) : m=0 := by
  by_contra hne
  have hm := sq_pos_of_ne_zero hne
  obtain ⟨n,hn⟩ := exists_nat_gt (K/m^2)
  have hn' : K/m^2 < (n+1 : ℕ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
  have hpos : (0:ℝ) < (n+1 : ℕ) := by positivity
  nlinarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hm).mp hn') hpos,h (n+1)]

end HNSix.Spherical
