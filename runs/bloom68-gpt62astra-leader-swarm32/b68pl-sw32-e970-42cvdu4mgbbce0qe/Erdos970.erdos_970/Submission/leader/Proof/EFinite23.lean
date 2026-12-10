import Submission.Proof.EZ23

/-! A uniform upper sieve for any finite prime bank bounded by a small power
of the tested interval length, once its cumulative reciprocal-totient mass is
known to capture half its Euler product. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Euler23
open Finset Real Masked23
open scoped Classical
noncomputable section

private theorem min_gain {P : Finset ℕ} {R : ℕ} (hR:0<R) : 1≤gain (spt P R) := by
  have hx : 1∈spt P R := mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl,hR⟩,by simp⟩
  have h := single_le_sum (f:=Harmonic23.mass) (s:=spt P R) (fun i _ ↦ (by unfold Harmonic23.mass; split_ifs <;> positivity)) hx
  simpa [Harmonic23.mass,gain] using h

private theorem gain_le (P : Finset ℕ) (R : ℕ) : gain (spt P R)≤R := by
  have hle (a : ℕ) (ha : a∈spt P R) : Harmonic23.mass a ≤ 1 := by
    unfold Harmonic23.mass
    split_ifs with h
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero h.ne_zero) : 1≤a.totient))
    · exact zero_le_one
  have hs := sum_le_sum hle
  have hh := card_le_card (filter_subset (fun n:ℕ ↦ n.primeFactors ⊆ P) (Icc 1 R))
  simp only [sum_const,nsmul_one] at hs
  exact hs.trans (by exact_mod_cast (by simpa [spt] using hh : (spt P R).card≤R))

/-- An elementary upper bound for an arbitrary sifted interval at `R^2≤H`.
Any omitted anchor is costed via the one-site square; `R` need not be a prime. -/
theorem safe_unconditional : ∃ K>(0:ℝ), ∀ (P : Finset ℕ) (R H : ℕ),
    (∀p∈P,p.Prime) → 0<R → R^2≤H → ∀ (a : ℤ) (r : ℕ→ℤ),
    (survivors a H P r:ℝ)*gain (spt P R) ≤ K*H := by
  obtain ⟨c,hc,h⟩ := host_square_front
  refine ⟨c+2,by linarith,fun P R H hp hR hRH a r ↦ ?_⟩
  let D := spt P R
  have hd : D⊆Icc 1 R := filter_subset _ _
  have hPr : ∀n∈D∪∅,n.primeFactors ⊆ P := by simpa only [union_empty] using (fun n (hn:n∈D) ↦ (mem_filter.1 hn).2)
  have hr' : (R:ℝ)≠0 := by exact_mod_cast hR.ne'
  obtain ⟨b,hb⟩ := crt_translate P hp r
  have hx := h (D:=D) (E:=∅) (B:=R) (X:=R) (R:=R) (H:=H) hd (empty_subset _) (by simp) hPr
    hR le_rfl hR le_rfl (by exact_mod_cast hRH) (by simpa [div_self hr',pow_two] using (Nat.cast_le.2 hRH : (↑(R^2):ℝ)≤H)) a a b r hb
  have he (S : Finset ℕ) (T : Finset (ℕ×ℕ)) : raw a H a b ∅ S T =0 := by simp [raw,lambda]
  rw [he,he] at hx
  simp only [gain,sum_empty,add_zero,mul_zero] at hx
  let G := gain D
  change ((survivors a H P r:ℝ)-1)*G^2 ≤ H*G+c*H at hx
  have hG : (1:ℝ)≤G := min_gain hR
  have hG' : 0<G := lt_of_lt_of_le zero_lt_one hG
  have hgH : G≤H := (gain_le P R).trans (Nat.cast_le.2 ((Nat.le_self_pow (by decide : 2≠0) _).trans hRH))
  apply le_of_mul_le_mul_right (a:=G) _ hG'
  have h1 := mul_le_mul_of_nonneg_right hgH hG'.le
  have h2 := le_mul_of_one_le_right (mul_nonneg hc.le (Nat.cast_nonneg H)) hG
  change (survivors a H P r:ℝ)*G*G ≤ (c+2)*H*G
  nlinarith only [hx,h1,h2]

#print axioms safe_unconditional
end
end Erdos970.Euler23
