import Submission.Proof.BinSplit1

/-! A strictly positive row tolerance on any fixed finite bank, even when the
ideal row width vanishes. It costs only `.001` in the final normalized sum. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Tolerant1
open Finset Real BinKernel1 BinPrice1 MaskedBins1 Frontier1 GridPrice1 SelMass1 KernelCoeff1
open scoped Classical
noncomputable section

def cap (K : ℕ) : ℝ := ((K:ℝ)+1)*((K:ℝ)+4+exp (2*((K:ℝ)+4)))
def tolerance (K : ℕ) : ℝ := (1000*cap K)⁻¹
lemma cap_pos (K : ℕ) : 0 < cap K := by unfold cap; positivity
lemma tolerance_pos (K : ℕ) : 0 < tolerance K := by unfold tolerance; have := cap_pos K; positivity

private lemma bounded (N K : ℕ) (hN : 0 < N) :
    ∑ s ∈ range (K*N), rho (((s:ℝ)+4)/(500*N))/(500*N) ≤ cap K := by
  let C := (K:ℝ)+4+exp (2*((K:ℝ)+4))
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hr s (hs : s ∈ range (K*N)) : rho (((s:ℝ)+4)/(500*N)) ≤ C := by
    let x := ((s:ℝ)+4)/(500*N)
    have hpos : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    have h1 : (s:ℝ) ≤ K*N := by exact_mod_cast (mem_range.mp hs).le
    have ht : x ≤ K+4 := by dsimp only [x]; rw [div_le_iff₀ (by positivity)]; nlinarith
    have hρ : rho x ≤ x+19/10000*exp (2*x) := Erdos970.Shelf15.rho_le x
    have hxx : exp (2*x) ≤ exp (2*((K:ℝ)+4)) := exp_le_exp.mpr (by linarith)
    dsimp only [C]; change rho x ≤ _; linarith [exp_pos (2*x)]
  calc
    _ ≤ ∑ _s ∈ range (K*N), C/(500*N) := sum_le_sum fun s hs => div_le_div_of_nonneg_right (hr s hs) (by positivity)
    _ = K*C/500 := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]; field_simp
    _ ≤ cap K := by change _ ≤ ((K:ℝ)+1)*C; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hc]

theorem stable (W : ℕ → ℝ) (N K : ℕ) (hN : 100 ≤ N) (hK : 499 ≤ K)
    (hn : ∀ k < K, 0 ≤ W k) (hsmall : ∀ k < 499,W k = 1)
    (hM : (∑ k ∈ range K,(W k * (((k:ℝ)+1)/500))/500) ≤ 758/1000)
    (hE : (∑ k ∈ range K,(W k * exp (2*(k:ℝ)/500))/500) ≤ 15) :
    (∑ s ∈ range (K*N), (clipped W (s/N)+tolerance K)*rho (((s:ℝ)+4)/(500*N))/(500*N)) ≤ 540/1000 := by
  have split s : (clipped W (s/N)+tolerance K)*rho (((s:ℝ)+4)/(500*N))/(500*N) =
      clipped W (s/N)*rho (((s:ℝ)+4)/(500*N))/(500*N) + tolerance K*(rho (((s:ℝ)+4)/(500*N))/(500*N)) := by ring
  simp_rw [split]; rw [sum_add_distrib,←mul_sum]
  have h := normalized W N K hN hK hn hsmall hM hE
  have hu := mul_le_mul_of_nonneg_left (bounded N K (by omega)) (tolerance_pos K).le
  have hc : tolerance K*cap K = 1/1000 := by unfold tolerance; field_simp [(cap_pos K).ne']
  rw [hc] at hu; linarith
theorem actual (Z : Finset ℤ) (P Gcds : Finset ℕ) (b R W N K : ℕ) (S : Finset (ℕ×ℕ))
    (A Q U M E : ℝ) (D : ℕ → ℝ) (hb : 1 < b) (hN : 100 ≤ N) (hK : 499 ≤ K) (hW : 0 < W)
    (hP : ∀ p ∈ P,Nat.Prime p) (hrough : ∀ p ∈ P, W < p)
    (hA0 : 0 ≤ A) (hQ0 : 0 ≤ Q) (hU0 : 0 ≤ U) (hE : 0 ≤ E)
    (hS : ∀ v ∈ S, v ∈ moduli P R ×ˢ moduli P R ∧ level b R v < K*N ∧ gcdOf v ∈ Gcds)
    (hA : ∀ g ∈ Gcds, ∀ i < K*N, arm (moduli P R) b R g i ≤ A)
    (hQ : ∀ l < K*N, (∑ g ∈ Gcds with Nat.log b g = l,(g:ℝ)⁻¹) ≤ Q*gcdCell (2*(500*N)) l)
    (hU : ∀ i < K*N, (∑ n ∈ moduli P (b^(i+1)),(n.totient:ℝ)⁻¹) ≤ U*coefCell (2*(500*N)) i)
    (hn : ∀ k < K, 0 ≤ D k) (hsmall : ∀ k < 499,D k = 1)
    (hM : (∑ k ∈ range K,(D k * (((k:ℝ)+1)/500))/500) ≤ 758/1000)
    (hMom : (∑ k ∈ range K,(D k * Real.exp (2*(k:ℝ)/500))/500) ≤ 15)
    (he : ∀ v ∈ S, |discrepancy Z M (lcmOf v)| ≤ E*(clipped D (level b R v/N)+tolerance K)/(lcmOf v:ℝ)) :
    ((Z.filter (fun x => ∀ p ∈ P, ¬ (p:ℤ) ∣ x)).card:ℝ) * (G P R)^2 ≤ M*G P R +
      ∑ v ∈ (moduli P R ×ˢ moduli P R) \ S,err Z P R M v +
      (540/1000)*(inflation R W*U)^2*E*Q*(500*N*A)^2 := by
  let m := 500*N
  have hm : 0 < m := by dsimp [m]; omega
  have hN' : 0 < N := by omega
  have hK' : 0 < K := by omega
  have hKN : 0 < K*N := by positivity
  have hcomp (s : ℕ) : s ≤ K*N-1 ↔ s < K*N := by omega
  have hf s (hs : s ≤ K*N-1) : 0 ≤ clipped D (s/N)+tolerance K := by
    apply add_nonneg _ (tolerance_pos K).le
    unfold clipped; split_ifs <;> try positivity
    exact hn _ ((Nat.div_lt_iff_lt_mul hN').mpr ((hcomp _).mp hs))
  have H := masked_price Z P Gcds b R W m (K*N-1) S A Q U M E _ hb hm hW hP hrough hA0 hQ0 hU0 hE
    (fun v hv => ⟨(hS v hv).1,(hcomp _).mpr (hS v hv).2.1,(hS v hv).2.2⟩)
    (fun g hg i hi => hA g hg i ((hcomp _).mp hi))
    (fun l hl => hQ l ((hcomp _).mp hl)) (fun i hi => hU i ((hcomp _).mp hi)) hf he
  rw [Nat.sub_add_cancel hKN] at H
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  have hs (s : ℕ) : (clipped D (s/N)+tolerance K) * ((m:ℝ)*rho (((s:ℝ)+4)/m)) =
      ((m:ℝ)^2) * ((clipped D (s/N)+tolerance K)*rho (((s:ℝ)+4)/m)/m) := by field_simp
  have hbound : (∑ s ∈ range (K*N), (clipped D (s/N)+tolerance K)*rho (((s:ℝ)+4)/m)/m) ≤ 540/1000 := by
    simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using stable D N K hN hK hn hsmall hM hMom
  simp_rw [hs] at H; rw [←mul_sum] at H
  refine H.trans (add_le_add_right ?_ _)
  calc
    _ ≤ (inflation R W*U)^2*E*A^2*Q*((m:ℝ)^2*(540/1000)) := by gcongr
    _ = _ := by dsimp only [m]; push_cast; ring

end
end Tolerant1
