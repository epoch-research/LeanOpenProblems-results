import Submission.SymmetricLift
import Submission.SplitPhase
import Submission.MajorScale773

/-! # Single-side major comparison on the flat split torus

For a single retained atom with major mixed coefficient, compare the relaxed `(x,y)`
mean to the integer `(u,w)` mean. The two applications of relatticing use the same
stride `p`; only on the sampled sublattice do we identify the atoms exactly.
-/

namespace Erdos773.SplitMajor

open SplitPhase MajorScale

private theorem liftError_le_three (s q R : ℕ) (E : ℝ) :
    liftError s q R E ≤ E + 3*(s : ℝ)*q/(2*(R : ℝ)+1) := by
  unfold liftError
  gcongr
  norm_num

variable (l : Lift) (c : Coeff) {a : ℤ} {d q M N p S V : ℕ} {β : ℝ}
  (hD : c.D = (a : ℝ)/d + β)
  (hβ : |β| ≤ (M : ℝ)/(N : ℝ)^2) (hC : |l.betaC c| ≤ (M : ℝ)/(N : ℝ)^2)
  (hA : |l.betaA c| ≤ (M : ℝ)/N) (hE : |l.betaE c| ≤ (M : ℝ)/N)
  (hlq : 0 < l.q) (hl : l.q ∣ q) (hd : d ∣ q) (hq : 0 < q) (hqM : q ≤ M)
  (hp : p.Prime) (hpM : M < p) (hp2 : p ≤ 2*M) (hM : 2 ≤ M)
  (hS : S = 2*M*N) (hVlo : N ≤ M*V) (hVhi : M*V ≤ 2*N)

include hD hβ hC hA hE hlq hl hd hq hqM hp hpM hp2 hM hS hVlo hVhi

/-- The relaxed and true single-atom means have error at most `600 M³/N`.
The quotient `S/p` in the true radius is natural-number division. -/
theorem singleMajor :
    ‖boxMean S (fun x => boxMean V (l.evalAtom c p x)) -
      boxMean (S/p) (fun u => boxMean (p*V) (c.atom u))‖ ≤ 600*(M : ℝ)^3/N := by
  have hc := prime_unit hp hpM hq hqM
  have hmatch (u y : ℤ) : l.evalAtom c p ((p : ℤ)*u) y = c.atom u ((p : ℤ)*y) := by
    simpa only [mul_comm u (p : ℤ)] using l.evalAtom_mul c hlq (hc.coprime_dvd_right hl) hp.pos u y
  -- The scale lemmas use positive N. At N = 0 both means are the same singleton.
  rcases eq_or_ne N 0 with rfl | hN
  · have hV : V = 0 := (Nat.mul_eq_zero.mp (by simpa using hVhi : M*V = 0)).resolve_left (by omega)
    have hz : l.evalAtom c p 0 0 = c.atom 0 0 := by simpa using hmatch 0 0
    simp [hS, hV, boxMean, box, hz]
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hM₂ : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM₁ : (1 : ℝ) ≤ M := by linarith
  have hM₀ : (0 : ℝ) < M := zero_lt_one.trans_le hM₁
  have hp' : (M : ℝ) ≤ p := by exact_mod_cast hpM.le
  have hp2' : (p : ℝ) ≤ 2*M := by exact_mod_cast hp2
  have hp4 : (p : ℝ) ≤ 4*(M : ℝ)^2 := by nlinarith only [hp2', hM₂, sq_nonneg ((M : ℝ)-1)]
  have hq' : (q : ℝ) ≤ M := by exact_mod_cast hqM
  have hS' : (S : ℝ) = 2*M*N := by exact_mod_cast hS
  have hNS : (N : ℝ) ≤ S := by
    rw [hS']
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2*M by linarith) hN'.le
  have hV : (V : ℝ) ≤ 2*N/M := (le_div_iff₀ hM₀).mpr (by rw [mul_comm]; exact_mod_cast hVhi)
  have hU : ((S/p : ℕ) : ℝ) ≤ 2*N := by
    rw [hS]
    exact_mod_cast (u_bounds (N := N) (by omega : 0 < M) hpM.le hp2).2
  obtain ⟨hNW, hW4⟩ := w_bounds hpM.le hp2 hVlo hVhi
  have hWlo : (N : ℝ) ≤ (p*V : ℕ) := by exact_mod_cast hNW
  have hWhi : ((p*V : ℕ) : ℝ) ≤ 4*N := by exact_mod_cast hW4
  let EX := 2*Real.pi*((p : ℝ)*q)*(12/(N : ℝ))
  let EW := 2*Real.pi*((p : ℝ)*q)*(11*(M : ℝ)/N)
  calc
    _ ≤ liftError p q S EX + liftError p q (p*V) EW := by
      apply symmetric_lift_nested p q q S V hp.pos hq hq hc hc
      · intro y _ x _; simp
      · intro y hy
        apply shortOsc_of_mul_abs_mul (by positivity) (by positivity)
        intro x hx x' hx' hxx'
        apply (evalAtom_osc l c y hD hd hl hxx' hM₀ hp'
          (abs_real_le_of_mem_box hx) (abs_real_le_of_mem_box hx')).trans
        exact mul_le_mul_of_nonneg_left (x_slope hM₀ hN' (Nat.cast_nonneg S) hS'.le
          ((abs_real_le_of_mem_box hy).trans hV) hβ hC hA) (by positivity)
      · intro u _ w _; simp
      · intro u hu
        apply shortOsc_of_mul_abs_mul (by positivity) (by positivity)
        intro w hw w' hw' hww'
        apply (atom_w_osc l c u hD hd hl hww'
          (abs_real_le_of_mem_box hw) (abs_real_le_of_mem_box hw')).trans
        exact mul_le_mul_of_nonneg_left (w_slope hM₀.le hN' (Nat.cast_nonneg (p*V)) hWhi
          ((abs_real_le_of_mem_box hu).trans hU) hβ hC hE) (by positivity)
      · exact fun u _ y _ => hmatch u y
    _ ≤ 400*(M : ℝ)^3/N + 200*(M : ℝ)^3/N := add_le_add
      ((liftError_le_three p q S EX).trans (x_lift_error hM₀.le hN' hNS
        (Nat.cast_nonneg p) hp4 (Nat.cast_nonneg q) hq' le_rfl))
      ((liftError_le_three p q (p*V) EW).trans (w_lift_error hM₁ hN' hWlo
        (Nat.cast_nonneg p) hp2' (Nat.cast_nonneg q) hq' le_rfl))
    _ = _ := by ring

/-- At heights `N = M^k`, `k ≥ 26`, the single-side comparison saves a half power of `N`. -/
theorem singleMajor_half_power {k : ℕ} (hNpow : N = M^k) (hk : 26 ≤ k) :
    ‖boxMean S (fun x => boxMean V (l.evalAtom c p x)) -
      boxMean (S/p) (fun u => boxMean (p*V) (c.atom u))‖ ≤ (N : ℝ)^(-(1 : ℝ)/2) := by
  calc
    _ ≤ 600*(M : ℝ)^3/N := singleMajor l c hD hβ hC hA hE hlq hl hd hq hqM hp hpM hp2 hM hS hVlo hVhi
    _ ≤ 1000*(M : ℝ)^3/N := by gcongr; norm_num
    _ ≤ _ := by
      rw [show (N : ℝ) = (M : ℝ)^k by exact_mod_cast hNpow]
      exact coarse_le_half_power_pow (by exact_mod_cast hM) hk

end Erdos773.SplitMajor
