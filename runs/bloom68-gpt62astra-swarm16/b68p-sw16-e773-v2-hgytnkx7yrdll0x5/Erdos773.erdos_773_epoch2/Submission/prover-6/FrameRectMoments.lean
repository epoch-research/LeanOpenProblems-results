import Submission.FrameRectGoodTrace
import Submission.FrameRectBadNormalized
import Submission.FlatCycleMix

/-! # Optional f356 trace handoff: both arithmetic inputs, in the identical law

The good proof itself does not import the trace or the bad-rectangle modules.
This adapter only specializes their statements; no fixed-row Fourier bound is assumed. -/

noncomputable section
namespace Erdos773.FrameRectGood
open FrameLag Finset
open scoped BigOperators

/-- The slot table has period at most the square of the determinant height. -/
theorem period_bounds {J : ℕ} (u : Row) (hd : ∀ j, 0 < mag j u ∧ mag j u ≤ J) (i : Fin 3) :
    0 < period i u ∧ period i u ≤ J^2 := by
  have pair (j k) : 0 < mag j u * mag k u ∧ mag j u * mag k u ≤ J^2 :=
    ⟨Nat.mul_pos (hd j).1 (hd k).1, (Nat.mul_le_mul (hd j).2 (hd k).2).trans_eq (sq J).symm⟩
  fin_cases i
  · exact pair 1 2
  · exact pair 0 2
  · exact pair 0 1

/-- Exactly the `hJgood` and `hJbad` for `FlatCycleMix.norm_cycle_kernel_le_of_mass_bounds`.
Only the preexisting bad theorem needs the nonzero-lag and bad-sieve cutoff hypotheses.
The good theorem alone has the weaker, separate envelopes in `frame_good_rectangle_le`. -/
theorem f118_trace_moments {U : Finset Row} {A : Row → Finset ℤ} {p : Row → ℝ} {q : Row → ℤ → ℝ}
    {R M B : ℕ} {K H₀ N : ℝ} (L : FrameRectBad.DrawLaw U A p q K ((M:ℝ)^2) H₀ N)
    (i : Fin 3) (hK : 1 ≤ K) (hB : 0 < B) (hBM : B^4 ≤ M) (hBR : B^2 ≤ R)
    (hbox : U ⊆ FrameBox.box R ×ˢ FrameBox.box R) (hg : ∀ u ∈ U, FrameBox.Good u)
    (hR : (R:ℝ) ≤ K*M)
    (hd : ∀ u ∈ U, ∀ j, (M:ℝ)^2/K ≤ (mag j u:ℝ) ∧ (mag j u:ℝ) ≤ K*(M:ℝ)^2)
    (hhi : ∀ u ∈ U, (mag i u:ℝ) ≤ K*H₀)
    (ha : ∀ u ∈ U, ∀ a ∈ A u, a ≠ 0 ∧ (a.natAbs:ℝ) ≤ K*H₀) :
    let X := triplesOf U A; let m := FrameRectBad.joint p q
    let E := FlatCycleMix.rectangle (lag i); let good := allGood (FrameBox.key ∘ row) B
    let J := ⌈K*(M:ℝ)^2⌉₊; let Z := ⌈K*H₀⌉₊; let T : ℝ := maxTau ((J^2)^4)
    FlatCycleMix.moment4 X m (fun v ↦ E v ∧ good v) (tupleRatio (period i ∘ row)) ≤
        27*K^8 * (T * (9*K^2*K*T^3))^3 / N ∧
      FlatCycleMix.mass4 X m (fun v ↦ E v ∧ ¬ good v) ≤
        (1296*K^5*(maxTau (J^3):ℝ)^4*(maxTau (J*Z):ℝ)^2/B)/N := by
  let J := ⌈K*(M:ℝ)^2⌉₊
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hM := (pow_pos hB 4).trans_le hBM
  let S : Sieve U p R M B K K :=
    ⟨hB,hBM,hbox,hg,hK,hR,hK'.le,L.row_nonneg,L.row_subprob,L.row_cap⟩
  have L' : Conditional U A q K H₀ := by
    constructor
    · intro u hu a h
      simpa only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] using (ha u hu a h).2
    · exact fun u hu a h ↦ ⟨L.cond_nonneg u hu a h, L.cond_cap u hu a h⟩
  have det (u) (hu : u ∈ U) j : 0 < mag j u ∧ mag j u ≤ J := by
    refine ⟨?_, Nat.cast_le.mp ((hd u hu j).2.trans (Nat.le_ceil _))⟩
    exact_mod_cast (div_pos L.D_pos hK').trans_le (hd u hu j).1
  constructor
  · exact frame_good_moment_le S L' i hK' L.H₀_pos L.D_pos L.scale
      (fun u hu ↦ ⟨by simpa only [mul_comm K] using (div_le_iff₀ hK').mp (hd u hu i).1, hhi u hu⟩)
      (fun u hu ↦ ⟨(det u hu i).1, (det u hu i).2.trans (Nat.le_pow (by decide : 0 < 2))⟩)
      (fun u hu ↦ period_bounds u (det u hu) i) (fun _ ↦ divcap_maxTau)
  · apply (le_div_iff₀ L.N_pos).mpr
    rw [mul_comm]
    have he : (fun v ↦ FlatCycleMix.rectangle (lag i) v ∧ ¬ allGood (FrameBox.key ∘ row) B v) =
        (fun v ↦ FrameRectBad.rectangle (lag i) (Equiv.refl _) v ∧ FrameRectBad.sixBad (FrameRectBad.gcdBad B) v) := by
      funext v; apply propext; rw [not_allGood_iff]; rfl
    rw [he]
    exact L.f118_normalized i (Equiv.refl _) hM hB hBR hbox hg hK' hR hd ha

end Erdos773.FrameRectGood
