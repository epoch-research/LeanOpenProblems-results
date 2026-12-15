import Submission.Spec
import Submission.BoseChowla
import Submission.PNT

/-!
# Bose–Chowla Lower Bound for Erdős Problem 241

Combining the cubic Bose–Chowla $B_3$ construction (`Erdos241.bose_chowla_three_cube`:
`p ≤ Erdos241.f (p ^ 3) 3` for every prime `p`), monotonicity of `Erdos241.f · 3`
(`Erdos241.f_mono_left`), and existence of primes in short intervals `((1 - ε) x, x]` from the
Prime Number Theorem (`Erdos241.PNT.exists_prime_in_interval`), we prove:
$$
\forall \varepsilon > 0,\ \forall^{\infty} N \in \mathbb{N},\
  (1 - \varepsilon) N^{1/3} \le f(N, 3).
$$
-/

open Filter

/-- **Bose–Chowla lower bound for Erdős Problem 241**:
For every `ε > 0`, eventually for all sufficiently large `N : ℕ`,
`(1 - ε) * N ^ (1 / 3) ≤ Erdos241.f N 3`. -/
theorem lower_bound_erdos_241 :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (Erdos241.f N 3 : ℝ) := by
  intro ε hε
  have hcbrt_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / 3)).comp tendsto_natCast_atTop_atTop
  have hev := hcbrt_atTop.eventually (Erdos241.PNT.exists_prime_in_interval hε)
  filter_upwards [hev] with N ⟨p, hp_prime, hp_gt, hp_le⟩
  have hp3_real : ((p ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
    calc ((p ^ 3 : ℕ) : ℝ)
      _ = (p : ℝ) ^ (3 : ℕ) := Nat.cast_pow p 3
      _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 3
      _ = ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      _ = (N : ℝ) ^ (((1 : ℝ) / 3) * 3) := (Real.rpow_mul (Nat.cast_nonneg N) _ 3).symm
      _ = (N : ℝ) ^ (1 : ℝ) := by norm_num
      _ = (N : ℝ) := Real.rpow_one (N : ℝ)
  have hp3_le : p ^ 3 ≤ N := Nat.cast_le.mp hp3_real
  have hf_ge : p ≤ Erdos241.f N 3 :=
    (Erdos241.bose_chowla_three_cube hp_prime).trans (Erdos241.f_mono_left 3 hp3_le)
  exact hp_gt.le.trans (Nat.cast_le.mpr hf_ge)
