import Submission.Proof.StaticPayoffPacket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Reading the integer saving as a density and choosing size thresholds -/
namespace StaticPayoff
noncomputable section
open PacketBlock.Seven (scalePower depth)
open Filter
open scoped Topology

/-- The exponent is fixed by the static Seven input; it does not shrink as
wall degrees or the parameters of later local arguments increase. -/
def sigma : ℝ := 14/(scalePower k0 : ℝ)

theorem scale_ge (k : ℕ) : 28 ≤ scalePower k := by unfold scalePower; omega

theorem sigma_pos : 0 < sigma := by
  have h : 0 < (scalePower k0 : ℝ) := by exact_mod_cast (by have := scale_ge k0; omega : 0 < scalePower k0)
  unfold sigma; positivity

theorem sigma_le_half : sigma ≤ 1/2 := by
  have h : (28:ℝ) ≤ scalePower k0 := by exact_mod_cast scale_ge k0
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

theorem real_of_power {n s A H : ℕ} (hh : 28 ≤ H) (h : s^H ≤ A^H*n^(2*H-14)) :
    (s:ℝ) ≤ A*(n:ℝ)^((2:ℝ)-14/H) := by
  have hp : 0 < H := by omega
  have eh : (2-14/(H:ℝ))*H = ((2*H-14:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 14 ≤ 2*H)]; push_cast; field_simp
  have h' : (s:ℝ)^H ≤ (A:ℝ)^H*(n:ℝ)^(2*H-14) := by exact_mod_cast h
  apply le_of_not_gt; intro bad
  have lt := pow_lt_pow_left₀ bad (by positivity) hp.ne'
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),eh,Real.rpow_natCast] at lt
  exact (not_lt_of_ge h') lt

theorem relative_of_count {n : ℕ} {s A : ℝ} (hn : 0 < n) (h : s ≤ A*(n:ℝ)^(2-sigma)) :
    s/(n:ℝ)^2 ≤ A*(n:ℝ)^(-sigma) := by
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply (div_le_iff₀ (pow_pos pos 2)).mpr
  apply h.trans_eq; rw [mul_assoc,← Real.rpow_natCast (n:ℝ) 2,← Real.rpow_add pos]; push_cast; ring_nf

/-- A separate threshold may be chosen for *each* coefficient (e.g. after
choosing a degree at a recursion depth); no uniform cutoff in that depth. -/
theorem density_threshold (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, A*(n:ℝ)^(-sigma) ≤ ε := by
  have t := (tendsto_rpow_neg_atTop sigma_pos).comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ ↦ A*(n:ℝ)^(-sigma)) atTop (𝓝 0) := by simpa using t.const_mul A
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_le_const he)
  exact ⟨N,hN⟩

end
end StaticPayoff
