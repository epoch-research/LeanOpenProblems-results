import Submission.VdcPhase

/-! Iterated differencing at a power scale `P`. A sparse progression of shifts makes
all off-diagonal gaps usable, regardless of how many shifts there are. -/

noncomputable section
namespace ET.Vdc
open Finset

/-- At least `Q³` shifts up to `M/P` with all gaps at least `M/P³`. -/
private lemma shifts {M P Q : ℝ} (hQ : 24 ≤ Q) (hP : Q^4 ≤ P) (hM : P^8 ≤ M) :
    ∃ (H : ℕ) (s : ℕ → ℕ), Q^3 ≤ H ∧
      (∀ j ∈ range H, (s j : ℝ) ≤ M/P) ∧
      ∀ j k : ℕ, k < j → M/P^3 ≤ (s j : ℝ) - s k := by
  have hq : 1 ≤ Q := by linarith
  have hp : 2 ≤ P := by linarith [(le_self_pow₀ hq (by decide : 4 ≠ 0)).trans hP]
  have hp₁ : 1 ≤ P := by linarith
  have hp₀ : 0 < P := by linarith
  have hm := (pow_le_pow_right₀ hp₁ (by decide : 3 ≤ 8)).trans hM
  have hm₀ : 0 < M := (by positivity : 0 < P^3).trans_le hm
  let H := ⌈Q^3⌉₊
  let D := ⌈M/P^3⌉₊
  have hH : (H : ℝ) ≤ P := by
    calc
      (H : ℝ) ≤ Q^3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ Q^3 + Q^3 := add_le_add le_rfl (one_le_pow₀ hq)
      _ = 2 * Q^3 := by ring
      _ ≤ Q * Q^3 := by gcongr; linarith
      _ = Q^4 := by ring
      _ ≤ P := hP
  have hD : (D : ℝ) ≤ M/P^2 := by
    have h : 1 ≤ M/P^3 := (le_div_iff₀ (by positivity)).mpr (by rwa [one_mul])
    calc
      (D : ℝ) ≤ M/P^3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ M/P^3 + M/P^3 := add_le_add le_rfl h
      _ = 2 * (M/P^3) := by ring
      _ ≤ P * (M/P^3) := by gcongr
      _ = M/P^2 := by field_simp
  refine ⟨H, fun j => j*D, Nat.le_ceil _, ?_, ?_⟩
  · intro j hj
    have h : (j : ℝ) ≤ P := (Nat.cast_le.mpr (mem_range.mp hj).le).trans hH
    rw [Nat.cast_mul]
    calc (j : ℝ) * D ≤ P * (M/P^2) := by gcongr
         _ = M/P := by field_simp
  · intro j k hkj
    have h : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
    rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (Nat.cast_nonneg D) (by linarith))

/-- Uniform cancellation for smooth phases. Each level increases the allowed
upper scale for `T` by a factor `P`, at the cost of taking a fourth root of
the saving. For arbitrary modulation we require enough room to difference once. -/
theorem powerSaving (n : ℕ) (L U : ℕ → ℝ) (hL : ∀ j, 0 < L j) (hU : ∀ j, 0 < U j) :
    ∃ r : ℝ, ∀ {M P Q T : ℝ} {N : ℕ} {z : ℂ} {F : ℕ → ℝ → ℝ},
      r ≤ P → 24 ≤ Q → Q ^ (4^n : ℕ) ≤ P → P^8 ≤ M →
      P^2 ≤ T → T ≤ M/P * P^n → (z = 1 ∨ (0 < n ∧ P^5 ≤ T)) →
      (N : ℝ) ≤ 2*M → ‖z‖ = 1 → Smooth M T (((n : ℝ)+3)*M) L U F →
      ‖block N z F‖ ≤ M/Q := by
  induction n generalizing L U with
  | zero =>
    refine ⟨cutoff L U, ?_⟩
    intro M P Q T N z F hr hQ hQP hM ht ht' hz' hN hz hf
    have hqp : Q ≤ P := by simpa using hQP
    have hp₁ : 1 ≤ P := by linarith
    have hm : 1 ≤ M := (one_le_pow₀ hp₁).trans hM
    have : z = 1 := by simpa using hz'
    subst z
    exact (hf.slow (hL 0) (hU 1) hm (by simp) (by linarith) hr ht
      (by simpa using ht') hN).trans (div_le_div_of_nonneg_left (by linarith) (by linarith) hqp)
  | succ n ih =>
    obtain ⟨r, ih⟩ := ih (fun j => L (j+1)) (fun j => U (j+1))
      (fun j => hL _) (fun j => hU _)
    refine ⟨max (cutoff L U) r, ?_⟩
    intro M P Q T N z F hr hQ hQP hM ht ht' hz' hN hz hf
    obtain ⟨hc, hr⟩ := max_le_iff.mp hr
    have hq₀ : 0 < Q := by linarith
    have hq₁ : 1 ≤ Q := by linarith
    have hq₄ := le_self_pow₀ hq₁ (by decide : 4 ≠ 0)
    have hpow : (Q^4) ^ (4^n : ℕ) ≤ P := by rw [← pow_mul, ← pow_succ']; exact hQP
    have hp₄ := (le_self_pow₀ (hq₁.trans hq₄) (by positivity : (4^n : ℕ) ≠ 0)).trans hpow
    have hp₃ := (pow_le_pow_right₀ hq₁ (by decide : 3 ≤ 4)).trans hp₄
    have hqp := hq₄.trans hp₄
    have hp₀ := hq₀.trans_le hqp
    have hp₁ := hq₁.trans hqp
    have hm : 1 ≤ M := (one_le_pow₀ hp₁).trans hM
    have hm₀ : 0 < M := by linarith
    by_cases hslow : z = 1 ∧ T ≤ M/P
    · rw [hslow.1]
      have hR : 3*M ≤ (((n+1 : ℕ) : ℝ)+3)*M := by gcongr; simp; positivity
      exact (hf.slow (hL 0) (hU 1) hm hR hp₀ hc ht hslow.2 hN).trans
        (div_le_div_of_nonneg_left hm₀.le hq₀ hqp)
    have hbig : P^5 ≤ T := by
      rcases hz' with he|⟨_, h⟩
      · have h : M/P ≤ T := (lt_of_not_ge (fun ht => hslow ⟨he, ht⟩)).le
        refine le_trans ?_ h
        rw [le_div_iff₀ hp₀, ← pow_succ]
        exact (pow_le_pow_right₀ hp₁ (by decide)).trans hM
      · exact h
    obtain ⟨H, s, hH, hs, hd⟩ := shifts hQ hp₄ hM
    refine differencing (s := s) (f := sample z F) hm₀ hQ hN hH ?_ ?_ ?_
    · exact fun j hj => (hs j hj).trans (div_le_div_of_nonneg_left hm₀.le (by positivity) hp₃)
    · intro i; simp [sample, hz]
    intro j hj k _ hkj
    rw [correlation hz]
    have hgap := hd j k hkj
    have hpos : 0 < (s j : ℝ) - s k := (by positivity : 0 < M/P^3).trans_le hgap
    have hupper := (sub_le_self (s j : ℝ) (Nat.cast_nonneg (s k))).trans (hs j hj)
    have hR : ((n : ℝ)+3)*M + s j ≤ (((n+1 : ℕ) : ℝ)+3)*M := by
      have he := (hs j hj).trans (div_le_self hm₀.le hp₁)
      rw [Nat.cast_succ]; linarith
    have hf' := hf.difference (Nat.cast_nonneg (s k)) (sub_pos.mp hpos) hR
    have hT : 0 < T := (by positivity : 0 < P^2).trans_le ht
    have hlo : P^2 ≤ T * ((s j : ℝ) - s k) / M := by
      calc P^2 = P^5 * (M/P^3) / M := by field_simp
           _ ≤ _ := by gcongr
    have hhi : T * ((s j : ℝ) - s k) / M ≤ M/P * P^n := by
      calc _ ≤ (M/P * P^(n+1)) * (M/P) / M := by gcongr
           _ = M/P * P^n := by rw [pow_succ]; field_simp
    exact (ih hr (hQ.trans hq₄) hpow hM hlo hhi (Or.inl rfl) hN (norm_one) hf').trans
      (div_le_div_of_nonneg_left hm₀.le (by positivity) (pow_le_pow_right₀ hq₁ (by decide)))

end ET.Vdc
