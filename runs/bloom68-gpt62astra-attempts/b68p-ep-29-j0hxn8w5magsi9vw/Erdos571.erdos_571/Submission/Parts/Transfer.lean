import Submission.Parts.Regular
import Submission.Parts.Links
import Submission.Parts.Expansion

namespace ET

/-- The light-link alternative supplies more edges than the old template's upper bound
on the link's vertex set. Here `e` counts branch pairs, not edges in the full host. -/
private lemma light_dense {k K C M n d v e : ℕ} {x B : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (hB : 0 < B) (hC : 0 < C) (hM : 0 < M) (hn : 0 < n) (hd : 0 < d)
    (hcost : (C : ℝ)*B*(2*(K : ℝ))^(1+x) < M)
    (hdegree : M * (n : ℝ)^(((k : ℝ)+2-x)⁻¹) ≤ (d : ℝ))
    (hv : v ≤ 2*K*d) (he : d^(k+3) ≤ C*n*e) : B * (v : ℝ)^(1+x) < e := by
  let b : ℝ := k+2-x
  have hb : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hMb : (M : ℝ) ≤ (M : ℝ)^b := Real.self_le_rpow_of_one_le (by exact_mod_cast hM) hb
  have hMn : (M : ℝ)*n ≤ (d : ℝ)^b := calc
    (M : ℝ)*n ≤ (M : ℝ)^b * n := by gcongr
    _ = ((M : ℝ)*(n : ℝ)^(b⁻¹))^b := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow hn₀.le hb₀.ne']
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hdegree hb₀.le
  have hbudget : ((C : ℝ)*B*(2*(K : ℝ))^(1+x))*n < (d : ℝ)^b :=
    (mul_lt_mul_of_pos_right hcost hn₀).trans_le hMn
  have he' : (d : ℝ)^(k+3) ≤ (C : ℝ)*n*e := by exact_mod_cast he
  apply (mul_lt_mul_iff_right₀ (show 0 < (C : ℝ)*n by positivity)).mp
  calc
    (C : ℝ)*n*(B*(v : ℝ)^(1+x)) ≤ (C : ℝ)*n*(B*(2*(K : ℝ)*d)^(1+x)) := by
      gcongr; exact_mod_cast hv
    _ = ((C : ℝ)*B*(2*(K : ℝ))^(1+x)*n) * (d : ℝ)^(1+x) := by
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2*K) hd₀.le]; ring
    _ < (d : ℝ)^b * (d : ℝ)^(1+x) := mul_lt_mul_of_pos_right hbudget (Real.rpow_pos_of_pos hd₀ _)
    _ = (d : ℝ)^(k+3) := by
      rw [← Real.rpow_add hd₀, ← Real.rpow_natCast]
      congr 1; push_cast; dsimp [b]; ring
    _ ≤ _ := he'

/-- Subdividing every old edge with `k` internal vertices and adding the two new
roots transfers the excess from `x` to `1/(k+2-x)`. -/
theorem Pat.upper_expand (P : Pat) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hE : Nonempty P.E)
    (hU : P.Upper x) (k : ℕ) : (P.expand k).Upper (((k : ℝ)+2-x)⁻¹) := by
  classical
  have hb : 1 ≤ (k : ℝ)+2-x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  apply regularUpper _ (inv_pos.mpr (zero_lt_one.trans_le hb)) (inv_le_one_of_one_le₀ hb)
  intro t ht K hK
  obtain ⟨B, hB, hprev⟩ := hU t ht
  obtain ⟨C, hC, hlink⟩ := linkLemma k (Fintype.card (P.PV t)+1) K (by omega) hK
  obtain ⟨M, hM⟩ := exists_nat_gt (max (C : ℝ) ((C : ℝ)*B*(2*(K : ℝ))^(1+x)))
  have hCM : C < M := by exact_mod_cast (le_max_left ..).trans_lt hM
  refine ⟨M, by omega, ?_⟩
  intro V _ G _ c proper d hdM hdn hn hdv
  obtain ⟨L,hr | hl⟩ := hlink G c proper d (by omega) hn hdv
  · exact L.lift_occurs proper ht hE (L.occurs_of_complete P t hr.2.2 (by omega) (by omega))
  · apply L.lift_occurs proper ht hE
    apply hprev L.aux L.side L.side_proper
    rw [L.card_aux_edgeFinset, Fintype.card_sum]
    exact light_dense hx₀ hx₁ hB hC (by omega : 0 < M) hn (by omega) ((le_max_right ..).trans_lt hM)
      hdn hl.1 hl.2

end ET
