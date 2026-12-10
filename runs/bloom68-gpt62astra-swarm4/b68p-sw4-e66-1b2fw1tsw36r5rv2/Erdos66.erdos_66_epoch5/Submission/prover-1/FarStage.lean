import Submission.StageData

/-! # Uniform scheduler bounds for two far-apart stages

At lag 32, write `s`, `t`, `j` for the stages of `x`, `y`, `n = x + y`.
If `s + 2 ≤ t`, a single cutoff on `x` suffices for all the estimates in
`FarFacts`. In particular, only the bottom estimate needs `S.D t ≤ x`.
-/
namespace Erdos66.Schedule.Ladder
open Filter

variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable (S : Schedule.Ladder P a r F c pad)

/-- Stage membership uses a closed lower endpoint and an open upper endpoint. -/
structure FarFacts (n x y : ℕ) : Prop where
  x_le_y : x ≤ y
  n_le_two_y : n ≤ 2*y
  x_pos : 0 < x
  s_le_t : S.occ 32 x ≤ S.occ 32 y
  t_le_j : S.occ 32 y ≤ S.occ 32 n
  stage_x : S.B (S.occ 32 x + 32) ≤ x ∧ x < S.B (S.occ 32 x + 33)
  stage_y : S.B (S.occ 32 y + 32) ≤ y ∧ y < S.B (S.occ 32 y + 33)
  stage_n : S.B (S.occ 32 n + 32) ≤ n ∧ n < S.B (S.occ 32 n + 33)
  two_Bx_le : 2 * S.B (S.occ 32 x) ≤ x
  two_By_le : 2 * S.B (S.occ 32 y) ≤ y
  log_ratio_x : Real.log ((n:ℝ)+1) / (4*(S.k (S.occ 32 n):ℝ)^192) ≤ Real.log ((n:ℝ)/x)
  log_ratio_B : Real.log ((n:ℝ)+1) / (4*(S.k (S.occ 32 n):ℝ)^192) ≤
    Real.log ((n:ℝ)/S.B (S.occ 32 y))
  log_bottom : S.D (S.occ 32 y) ≤ x → Real.log ((n:ℝ)+1) / (8*(S.k (S.occ 32 n):ℝ)^192) ≤
    Real.log (S.D (S.occ 32 x))
  quartic : ((S.occ 32 n : ℝ) + S.A)^4 ≤ Real.log n

/-- The quartic barrier transfers to a target in a proper stage, at any lag. -/
theorem occ_quartic_le_log {lag n : ℕ} (hn : S.B lag ≤ n) :
    ((S.occ lag n : ℝ) + S.A)^4 ≤ Real.log n := by
  have h := (S.B_strict.monotone (Nat.le_add_right (S.occ lag n) lag)).trans (S.occ_spec hn).1
  exact (S.large _).trans (Real.log_le_log (by exact_mod_cast S.B_pos _) (by exact_mod_cast h))

private theorem two_B_le_start (s : ℕ) : 2 * S.B s ≤ S.B (s+32) := by
  have h : S.B s < S.B (s+32) := S.B_strict (by omega)
  by_contra! hlt
  exact h.ne' (Nat.eq_of_dvd_of_lt_two_mul (S.B_pos _).ne' (S.B_dvd_B (by omega)) hlt)

private theorem log_succ_le_twice {n z : ℕ} (hnz : n ≤ 2*z) (hz : 3 ≤ z) :
    Real.log ((n:ℝ)+1) ≤ 2*Real.log z := by
  have hsq : n+1 ≤ z^2 := by nlinarith only [hnz, hz, Nat.mul_le_mul_left z hz]
  calc
    _ ≤ Real.log ((z:ℝ)^2) := Real.log_le_log (by positivity) (by exact_mod_cast hsq)
    _ = _ := by norm_num [Real.log_pow]

/-- A single unused stage step supplies the ratio bound for every denominator
up to `B (t+31)`. The tier at that step need not equal the target tier. -/
private theorem far_ratio {n t j : ℕ} (hc : 34 ≤ c) (htj : t ≤ j) (ht : 3 ≤ S.k t)
    (hn : S.B (t+32) ≤ n) (hl : Real.log ((n:ℝ)+1) ≤ 2*Real.log n)
    {z : ℕ} (hz : 0 < z) (hzb : z ≤ S.B (t+31)) :
    Real.log ((n:ℝ)+1) / (4*(S.k j:ℝ)^192) ≤ Real.log ((n:ℝ)/z) := by
  have hk : 0 < (S.k j:ℝ) := by exact_mod_cast S.W.positive j
  have hk' : 0 < (S.k (t+31):ℝ) := by exact_mod_cast S.W.positive (t+31)
  have h1 : (1:ℝ) ≤ S.k j := by exact_mod_cast S.W.positive j
  have hspan : S.k (t+31) ≤ S.k j + 1 :=
    (S.W.span t (t+31) (by omega)).trans (Nat.succ_le_succ (S.W.mono htj))
  have hcap : (S.k (t+31):ℝ) ≤ 2*(S.k j:ℝ)^192 := by
    have hspan' : (S.k (t+31):ℝ) ≤ (S.k j:ℝ)+1 := by exact_mod_cast hspan
    linarith only [hspan', h1, le_self_pow₀ h1 (by decide : 192 ≠ 0)]
  have hgap := S.lag_gap (t+31) 1 n (by omega)
    (ht.trans (S.W.mono (Nat.le_add_right t 31))) hn
  have hB : 0 < (S.B (t+31):ℝ) := by exact_mod_cast S.B_pos _
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (S.B_pos _).trans_le hn
  calc
    _ ≤ Real.log n / (S.k (t+31):ℝ) := by
      apply (div_le_div_iff₀ (by positivity) hk').2
      calc
        _ ≤ (2*Real.log n) * (2*(S.k j:ℝ)^192) :=
          mul_le_mul hl hcap hk'.le (by positivity)
        _ = _ := by ring
    _ ≤ Real.log ((n:ℝ)/S.B (t+31)) := by
      simpa only [Nat.cast_one, div_mul_eq_mul_div, one_mul] using hgap
    _ ≤ _ := Real.log_le_log (div_pos hn' hB)
      (div_le_div_of_nonneg_left hn'.le (by exact_mod_cast hz) (by exact_mod_cast hzb))

/-- Pointwise version: beyond startup it suffices to check the old tier only. -/
theorem farFacts_of_tier (hc : 34 ≤ c) {n x y : ℕ} (hx : S.B 32 ≤ x) (hsum : x+y = n)
    (hsep : S.occ 32 x + 2 ≤ S.occ 32 y) (hk : 2048 ≤ S.k (S.occ 32 x))
    (hl : 8 ≤ Real.log (S.k (S.occ 32 x))) : S.FarFacts n x y := by
  let s := S.occ 32 x
  let t := S.occ 32 y
  let j := S.occ 32 n
  change s+2 ≤ t at hsep
  have hxy : x ≤ y := by
    by_contra! h
    have hts : t ≤ s := S.occ_mono 32 h.le
    omega
  have hyn : y ≤ n := by omega
  have hn2 : n ≤ 2*y := by omega
  have hx3 : 3 ≤ x := (by decide : 3 ≤ 32).trans ((S.B_strict.id_le 32).trans hx)
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := hx0.trans_le hxy
  have hst : s ≤ t := by omega
  have htj : t ≤ j := S.occ_mono 32 hyn
  have hxs : S.B (s+32) ≤ x ∧ x < S.B (s+33) := S.occ_spec hx
  have hys : S.B (t+32) ≤ y ∧ y < S.B (t+33) := S.occ_spec (hx.trans hxy)
  have hn := (hx.trans hxy).trans hyn
  have hly := log_succ_le_twice hn2 (hx3.trans hxy)
  have hln := log_succ_le_twice (show n ≤ 2*n by omega) ((hx3.trans hxy).trans hyn)
  have hkt : 3 ≤ S.k t := (show 3 ≤ 2048 by decide).trans (hk.trans (S.W.mono hst))
  have gap (z : ℕ) := S.far_ratio hc htj hkt (hys.1.trans hyn) hln (z := z)
  refine ⟨hxy, hn2, hx0, hst, htj, hxs, hys, S.occ_spec hn,
    (S.two_B_le_start s).trans hxs.1, (S.two_B_le_start t).trans hys.1,
    gap x hx0 (hxs.2.le.trans (S.B_strict.monotone (by omega))),
    gap (S.B t) (S.B_pos t) (S.B_strict.monotone (Nat.le_add_right t 31)), ?_, S.occ_quartic_le_log hn⟩
  intro hd
  have hb := S.remote_bottom (j := t) (t := s) (e := 33) (n := y) (by omega) hst
    ((by decide : 8 ≤ 2048).trans hk) hl ((by decide : 32*33 ≤ 2048).trans hk)
    (hd.trans hxs.2.le) hy0 hys.2.le
  have hpow : (S.k t:ℝ)^192 ≤ (S.k j:ℝ)^192 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast S.W.mono htj) _
  have hk0 : 0 < (S.k j:ℝ) := by exact_mod_cast S.W.positive j
  change Real.log ((n:ℝ)+1) / (8*(S.k j:ℝ)^192) ≤ Real.log (S.D s)
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ 2*Real.log y := hly
    _ ≤ 2*(4*(S.k j:ℝ)^192*Real.log (S.D s)) := by
      apply mul_le_mul_of_nonneg_left (hb.trans ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
        (Real.log_natCast_nonneg _)
    _ = _ := by ring

/-- One trimmed initial segment works for every far pair and every target. -/
theorem exists_farFacts (hc : 34 ≤ c) : ∃ N : ℕ, ∀ n x y : ℕ, N ≤ x → x+y = n →
    S.occ 32 x + 2 ≤ S.occ 32 y → S.FarFacts n x y := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp S.W.divergent)
  obtain ⟨u, hu⟩ := eventually_atTop.1 <|
    (S.W.divergent.eventually_ge_atTop 2048).and (hlog.eventually_ge_atTop 8)
  refine ⟨S.B (u+32), ?_⟩
  intro n x y hx hsum hsep
  have hx32 := (S.B_strict.monotone (show 32 ≤ u+32 by omega)).trans hx
  have hus : u ≤ S.occ 32 x := by
    have := S.B_strict.lt_iff_lt.mp (hx.trans_lt (S.occ_spec hx32).2)
    omega
  exact S.farFacts_of_tier hc hx32 hsum hsep (hu _ hus).1 (hu _ hus).2

end Erdos66.Schedule.Ladder
