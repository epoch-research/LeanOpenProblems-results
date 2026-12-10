import Submission.Proof.Work8.PrimeDyad

/-! # From a finite decoder score to raw harmonic agreement

The target is a whole dyad. Its alphabet size `Q=2^(d+1)` costs only a
logarithm relative to its cardinality. A logarithmic cost for each of at
most `H` earlier axes is harmless since `k,H` are fixed before the onset.
-/
set_option autoImplicit false
open Finset Real Filter
namespace Recall7

/-- Cancel both target alphabet scales before absorbing the logarithmic factors. -/
theorem score_cancel {β S good Q D T m : ℝ} (hS : 0 < S) (hQ : 0 ≤ Q)
    (_hD : 0 ≤ D) (hT : 0 ≤ T) (hm : 0 ≤ m) (hwidth : Q ≤ D*S)
    (hraw : good ≤ m*Q) (hscore : (β*S)^2 ≤ good*(Q*T)) : β^2 ≤ m*D^2*T := by
  apply le_of_mul_le_mul_right (a := S^2) _ (sq_pos_of_pos hS)
  calc
    β^2 * S^2 = (β*S)^2 := (mul_pow ..).symm
    _ ≤ good*(Q*T) := hscore
    _ ≤ (m*Q)*(Q*T) := mul_le_mul_of_nonneg_right hraw (mul_nonneg hQ hT)
    _ = (m*Q^2)*T := by ring
    _ ≤ (m*(D*S)^2)*T := by gcongr
    _ = _ := by ring

private lemma logLoss (n : ℕ) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, 2*(C*log L)^n ≤ L^ε := by
  have h := ((isLittleO_log_rpow_rpow_atTop (n:ℝ) hε).const_mul_left (2*C^n)).bound (c := 1) one_pos
  filter_upwards [eventually_gt_atTop (0:ℝ), h] with L hL h'
  calc
    _ = (2 * C^n) * (log L)^n := by rw [mul_pow]; ring
    _ ≤ _ := (Real.le_norm_self _).trans (by
      simpa only [Real.rpow_natCast, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le ε)] using h')

/-- The exact score from `Grid15.select_word` with `b=L^(-1.1k)`.
Its `G` can be an arbitrary agreement filter inside the physical last dyad. -/
theorem eventually_raw (k H : ℕ) (hk : 1 ≤ k) (C : ℝ) : ∀ᶠ L : ℝ in atTop,
    ∀ (d r : ℕ) (J : ℝ) (G : Finset ℕ), r ≤ H →
      L^(40*(k:ℝ)) ≤ (2:ℝ)^d → (2:ℝ)^(d+1) ≤ L^(60*(k:ℝ)) →
      0 ≤ J → J ≤ C*(1+log L) → G ⊆ Box8.primeDyad d →
      (L^(-1.1*(k:ℝ)) * (Box8.primeDyad d).card)^2 ≤
        (G.card : ℝ) * ((2:ℝ)^(d+1)*(1+log ((2:ℝ)^(d+1)))^3*(J+J^r)) →
      L^(-3*(k:ℝ)) ≤ ∑ p ∈ G, 1/(p:ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  let V := 60*(k:ℝ)
  let D := Box8.primeDyadLogCost V
  let K := 2 + 2*D + 2*|C| + V
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hD : 0 < D := Box8.primeDyadLogCost_pos hV
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg C]
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Box8.eventually_primeDyad_width_le (u:=40*(k:ℝ)) (by positivity) V,
    logLoss (H+6) (ε:=0.8*(k:ℝ)) (by positivity) K]
      with L hL hlog hw hLoss
  intro d r J G hr hlo hhi hJ hJC hG hs
  set S := Box8.primeDyad d
  set P := (2:ℝ)^d
  set Q := (2:ℝ)^(d+1)
  have hPQ : Q = 2*P := by dsimp [P,Q]; ring
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQ₁ : 1 ≤ Q := one_le_pow₀ (by norm_num) ..
  have hSwidth : P ≤ D * log L * (S.card:ℝ) := hw d hlo (by
    have hu : Q ≤ L^V := hhi
    nlinarith only [hPQ, hu, hQ])
  have hSp : 0 < (S.card:ℝ) := by
    by_contra! hh
    have z := le_antisymm hh (Nat.cast_nonneg S.card)
    rw [z,mul_zero] at hSwidth
    linarith only [hPQ,hQ,hSwidth]
  let U := K*log L
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hK hlog
  have h0L : 0 < L := zero_lt_one.trans_le hL
  have hKU : 2*D*log L ≤ U := by
    apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ log L)
    dsimp [K]; linarith [abs_nonneg C]
  have hwidth : Q ≤ U*(S.card:ℝ) := by
    rw [hPQ]
    exact (show 2*P ≤ (2*D*log L)*S.card by linarith only [hSwidth]).trans
      (mul_le_mul_of_nonneg_right hKU (Nat.cast_nonneg _))
  have hcost : 1 + log Q ≤ U := by
    have hlogQ := Real.log_le_log hQ hhi
    rw [Real.log_rpow h0L] at hlogQ
    have hV1 : 1+V ≤ K := by dsimp [K]; linarith [abs_nonneg C]
    calc
      1+log Q ≤ (1+V)*log L := by dsimp [V] at *; linarith
      _ ≤ U := mul_le_mul_of_nonneg_right hV1 (by linarith)
  have hJU : J ≤ U := by
    calc
      J ≤ C*(1+log L) := hJC
      _ ≤ |C| * (1+log L) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |C| * (2*log L) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = (2*|C|)*log L := by ring
      _ ≤ U := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        dsimp [K]; linarith
  have hJr : J + J^r ≤ 2*U^(H+1) := by
    have A : J^r ≤ U^(H+1) := (pow_le_pow_left₀ hJ hJU _).trans (pow_le_pow_right₀ hU (by omega))
    have B : U ≤ U^(H+1) := by simpa using pow_le_pow_right₀ hU (show 1≤H+1 by omega)
    linarith only [hJU,A,B]
  have hlogQ₀ : 0 ≤ 1+log Q := by linarith [log_nonneg hQ₁]
  let T := (1+log Q)^3*(J+J^r)
  let m := ∑ p ∈ G, 1/(p:ℝ)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hraw : (G.card:ℝ) ≤ m*Q := (div_le_iff₀ hQ).mp
    (by simpa only [hPQ,P] using Box8.primeDyad_card_div_le_harmonic hG)
  have hscore : (L^(-1.1*(k:ℝ)))^2 ≤ m*U^2*T :=
    score_cancel hSp hQ.le (by linarith) (by dsimp [T]; positivity) hm hwidth hraw (by
      dsimp only [T]; simpa only [mul_assoc] using hs)
  have hT : U^2*T ≤ L^(0.8*(k:ℝ)) := by
    apply le_trans _ hLoss
    calc
      U^2*T ≤ U^2*(U^3*(2*U^(H+1))) := by dsimp [T]; gcongr
      _ = 2*(K*log L)^(H+6) := by dsimp [U]; rw [pow_add, pow_succ]; ring
  have hsq : (L^(-1.1*(k:ℝ)))^2 = L^(-3*(k:ℝ))*L^(0.8*(k:ℝ)) := by
    rw [pow_two, ← Real.rpow_add h0L, ← Real.rpow_add h0L]; congr 1; ring
  apply le_of_mul_le_mul_right (a := L^(0.8*(k:ℝ))) _ (rpow_pos_of_pos h0L _)
  rw [← hsq]
  exact hscore.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hT hm)

/-- A raw bound on the selected dyad gives the same raw bound on any prime
set containing the specified common band. -/
theorem lift_harmonic {d : ℕ} {L u v : ℝ} {T : Finset ℕ} {test : ℕ → Prop}
    [DecidablePred test] (hlo : L^u ≤ (2:ℝ)^d) (hhi : (2:ℝ)^(d+1) ≤ L^v)
    (hT : ∀ p:ℕ, p.Prime → L^u ≤ p → (p:ℝ) ≤ L^v → p ∈ T) :
    (∑ p ∈ (Box8.primeDyad d).filter test, 1/(p:ℝ)) ≤
      ∑ p ∈ T.filter test, 1/(p:ℝ) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨hpd,hpt⟩ := mem_filter.mp hp
  change p ∈ (Ico (2^d) (2^(d+1))).filter Nat.Prime at hpd
  obtain ⟨hpb,hpp⟩ := mem_filter.mp hpd
  obtain ⟨h1,h2⟩ := mem_Ico.mp hpb
  exact mem_filter.mpr ⟨hT p hpp (hlo.trans (by exact_mod_cast h1))
    ((show (p:ℝ) ≤ (2:ℝ)^(d+1) by exact_mod_cast h2.le).trans hhi),hpt⟩

end Recall7
