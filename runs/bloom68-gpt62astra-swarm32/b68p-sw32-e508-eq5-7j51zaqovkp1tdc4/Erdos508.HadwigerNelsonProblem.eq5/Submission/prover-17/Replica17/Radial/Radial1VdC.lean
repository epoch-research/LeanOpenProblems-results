import Submission.Replica17.Radial.Radial1API
import Submission.Replica17.Radial.Radial1Poly

/-! # Polynomial cancellation by scalar van der Corput differencing

We use the mean only on scalar functions. Positivity of a pointwise squared norm
controls a finite sum of translates, without a measurability assumption on the action.
-/

namespace Radial1

open Finset
open scoped RealInnerProductSpace

universe u

private theorem small_zero : Small (0 : ℝ → ℝ) :=
  ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩

private theorem small_add {f g : ℝ → ℝ} (hf : Small f) (hg : Small g) : Small (f + g) := by
  obtain ⟨R, M, hR, hM, hfb, hfz⟩ := hf
  obtain ⟨S, N, hS, hN, hgb, hgz⟩ := hg
  refine ⟨max R S, M + N, hR.trans (le_max_left _ _), add_nonneg hM hN, ?_, ?_⟩
  · exact fun t => (abs_add_le (f t) (g t)).trans (add_le_add (hfb t) (hgb t))
  · intro t ht
    simp [hfz t ((le_max_left _ _).trans_lt ht), hgz t ((le_max_right _ _).trans_lt ht)]

private theorem small_smul (a : ℝ) {f : ℝ → ℝ} (hf : Small f) : Small (a • f) := by
  obtain ⟨R, M, hR, hM, hfb, hfz⟩ := hf
  refine ⟨R, |a| * M, hR, mul_nonneg (abs_nonneg _) hM, ?_, ?_⟩
  · intro t
    change |a * f t| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfb t) (abs_nonneg _)
  · intro t ht
    simp [hfz t ht]

private theorem small_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Small (f i)) : Small (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero
  | insert i s hi ih => simpa [sum_insert hi] using small_add (hf i) ih

private theorem app_sum (L : Mean) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Small (f i)) : L.app (∑ i ∈ s, f i) = ∑ i ∈ s, L.app (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.smul 0 small_zero
  | insert i s hi ih => simp [sum_insert hi, L.add (hf i) (small_sum s f hf), ih]

section ScalarEstimate

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem young_inner (x y : H) (r : ℝ) :
    0 ≤ ⟪x, x⟫ + r ^ 2 * ⟪y, y⟫ + (-2 * r) * ⟪x, y⟫ := by
  have h := real_inner_self_nonneg (x := x - r • y)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x y] at h
  linarith only [h]

/-- A scalar Gram estimate: arbitrarily many pairwise mean-orthogonal vectors with
identical diagonal and identical pairing against a *single* test function have zero pairing. -/
private theorem gram_cancel (L : Mean) (X : ℕ → ℝ → H) (U : ℝ → H) (A B : ℝ)
    (hF : ∀ i, Small (fun t => ⟪X i t, U t⟫))
    (hG : ∀ i j, Small (fun t => ⟪X i t, X j t⟫))
    (hD : Small (fun t => ⟪U t, U t⟫))
    (hA : ∀ i, L.app (fun t => ⟪X i t, U t⟫) = A)
    (hB : ∀ i j, L.app (fun t => ⟪X i t, X j t⟫) = if i = j then B else 0) : A = 0 := by
  classical
  let F i t := ⟪X i t, U t⟫
  let G i j t := ⟪X i t, X j t⟫
  let D t := ⟪U t, U t⟫
  have estimate (n : ℕ) (r : ℝ) :
      0 ≤ (n : ℝ) * B + r ^ 2 * L.app D + (-2 * r) * (n * A) := by
    let fs := ∑ i ∈ range n, F i
    let gs := ∑ i ∈ range n, ∑ j ∈ range n, G i j
    have hf : Small fs := small_sum _ _ hF
    have hg : Small gs := small_sum _ _ (fun i => small_sum _ _ (hG i))
    have mf : L.app fs = n * A := by
      rw [show L.app fs = _ from app_sum L (range n) F hF]
      simp [F, hA]
    have mg : L.app gs = n * B := by
      rw [show L.app gs = _ from app_sum L (range n) _ (fun i => small_sum _ _ (hG i))]
      simp_rw [app_sum L (range n) (G _) (hG _)]
      simp +contextual [G, hB]
    have h := L.pos (small_add (small_add hg (small_smul (r ^ 2) hD))
        (small_smul (-2 * r) hf)) (fun t => by
      have hy := young_inner (∑ i ∈ range n, X i t) (U t) r
      simp only [sum_inner] at hy
      simpa only [fs, gs, F, G, D, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, inner_sum] using hy)
    rwa [L.add (small_add hg (small_smul (r ^ 2) hD)) (small_smul (-2 * r) hf),
      L.add hg (small_smul (r ^ 2) hD), L.smul _ hD, L.smul _ hf, mf, mg] at h
  -- If A ≠ 0, choose r so that the negative term beats the diagonal by n.
  by_contra hne
  let r := (B + 1) / (2 * A)
  have hr : 2 * r * A = B + 1 := by dsimp [r]; field_simp
  obtain ⟨n, hn⟩ := exists_nat_gt (r ^ 2 * L.app D)
  nlinarith only [estimate n r, hn, congrArg (fun z : ℝ => z * n) hr]

private theorem small_inner_of_bounds {X Y : ℝ → H} {R M N : ℝ} (hR : 0 ≤ R)
    (hX : ∀ t, ‖X t‖ ≤ M) (hY : ∀ t, ‖Y t‖ ≤ N) (hZ : ∀ t, R < |t| → X t = 0) :
    Small (fun t => ⟪X t, Y t⟫) := by
  have hM := (norm_nonneg (X 0)).trans (hX 0)
  have hN := (norm_nonneg (Y 0)).trans (hY 0)
  refine ⟨R, M * N, hR, mul_nonneg hM hN, ?_, ?_⟩
  · exact fun t => (abs_real_inner_le_norm _ _).trans (mul_le_mul (hX t) (hY t) (norm_nonneg _) hM)
  · intro t ht
    simp [hZ t ht]

/-- Scalar van der Corput for a bounded, boundedly supported vector-valued function.
The cutoff `U` equals `w` on the common support of *all* the chosen translates. -/
private theorem cancel_of_translates (L : Mean) (W : ℝ → H) (w : H) {R M : ℝ}
    (hR : 0 ≤ R) (hW : ∀ t, ‖W t‖ ≤ M) (hZ : ∀ t, R < |t| → W t = 0)
    (horth : ∀ a b : ℝ, a ≠ b → L.app (fun t => ⟪W (t + a), W (t + b)⟫) = 0) :
    L.app (fun t => ⟪W t, w⟫) = 0 := by
  classical
  let s (i : ℕ) := ((i : ℝ) + 2)⁻¹
  have hinj : Function.Injective s := by
    intro i j hij
    have hh := inv_inj.mp hij
    exact_mod_cast add_right_cancel hh
  have hs (i : ℕ) : |s i| ≤ 1 := by
    dsimp [s]
    rw [abs_of_nonneg (by positivity)]
    apply inv_le_one_of_one_le₀
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  let X i t := W (t + s i)
  let U (t : ℝ) := if |t| ≤ R + 1 then w else 0
  have hX (i t) : ‖X i t‖ ≤ M := hW _
  have hXZ (i t) (ht : R + 1 < |t|) : X i t = 0 := by
    apply hZ
    have h : |t| ≤ |t + s i| + |s i| := by simpa using abs_sub (t + s i) (s i)
    linarith only [ht, h, hs i]
  have hU (t) : ‖U t‖ ≤ ‖w‖ := by dsimp [U]; split <;> simp
  have hUZ (t) (ht : R + 1 < |t|) : U t = 0 := if_neg ht.not_ge
  have hR' : 0 ≤ R + 1 := by linarith
  refine gram_cancel L X U _ (L.app (fun t => ⟪W t, W t⟫))
    (fun i => small_inner_of_bounds hR' (hX i) hU (hXZ i))
    (fun i j => small_inner_of_bounds hR' (hX i) (hX j) (hXZ i))
    (small_inner_of_bounds hR' hU hU hUZ) ?_ ?_
  · intro i
    have he : (fun t => ⟪X i t, U t⟫) = (fun t => ⟪X i t, w⟫) := by
      funext t
      by_cases h : |t| ≤ R + 1
      · simp [U, h]
      · simp [hXZ i t (lt_of_not_ge h)]
    rw [he]
    exact L.trans (small_inner_of_bounds hR hW (fun _ => le_refl ‖w‖) hZ) (s i)
  · intro i j
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      exact L.trans (small_inner_of_bounds hR hW hW hZ) (s i)
    · rw [if_neg he]
      exact horth _ _ (fun h => he (hinj h))

end ScalarEstimate

private theorem weight_small (φ : ℝ → ℝ) (hφ : Continuous φ) (hcs : HasCompactSupport φ) :
    Small φ := by
  obtain ⟨R, hR, hR'⟩ := hcs.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hφ
  refine ⟨R, M, hR.le, (norm_nonneg _).trans (hM 0), fun t => hM t, ?_⟩
  intro t ht
  by_contra hn
  exact ht.not_ge (hR' t (subset_tsupport φ hn))

private theorem inner_op_sub {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ρ : Rep ℝ H) (a b : ℝ) (v : H) : ⟪ρ.op a v, ρ.op b v⟫ = ⟪ρ.op (a - b) v, v⟫ := by
  have h : ρ.op a v = ρ.op b (ρ.op (a - b) v) := by
    rw [← ρ.add_op, add_sub_cancel]
  rw [h, (ρ.op b).inner_map_map]

/-- Linear cancellation for a singular vector implies cancellation for every nonconstant
real polynomial, with any continuous compactly supported real weight. -/
theorem poly_cancel {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Mean) (hL : LinearCancellation.{u} L) (ρ : Rep ℝ H) (v w : H)
    (hv : ∀ y, Continuous (fun t : ℝ => ρ.op t y) → inner ℝ v y = 0)
    (P : Polynomial ℝ) (hP : 0 < P.natDegree) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hcs : HasCompactSupport φ) : L.app (fun t => φ t * inner ℝ (ρ.op (P.eval t) v) w) = 0 := by
  classical
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P w φ with
  | h d ih =>
    by_cases hone : P.natDegree = 1
    · obtain ⟨a, b, ha, he⟩ := exists_eval_eq_mul_add_of_natDegree_eq_one P hone
      simpa only [he] using hL H ρ v w hv a b ha φ hφ hcs
    obtain ⟨R, M, hR, _, hM, hZ⟩ := weight_small φ hφ hcs
    let W (t : ℝ) := φ t • ρ.op (P.eval t) v
    have hW (t : ℝ) : ‖W t‖ ≤ M * ‖v‖ := by
      dsimp [W]
      rw [norm_smul, LinearIsometry.norm_map]
      exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
    have hWZ (t : ℝ) (ht : R < |t|) : W t = 0 := by simp [W, hZ t ht]
    have horth (a b : ℝ) (hab : a ≠ b) : L.app (fun t => ⟪W (t + a), W (t + b)⟫) = 0 := by
      let Q := P.comp (Polynomial.X + Polynomial.C a) - P.comp (Polynomial.X + Polynomial.C b)
      have hdQ : Q.natDegree = P.natDegree - 1 := natDegree_comp_X_add_C_sub_comp_X_add_C P a b hab
      have hpos : 0 < Q.natDegree := by omega
      have hlt : Q.natDegree < d := by omega
      let ψ (t : ℝ) := φ (t + a) * φ (t + b)
      have hψ : Continuous ψ := (hφ.comp (continuous_id.add continuous_const)).mul
        (hφ.comp (continuous_id.add continuous_const))
      have hcψ : HasCompactSupport ψ := (hcs.comp_homeomorph (Homeomorph.addRight a)).mul_right
      have hInd : L.app (fun t => ψ t * ⟪ρ.op (Q.eval t) v, v⟫) = 0 := by
        apply ih Q.natDegree hlt <;> first | assumption | rfl
      simpa only [W, ψ, Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, real_inner_smul_left, real_inner_smul_right,
        inner_op_sub, mul_assoc, mul_left_comm] using hInd
    simpa only [W, real_inner_smul_left] using cancel_of_translates L W w hR hW hWZ horth

end Radial1
