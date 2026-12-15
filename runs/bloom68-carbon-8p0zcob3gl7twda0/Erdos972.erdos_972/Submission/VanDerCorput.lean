import Submission.TypeISums

/-!
# Van der Corput's A-Process (Weyl Differencing Inequality)

This module proves **Van der Corput's Fundamental Weyl-Differencing Inequality**
(`van_der_corput_weyl_diff_le`): for any real phase `f : ℕ → ℝ`, length `N : ℕ`, and shift
parameter `H ≥ 1`,
`H ^ 2 * ((∑_{n < N} cos(2π f(n)))^2 + (∑_{n < N} sin(2π f(n)))^2) ≤
  (N + H) * (N * H + 2 * ∑_{k ∈ Ico 1 H} (H - k) * |∑_{n < N - k} cos(2π (f(n + k) - f(n)))|)`.

Iterating `van_der_corput_weyl_diff_le` (`k`-th derivative process) together with
`addCharNormSq_le` (`Submission/TypeISums.lean`) is the analytic engine behind exponential-sum
bounds for `∑_{n ~ M} n^{i t}` and the Vinogradov–Korobov zero-free region.
-/

open scoped BigOperators

namespace Erdos972

noncomputable section

/-- Van der Corput's Weyl-differencing inequality (A-process) on `Finset.range N`. -/
theorem van_der_corput_weyl_diff_le (f : ℕ → ℝ) (N : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    (H : ℝ) ^ 2 *
      ((∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * f n)) ^ 2 +
       (∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * f n)) ^ 2) ≤
      ((N + H : ℕ) : ℝ) *
        ((N : ℝ) * (H : ℝ) +
         2 * ∑ k ∈ Finset.Ico 1 H, ((H - k : ℕ) : ℝ) *
           |∑ n ∈ Finset.range (N - k), Real.cos (2 * Real.pi * (f (n + k) - f n))|) := by
  classical
  let M_set : Finset ℤ := Finset.Ico (0 : ℤ) ((N + H : ℕ) : ℤ)
  let cZ : ℤ → ℝ := fun z ↦ if 0 ≤ z ∧ z < (N : ℤ) then Real.cos (2 * Real.pi * f z.toNat) else 0
  let sZ : ℤ → ℝ := fun z ↦ if 0 ≤ z ∧ z < (N : ℤ) then Real.sin (2 * Real.pi * f z.toNat) else 0
  -- Shift-invariance of summing `cZ (m - h)` and `sZ (m - h)` over `m ∈ Ico 0 (N + H)` for `h < H`
  have hshift_sum : ∀ (g : ℕ → ℝ) (h : ℕ), h < H →
      (∑ m ∈ M_set, (if 0 ≤ m - (h : ℤ) ∧ m - (h : ℤ) < (N : ℤ) then g (m - (h : ℤ)).toNat else 0)) =
        ∑ n ∈ Finset.range N, g n := by
    intro g h hh
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ ↦ (m - (h : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨h0, hlt⟩
      exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq
      rcases (Finset.mem_filter.mp hm₁).2 with ⟨h0₁, _⟩
      rcases (Finset.mem_filter.mp hm₂).2 with ⟨h0₂, _⟩
      omega
    · intro n hn
      have hnlt : n < N := Finset.mem_range.mp hn
      refine ⟨(n : ℤ) + (h : ℤ), ?_, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · intro m _
      rfl
  have hH_cos : (H : ℝ) * (∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * f n)) =
      ∑ m ∈ M_set, ∑ h ∈ Finset.range H, cZ (m - (h : ℤ)) := by
    rw [Finset.sum_comm]
    calc
      (H : ℝ) * (∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * f n))
        = ∑ _h ∈ Finset.range H, (∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * f n)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ h ∈ Finset.range H, ∑ m ∈ M_set, cZ (m - (h : ℤ)) := by
            refine Finset.sum_congr rfl fun h hh ↦ ?_
            exact (hshift_sum (fun n ↦ Real.cos (2 * Real.pi * f n)) h (Finset.mem_range.mp hh)).symm
  have hH_sin : (H : ℝ) * (∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * f n)) =
      ∑ m ∈ M_set, ∑ h ∈ Finset.range H, sZ (m - (h : ℤ)) := by
    rw [Finset.sum_comm]
    calc
      (H : ℝ) * (∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * f n))
        = ∑ _h ∈ Finset.range H, (∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * f n)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ h ∈ Finset.range H, ∑ m ∈ M_set, sZ (m - (h : ℤ)) := by
            refine Finset.sum_congr rfl fun h hh ↦ ?_
            exact (hshift_sum (fun n ↦ Real.sin (2 * Real.pi * f n)) h (Finset.mem_range.mp hh)).symm
  -- Apply Cauchy–Schwarz over `m ∈ M_set`
  have hM_card : (M_set.card : ℝ) = ((N + H : ℕ) : ℝ) := by
    have hcardZ : M_set.card = N + H := by
      dsimp only [M_set]
      rw [Int.card_Ico]
      omega
    exact_mod_cast hcardZ
  have hcs_cos := Finset.sum_mul_sq_le_sq_mul_sq M_set (fun _ ↦ (1 : ℝ))
    (fun m ↦ ∑ h ∈ Finset.range H, cZ (m - (h : ℤ)))
  have hcs_sin := Finset.sum_mul_sq_le_sq_mul_sq M_set (fun _ ↦ (1 : ℝ))
    (fun m ↦ ∑ h ∈ Finset.range H, sZ (m - (h : ℤ)))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hM_card] at hcs_cos hcs_sin
  have hcs_both :
      (H : ℝ) ^ 2 *
        ((∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * f n)) ^ 2 +
         (∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * f n)) ^ 2) ≤
        ((N + H : ℕ) : ℝ) *
          ∑ m ∈ M_set,
            ((∑ h ∈ Finset.range H, cZ (m - (h : ℤ))) ^ 2 +
             (∑ h ∈ Finset.range H, sZ (m - (h : ℤ))) ^ 2) := by
    have hlhs : (H : ℝ) ^ 2 *
        ((∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * f n)) ^ 2 +
         (∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * f n)) ^ 2) =
        ((H : ℝ) * ∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * f n)) ^ 2 +
        ((H : ℝ) * ∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * f n)) ^ 2 := by ring
    rw [hlhs, hH_cos, hH_sin, Finset.sum_add_distrib, mul_add]
    linarith
  refine hcs_both.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- Expand inner squares and swap `m ∈ M_set` inside `(h₁, h₂) ∈ range H × range H`
  let corr : ℕ → ℕ → ℝ := fun h₁ h₂ ↦
    ∑ m ∈ M_set, (cZ (m - (h₁ : ℤ)) * cZ (m - (h₂ : ℤ)) + sZ (m - (h₁ : ℤ)) * sZ (m - (h₂ : ℤ)))
  have hexp_inner :
      ∑ m ∈ M_set,
        ((∑ h ∈ Finset.range H, cZ (m - (h : ℤ))) ^ 2 +
         (∑ h ∈ Finset.range H, sZ (m - (h : ℤ))) ^ 2) =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, corr h₁ h₂ := by
    have hpt : ∀ m,
        (∑ h ∈ Finset.range H, cZ (m - (h : ℤ))) ^ 2 +
        (∑ h ∈ Finset.range H, sZ (m - (h : ℤ))) ^ 2 =
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            (cZ (m - (h₁ : ℤ)) * cZ (m - (h₂ : ℤ)) + sZ (m - (h₁ : ℤ)) * sZ (m - (h₂ : ℤ))) := by
      intro m
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h₁ _ ↦ (Finset.sum_add_distrib).symm
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_comm
  rw [hexp_inner]
  have hcorr_symm : ∀ h₁ h₂, corr h₁ h₂ = corr h₂ h₁ := by
    intro h₁ h₂; dsimp only [corr]; refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hcorr_diag : ∀ h ∈ Finset.range H, corr h h = (N : ℝ) := by
    intro h hh
    dsimp only [corr, cZ, sZ]
    have h1 : ∀ m : ℤ,
        ((if 0 ≤ m - (h : ℤ) ∧ m - (h : ℤ) < (N : ℤ) then Real.cos (2 * Real.pi * f (m - (h : ℤ)).toNat) else 0) *
         (if 0 ≤ m - (h : ℤ) ∧ m - (h : ℤ) < (N : ℤ) then Real.cos (2 * Real.pi * f (m - (h : ℤ)).toNat) else 0) +
         (if 0 ≤ m - (h : ℤ) ∧ m - (h : ℤ) < (N : ℤ) then Real.sin (2 * Real.pi * f (m - (h : ℤ)).toNat) else 0) *
         (if 0 ≤ m - (h : ℤ) ∧ m - (h : ℤ) < (N : ℤ) then Real.sin (2 * Real.pi * f (m - (h : ℤ)).toNat) else 0)) =
        if 0 ≤ m - (h : ℤ) ∧ m - (h : ℤ) < (N : ℤ) then (1 : ℝ) else 0 := by
      intro m
      split_ifs with hm
      · have hp := Real.sin_sq_add_cos_sq (2 * Real.pi * f (m - (h : ℤ)).toNat)
        linarith [sq (Real.cos (2 * Real.pi * f (m - (h : ℤ)).toNat)),
          sq (Real.sin (2 * Real.pi * f (m - (h : ℤ)).toNat))]
      · ring
    simp_rw [h1]
    rw [hshift_sum (fun _ ↦ (1 : ℝ)) h (Finset.mem_range.mp hh)]
    simp [Finset.sum_const, nsmul_eq_mul]
  -- Evaluate `corr h₁ h₂` for `h₂ < h₁ < H` (`k = h₁ - h₂`)
  have hcorr_gt : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H, h₂ < h₁ →
      corr h₁ h₂ = ∑ n ∈ Finset.range (N - (h₁ - h₂)),
        Real.cos (2 * Real.pi * (f (n + (h₁ - h₂)) - f n)) := by
    intro h₁ hh₁ h₂ _ hlt
    have hh₁_lt : h₁ < H := Finset.mem_range.mp hh₁
    set k := h₁ - h₂
    dsimp only [corr, cZ, sZ]
    have hpt : ∀ m : ℤ,
        ((if 0 ≤ m - (h₁ : ℤ) ∧ m - (h₁ : ℤ) < (N : ℤ) then Real.cos (2 * Real.pi * f (m - (h₁ : ℤ)).toNat) else 0) *
         (if 0 ≤ m - (h₂ : ℤ) ∧ m - (h₂ : ℤ) < (N : ℤ) then Real.cos (2 * Real.pi * f (m - (h₂ : ℤ)).toNat) else 0) +
         (if 0 ≤ m - (h₁ : ℤ) ∧ m - (h₁ : ℤ) < (N : ℤ) then Real.sin (2 * Real.pi * f (m - (h₁ : ℤ)).toNat) else 0) *
         (if 0 ≤ m - (h₂ : ℤ) ∧ m - (h₂ : ℤ) < (N : ℤ) then Real.sin (2 * Real.pi * f (m - (h₂ : ℤ)).toNat) else 0)) =
        if 0 ≤ m - (h₁ : ℤ) ∧ m - (h₂ : ℤ) < (N : ℤ) then
          Real.cos (2 * Real.pi * (f ((m - (h₁ : ℤ)).toNat + k) - f (m - (h₁ : ℤ)).toNat))
        else 0 := by
      intro m
      by_cases hcond : 0 ≤ m - (h₁ : ℤ) ∧ m - (h₂ : ℤ) < (N : ℤ)
      · have hc1 : 0 ≤ m - (h₁ : ℤ) ∧ m - (h₁ : ℤ) < (N : ℤ) := ⟨hcond.1, by omega⟩
        have hc2 : 0 ≤ m - (h₂ : ℤ) ∧ m - (h₂ : ℤ) < (N : ℤ) := ⟨by omega, hcond.2⟩
        repeat rw [if_pos hc1]
        repeat rw [if_pos hc2]
        rw [if_pos hcond]
        have hidx : (m - (h₂ : ℤ)).toNat = (m - (h₁ : ℤ)).toNat + k := by omega
        rw [hidx]
        have harg : 2 * Real.pi * (f ((m - (h₁ : ℤ)).toNat + k) - f (m - (h₁ : ℤ)).toNat) =
            2 * Real.pi * f ((m - (h₁ : ℤ)).toNat + k) - 2 * Real.pi * f (m - (h₁ : ℤ)).toNat := by ring
        rw [harg, Real.cos_sub]
        ring
      · rw [if_neg hcond]
        by_cases hc1 : 0 ≤ m - (h₁ : ℤ) ∧ m - (h₁ : ℤ) < (N : ℤ)
        · have hc2 : ¬ (0 ≤ m - (h₂ : ℤ) ∧ m - (h₂ : ℤ) < (N : ℤ)) := fun h2 ↦ hcond ⟨hc1.1, h2.2⟩
          repeat rw [if_pos hc1]
          repeat rw [if_neg hc2]
          ring
        · repeat rw [if_neg hc1]
          ring
    simp_rw [hpt, ← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ ↦ (m - (h₁ : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨h0, hltN⟩
      exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq
      rcases (Finset.mem_filter.mp hm₁).2 with ⟨h0₁, _⟩
      rcases (Finset.mem_filter.mp hm₂).2 with ⟨h0₂, _⟩
      omega
    · intro n hn
      have hn_lt : n < N - k := Finset.mem_range.mp hn
      refine ⟨(n : ℤ) + (h₁ : ℤ), ?_, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · intro m _
      rfl
  -- Split `(h₁, h₂)` into `h₁ = h₂`, `h₂ < h₁`, and `h₁ < h₂`
  have hsplit :
      ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, corr h₁ h₂ =
        (∑ h₁ ∈ Finset.range H, corr h₁ h₁) +
        (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun x ↦ x < h₁), corr h₁ h₂) +
        (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun x ↦ h₁ < x), corr h₁ h₂) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h₁ hh₁ ↦ ?_
    rw [← Finset.add_sum_erase (Finset.range H) _ hh₁]
    have hpart : (Finset.range H).erase h₁ =
        (Finset.range H).filter (fun x ↦ x < h₁) ∪ (Finset.range H).filter (fun x ↦ h₁ < x) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ⟨hne, hx⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
        fun h ↦ h.elim (fun ⟨hx, hlt⟩ ↦ ⟨hlt.ne, hx⟩) (fun ⟨hx, hgt⟩ ↦ ⟨hgt.ne', hx⟩)⟩
    have hdisj : Disjoint ((Finset.range H).filter (fun x ↦ x < h₁))
        ((Finset.range H).filter (fun x ↦ h₁ < x)) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    rw [hpart, Finset.sum_union hdisj, add_assoc]
  have hsymm_tri :
      ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun x ↦ h₁ < x), corr h₁ h₂ =
        ∑ h₂ ∈ Finset.range H, ∑ h₁ ∈ (Finset.range H).filter (fun x ↦ x < h₂), corr h₂ h₁ := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ ↦ Finset.sum_congr rfl fun h₁ _ ↦ ?_
    split_ifs with hlt
    · exact hcorr_symm h₁ h₂
    · rfl
  have hdiag_val : ∑ h₁ ∈ Finset.range H, corr h₁ h₁ = (N : ℝ) * (H : ℝ) := by
    rw [Finset.sum_congr rfl hcorr_diag, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  -- Group pairs `(h₁, h₂)` with `h₂ < h₁ < H` by `k = h₁ - h₂ ∈ Ico 1 H` (exact multiplicity `H - k`)
  let T_pairs := ((Finset.range H) ×ˢ (Finset.range H)).filter (fun p : ℕ × ℕ ↦ p.2 < p.1)
  have htri_le :
      ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun x ↦ x < h₁), corr h₁ h₂ ≤
        ∑ k ∈ Finset.Ico 1 H, ((H - k : ℕ) : ℝ) *
          |∑ n ∈ Finset.range (N - k), Real.cos (2 * Real.pi * (f (n + k) - f n))| := by
    let F_abs : ℕ → ℝ := fun k ↦
      |∑ n ∈ Finset.range (N - k), Real.cos (2 * Real.pi * (f (n + k) - f n))|
    have hstep1 :
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun x ↦ x < h₁), corr h₁ h₂ ≤
          ∑ p ∈ T_pairs, F_abs (p.1 - p.2) := by
      have heq_prod :
          ∑ p ∈ T_pairs, F_abs (p.1 - p.2) =
            ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun x ↦ x < h₁),
              F_abs (h₁ - h₂) := by
        dsimp only [T_pairs]
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun h₁ _ ↦ (Finset.sum_filter _ _).symm
      rw [heq_prod]
      refine Finset.sum_le_sum fun h₁ hh₁ ↦ Finset.sum_le_sum fun h₂ hh₂ ↦ ?_
      rcases Finset.mem_filter.mp hh₂ with ⟨hh₂_mem, hlt⟩
      rw [hcorr_gt h₁ hh₁ h₂ hh₂_mem hlt]
      exact le_abs_self _
    have hmaps_k : ∀ p ∈ T_pairs, p.1 - p.2 ∈ Finset.Ico 1 H := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hlt⟩
      have hh₁ : p.1 < H := Finset.mem_range.mp (Finset.mem_product.mp hp_prod).1
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hfiber_eq : ∀ k ∈ Finset.Ico 1 H,
        (T_pairs.filter (fun p : ℕ × ℕ ↦ p.1 - p.2 = k)).card = H - k := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkH⟩
      rw [← Finset.card_range (H - k)]
      refine Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpT, hdiff⟩
        rcases Finset.mem_filter.mp hpT with ⟨hp_prod, _⟩
        have hh₁ : p.1 < H := Finset.mem_range.mp (Finset.mem_product.mp hp_prod).1
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ hsnd
        rcases Finset.mem_filter.mp hp₁ with ⟨hpT₁, hdiff₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hpT₂, hdiff₂⟩
        have hlt₁ := (Finset.mem_filter.mp hpT₁).2
        have hlt₂ := (Finset.mem_filter.mp hpT₂).2
        exact Prod.ext (by omega) hsnd
      · intro h₂ hh₂
        have hh₂_lt : h₂ < H - k := Finset.mem_range.mp hh₂
        refine ⟨(h₂ + k, h₂), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by omega⟩, by omega⟩
        · exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (by omega)
    calc
      ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun x ↦ x < h₁), corr h₁ h₂
        ≤ ∑ p ∈ T_pairs, F_abs (p.1 - p.2) := hstep1
      _ = ∑ k ∈ Finset.Ico 1 H, ∑ p ∈ T_pairs.filter (fun p ↦ p.1 - p.2 = k), F_abs (p.1 - p.2) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps_k]
      _ = ∑ k ∈ Finset.Ico 1 H, ((H - k : ℕ) : ℝ) * F_abs k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          calc
            ∑ p ∈ T_pairs.filter (fun p ↦ p.1 - p.2 = k), F_abs (p.1 - p.2)
              = ∑ _p ∈ T_pairs.filter (fun p ↦ p.1 - p.2 = k), F_abs k := by
                  refine Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
            _ = ((T_pairs.filter (fun p ↦ p.1 - p.2 = k)).card : ℝ) * F_abs k := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((H - k : ℕ) : ℝ) * F_abs k := by rw [hfiber_eq k hk]
  linarith

/-- Generic Abel summation bound for a monotone multiplier `γ` bounded by `B` and unit-bounded `s`:
`|∑ n ∈ range K, γ n * (s (n + 1) - s n)| ≤ 4 * B`. -/
lemma abs_sum_mul_sub_le_of_mono {γ s : ℕ → ℝ} {K : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ n ≤ K, |s n| ≤ 1) (hγ : ∀ n < K, |γ n| ≤ B)
    (hmono : (∀ n, n + 1 < K → γ n ≤ γ (n + 1)) ∨ (∀ n, n + 1 < K → γ (n + 1) ≤ γ n)) :
    |∑ n ∈ Finset.range K, γ n * (s (n + 1) - s n)| ≤ 4 * B := by
  rcases K with _ | d
  · simp [hB]
  · -- Exact Abel summation by parts on `range (d + 1)`
    have habel : ∀ m : ℕ,
        ∑ n ∈ Finset.range (m + 1), γ n * (s (n + 1) - s n) =
          γ m * s (m + 1) - γ 0 * s 0 - ∑ n ∈ Finset.range m, (γ (n + 1) - γ n) * s (n + 1) := by
      intro m
      induction m with
      | zero => simp; ring
      | succ j ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          ring
    have htel : ∀ (f : ℕ → ℝ) (m : ℕ), ∑ n ∈ Finset.range m, (f (n + 1) - f n) = f m - f 0 := by
      intro f m
      induction m with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ih]; ring
    rw [habel d]
    have h1 : |γ d * s (d + 1)| ≤ B := by
      rw [abs_mul]
      have ha := hγ d (Nat.lt_succ_self d)
      have hb := hs (d + 1) le_rfl
      nlinarith [abs_nonneg (γ d), abs_nonneg (s (d + 1))]
    have h2 : |γ 0 * s 0| ≤ B := by
      rw [abs_mul]
      have ha := hγ 0 (Nat.zero_lt_succ d)
      have hb := hs 0 (Nat.zero_le _)
      nlinarith [abs_nonneg (γ 0), abs_nonneg (s 0)]
    have h3 : |∑ n ∈ Finset.range d, (γ (n + 1) - γ n) * s (n + 1)| ≤ 2 * B := by
      calc
        |∑ n ∈ Finset.range d, (γ (n + 1) - γ n) * s (n + 1)|
          ≤ ∑ n ∈ Finset.range d, |(γ (n + 1) - γ n) * s (n + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range d, |γ (n + 1) - γ n| := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [abs_mul]
            have hsn := hs (n + 1) (by have := Finset.mem_range.mp hn; omega)
            nlinarith [abs_nonneg (γ (n + 1) - γ n), abs_nonneg (s (n + 1))]
        _ ≤ 2 * B := by
            rcases hmono with hinc | hdec
            · have heq : ∑ n ∈ Finset.range d, |γ (n + 1) - γ n| =
                  ∑ n ∈ Finset.range d, (γ (n + 1) - γ n) := by
                refine Finset.sum_congr rfl fun n hn ↦ abs_of_nonneg ?_
                have := hinc n (by have := Finset.mem_range.mp hn; omega)
                linarith
              rw [heq, htel γ d]
              have hdB := le_abs_self (γ d) |>.trans (hγ d (Nat.lt_succ_self d))
              have h0B := neg_le_abs (γ 0) |>.trans (hγ 0 (Nat.zero_lt_succ d))
              linarith
            · have heq : ∑ n ∈ Finset.range d, |γ (n + 1) - γ n| =
                  -(∑ n ∈ Finset.range d, (γ (n + 1) - γ n)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun n hn ↦ ?_
                have := hdec n (by have := Finset.mem_range.mp hn; omega)
                rw [abs_of_nonpos (by linarith)]
              rw [heq, htel γ d]
              have hdB := neg_le_abs (γ d) |>.trans (hγ d (Nat.lt_succ_self d))
              have h0B := le_abs_self (γ 0) |>.trans (hγ 0 (Nat.zero_lt_succ d))
              linarith
    have htri1 := abs_sub_le (γ d * s (d + 1) - γ 0 * s 0) 0
      (∑ n ∈ Finset.range d, (γ (n + 1) - γ n) * s (n + 1))
    have htri2 := abs_sub_le (γ d * s (d + 1)) 0 (γ 0 * s 0)
    simp only [sub_zero, zero_sub, abs_neg] at htri1 htri2
    linarith

/-- **Kusmin–Landau Exponential Sum Inequality**:
If `0 < lam ≤ 1 / 2`, `lam ≤ g (n + 1) - g n ≤ 1 - lam` for all `n < M`, and the first differences
`g (n + 1) - g n` are monotone (either nondecreasing or nonincreasing), then
`|∑_{n ≤ M} cos(2π g(n))| ≤ 1 / lam + 2` and `|∑_{n ≤ M} sin(2π g(n))| ≤ 1 / lam + 2`. -/
theorem kusmin_landau_le {g : ℕ → ℝ} {M : ℕ} {lam : ℝ} (hlam_pos : 0 < lam)
    (hrange : ∀ n < M, lam ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ 1 - lam)
    (hmono : (∀ n, n + 1 < M → g (n + 1) - g n ≤ g (n + 2) - g (n + 1)) ∨
             (∀ n, n + 1 < M → g (n + 2) - g (n + 1) ≤ g (n + 1) - g n)) :
    |∑ n ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * g n)| ≤ 1 / lam + 2 ∧
    |∑ n ∈ Finset.range (M + 1), Real.sin (2 * Real.pi * g n)| ≤ 1 / lam + 2 := by
  let θ : ℕ → ℝ := fun n ↦ g (n + 1) - g n
  let c : ℕ → ℝ := fun n ↦ Real.cos (2 * Real.pi * g n)
  let s : ℕ → ℝ := fun n ↦ Real.sin (2 * Real.pi * g n)
  let γ : ℕ → ℝ := fun n ↦ Real.cos (Real.pi * θ n) / Real.sin (Real.pi * θ n)
  have hsin_ge : ∀ n < M, 2 * lam ≤ Real.sin (Real.pi * θ n) := by
    intro n hn
    rcases hrange n hn with ⟨hlo, hhi⟩
    have hpos_arg : 0 ≤ Real.pi * θ n := mul_nonneg Real.pi_pos.le (by linarith)
    have hle_pi : Real.pi * θ n ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * θ n) := Real.sin_nonneg_of_nonneg_of_le_pi hpos_arg hle_pi
    have hint_ge : lam ≤ intDist (θ n) := by
      unfold intDist
      set z : ℤ := round (θ n)
      rcases le_or_gt z 0 with hz0 | hz1
      · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hj := two_mul_intDist_le_abs_sin_pi (θ n)
    rw [abs_of_nonneg hsin_nn] at hj
    linarith
  have hγ_bound : ∀ n < M, |γ n| ≤ 1 / (2 * lam) := by
    intro n hn
    have hsin := hsin_ge n hn
    have hsin_pos : 0 < Real.sin (Real.pi * θ n) := by linarith
    dsimp only [γ]
    rw [abs_div, abs_of_pos hsin_pos]
    calc
      |Real.cos (Real.pi * θ n)| / Real.sin (Real.pi * θ n)
        ≤ 1 / Real.sin (Real.pi * θ n) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsin_pos.le
      _ ≤ 1 / (2 * lam) := div_le_div_of_nonneg_left zero_le_one (by positivity) hsin
  -- `cot(π θ)` reverses monotonicity because `γ a - γ b = sin(π(b - a)) / (sin(π a) sin(π b))`
  have hcot_anti : ∀ n, n + 1 < M → θ n ≤ θ (n + 1) → γ (n + 1) ≤ γ n := by
    intro n hn hle
    have hs1 : 0 < Real.sin (Real.pi * θ n) := by linarith [hsin_ge n (by omega)]
    have hs2 : 0 < Real.sin (Real.pi * θ (n + 1)) := by linarith [hsin_ge (n + 1) hn]
    have hdiff : γ n - γ (n + 1) =
        Real.sin (Real.pi * (θ (n + 1) - θ n)) /
          (Real.sin (Real.pi * θ n) * Real.sin (Real.pi * θ (n + 1))) := by
      dsimp only [γ]
      rw [div_sub_div _ _ hs1.ne' hs2.ne']
      congr 1
      have harg : Real.pi * (θ (n + 1) - θ n) = Real.pi * θ (n + 1) - Real.pi * θ n := by ring
      rw [harg, Real.sin_sub]
      ring
    have hsub_nn : 0 ≤ Real.pi * (θ (n + 1) - θ n) := mul_nonneg Real.pi_pos.le (by linarith)
    have hsub_pi : Real.pi * (θ (n + 1) - θ n) ≤ Real.pi := by
      have h1 := (hrange n (by omega)).1
      have h2 := (hrange (n + 1) hn).2
      dsimp only [θ] at h1 h2 ⊢
      nlinarith [Real.pi_pos]
    have hnum_nn := Real.sin_nonneg_of_nonneg_of_le_pi hsub_nn hsub_pi
    have hquot_nn : 0 ≤ γ n - γ (n + 1) := by rw [hdiff]; positivity
    linarith
  have hcot_mono : ∀ n, n + 1 < M → θ (n + 1) ≤ θ n → γ n ≤ γ (n + 1) := by
    intro n hn hle
    have hs1 : 0 < Real.sin (Real.pi * θ n) := by linarith [hsin_ge n (by omega)]
    have hs2 : 0 < Real.sin (Real.pi * θ (n + 1)) := by linarith [hsin_ge (n + 1) hn]
    have hdiff : γ (n + 1) - γ n =
        Real.sin (Real.pi * (θ n - θ (n + 1))) /
          (Real.sin (Real.pi * θ (n + 1)) * Real.sin (Real.pi * θ n)) := by
      dsimp only [γ]
      rw [div_sub_div _ _ hs2.ne' hs1.ne']
      congr 1
      have harg : Real.pi * (θ n - θ (n + 1)) = Real.pi * θ n - Real.pi * θ (n + 1) := by ring
      rw [harg, Real.sin_sub]
      ring
    have hsub_nn : 0 ≤ Real.pi * (θ n - θ (n + 1)) := mul_nonneg Real.pi_pos.le (by linarith)
    have hsub_pi : Real.pi * (θ n - θ (n + 1)) ≤ Real.pi := by
      have h1 := (hrange (n + 1) hn).1
      have h2 := (hrange n (by omega)).2
      dsimp only [θ] at h1 h2 ⊢
      nlinarith [Real.pi_pos]
    have hnum_nn := Real.sin_nonneg_of_nonneg_of_le_pi hsub_nn hsub_pi
    have hquot_nn : 0 ≤ γ (n + 1) - γ n := by rw [hdiff]; positivity
    linarith
  have hγ_mono : (∀ n, n + 1 < M → γ n ≤ γ (n + 1)) ∨ (∀ n, n + 1 < M → γ (n + 1) ≤ γ n) := by
    rcases hmono with hinc | hdec
    · exact Or.inr fun n hn ↦ hcot_anti n hn (hinc n hn)
    · exact Or.inl fun n hn ↦ hcot_mono n hn (hdec n hn)
  -- Pointwise cotangent identities for `c n` and `s n` (`n < M`)
  have hc_id : ∀ n < M, c n = -(1 / 2) * (c (n + 1) - c n) + (1 / 2) * (γ n * (s (n + 1) - s n)) := by
    intro n hn
    let μ : ℝ := Real.pi * (g (n + 1) + g n)
    let β : ℝ := Real.pi * θ n
    have hs_ne : Real.sin β ≠ 0 := by dsimp only [β]; linarith [hsin_ge n hn]
    have hg1 : 2 * Real.pi * g (n + 1) = μ + β := by dsimp only [μ, β, θ]; ring
    have hg0 : 2 * Real.pi * g n = μ - β := by dsimp only [μ, β, θ]; ring
    have hc_diff : c (n + 1) - c n = -2 * Real.sin μ * Real.sin β := by
      dsimp only [c]; rw [hg1, hg0, Real.cos_add, Real.cos_sub]; ring
    have hs_diff : s (n + 1) - s n = 2 * Real.cos μ * Real.sin β := by
      dsimp only [s]; rw [hg1, hg0, Real.sin_add, Real.sin_sub]; ring
    rw [hc_diff, hs_diff]
    dsimp only [c, γ]
    rw [hg0, Real.cos_sub]
    change Real.cos μ * Real.cos β + Real.sin μ * Real.sin β =
      -(1 / 2) * (-2 * Real.sin μ * Real.sin β) +
        (1 / 2) * (Real.cos β / Real.sin β * (2 * Real.cos μ * Real.sin β))
    field_simp
    ring
  have hs_id : ∀ n < M,
      s n = -(1 / 2) * (s (n + 1) - s n) + (-(1 / 2)) * (γ n * (c (n + 1) - c n)) := by
    intro n hn
    let μ : ℝ := Real.pi * (g (n + 1) + g n)
    let β : ℝ := Real.pi * θ n
    have hs_ne : Real.sin β ≠ 0 := by dsimp only [β]; linarith [hsin_ge n hn]
    have hg1 : 2 * Real.pi * g (n + 1) = μ + β := by dsimp only [μ, β, θ]; ring
    have hg0 : 2 * Real.pi * g n = μ - β := by dsimp only [μ, β, θ]; ring
    have hc_diff : c (n + 1) - c n = -2 * Real.sin μ * Real.sin β := by
      dsimp only [c]; rw [hg1, hg0, Real.cos_add, Real.cos_sub]; ring
    have hs_diff : s (n + 1) - s n = 2 * Real.cos μ * Real.sin β := by
      dsimp only [s]; rw [hg1, hg0, Real.sin_add, Real.sin_sub]; ring
    rw [hc_diff, hs_diff]
    dsimp only [s, γ]
    rw [hg0, Real.sin_sub]
    change Real.sin μ * Real.cos β - Real.cos μ * Real.sin β =
      -(1 / 2) * (2 * Real.cos μ * Real.sin β) +
        (-(1 / 2)) * (Real.cos β / Real.sin β * (-2 * Real.sin μ * Real.sin β))
    field_simp
    ring
  have htel : ∀ (K : ℕ) (f : ℕ → ℝ), ∑ n ∈ Finset.range K, (f (n + 1) - f n) = f K - f 0 := by
    intro K f
    induction K with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih]; ring
  have hc_unit : ∀ n ≤ M, |c n| ≤ 1 := fun n _ ↦ Real.abs_cos_le_one _
  have hs_unit : ∀ n ≤ M, |s n| ≤ 1 := fun n _ ↦ Real.abs_sin_le_one _
  have habel_s := abs_sum_mul_sub_le_of_mono (by positivity : (0 : ℝ) ≤ 1 / (2 * lam)) hs_unit hγ_bound hγ_mono
  have habel_c := abs_sum_mul_sub_le_of_mono (by positivity : (0 : ℝ) ≤ 1 / (2 * lam)) hc_unit hγ_bound hγ_mono
  have h4B : 4 * (1 / (2 * lam)) = 2 / lam := by field_simp; ring
  rw [h4B] at habel_s habel_c
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_range_succ]
    have hsum_c : ∑ n ∈ Finset.range M, c n =
        -(1 / 2) * (c M - c 0) + (1 / 2) * ∑ n ∈ Finset.range M, γ n * (s (n + 1) - s n) := by
      calc
        ∑ n ∈ Finset.range M, c n
          = ∑ n ∈ Finset.range M,
              (-(1 / 2) * (c (n + 1) - c n) + (1 / 2) * (γ n * (s (n + 1) - s n))) :=
            Finset.sum_congr rfl fun n hn ↦ hc_id n (Finset.mem_range.mp hn)
        _ = -(1 / 2) * (∑ n ∈ Finset.range M, (c (n + 1) - c n)) +
              (1 / 2) * ∑ n ∈ Finset.range M, γ n * (s (n + 1) - s n) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = -(1 / 2) * (c M - c 0) + (1 / 2) * ∑ n ∈ Finset.range M, γ n * (s (n + 1) - s n) := by
            rw [htel M c]
    rw [hsum_c]
    have hcM := Real.abs_cos_le_one (2 * Real.pi * g M)
    have hc0 := Real.abs_cos_le_one (2 * Real.pi * g 0)
    rcases abs_le.mp hcM with ⟨hcM1, hcM2⟩
    rcases abs_le.mp hc0 with ⟨hc01, hc02⟩
    rcases abs_le.mp habel_s with ⟨has1, has2⟩
    dsimp only [c] at hcM1 hcM2 hc01 hc02 ⊢
    rw [abs_le]
    have hdiv2 : (1 / 2 : ℝ) * (2 / lam) = 1 / lam := by ring
    constructor <;> linarith
  · rw [Finset.sum_range_succ]
    have hsum_s : ∑ n ∈ Finset.range M, s n =
        -(1 / 2) * (s M - s 0) + (-(1 / 2)) * ∑ n ∈ Finset.range M, γ n * (c (n + 1) - c n) := by
      calc
        ∑ n ∈ Finset.range M, s n
          = ∑ n ∈ Finset.range M,
              (-(1 / 2) * (s (n + 1) - s n) + (-(1 / 2)) * (γ n * (c (n + 1) - c n))) :=
            Finset.sum_congr rfl fun n hn ↦ hs_id n (Finset.mem_range.mp hn)
        _ = -(1 / 2) * (∑ n ∈ Finset.range M, (s (n + 1) - s n)) +
              (-(1 / 2)) * ∑ n ∈ Finset.range M, γ n * (c (n + 1) - c n) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = -(1 / 2) * (s M - s 0) + (-(1 / 2)) * ∑ n ∈ Finset.range M, γ n * (c (n + 1) - c n) := by
            rw [htel M s]
    rw [hsum_s]
    have hsM := Real.abs_sin_le_one (2 * Real.pi * g M)
    have hs0 := Real.abs_sin_le_one (2 * Real.pi * g 0)
    rcases abs_le.mp hsM with ⟨hsM1, hsM2⟩
    rcases abs_le.mp hs0 with ⟨hs01, hs02⟩
    rcases abs_le.mp habel_c with ⟨hac1, hac2⟩
    dsimp only [s] at hsM1 hsM2 hs01 hs02 ⊢
    rw [abs_le]
    have hdiv2 : (1 / 2 : ℝ) * (2 / lam) = 1 / lam := by ring
    constructor <;> linarith

end

end Erdos972
