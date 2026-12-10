import Submission.Radial.Basic

/-!
# Vanishing on a prescribed circle

For a real parameter `t` in a small window near `1`, use the points of angles
`j * arccos t` on the circle of radius `r`. Their squared chord lengths are
polynomials in `t`. The window is chosen once for the whole finite configuration:
all its off-diagonal squared chord lengths are strictly positive there.

Interval testing the Gram inequality keeps the fixed center-to-leaf coefficient
and removes all the off-diagonal entries. No measurability is needed.
-/

namespace Erdos508.Radial

noncomputable section

open Finset Polynomial

private def site (r : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  ⟨r * Real.cos (j * Real.arccos t), r * Real.sin (j * Real.arccos t)⟩

private theorem norm_site {r : ℝ} (hr : 0 ≤ r) (j : ℕ) (t : ℝ) : ‖site r j t‖ = r := by
  rw [Complex.norm_def]
  calc
    _ = Real.sqrt (r ^ 2) := by
      apply congrArg Real.sqrt
      rw [Complex.normSq_apply]
      dsimp only [site]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (j * Real.arccos t)
    _ = r := Real.sqrt_sq hr

private def chordPoly (r : ℝ) (n : ℕ) : ℝ[X] := C (2 * r ^ 2) * (1 - Chebyshev.T ℝ n)

private theorem chord_degree {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    (chordPoly r n).natDegree = n := by
  rw [chordPoly, natDegree_C_mul (by positivity), natDegree_sub_eq_right_of_natDegree_lt]
  · simp [Chebyshev.natDegree_T]
  · simpa [Chebyshev.natDegree_T] using hn

private theorem chord_eval (r : ℝ) (n : ℕ) {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 1) :
    (chordPoly r n).eval t = 2 * r ^ 2 * (1 - Real.cos (n * Real.arccos t)) := by
  have e := Chebyshev.T_real_cos (Real.arccos t) (n : ℤ)
  rw [Real.cos_arccos hl hu] at e
  simp [chordPoly, e]

private theorem norm_chord (r : ℝ) {j k : ℕ} (hjk : j ≤ k) {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 1) :
    ‖-site r j t + site r k t‖ = Real.sqrt ((chordPoly r (k - j)).eval t) := by
  rw [Complex.norm_def, chord_eval r (k - j) hl hu]
  apply congrArg Real.sqrt
  rw [Nat.cast_sub hjk, sub_mul, Real.cos_sub]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    site]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (j * Real.arccos t) +
    r ^ 2 * Real.sin_sq_add_cos_sq (k * Real.arccos t)

/-- Choose `cos θ ≤ t ≤ b < 1` with `θ = π/(N+2)`. For every positive `n < N`,
`n * arccos t` then lies in `(0, π]`, away from a full turn. -/
private theorem chord_window {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ a b : ℝ, a < b ∧ -1 < a ∧ b < 1 ∧ ∀ n : ℕ, 0 < n → n < N →
      ∀ t : ℝ, a ≤ t → t ≤ b → 0 < (chordPoly r n).eval t := by
  let θ := Real.pi / ((N : ℝ) + 2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hπ : θ < Real.pi := div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have ha : Real.cos θ < 1 := by
    simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hπ.le hθ
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hlo : -1 < Real.cos θ := by
    simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le (le_refl _) hπ
  refine ⟨Real.cos θ, b, hab, hlo, hb, ?_⟩
  intro n hn hnN t hat htb
  have ht : 0 < Real.arccos t := Real.arccos_pos.mpr (htb.trans_lt hb)
  have hθt : Real.arccos t ≤ θ := by
    simpa only [Real.arccos_cos hθ.le hπ.le] using Real.arccos_le_arccos hat
  have hn' : (n : ℝ) < N := by exact_mod_cast hnN
  have hu : (n : ℝ) * Real.arccos t ≤ Real.pi := calc
    _ ≤ ((N : ℝ) + 2) * θ := mul_le_mul (by linarith) hθt ht.le (by positivity)
    _ = Real.pi := by dsimp [θ]; field_simp
  rw [chord_eval r n (hlo.le.trans hat) (htb.trans hb.le)]
  have hcos : Real.cos (n * Real.arccos t) < 1 := by
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hu (mul_pos (by exact_mod_cast hn) ht)
  exact mul_pos (by positivity) (sub_pos.mpr hcos)

/- Interval testing of bounded Gram entries. -/

private theorem const_ub (c : ℝ) : UB (fun _ : ℝ => c) := ⟨‖c‖, fun _ => le_rfl⟩

private theorem mul_ub (c : ℝ) {f : ℝ → ℝ} (hf : UB f) : UB (fun t => c * f t) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨‖c‖ * C, fun t => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg c))⟩

private theorem sum_ub {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, UB (f i)) :
    UB (fun t => ∑ i ∈ s, f i t) := by
  choose C hC using hf
  exact ⟨∑ i ∈ s, C i, fun t => (norm_sum_le _ _).trans (sum_le_sum fun i _ => hC i t)⟩

private theorem cut_test (a b : ℝ) {f : ℝ → ℝ} (hf : UB f) : Test (cut a b f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨⟨C, fun t => ?_⟩, |a| + |b| + 1, fun t ht => ?_⟩
  · by_cases ht : a ≤ t ∧ t < b
    · simpa only [cut, if_pos ht] using hC t
    · simpa only [cut, if_neg ht, norm_zero] using (norm_nonneg _).trans (hC t)
  · apply if_neg
    rintro ⟨hat, htb⟩
    exact ht.not_gt (abs_lt.mpr ⟨by linarith [neg_le_abs a, abs_nonneg b],
      by linarith [le_abs_self b, abs_nonneg a]⟩)

private theorem box_congr_on (M : Length) {a b : ℝ} {f g : ℝ → ℝ}
    (h : ∀ t, a ≤ t → t ≤ b → f t = g t) : M.box a b f = M.box a b g := by
  apply congrArg M.mass
  funext t
  by_cases ht : a ≤ t ∧ t < b
  · simp only [cut, if_pos ht, h t ht.1 ht.2.le]
  · simp only [cut, if_neg ht]

private theorem box_mul (M : Length) (a b c : ℝ) {f : ℝ → ℝ} (hf : UB f) :
    M.box a b (fun t => c * f t) = c * M.box a b f := by
  unfold Length.box
  rw [← M.mass_mul c (cut_test a b hf)]
  apply congrArg M.mass
  funext t
  by_cases ht : a ≤ t ∧ t < b <;> simp [cut, ht]

private theorem box_const (M : Length) (a b c : ℝ) :
    M.box a b (fun _ => c) = c * max (b-a) 0 := by
  simpa [Length.box, M.mass_interval] using box_mul M a b c (const_ub 1)

private theorem box_add (M : Length) (a b : ℝ) {f g : ℝ → ℝ} (hf : UB f) (hg : UB g) :
    M.box a b (fun t => f t + g t) = M.box a b f + M.box a b g := by
  unfold Length.box
  rw [← M.mass_add (cut_test a b hf) (cut_test a b hg)]
  apply congrArg M.mass
  funext t
  by_cases ht : a ≤ t ∧ t < b <;> simp [cut, ht]

private theorem box_sum (M : Length) (a b : ℝ) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, UB (f i)) : M.box a b (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, M.box a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [box_const]
  | insert i s hi ih => simp only [sum_insert hi, box_add M a b (hf i) (sum_ub s f hf), ih]

private theorem box_mono (M : Length) (a b : ℝ) {f g : ℝ → ℝ} (hf : UB f) (hg : UB g)
    (h : ∀ t, f t ≤ g t) : M.box a b f ≤ M.box a b g := by
  apply M.mass_mono (cut_test a b hf) (cut_test a b hg)
  intro t
  by_cases ht : a ≤ t ∧ t < b <;> simp [cut, ht, h]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If the `N` leaves all give the same coefficient `q` at the center and have
zero box integrals for their pairwise cross terms, then `N * q² ≤ ‖h‖⁴`. -/
private theorem gram_bound (M : Length) {a b : ℝ} (hab : a < b) (h : H) {N : ℕ}
    (U : Fin N → ℝ → H) {q : ℝ} (hnorm : ∀ j t, ‖U j t‖ = ‖h‖)
    (hcenter : ∀ j t, inner ℝ h (U j t) = q)
    (hoff : ∀ j k, j ≠ k → M.box a b (fun t => inner ℝ (U j t) (U k t)) = 0) :
    (N : ℝ) * q ^ 2 ≤ ‖h‖ ^ 4 := by
  classical
  by_cases hN : N = 0
  · subst N; simp
  let G (j k : Fin N) (t : ℝ) := inner ℝ (U j t) (U k t)
  let S (t : ℝ) := ∑ j, ∑ k, G j k t
  have hG (j k) : UB (G j k) := ⟨‖h‖ ^ 2, fun t => by
    simpa only [G, sq, hnorm] using norm_inner_le_norm (𝕜 := ℝ) (U j t) (U k t)⟩
  have hrow (j) := sum_ub univ (G j) (hG j)
  have hS : UB S := sum_ub univ _ hrow
  have pointwise (t) : ((N : ℝ) * q) ^ 2 ≤ ‖h‖ ^ 2 * S t := by
    have cs := real_inner_mul_inner_self_le h (∑ j, U j t)
    simp_rw [sum_inner, inner_sum] at cs
    rw [sq ((N : ℝ) * q)]
    simpa only [S, G, hcenter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      real_inner_self_eq_norm_sq h] using cs
  have entry (j k) : M.box a b (G j k) = if j = k then ‖h‖ ^ 2 * (b-a) else 0 := by
    split_ifs with hjk
    · subst k
      have e : G j j = fun _ => ‖h‖ ^ 2 := funext fun t => by simp [G, hnorm]
      rw [e, box_const, max_eq_left (sub_nonneg.mpr hab.le)]
    · exact hoff j k hjk
  have diagonal : M.box a b S = (N : ℝ) * (‖h‖ ^ 2 * (b-a)) := by
    dsimp only [S]
    rw [box_sum M a b univ _ hrow]
    simp only [box_sum M a b univ _ (hG _), entry, sum_ite_eq, mem_univ, if_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have integrated := box_mono M a b (const_ub _) (mul_ub _ hS) pointwise
  rw [box_const, max_eq_left (sub_nonneg.mpr hab.le), box_mul M a b _ hS, diagonal] at integrated
  refine le_of_mul_le_mul_left (a := (N : ℝ)) ?_ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  refine le_of_mul_le_mul_right (a := b-a) ?_ (sub_pos.mpr hab)
  calc
    _ = ((N : ℝ) * q) ^ 2 * (b-a) := by ring
    _ ≤ ‖h‖ ^ 2 * ((N : ℝ) * (‖h‖ ^ 2 * (b-a))) := integrated
    _ = _ := by ring

/-- Nonconstant squared-radius polynomial tests, used only on windows where the polynomial
is positive, force a radial translation coefficient to vanish at every positive radius. -/
theorem circle_zero_of_poly_means (M : Length) (T : Action ℂ H) (h : H) (g : ℝ → ℝ)
    (hg : ∀ x : ℂ, inner ℝ h (T.op x h) = g ‖x‖)
    (hkill : ∀ p : Polynomial ℝ, 0 < p.natDegree → ∀ a b : ℝ,
      (∀ t, a ≤ t → t ≤ b → 0 < p.eval t) → M.box a b (fun t => g (Real.sqrt (p.eval t))) = 0) :
    ∀ r : ℝ, 0 < r → g r = 0 := by
  intro r hr
  have bound (N : ℕ) : (N : ℝ) * (g r) ^ 2 ≤ ‖h‖ ^ 4 := by
    obtain ⟨a, b, hab, ha, hb, hpos⟩ := chord_window hr N
    let U (j : Fin N) (t : ℝ) := T.op (site r j.val t) h
    have ordered (j k : Fin N) (hjk : j < k) :
        M.box a b (fun t => inner ℝ (U j t) (U k t)) = 0 := by
      let n := k.val - j.val
      have hn : 0 < n := Nat.sub_pos_of_lt hjk
      have hnN : n < N := (Nat.sub_le _ _).trans_lt k.isLt
      calc
        _ = M.box a b (fun t => g (Real.sqrt ((chordPoly r n).eval t))) := by
          apply box_congr_on
          intro t hat htb
          dsimp only [U]
          rw [T.inner_op, hg, norm_chord r (Fin.val_le_of_le hjk.le) (ha.le.trans hat)
            (htb.trans hb.le)]
        _ = 0 := hkill _ (by rwa [chord_degree hr hn]) a b (hpos n hn hnN)
    apply gram_bound M hab h U
    · intro j t; exact (T.op _).norm_map h
    · intro j t; exact (hg _).trans (congrArg g (norm_site hr.le j t))
    · intro j k hjk
      rcases lt_or_gt_of_ne hjk with hj | hk
      · exact ordered j k hj
      · calc
          _ = M.box a b (fun t => inner ℝ (U k t) (U j t)) :=
            congrArg (M.box a b) (funext fun t => real_inner_comm (U k t) (U j t))
          _ = 0 := ordered k j hk
  by_contra hne
  obtain ⟨N, hN⟩ := exists_lt_nsmul (sq_pos_of_ne_zero hne) (‖h‖ ^ 4)
  rw [nsmul_eq_mul] at hN
  exact hN.not_ge (bound N)

end
end Erdos508.Radial
