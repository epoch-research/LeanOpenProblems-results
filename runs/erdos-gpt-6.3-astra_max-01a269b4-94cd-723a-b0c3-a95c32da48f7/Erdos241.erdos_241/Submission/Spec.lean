import FormalConjecturesUtil
import Submission.Bose
import Submission.Shifts
import Submission.Moment
import Submission.Dilations

/-!
# Erdős Problem 241

*References:*
- [erdosproblems.com/30](https://www.erdosproblems.com/30)
- [erdosproblems.com/241](https://www.erdosproblems.com/241)
- [BoCh62] Bose, R. C. and Chowla, S., Theorems in the additive theory of numbers. Comment. Math.
  Helv. (1962/63), 141-147.
- [Gr01] Green, Ben, The number of squares and {$B_h[g]$} sets. Acta Arith. (2001), 365-390.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [Wh24] White, Ethan Patrick, An optimal $L^2$ autoconvolution inequality. Canad. Math. Bull.
  67 (2024), 108-121. [doi:10.4153/S0008439523000565](https://doi.org/10.4153/S0008439523000565)
-/

open Filter Finset
open scoped Asymptotics

namespace Erdos241

/--
Let $f(N)$ be the maximum size of $A\subseteq \{1,\ldots,N\}$ such that the sums $a+b+c$ with
$a,b,c\in A$ are all distinct (aside from the trivial coincidences).

Formalization note: this is generalized to allow for different $r$.
-/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  letI candidates := (Icc 1 N).powerset.filter (fun A ↦
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂)
  candidates.sup card

theorem card_le_f {A : Finset ℕ} {N r : ℕ} (ha : A ⊆ Icc 1 N) (hu : UniqueSums A r) :
    #A ≤ f N r := by
  classical
  unfold f
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr ha, hu⟩)

/-- The lower half of the asymptotic conjecture, for every `r ≥ 2`. -/
theorem f_lower {r : ℕ} (hr : 1 < r) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ (1 / (r : ℝ)) < (f N r : ℝ) := by
  filter_upwards [Bose.lower hr hc hc'] with N h
  obtain ⟨A, ha, hu, hl⟩ := h
  exact hl.trans_le (Nat.cast_le.mpr (card_le_f ha hu))

/-- The supremum in `f` is attained. -/
theorem f_witness (N r : ℕ) (hr : 0 < r) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ UniqueSums A r ∧ #A = f N r := by
  classical
  let S := (Icc 1 N).powerset.filter (fun A ↦ UniqueSums A r)
  have hS : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro x _ hx _ h _ _
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (hx.symm ▸ hr)
    exact (notMem_empty _ (h a ha)).elim
  obtain ⟨A,hA,he⟩ := exists_mem_eq_sup S hS card
  exact ⟨A, mem_powerset.mp (mem_filter.mp hA).1, (mem_filter.mp hA).2, he.symm⟩

lemma f_three_tendsto : Tendsto (fun N ↦ (f N 3 : ℝ)) atTop atTop := by
  have ht := (tendsto_rpow_atTop (y := 1 / ((3 : ℕ) : ℝ)) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_atTop_mono' _
    (f_lower (r := 3) (by decide) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
      |>.mono fun _ h ↦ h.le) (ht.const_mul_atTop (by norm_num))

/-- Consequence of the elementary shifted-pair collision bound. -/
theorem f_cube_upper {c : ℝ} (hc : 4 < c) :
    ∀ᶠ N in atTop, (f N 3 : ℝ) ^ 3 < c * N := by
  obtain ⟨L, hL⟩ := exists_nat_gt (4 / (c - 4))
  have hl : 0 < (L : ℝ) := (div_pos (by norm_num) (sub_pos.mpr hc)).trans hL
  have hd : 0 < c * L - 4 * (L + 1 : ℝ) := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hc)).mp hL]
  filter_upwards [f_three_tendsto.eventually
    (eventually_gt_atTop (2 * (L : ℝ) * (L + 1 : ℝ) * c / (c * L - 4 * (L + 1 : ℝ)))),
    f_three_tendsto.eventually (eventually_gt_atTop 0)] with N ht hm
  obtain ⟨A,hs,hu,hA⟩ := f_witness N 3 (by decide)
  let m : ℝ := f N 3
  have hw : m^3 * (L * m^2) ≤ 2 * (2 * N + L * m^2) * (L * m^2 + m^2) := by
    have h := Shifts.window (H := L * #A^2) hs hu
    rw [hA] at h
    unfold m
    exact_mod_cast h
  change 0 < m at hm
  have hw' : m^3 * L ≤ 2 * (2 * N + L * m^2) * (L + 1 : ℝ) := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
    linarith
  change 2 * (L : ℝ) * (L + 1 : ℝ) * c / (c * L - 4 * (L + 1 : ℝ)) < m at ht
  have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp ht) (sq_pos_of_pos hm)
  have h₂ := mul_le_mul_of_nonneg_left hw' (show 0 ≤ c by linarith)
  apply (mul_lt_mul_iff_right₀ (show 0 < 4 * (L + 1 : ℝ) by positivity)).mp
  change 4 * (L + 1 : ℝ) * m^3 < _
  linarith

/-- The low frequencies 1 through 320 and their reflections in the
shifted-pair count give a cubed upper constant of 3.485. -/
theorem f_cube_refined : ∀ᶠ N in atTop, (f N 3 : ℝ)^3 < 697/200 * N := by
  filter_upwards [f_three_tendsto.eventually (eventually_gt_atTop 1000000000000),
    f_cube_upper (c:=5) (by norm_num), eventually_gt_atTop 640] with N hm h₅ hN
  obtain ⟨A,hs,hu,hA⟩ := f_witness N 3 (by decide)
  let m : ℝ := f N 3
  change 1000000000000 < m at hm
  change m^3 < 5 * N at h₅
  have hp : 0 < m := by linarith
  have hsmall : 100000000000 * m^2 < N := by
    linarith [mul_lt_mul_of_pos_right hm (sq_pos_of_pos hp)]
  have ht : 100000000000 * #A^2 < N := by
    rw [hA]
    unfold m at hsmall
    exact_mod_cast hsmall
  have h := Shifts.window_fourier (H:=100000*#A^2) hs hu (by omega) (by omega)
  rw [hA] at h
  push_cast at h
  have h' : 11478700000 * m^3 ≤ (2*N+100000*m^2) * 20000200000 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hp 5)).mp
    unfold m
    linarith only [h]
  change m^3 < _
  linarith [sq_nonneg m]

theorem f_cube_three_half : ∀ᶠ N in atTop, (f N 3 : ℝ)^3 < 7/2 * N := by
  filter_upwards [f_cube_refined] with N h
  linarith [Nat.cast_nonneg (α := ℝ) N]

private lemma third_cube (N : ℕ) : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = N := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- The remaining sharp upper bound is equivalent to the stated asymptotic. -/
theorem asymptotic_iff_upper :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    (∀ c : ℝ, 1 < c → ∀ᶠ N in atTop, (f N 3 : ℝ)^3 < c * N) := by
  have hp : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := by
    filter_upwards [eventually_gt_atTop 0] with N h using by positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hp.mono fun _ h ↦ h.ne')]
  constructor
  · intro ht c hc
    have h := ht.pow 3
    rw [one_pow] at h
    filter_upwards [(tendsto_order.mp h).2 c hc, eventually_gt_atTop 0] with N hN hN'
    change ((f N 3 : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 3))) ^ 3 < c at hN
    rw [div_pow, third_cube] at hN
    exact (div_lt_iff₀ (by positivity)).mp hN
  · intro hu
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨c, hc, hc'⟩ := exists_between (max_lt hb zero_lt_one)
      filter_upwards [f_lower (r := 3) (by decide) ((max_lt_iff.mp hc).2) hc', hp] with N hN h
      apply (lt_div_iff₀ h).mpr
      exact (mul_lt_mul_of_pos_right ((max_lt_iff.mp hc).1) h).trans (by simpa using hN)
    · intro c hc
      filter_upwards [hu (c^3) (one_lt_pow₀ hc (by decide)), hp] with N hN h
      apply (div_lt_iff₀ h).mpr
      apply lt_of_pow_lt_pow_left₀ 3 (mul_nonneg (by linarith) h.le)
      rw [mul_pow, third_cube]
      exact hN

/-- A four-term formulation. The allowed dilations are bounded independently of
`N`. Only sets with `N ≤ #A^3` have to be tested. -/
def SmallDilations : Prop :=
  ∀ c : ℝ, 1 < c → ∃ r : ℕ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Icc 1 N → UniqueSums A 3 → N ≤ #A^3 →
      ∃ b ∈ Icc 1 (r^3), (Dilations.count A (Dilations.period (r^3) N) b : ℝ) <
        c * (#A:ℝ)^5

open Dilations in
theorem asymptotic_iff_dilations :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    SmallDilations := by
  rw [asymptotic_iff_upper]
  constructor
  · intro hu c hc
    obtain ⟨d,hd,hd'⟩ := exists_between hc
    obtain ⟨r,hr⟩ := exists_nat_gt (7848 / (c-d))
    have h₀ : (0:ℝ) < r := (div_pos (by norm_num) (sub_pos.mpr hd')).trans hr
    have hε : d + 7848 / r < c := by
      rw [← lt_sub_iff_add_lt', div_lt_iff₀ h₀]
      linarith only [(div_lt_iff₀ (sub_pos.mpr hd')).mp hr]
    have hr' : 0 < r := by exact_mod_cast h₀
    refine ⟨r, hr', ?_⟩
    filter_upwards [hu d hd, eventually_gt_atTop ((r^3).factorial + 1)] with N hN hn
    intro A ha ha' hm
    let L := period (r^3) N
    have hL := period_bounds (r^3) N
    have hl : 0 < (L:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hL.1
    have hdL : (#A:ℝ)^3 ≤ d * L := calc
      _ ≤ (f N 3 : ℝ)^3 := pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (card_le_f ha ha')) _
      _ ≤ d * N := hN.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hL.1.le) (by linarith)
    have hm' : 0 < #A := Nat.pos_of_ne_zero (fun e ↦ by rw [e] at hm; simp at hm; omega)
    obtain ⟨b,hb,hc'⟩ := exists_dilation ha ha' hm (by omega) hr' rfl (by omega)
    refine ⟨b,hb,(mul_lt_mul_iff_right₀ hl).mp ?_⟩
    apply lt_of_le_of_lt hc'
    linarith only [mul_le_mul_of_nonneg_right hdL (show 0 ≤ (#A:ℝ)^5 by positivity),
      mul_lt_mul_of_pos_right hε (show 0 < (L:ℝ) * (#A:ℝ)^5 by positivity)]
  · intro h c hc
    obtain ⟨d,hd,hd'⟩ := exists_between hc
    obtain ⟨r,_,hr⟩ := h d hd
    have he : ∀ᶠ N : ℕ in atTop, d * (period (r^3) N : ℝ) < c * N := by
      filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
        (eventually_gt_atTop (d * ((r^3).factorial + (1:ℝ)) / (c-d)))] with N hN
      have hL : (period (r^3) N : ℝ) ≤ (N:ℝ) + (r^3).factorial + 1 := by
        exact_mod_cast (period_bounds (r^3) N).2
      linarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ d by linarith),
        (div_lt_iff₀ (sub_pos.mpr hd')).mp hN]
    filter_upwards [hr,he,eventually_gt_atTop 0] with N hh hN hn
    obtain ⟨A,ha,hu,hf⟩ := f_witness N 3 (by decide)
    rw [← hf]
    by_cases hm : N ≤ #A^3
    · obtain ⟨b,_,hb⟩ := hh A ha hu hm
      have hp : 0 < #A := Nat.pos_of_ne_zero (fun e ↦ by rw [e] at hm; simp at hm; omega)
      have hl := hn.trans (period_bounds (r^3) N).1
      have h' := (zero_le_count A hl b).trans_lt
        (mul_lt_mul_of_pos_left hb (Nat.cast_pos.mpr hl))
      apply lt_trans _ hN
      apply (mul_lt_mul_iff_left₀ (show 0 < (#A:ℝ)^5 by positivity)).mp
      linarith only [h']
    · have h' : (#A:ℝ)^3 < N := by exact_mod_cast lt_of_not_ge hm
      exact h'.trans (lt_mul_of_one_lt_left (Nat.cast_pos.mpr hn) hc)

/--
Is it true that $f(N)\sim N^{1/3}$?

Originally asked to Erdős by Bose.

This is discussed in problem C11 of Guy's collection [Gu04].
-/
theorem erdos_241 :
    (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  sorry

/--
The conjecture that the size of the set $A\subseteq \{1,\ldots,N\}$ is asymptotically $N^{1/r}$.
-/
def BoseChowlaConjecture (r : ℕ) : Prop :=
  (fun N ↦ (f N r : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / r))

end Erdos241

theorem Erdos241.erdos_241.disproof : ¬ (type_of% @Erdos241.erdos_241) := sorry
