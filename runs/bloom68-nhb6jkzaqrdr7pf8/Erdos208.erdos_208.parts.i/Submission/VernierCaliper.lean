import FormalConjecturesUtil

/-!
# Extreme-Anchor Triangle Inequality, Box Pigeonhole, and Two-Scale Dominance Lemmas
-/

open Finset

namespace Erdos208

/-- **Extreme-Anchor Triangle Inequality Lemma**:
For any `μ_min ≤ μ_s ≤ μ_max` and any `μ_b : ℤ`, choosing `μ_a` to be whichever of `μ_min` or `μ_max`
is further from `μ_b` guarantees `|μ_s - μ_a| ≤ μ_max - μ_min ≤ 2 * |μ_b - μ_a|`. -/
lemma extreme_anchor_triangle_ineq {μ_min μ_max μ_s μ_b : ℤ}
    (hs1 : μ_min ≤ μ_s) (hs2 : μ_s ≤ μ_max) :
    let μ_a := if |μ_b - μ_min| ≥ |μ_b - μ_max| then μ_min else μ_max
    |μ_s - μ_a| ≤ μ_max - μ_min ∧ μ_max - μ_min ≤ 2 * |μ_b - μ_a| := by
  dsimp only
  have htri : μ_max - μ_min ≤ |μ_b - μ_min| + |μ_b - μ_max| := by
    have : μ_max - μ_min = (μ_b - μ_min) - (μ_b - μ_max) := by ring
    linarith [abs_nonneg (μ_b - μ_min), abs_nonneg (μ_b - μ_max),
      le_abs_self (μ_b - μ_min), neg_le_abs (μ_b - μ_max),
      le_abs_self (μ_b - μ_max), neg_le_abs (μ_b - μ_min)]
  split_ifs with hcond
  · constructor
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · linarith
  · push Not at hcond
    constructor
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · linarith

/-- **Extreme-Anchor Coefficient Bound**:
If `∑ i ∈ I, c i * (μ i - μ_a) + c_b * (μ_b - μ_a) = 0`, `μ_b ≠ μ_a`, and
`∀ i ∈ I, |μ i - μ_a| ≤ 2 * |μ_b - μ_a|`, then `|c_b| ≤ 2 * ∑ i ∈ I, |c i|` and
`|(-c_b - ∑ i ∈ I, c i)| ≤ 3 * ∑ i ∈ I, |c i|`. -/
lemma extreme_anchor_coeff_bound {α : Type*} (I : Finset α) (c μ : α → ℤ) (μ_a μ_b c_b : ℤ)
    (hne : μ_b ≠ μ_a)
    (hdom : ∀ i ∈ I, |μ i - μ_a| ≤ 2 * |μ_b - μ_a|)
    (heq : ∑ i ∈ I, c i * (μ i - μ_a) + c_b * (μ_b - μ_a) = 0) :
    |c_b| ≤ 2 * ∑ i ∈ I, |c i| ∧ |-c_b - ∑ i ∈ I, c i| ≤ 3 * ∑ i ∈ I, |c i| := by
  have hpos : 0 < |μ_b - μ_a| := abs_pos.2 (sub_ne_zero.2 hne)
  have h1 : |c_b| * |μ_b - μ_a| = |∑ i ∈ I, c i * (μ i - μ_a)| := by
    rw [← abs_mul]
    have : c_b * (μ_b - μ_a) = - ∑ i ∈ I, c i * (μ i - μ_a) := by linarith
    rw [this, abs_neg]
  have h2 : |∑ i ∈ I, c i * (μ i - μ_a)| ≤ (2 * ∑ i ∈ I, |c i|) * |μ_b - μ_a| := by
    calc |∑ i ∈ I, c i * (μ i - μ_a)|
      _ ≤ ∑ i ∈ I, |c i * (μ i - μ_a)| := abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ I, |c i| * |μ i - μ_a| := sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i ∈ I, |c i| * (2 * |μ_b - μ_a|) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hdom i hi) (abs_nonneg _)
      _ = (2 * ∑ i ∈ I, |c i|) * |μ_b - μ_a| := by
          rw [← sum_mul]
          ring
  have hcb : |c_b| ≤ 2 * ∑ i ∈ I, |c i| := by
    nlinarith
  refine ⟨hcb, ?_⟩
  have hca : |-c_b - ∑ i ∈ I, c i| ≤ |c_b| + ∑ i ∈ I, |c i| := by
    have : -c_b - ∑ i ∈ I, c i = -(c_b + ∑ i ∈ I, c i) := by ring
    rw [this, abs_neg]
    exact le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
  linarith

/-- **Centering Identity**:
If `c_a = -c_b - ∑ i ∈ I, c i` and `∑ i ∈ I, c i * (μ i - μ_a) + c_b * (μ_b - μ_a) = 0`,
then `c_a + c_b + ∑ i ∈ I, c i = 0` and `c_a * μ_a + c_b * μ_b + ∑ i ∈ I, c i * μ i = 0`. -/
lemma centering_moment_identity {α : Type*} (I : Finset α) (c μ : α → ℤ) (μ_a μ_b c_a c_b : ℤ)
    (hca : c_a = -c_b - ∑ i ∈ I, c i)
    (heq : ∑ i ∈ I, c i * (μ i - μ_a) + c_b * (μ_b - μ_a) = 0) :
    c_a + c_b + ∑ i ∈ I, c i = 0 ∧
      c_a * μ_a + c_b * μ_b + ∑ i ∈ I, c i * μ i = 0 := by
  constructor
  · linarith
  · have hsum : ∑ i ∈ I, c i * (μ i - μ_a) = ∑ i ∈ I, c i * μ i - (∑ i ∈ I, c i) * μ_a := by
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by ring
    rw [hca]
    linarith

/-- **Two-Scale Position-Weighted Moment Dominance Theorem**:
In a two-scale configuration where `∀ i ∈ I, |n i - n_a| ≤ D_group`, `|n_b - n_a| ≥ K * D_group`,
`W₀ ≤ μ i ≤ 2 * W₀`, `W₀ ≤ μ_b ≤ 2 * W₀`, `|c i| ≤ L₀`, and `2 * |c_b| ≥ L₀`,
if `K ≥ 8 * I.card`, then the single target term `c_b * μ_b * (n_b - n_a)` dominates all vernier
terms `∑ i ∈ I, c i * μ i * (n i - n_a)` combined! -/
theorem two_scale_position_moment_dominance {α : Type*} (I : Finset α) (c μ n : α → ℤ)
    (μ_a μ_b n_a n_b c_a c_b W₀ L₀ D_group K : ℤ)
    (hW₀ : 0 < W₀) (hD : 0 ≤ D_group)
    (hμ_b : W₀ ≤ μ_b ∧ μ_b ≤ 2 * W₀)
    (hμ_i : ∀ i ∈ I, 0 ≤ μ i ∧ μ i ≤ 2 * W₀)
    (hn_i : ∀ i ∈ I, |n i - n_a| ≤ D_group)
    (hn_b : K * D_group ≤ |n_b - n_a|)
    (hc_i : ∀ i ∈ I, |c i| ≤ L₀)
    (hc_b : L₀ ≤ 2 * |c_b|)
    (hK : 8 * (I.card : ℤ) ≤ K) :
    |∑ i ∈ I, c i * μ i * (n i - n_a)| ≤ (1 : ℤ) * (|c_b| * μ_b * |n_b - n_a|) / 2 ∧
      |c_b| * μ_b * |n_b - n_a| ≤
        2 * |c_a * μ_a * (n_a - n_a) + c_b * μ_b * (n_b - n_a) + ∑ i ∈ I, c i * μ i * (n i - n_a)| := by
  have h_each : ∀ i ∈ I, |c i * μ i * (n i - n_a)| ≤ 4 * |c_b| * μ_b * D_group := by
    intro i hi
    rw [abs_mul, abs_mul, abs_of_nonneg (hμ_i i hi).1]
    have hci := hc_i i hi
    have hμi := (hμ_i i hi).2
    have hni := hn_i i hi
    have h1 : |c i| * μ i ≤ 4 * |c_b| * μ_b := by nlinarith [abs_nonneg (c i), abs_nonneg c_b]
    calc |c i| * μ i * |n i - n_a|
      _ ≤ (4 * |c_b| * μ_b) * D_group :=
          mul_le_mul h1 hni (abs_nonneg _) (by nlinarith [abs_nonneg c_b])
      _ = 4 * |c_b| * μ_b * D_group := by ring
  have h_sum : |∑ i ∈ I, c i * μ i * (n i - n_a)| ≤ 4 * (I.card : ℤ) * |c_b| * μ_b * D_group := by
    calc |∑ i ∈ I, c i * μ i * (n i - n_a)|
      _ ≤ ∑ i ∈ I, |c i * μ i * (n i - n_a)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, (4 * |c_b| * μ_b * D_group) := sum_le_sum h_each
      _ = 4 * (I.card : ℤ) * |c_b| * μ_b * D_group := by
          rw [sum_const, nsmul_eq_mul]
          ring
  have h_kd : 8 * (I.card : ℤ) * D_group ≤ |n_b - n_a| := by
    calc 8 * (I.card : ℤ) * D_group
      _ ≤ K * D_group := mul_le_mul_of_nonneg_right hK hD
      _ ≤ |n_b - n_a| := hn_b
  have h_prod : 0 ≤ |c_b| * μ_b := mul_nonneg (abs_nonneg c_b) (by linarith)
  have h_main : 2 * |∑ i ∈ I, c i * μ i * (n i - n_a)| ≤ |c_b| * μ_b * |n_b - n_a| := by
    calc 2 * |∑ i ∈ I, c i * μ i * (n i - n_a)|
      _ ≤ 2 * (4 * (I.card : ℤ) * |c_b| * μ_b * D_group) := by linarith
      _ = (|c_b| * μ_b) * (8 * (I.card : ℤ) * D_group) := by ring
      _ ≤ (|c_b| * μ_b) * |n_b - n_a| := mul_le_mul_of_nonneg_left h_kd h_prod
      _ = |c_b| * μ_b * |n_b - n_a| := by ring
  constructor
  · omega
  · have h_zero : c_a * μ_a * (n_a - n_a) = 0 := by ring
    rw [h_zero, zero_add]
    have h_abs_main : |c_b * μ_b * (n_b - n_a)| = |c_b| * μ_b * |n_b - n_a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ μ_b)]
    have h_tri : |c_b * μ_b * (n_b - n_a)| ≤
        |c_b * μ_b * (n_b - n_a) + ∑ i ∈ I, c i * μ i * (n i - n_a)| +
        |∑ i ∈ I, c i * μ i * (n i - n_a)| := by
      simpa using abs_add_le (c_b * μ_b * (n_b - n_a) + ∑ i ∈ I, c i * μ i * (n i - n_a))
        (- ∑ i ∈ I, c i * μ i * (n i - n_a))
    linarith

/-- **Finite Box Pigeonhole Principle**:
Given a finite set `B` and a map `Φ : β → γ` into a set `T` with `T.card < B.card`,
there exist two distinct elements `x₁ ≠ x₂` in `B` such that `Φ x₁ = Φ x₂`. -/
lemma exists_ne_of_card_lt {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (B : Finset β) (T : Finset γ) (Φ : β → γ)
    (hmaps : ∀ x ∈ B, Φ x ∈ T) (hlt : T.card < B.card) :
    ∃ x₁ ∈ B, ∃ x₂ ∈ B, x₁ ≠ x₂ ∧ Φ x₁ = Φ x₂ := by
  have hnotinj : ¬ Set.InjOn Φ B := by
    intro hinj
    have hle := card_le_card_of_injOn Φ hmaps hinj
    omega
  rw [Set.InjOn] at hnotinj
  push Not at hnotinj
  obtain ⟨x₁, hx₁, x₂, hx₂, heq, hne⟩ := hnotinj
  exact ⟨x₁, hx₁, x₂, hx₂, hne, heq⟩

/-- **Modulo-Step Pigeonhole Lemma**:
For any finite set `A₀ : Finset ℤ` and any `step > 0`, if `step.toNat < A₀.card`, then there
exist `a₁, a₂ ∈ A₀` and an integer `t ≥ 1` such that `a₁ - a₂ = t * step`. -/
theorem exists_mod_step_collision (A₀ : Finset ℤ) (step : ℤ)
    (hstep : 0 < step) (hcard : step.toNat < A₀.card) :
    ∃ a₁ ∈ A₀, ∃ a₂ ∈ A₀, ∃ t : ℤ, 1 ≤ t ∧ a₁ - a₂ = t * step := by
  let T := Ico (0 : ℤ) step
  have hT_card : T.card = step.toNat := by
    simp [T, Int.card_Ico]
  have hmaps : ∀ a ∈ A₀, a % step ∈ T := by
    intro a _
    rw [mem_Ico]
    exact ⟨Int.emod_nonneg a (ne_of_gt hstep), Int.emod_lt_of_pos a hstep⟩
  have hlt : T.card < A₀.card := by omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hne, heq⟩ := exists_ne_of_card_lt A₀ T (fun a => a % step) hmaps hlt
  have h₁ := Int.mul_ediv_add_emod x₁ step
  have h₂ := Int.mul_ediv_add_emod x₂ step
  rcases lt_trichotomy x₁ x₂ with hlt_x | rfl | hgt_x
  · refine ⟨x₂, hx₂, x₁, hx₁, x₂ / step - x₁ / step, ?_, by linarith⟩
    have : 0 < (x₂ / step - x₁ / step) * step := by linarith
    nlinarith
  · exact absurd rfl hne
  · refine ⟨x₁, hx₁, x₂, hx₂, x₁ / step - x₂ / step, ?_, by linarith⟩
    have : 0 < (x₁ / step - x₂ / step) * step := by linarith
    nlinarith

/-- **Additive Sumset Residue Growth Lemma**:
Given a finite set `A : Finset ℤ`, a step `d > 0`, `L₀ : ℕ`, and a subset `R ⊆ A` whose elements
have pairwise distinct residues modulo `d` (`Set.InjOn (fun a => a % d) R`), the sumset
`A' = (A ×ˢ Icc (0 : ℤ) L₀).image (fun p => p.1 + p.2 * d)` has cardinality at least
`A.card + R.card * L₀`. -/
theorem card_sumset_ge_add_mul_residues (A R : Finset ℤ) (d : ℤ) (L₀ : ℕ)
    (hd : 0 < d) (hRA : R ⊆ A) (hinjR : Set.InjOn (fun a => a % d) R) :
    A.card + R.card * L₀ ≤
      ((A ×ˢ Icc (0 : ℤ) (L₀ : ℤ)).image (fun p : ℤ × ℤ => p.1 + p.2 * d)).card := by
  classical
  let A' := (A ×ˢ Icc (0 : ℤ) (L₀ : ℤ)).image (fun p : ℤ × ℤ => p.1 + p.2 * d)
  have hA_sub : A ⊆ A' := by
    intro a ha
    rw [mem_image]
    refine ⟨(a, 0), ?_, by ring⟩
    rw [mem_product, mem_Icc]
    exact ⟨ha, le_rfl, Nat.cast_nonneg L₀⟩
  let fiber (r : ℤ) : Finset ℤ := A.filter (fun a => a % d = r % d)
  have hfiber_ne : ∀ r ∈ R, (fiber r).Nonempty := by
    intro r hr
    exact ⟨r, mem_filter.2 ⟨hRA hr, rfl⟩⟩
  let maxA (r : ℤ) : ℤ := if hr : r ∈ R then (fiber r).max' (hfiber_ne r hr) else 0
  have hmax_mem : ∀ r ∈ R, maxA r ∈ A ∧ (maxA r) % d = r % d ∧
      ∀ a ∈ A, a % d = r % d → a ≤ maxA r := by
    intro r hr
    have hmem : maxA r ∈ fiber r := by
      dsimp [maxA]
      rw [dif_pos hr]
      exact max'_mem (fiber r) (hfiber_ne r hr)
    rw [mem_filter] at hmem
    refine ⟨hmem.1, hmem.2, fun a ha hmod => ?_⟩
    dsimp [maxA]
    rw [dif_pos hr]
    exact le_max' (fiber r) a (mem_filter.2 ⟨ha, hmod⟩)
  let Φ : ℤ × ℤ → ℤ := fun p => maxA p.1 + p.2 * d
  let B := R ×ˢ Icc (1 : ℤ) (L₀ : ℤ)
  have hB_sub : B.image Φ ⊆ A' := by
    intro y hy
    rw [mem_image] at hy
    obtain ⟨⟨r, x⟩, hrx, rfl⟩ := hy
    rw [mem_product, mem_Icc] at hrx
    rw [mem_image]
    refine ⟨(maxA r, x), ?_, rfl⟩
    rw [mem_product, mem_Icc]
    exact ⟨(hmax_mem r hrx.1).1, by linarith, hrx.2.2⟩
  have hdisj : Disjoint A (B.image Φ) := by
    rw [disjoint_left]
    intro y hyA hyB
    rw [mem_image] at hyB
    obtain ⟨⟨r, x⟩, hrx, rfl⟩ := hyB
    rw [mem_product, mem_Icc] at hrx
    have hspec := hmax_mem r hrx.1
    have hmod : (maxA r + x * d) % d = r % d := by
      rw [Int.add_mul_emod_self_right, hspec.2.1]
    have hle := hspec.2.2 (maxA r + x * d) hyA hmod
    nlinarith
  have hinjΦ : Set.InjOn Φ B := by
    intro ⟨r₁, x₁⟩ h₁ ⟨r₂, x₂⟩ h₂ heq
    rw [mem_coe, mem_product, mem_Icc] at h₁ h₂
    dsimp [Φ] at heq
    have hmod₁ : (maxA r₁ + x₁ * d) % d = r₁ % d := by
      rw [Int.add_mul_emod_self_right, (hmax_mem r₁ h₁.1).2.1]
    have hmod₂ : (maxA r₂ + x₂ * d) % d = r₂ % d := by
      rw [Int.add_mul_emod_self_right, (hmax_mem r₂ h₂.1).2.1]
    have hr_eq : r₁ = r₂ := by
      apply hinjR (mem_coe.2 h₁.1) (mem_coe.2 h₂.1)
      dsimp only
      rw [← hmod₁, heq, hmod₂]
    subst hr_eq
    have hx_eq : x₁ = x₂ := by nlinarith
    rw [hx_eq]
  have hcard_union : (A ∪ B.image Φ).card ≤ A'.card :=
    card_le_card (union_subset hA_sub hB_sub)
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinjΦ, card_product, Int.card_Icc] at hcard_union
  have hIcc : ((L₀ : ℤ) + 1 - 1).toNat = L₀ := by omega
  rw [hIcc] at hcard_union
  exact hcard_union

/-- **Multiplicative GCD-Drop Sumset Growth Lemma**:
Given `A : Finset ℤ` whose elements are all multiples of `g₁ > 0`, a step `d > 0`, `L₀ : ℕ`,
and `q : ℕ` (`q ≤ L₀ + 1`) such that `∀ x₁ x₂ : ℤ, |x₁ - x₂| < q → g₁ ∣ (x₁ - x₂) * d → x₁ = x₂`,
the sumset `A' = (A ×ˢ Icc (0 : ℤ) L₀).image (fun p => p.1 + p.2 * d)` has cardinality at least
`q * A.card`. -/
theorem card_sumset_ge_mul_quot (A : Finset ℤ) (g₁ d : ℤ) (L₀ q : ℕ)
    (hdvdA : ∀ a ∈ A, g₁ ∣ a) (hq : q ≤ L₀ + 1)
    (hcop : ∀ x₁ x₂ : ℤ, |x₁ - x₂| < (q : ℤ) → g₁ ∣ (x₁ - x₂) * d → x₁ = x₂) :
    A.card * q ≤
      ((A ×ˢ Icc (0 : ℤ) (L₀ : ℤ)).image (fun p : ℤ × ℤ => p.1 + p.2 * d)).card := by
  classical
  let B := A ×ˢ Ico (0 : ℤ) (q : ℤ)
  let Φ : ℤ × ℤ → ℤ := fun p => p.1 + p.2 * d
  have hB_sub : B ⊆ A ×ˢ Icc (0 : ℤ) (L₀ : ℤ) := by
    intro ⟨a, x⟩ hax
    rw [mem_product, mem_Ico] at hax
    rw [mem_product, mem_Icc]
    exact ⟨hax.1, hax.2.1, by omega⟩
  have hinjΦ : Set.InjOn Φ B := by
    intro ⟨a₁, x₁⟩ h₁ ⟨a₂, x₂⟩ h₂ heq
    rw [mem_coe, mem_product, mem_Ico] at h₁ h₂
    dsimp [Φ] at heq
    have hdiff : (x₁ - x₂) * d = a₂ - a₁ := by linarith
    have hg₁ : g₁ ∣ (x₁ - x₂) * d := by
      rw [hdiff]
      exact dvd_sub (hdvdA a₂ h₂.1) (hdvdA a₁ h₁.1)
    have habs : |x₁ - x₂| < (q : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have hx_eq : x₁ = x₂ := hcop x₁ x₂ habs hg₁
    subst hx_eq
    have ha_eq : a₁ = a₂ := by linarith
    rw [ha_eq]
  have hcard : (B.image Φ).card ≤
      ((A ×ˢ Icc (0 : ℤ) (L₀ : ℤ)).image Φ).card :=
    card_le_card (image_subset_image hB_sub)
  rw [card_image_of_injOn hinjΦ, card_product, Int.card_Ico] at hcard
  have hIco : ((q : ℤ) - 0).toNat = q := by omega
  rw [hIco] at hcard
  exact hcard


/-- **Cartesian Box Pigeonhole Kernel Theorem with Non-Zero Last Coordinate**:
Given `k ≥ 1`, `W₀ ≥ 1`, `L₀ ≥ 1`, and `μ 0, ..., μ k ∈ [W₀, 2 * W₀]` such that
`(k + 1) * (2 * W₀) * L₀ < (L₀ + 1) ^ (k + 1)`, there exist integer coefficients `c : ℕ → ℤ`
and a last active index `b ∈ [1, k]` such that:
1. `∀ s ≤ b, |c s| ≤ L₀`,
2. `∀ s > b, c s = 0`,
3. `1 ≤ |c b|`,
4. `∑ s ∈ range (b + 1), c s * μ s = 0`. -/
theorem exists_box_kernel_with_last_nonzero (k : ℕ) (μ : ℕ → ℤ) (W₀ L₀ : ℤ)
    (hk : 1 ≤ k) (hW₀ : 1 ≤ W₀) (hL₀ : 1 ≤ L₀)
    (hμ : ∀ s ≤ k, W₀ ≤ μ s ∧ μ s ≤ 2 * W₀)
    (hbox : ((k : ℤ) + 1) * (2 * W₀) * L₀ + 1 < (L₀ + 1) ^ (k + 1)) :
    ∃ (c : ℕ → ℤ) (b : ℕ),
      1 ≤ b ∧ b ≤ k ∧
      (∀ s ≤ b, |c s| ≤ L₀) ∧
      (∀ s, b < s → c s = 0) ∧
      1 ≤ |c b| ∧
      ∑ s ∈ range (b + 1), c s * μ s = 0 := by
  classical
  let I_box := Icc (0 : ℤ) L₀
  let Box : Finset (Fin (k + 1) → ℤ) := Fintype.piFinset (fun _ : Fin (k + 1) => I_box)
  let M_max : ℤ := ((k : ℤ) + 1) * (2 * W₀ * L₀)
  let T : Finset ℤ := Icc (0 : ℤ) M_max
  let Φ : (Fin (k + 1) → ℤ) → ℤ := fun x => ∑ i : Fin (k + 1), x i * μ i.val
  have hM_nonneg : 0 ≤ M_max := by positivity
  have hmaps : ∀ x ∈ Box, Φ x ∈ T := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx
    rw [mem_Icc]
    constructor
    · refine sum_nonneg fun i _ => ?_
      have hxi := mem_Icc.1 (hx i)
      have hμi := (hμ i.val (by omega)).1
      exact mul_nonneg hxi.1 (by linarith)
    · calc ∑ i : Fin (k + 1), x i * μ i.val
        _ ≤ ∑ _i : Fin (k + 1), (2 * W₀ * L₀) := by
          refine sum_le_sum fun i _ => ?_
          have hxi := mem_Icc.1 (hx i)
          have hμi := (hμ i.val (by omega)).2
          calc x i * μ i.val
            _ ≤ L₀ * (2 * W₀) := mul_le_mul hxi.2 hμi (by linarith [(hμ i.val (by omega)).1]) (by linarith)
            _ = 2 * W₀ * L₀ := by ring
        _ = M_max := by
          rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hcard_lt : T.card < Box.card := by
    have hBox_card : Box.card = (L₀ + 1).toNat ^ (k + 1) := by
      dsimp [Box, I_box]
      rw [Fintype.card_piFinset, prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega
    have hT_card : T.card = (M_max + 1).toNat := by
      dsimp [T]
      rw [Int.card_Icc]
      omega
    rw [hBox_card, hT_card]
    zify
    rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by positivity)]
    dsimp [M_max]
    linarith
  obtain ⟨x₁, hx₁, x₂, hx₂, hne, hΦ_eq⟩ := exists_ne_of_card_lt Box T Φ hmaps hcard_lt
  rw [Fintype.mem_piFinset] at hx₁ hx₂
  let c : ℕ → ℤ := fun s => if hs : s < k + 1 then x₁ ⟨s, hs⟩ - x₂ ⟨s, hs⟩ else 0
  have hc_bound : ∀ s, |c s| ≤ L₀ := by
    intro s
    dsimp [c]
    split_ifs with hs
    · have h1 := mem_Icc.1 (hx₁ ⟨s, hs⟩)
      have h2 := mem_Icc.1 (hx₂ ⟨s, hs⟩)
      rw [abs_le]
      constructor <;> linarith
    · rw [abs_zero]
      linarith
  have hc_sum_full : ∑ s ∈ range (k + 1), c s * μ s = 0 := by
    have h_fin : ∑ s ∈ range (k + 1), c s * μ s = ∑ i : Fin (k + 1), (x₁ i - x₂ i) * μ i.val := by
      rw [← Fin.sum_univ_eq_sum_range (fun s => c s * μ s) (k + 1)]
      refine sum_congr rfl fun i _ => ?_
      dsimp [c]
      rw [if_pos i.isLt]
    rw [h_fin]
    have h_sub : ∑ i : Fin (k + 1), (x₁ i - x₂ i) * μ i.val = Φ x₁ - Φ x₂ := by
      dsimp [Φ]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by ring
    rw [h_sub, hΦ_eq, sub_self]
  let S_nz := (range (k + 1)).filter (fun s => c s ≠ 0)
  have hS_ne : S_nz.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
    refine ⟨i₀.val, mem_filter.2 ⟨mem_range.2 i₀.isLt, ?_⟩⟩
    dsimp [c]
    rw [if_pos i₀.isLt]
    exact sub_ne_zero.2 hi₀
  let b := S_nz.max' hS_ne
  have hb_mem : b ∈ S_nz := max'_mem S_nz hS_ne
  rw [mem_filter, mem_range] at hb_mem
  have hb_gt : ∀ s, b < s → c s = 0 := by
    intro s hs
    by_contra hnz
    by_cases hsk : s < k + 1
    · have hs_mem : s ∈ S_nz := mem_filter.2 ⟨mem_range.2 hsk, hnz⟩
      have : s ≤ b := le_max' S_nz s hs_mem
      omega
    · dsimp [c] at hnz
      rw [dif_neg hsk] at hnz
      exact hnz rfl
  have hc_sum_b : ∑ s ∈ range (b + 1), c s * μ s = 0 := by
    have hb_le : b + 1 ≤ k + 1 := by omega
    rw [← sum_range_add_sum_Ico _ hb_le] at hc_sum_full
    have h_tail : ∑ s ∈ Ico (b + 1) (k + 1), c s * μ s = 0 := by
      refine sum_eq_zero fun s hs => ?_
      rw [mem_Ico] at hs
      rw [hb_gt s (by omega), zero_mul]
    linarith
  have hcb_ge : 1 ≤ |c b| := Int.one_le_abs hb_mem.2
  have hb_pos : 1 ≤ b := by
    by_contra hb0
    have hb_eq : b = 0 := by omega
    rw [hb_eq, zero_add, range_one, sum_singleton] at hc_sum_b
    have hμ0 : 1 ≤ μ 0 := le_trans hW₀ (hμ 0 (by omega)).1
    have hcb0 : c 0 ≠ 0 := by rw [← hb_eq]; exact hb_mem.2
    rcases mul_eq_zero.1 hc_sum_b with h1 | h2
    · exact hcb0 h1
    · omega
  exact ⟨c, b, hb_pos, by omega, fun s _ => hc_bound s, hb_gt, hcb_ge, hc_sum_b⟩

end Erdos208
