import Submission.TranslationInvariantCrootSisask
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Combinatorics.Additive.Randomisation

/-!
# The 4-Step Sifted Bogolyubov Theorem on Finite Abelian Groups

This file establishes:
1. The Croot-Sisask Shift-Set Lemma (`croot_sisask_shift_set`) and its `t`-fold telescoping bound
   (`expect_shift_sum_pow_le`) in pure natural-number powers `^ (2 * m)`.
2. Discrete Fourier Transform (`fourierCoeff`) on finite abelian groups `G`, Fourier inversion,
   Parseval's identity, and convolution/correlation identities.
3. Chang's Lemma via `AddDissociated.randomisation` and `Real.convexOn_exp`, bounding the spanning
   dimension of the large spectrum `Spec_η(μ_X)`.
4. Bohr sets `bohrSet Λ ρ`, pigeonhole size lower bounds, and the 4-Step Sifted Bogolyubov Theorem.
-/

namespace Erdos3

open Finset Function Complex
open scoped BigOperators ComplexConjugate

/- ### 1. The Croot-Sisask Shift-Set Lemma and `t`-Fold Telescoping -/

/-- If `F : G → ℝ` satisfies `𝔼 y : G, (F (y - z) - F y) ^ (2 * m) ≤ B₀` for all `z ∈ X`, then
for any `t ≥ 1` and any sequence `z : ℕ → G` with `∀ r < t, z r ∈ X`, the `t`-fold sum
`S_z t = ∑ i ∈ range t, z i` satisfies
`𝔼 y : G, (F (y - S_z t) - F y) ^ (2 * m) ≤ (t : ℝ) ^ (2 * m) * B₀`. -/
lemma expect_shift_sum_pow_le {G : Type*} [AddCommGroup G] [Fintype G]
    (F : G → ℝ) (X : Finset G) {m t : ℕ} (ht : 0 < t) {B₀ : ℝ}
    (hX : ∀ z ∈ X, (𝔼 y : G, (F (y - z) - F y) ^ (2 * m)) ≤ B₀)
    (z : ℕ → G) (hz : ∀ r < t, z r ∈ X) :
    (𝔼 y : G, (F (y - ∑ i ∈ Finset.range t, z i) - F y) ^ (2 * m)) ≤
      (t : ℝ) ^ (2 * m) * B₀ := by
  let S : ℕ → G := fun r ↦ ∑ i ∈ Finset.range r, z i
  have h_rt_nonempty : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr ht.ne'
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have h_tele : ∀ y : G,
      F (y - S t) - F y =
        (t : ℝ) * 𝔼 r ∈ Finset.range t, (F ((y - S r) - z r) - F (y - S r)) := by
    intro y
    rw [Finset.expect_eq_sum_div_card, Finset.card_range, mul_div_cancel₀ _ ht_pos.ne']
    have h_step : ∀ r : ℕ, F ((y - S r) - z r) - F (y - S r) =
        F (y - S (r + 1)) - F (y - S r) := by
      intro r
      simp [S, Finset.sum_range_succ, sub_add_eq_sub_sub]
    simp_rw [h_step]
    simpa [S] using (Finset.sum_range_sub (fun r ↦ F (y - S r)) t).symm
  have h_pt : ∀ y : G,
      (F (y - S t) - F y) ^ (2 * m) ≤
        (t : ℝ) ^ (2 * m) *
          𝔼 r ∈ Finset.range t, (F ((y - S r) - z r) - F (y - S r)) ^ (2 * m) := by
    intro y
    rw [h_tele y, mul_pow]
    gcongr
    exact expect_pow_two_mul_le h_rt_nonempty (fun r ↦ F ((y - S r) - z r) - F (y - S r)) m
  calc
    (𝔼 y : G, (F (y - S t) - F y) ^ (2 * m))
      ≤ 𝔼 y : G, (t : ℝ) ^ (2 * m) *
          𝔼 r ∈ Finset.range t, (F ((y - S r) - z r) - F (y - S r)) ^ (2 * m) :=
        expect_le_expect_of_forall fun y _ ↦ h_pt y
    _ = (t : ℝ) ^ (2 * m) *
          𝔼 r ∈ Finset.range t, 𝔼 y : G, (F ((y - S r) - z r) - F (y - S r)) ^ (2 * m) := by
        rw [← Finset.mul_expect, Finset.expect_comm]
    _ = (t : ℝ) ^ (2 * m) *
          𝔼 r ∈ Finset.range t, 𝔼 y : G, (F (y - z r) - F y) ^ (2 * m) := by
        congr 1
        refine Finset.expect_congr rfl fun r _ ↦ ?_
        exact expect_sub_right (fun y ↦ (F (y - z r) - F y) ^ (2 * m)) (S r)
    _ ≤ (t : ℝ) ^ (2 * m) * 𝔼 _r ∈ Finset.range t, B₀ := by
        gcongr with r hr
        exact hX (z r) (hz r (Finset.mem_range.mp hr))
    _ = (t : ℝ) ^ (2 * m) * B₀ := by
        rw [Finset.expect_const h_rt_nonempty]

/-- The Croot-Sisask Shift-Set Lemma in natural-number powers `^ (2 * m)`:
given any nonempty `B : Finset G`, any `ψ : G → ℝ`, and `m, ℓ ≥ 1`, there exists a nonempty shift
set `X : Finset G` with `0 ∈ X` and `(Fintype.card G) * B.card ^ ℓ ≤ 2 * (Fintype.card G) ^ ℓ * X.card`
such that for all `z ∈ X`:
`𝔼 y : G, (nConv (muSet B) ψ (y - z) - nConv (muSet B) ψ y) ^ (2 * m) ≤
  8 * ((4 * m : ℝ) ^ 2 / ℓ) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m))`. -/
theorem croot_sisask_shift_set {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) (ψ : G → ℝ)
    {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) :
    ∃ X : Finset G, 0 ∈ X ∧
      Fintype.card G * B.card ^ ℓ ≤ 2 * (Fintype.card G) ^ ℓ * X.card ∧
      ∀ z ∈ X,
        (𝔼 y : G, (nConv (muSet B) ψ (y - z) - nConv (muSet B) ψ y) ^ (2 * m)) ≤
          8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m)) := by
  let PB : Finset (Fin ℓ → G) := Fintype.piFinset (fun _ : Fin ℓ ↦ B)
  have hPB_card : PB.card = B.card ^ ℓ := by simp [PB]
  have hPB_nonempty : PB.Nonempty := (Fintype.piFinset_nonempty).mpr (fun _ ↦ hB)
  let F : G → ℝ := nConv (muSet B) ψ
  let Φ : (Fin ℓ → G) → ℝ := fun b ↦
    𝔼 x : G, ((𝔼 j : Fin ℓ, ψ (x - b j)) - F x) ^ (2 * m)
  let M : ℝ := 2 * ((2 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m))
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    have hψ_nonneg : 0 ≤ 𝔼 x : G, (ψ x) ^ (2 * m) :=
      expect_nonneg_of_forall fun x _ ↦ Even.pow_nonneg (even_two_mul m) (ψ x)
    positivity
  have hΦ_nonneg : ∀ b : Fin ℓ → G, 0 ≤ Φ b :=
    fun b ↦ expect_nonneg_of_forall fun x _ ↦ Even.pow_nonneg (even_two_mul m) _
  have h_avg : (𝔼 b ∈ PB, Φ b) ≤ M := croot_sisask_L2m_general hB ψ hm hℓ
  let S : Finset (Fin ℓ → G) := PB.filter (fun b ↦ Φ b ≤ 2 * M)
  have hS_card : B.card ^ ℓ ≤ 2 * S.card := by
    rw [← hPB_card]
    by_contra! h_lt
    have h_sdiff_card : PB.card < 2 * (PB \ S).card := by
      have h_sub : S ⊆ PB := Finset.filter_subset _ PB
      have h_add : (PB \ S).card + S.card = PB.card := Finset.card_sdiff_add_card_eq_card h_sub
      omega
    have h_sdiff_nonempty : (PB \ S).Nonempty := by
      rw [← Finset.card_pos]
      omega
    have h_gt : ∀ b ∈ PB \ S, 2 * M < Φ b := by
      intro b hb
      rw [Finset.mem_sdiff, Finset.mem_filter] at hb
      have hnot : ¬ Φ b ≤ 2 * M := fun h ↦ hb.2 ⟨hb.1, h⟩
      linarith
    have h_sum_lt : ((PB \ S).card : ℝ) * (2 * M) < ∑ b ∈ PB, Φ b := by
      calc
        ((PB \ S).card : ℝ) * (2 * M)
          = ∑ _b ∈ PB \ S, (2 * M) := by simp
        _ < ∑ b ∈ PB \ S, Φ b := Finset.sum_lt_sum_of_nonempty h_sdiff_nonempty h_gt
        _ ≤ ∑ b ∈ PB, Φ b := by
            gcongr
            · exact fun b _ _ ↦ hΦ_nonneg b
            · exact Finset.sdiff_subset
    have h_sum_le : ∑ b ∈ PB, Φ b ≤ (PB.card : ℝ) * M := by
      have hPB_pos : (0 : ℝ) < (PB.card : ℝ) := by exact_mod_cast hPB_nonempty.card_pos
      rw [Finset.expect_eq_sum_div_card, div_le_iff₀ hPB_pos] at h_avg
      linarith
    have h_card_real : (PB.card : ℝ) ≤ 2 * ((PB \ S).card : ℝ) := by exact_mod_cast h_sdiff_card.le
    nlinarith
  let Δ : G → (Fin ℓ → G) := fun x _ ↦ x
  let X' : (Fin ℓ → G) → Finset G :=
    fun a ↦ Finset.univ.filter (fun x : G ↦ a - Δ x ∈ S)
  have h_sum_X' : (∑ a : Fin ℓ → G, (X' a).card) = Fintype.card G * S.card := by
    simp only [X', Finset.card_filter]
    rw [Finset.sum_comm]
    have h_inner : ∀ x : G, (∑ a : Fin ℓ → G, if a - Δ x ∈ S then 1 else 0) = S.card := by
      intro x
      let e : (Fin ℓ → G) ≃ (Fin ℓ → G) := Equiv.subRight (Δ x)
      have he := Fintype.sum_equiv e (fun a ↦ if a - Δ x ∈ S then 1 else 0)
        (fun b ↦ if b ∈ S then 1 else 0) (fun a ↦ rfl)
      rw [he, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [h_inner]
  have h_univ_nonempty : (Finset.univ : Finset (Fin ℓ → G)).Nonempty :=
    ⟨Δ hB.choose, Finset.mem_univ _⟩
  have h_le_sum : ∑ _a ∈ (Finset.univ : Finset (Fin ℓ → G)), Fintype.card G * S.card ≤
      ∑ a ∈ (Finset.univ : Finset (Fin ℓ → G)), (Fintype.card G) ^ ℓ * (X' a).card := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum, h_sum_X']
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_le_of_sum_le h_univ_nonempty h_le_sum
  have hX'_card : Fintype.card G * B.card ^ ℓ ≤ 2 * (Fintype.card G) ^ ℓ * (X' a₀).card := by
    calc
      Fintype.card G * B.card ^ ℓ
        ≤ Fintype.card G * (2 * S.card) := Nat.mul_le_mul_left _ hS_card
      _ = 2 * (Fintype.card G * S.card) := by ring
      _ ≤ 2 * ((Fintype.card G) ^ ℓ * (X' a₀).card) := Nat.mul_le_mul_left 2 ha₀
      _ = 2 * (Fintype.card G) ^ ℓ * (X' a₀).card := by ring
  have hX'_nonempty : (X' a₀).Nonempty := by
    rw [← Finset.card_pos]
    have hG_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨hB.choose⟩
    have hB_pos : 0 < B.card ^ ℓ := Nat.pow_pos hB.card_pos
    have h_lhs_pos : 0 < Fintype.card G * B.card ^ ℓ := Nat.mul_pos hG_pos hB_pos
    have h_rhs_pos : 0 < 2 * (Fintype.card G) ^ ℓ * (X' a₀).card :=
      lt_of_lt_of_le h_lhs_pos hX'_card
    exact Nat.pos_of_mul_pos_left h_rhs_pos
  rcases hX'_nonempty with ⟨x₀, hx₀⟩
  let X : Finset G := (X' a₀).image (fun x ↦ x - x₀)
  have hX_card : X.card = (X' a₀).card :=
    Finset.card_image_of_injective _ (sub_left_injective)
  refine ⟨X, ?_, ?_, ?_⟩
  · rw [Finset.mem_image]
    exact ⟨x₀, hx₀, sub_self x₀⟩
  · rwa [hX_card]
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    let b : Fin ℓ → G := a₀ - Δ x
    let b₀ : Fin ℓ → G := a₀ - Δ x₀
    have hb : Φ b ≤ 2 * M := by
      have hx' : b ∈ S := (Finset.mem_filter.mp hx).2
      exact (Finset.mem_filter.mp hx').2
    have hb₀ : Φ b₀ ≤ 2 * M := by
      have hx₀' : b₀ ∈ S := (Finset.mem_filter.mp hx₀).2
      exact (Finset.mem_filter.mp hx₀').2
    have h_emp_eq : ∀ y : G,
        (𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) = 𝔼 j : Fin ℓ, ψ (y - b₀ j) := by
      intro y
      refine Finset.expect_congr rfl fun j _ ↦ ?_
      congr 1
      dsimp [b, b₀, Δ]
      abel
    have h_diff : ∀ y : G,
        F (y - (x - x₀)) - F y =
          ((𝔼 j : Fin ℓ, ψ (y - b₀ j)) - F y) -
            ((𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) - F (y - (x - x₀))) := by
      intro y
      rw [h_emp_eq y]
      ring
    calc
      (𝔼 y : G, (F (y - (x - x₀)) - F y) ^ (2 * m))
        ≤ 𝔼 y : G, (2 : ℝ) ^ (2 * m) *
            (((𝔼 j : Fin ℓ, ψ (y - b₀ j)) - F y) ^ (2 * m) +
              ((𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) - F (y - (x - x₀))) ^ (2 * m)) := by
          refine expect_le_expect_of_forall fun y _ ↦ ?_
          rw [h_diff y]
          exact sub_pow_two_mul_le _ _ m
      _ = (2 : ℝ) ^ (2 * m) *
            (Φ b₀ + 𝔼 y : G,
              ((𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) - F (y - (x - x₀))) ^ (2 * m)) := by
          rw [← Finset.mul_expect, Finset.expect_add_distrib]
      _ = (2 : ℝ) ^ (2 * m) * (Φ b₀ + Φ b) := by
          congr 2
          exact expect_sub_right
            (fun y ↦ ((𝔼 j : Fin ℓ, ψ (y - b j)) - F y) ^ (2 * m)) (x - x₀)
      _ ≤ (2 : ℝ) ^ (2 * m) * (2 * M + 2 * M) := by gcongr
      _ = 8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m)) := by
          dsimp [M]
          have h_four : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ 2) ^ m := pow_mul 2 2 m
          have h_mul : ((2 : ℝ) ^ 2) ^ m * ((2 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m =
              ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m := by
            rw [← mul_pow]
            congr 1
            ring
          rw [h_four]
          linear_combination 8 * (𝔼 x : G, (ψ x) ^ (2 * m)) * h_mul

/- ### 2. Discrete Fourier Transform on Finite Abelian Groups -/

/-- Discrete Fourier coefficient of `f : G → ℝ` at a character `ψ : AddChar G ℂ`:
`fourierCoeff f ψ = 𝔼 x : G, (f x : ℂ) * conj (ψ x)`. -/
noncomputable def fourierCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (ψ : AddChar G ℂ) : ℂ :=
  𝔼 x : G, (f x : ℂ) * conj (ψ x)

@[simp]
lemma fourierCoeff_zero {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    fourierCoeff f 0 = ((𝔼 x : G, f x : ℝ) : ℂ) := by
  simp [fourierCoeff, Complex.ofReal_expect]

lemma fourierCoeff_neg {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (ψ : AddChar G ℂ) :
    fourierCoeff f (-ψ) = conj (fourierCoeff f ψ) := by
  unfold fourierCoeff
  rw [map_expect (starRingEnd ℂ)]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [AddChar.neg_apply, AddChar.map_neg_eq_conj, RingHomCompTriple.comp_apply, map_mul,
    Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]

@[simp]
lemma norm_fourierCoeff_neg {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (ψ : AddChar G ℂ) :
    ‖fourierCoeff f (-ψ)‖ = ‖fourierCoeff f ψ‖ := by
  rw [fourierCoeff_neg, RCLike.norm_conj]

lemma norm_fourierCoeff_le_expect_abs {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (ψ : AddChar G ℂ) :
    ‖fourierCoeff f ψ‖ ≤ 𝔼 x : G, |f x| := by
  unfold fourierCoeff
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
    RCLike.norm_natCast]
  gcongr
  calc
    ‖∑ x : G, (f x : ℂ) * conj (ψ x)‖
      ≤ ∑ x : G, ‖(f x : ℂ) * conj (ψ x)‖ := norm_sum_le _ _
    _ = ∑ x : G, |f x| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
          ψ.norm_apply, mul_one]

lemma norm_fourierCoeff_muSet_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    ‖fourierCoeff (muSet A) ψ‖ ≤ 1 := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [fourierCoeff, muSet]
  calc
    ‖fourierCoeff (muSet A) ψ‖
      ≤ 𝔼 x : G, |muSet A x| := norm_fourierCoeff_le_expect_abs (muSet A) ψ
    _ = 𝔼 x : G, muSet A x := by
        refine Finset.expect_congr rfl fun x _ ↦ abs_of_nonneg (muSet_nonneg A x)
    _ = 1 := expect_muSet hA

/-- Fourier Inversion Formula on a finite abelian group `G`:
`∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x = f x`. -/
lemma sum_fourierCoeff_mul_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℝ) (x : G) :
    (∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x) = (f x : ℂ) := by
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨x⟩
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
  simp only [fourierCoeff, Fintype.expect_eq_sum_div_card]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h_orth : ∀ y : G,
      (∑ ψ : AddChar G ℂ, (f y : ℂ) * conj (ψ y) * ψ x) =
        if x - y = 0 then (f y : ℂ) * (Fintype.card G : ℂ) else 0 := by
    intro y
    have h_char : ∀ ψ : AddChar G ℂ,
        (f y : ℂ) * conj (ψ y) * ψ x = (f y : ℂ) * ψ (x - y) := by
      intro ψ
      rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj]
      ring
    simp_rw [h_char, ← Finset.mul_sum, AddChar.sum_apply_eq_ite]
    split_ifs <;> ring
  simp_rw [h_orth, sub_eq_zero]
  simp [hG_ne]

/-- Fourier coefficient of normalized convolution `nConv f g`:
`fourierCoeff (nConv f g) ψ = fourierCoeff f ψ * fourierCoeff g ψ`. -/
lemma fourierCoeff_nConv {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℝ) (ψ : AddChar G ℂ) :
    fourierCoeff (nConv f g) ψ = fourierCoeff f ψ * fourierCoeff g ψ := by
  unfold fourierCoeff nConv
  simp_rw [Complex.ofReal_expect, Complex.ofReal_mul, Finset.expect_mul]
  rw [Finset.expect_comm]
  have h_shift : ∀ y : G,
      (𝔼 x : G, (f y : ℂ) * (g (x - y) : ℂ) * conj (ψ x)) =
        ((f y : ℂ) * conj (ψ y)) * 𝔼 z : G, (g z : ℂ) * conj (ψ z) := by
    intro y
    have he := Fintype.expect_equiv (Equiv.addRight y)
      (fun z ↦ (f y : ℂ) * (g ((z + y) - y) : ℂ) * conj (ψ (z + y)))
      (fun x ↦ (f y : ℂ) * (g (x - y) : ℂ) * conj (ψ x)) (fun _ ↦ rfl)
    rw [← he]
    simp_rw [add_sub_cancel_right, ψ.map_add_eq_mul, map_mul]
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun z _ ↦ ?_
    ring
  rw [Finset.expect_congr rfl (fun y _ ↦ h_shift y), ← Finset.expect_mul]

/-- Fourier coefficient of normalized correlation `nCorr f g`:
`fourierCoeff (nCorr f g) ψ = conj (fourierCoeff f ψ) * fourierCoeff g ψ`. -/
lemma fourierCoeff_nCorr {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℝ) (ψ : AddChar G ℂ) :
    fourierCoeff (nCorr f g) ψ = conj (fourierCoeff f ψ) * fourierCoeff g ψ := by
  unfold fourierCoeff nCorr
  rw [map_expect (starRingEnd ℂ)]
  simp_rw [Complex.ofReal_expect, Complex.ofReal_mul, Finset.expect_mul, map_mul,
    Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.expect_comm]
  have h_shift : ∀ y : G,
      (𝔼 x : G, (f y : ℂ) * (g (y + x) : ℂ) * conj (ψ x)) =
        ((f y : ℂ) * ψ y) * 𝔼 z : G, (g z : ℂ) * conj (ψ z) := by
    intro y
    have he := Fintype.expect_equiv (Equiv.addLeft (-y))
      (fun z ↦ (f y : ℂ) * (g (y + (-y + z)) : ℂ) * conj (ψ (-y + z)))
      (fun x ↦ (f y : ℂ) * (g (y + x) : ℂ) * conj (ψ x)) (fun _ ↦ rfl)
    rw [← he]
    have h_inner : ∀ z : G,
        (f y : ℂ) * (g (y + (-y + z)) : ℂ) * conj (ψ (-y + z)) =
          ((f y : ℂ) * ψ y) * ((g z : ℂ) * conj (ψ z)) := by
      intro z
      rw [add_neg_cancel_left, ψ.map_add_eq_mul, ψ.map_neg_eq_conj, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    simp_rw [h_inner, ← Finset.mul_expect]
  rw [Finset.expect_congr rfl (fun y _ ↦ h_shift y), ← Finset.expect_mul]

/-- Parseval's Identity on a finite abelian group `G`:
`∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 = 𝔼 x : G, (f x) ^ 2`. -/
lemma sum_norm_fourierCoeff_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℝ) :
    (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2) = 𝔼 x : G, (f x) ^ 2 := by
  have h_inv := sum_fourierCoeff_mul_apply (nCorr f f) 0
  have h_zero : nCorr f f 0 = 𝔼 x : G, (f x) ^ 2 := by
    simp [nCorr, sq]
  rw [h_zero] at h_inv
  have h_lhs : (∑ ψ : AddChar G ℂ, fourierCoeff (nCorr f f) ψ * ψ 0) =
      ((∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [ψ.map_zero_eq_one, mul_one, fourierCoeff_nCorr, mul_comm, Complex.mul_conj']
  exact Complex.ofReal_injective (h_lhs.symm.trans h_inv)

/- ### 3. Chang's Lemma via `AddDissociated.randomisation` and `convexOn_exp` -/

/-- Quadratic upper bound on `Real.exp (t * x)` for `|x| ≤ 1` and `0 ≤ t ≤ 1`:
`Real.exp (t * x) ≤ (1 + t ^ 2) + t * x`. -/
lemma exp_le_one_add_sq_add {x t : ℝ} (hx : |x| ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * x) ≤ (1 + t ^ 2) + t * x := by
  have htx : ‖t * x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0]
    nlinarith
  have h_bound := Real.norm_exp_sub_one_sub_id_le htx
  simp only [Real.norm_eq_abs, sq_abs] at h_bound
  have h_le : Real.exp (t * x) - 1 - t * x ≤ (t * x) ^ 2 :=
    (le_abs_self _).trans h_bound
  have h_sq : (t * x) ^ 2 ≤ t ^ 2 := by
    rw [mul_pow]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
    nlinarith
  linarith

/-- Jensen's inequality for `Real.exp` with `Finset.expect`. -/
lemma expect_exp_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (g : ι → ℝ) :
    Real.exp (𝔼 i ∈ s, g i) ≤ 𝔼 i ∈ s, Real.exp (g i) := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  let w : ι → ℝ := fun _ ↦ (s.card : ℝ)⁻¹
  have hw0 : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i ∈ s, w i = 1 := by simp [w, hcard.ne']
  have hj := convexOn_exp.map_sum_le hw0 hw1 (fun i _ ↦ Set.mem_univ (g i))
  simp only [w, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] at hj
  exact hj

/-- Real-part correlation identity for `fourierCoeff (muSet B) ψ`:
`𝔼 a ∈ B, (fourierCoeff (muSet B) ψ * ψ a).re = ‖fourierCoeff (muSet B) ψ‖ ^ 2`. -/
lemma expect_re_fourierCoeff_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (ψ : AddChar G ℂ) :
    (𝔼 a ∈ B, (fourierCoeff (muSet B) ψ * ψ a).re) = ‖fourierCoeff (muSet B) ψ‖ ^ 2 := by
  rw [← expect_muSet_mul B (fun a ↦ (fourierCoeff (muSet B) ψ * ψ a).re)]
  have h_pt : ∀ a : G,
      muSet B a * (fourierCoeff (muSet B) ψ * ψ a).re =
        (fourierCoeff (muSet B) ψ * ((muSet B a : ℂ) * ψ a)).re := by
    intro a
    rw [← mul_assoc, mul_comm (fourierCoeff (muSet B) ψ) (muSet B a : ℂ), mul_assoc,
      Complex.re_ofReal_mul]
  simp_rw [h_pt]
  have h_re : (𝔼 a : G, (fourierCoeff (muSet B) ψ * ((muSet B a : ℂ) * ψ a)).re) =
      (fourierCoeff (muSet B) ψ * 𝔼 a : G, (muSet B a : ℂ) * ψ a).re := by
    rw [Finset.mul_expect, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      ← Complex.re_sum, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  rw [h_re]
  have h_conj : (𝔼 a : G, (muSet B a : ℂ) * ψ a) = conj (fourierCoeff (muSet B) ψ) := by
    unfold fourierCoeff
    rw [map_expect (starRingEnd ℂ)]
    refine Finset.expect_congr rfl fun a _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [h_conj, Complex.mul_conj']
  norm_cast

/-- Chang's Lemma for any dissociated subset `S` of the `η`-large spectrum of `muSet B`:
if `AddDissociated (S : Set (AddChar G ℂ))` and `∀ ψ ∈ S, η ≤ ‖fourierCoeff (muSet B) ψ‖`
with `0 < η ≤ 1`, then
`(B.card : ℝ) * Real.exp ((η ^ 2 / 4) * (S.card : ℝ)) ≤ (Fintype.card G : ℝ)`. -/
theorem chang_dissociated_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) {S : Finset (AddChar G ℂ)}
    (hS_diss : AddDissociated (S : Set (AddChar G ℂ)))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hS_spec : ∀ ψ ∈ S, η ≤ ‖fourierCoeff (muSet B) ψ‖) :
    (B.card : ℝ) * Real.exp ((η ^ 2 / 4) * (S.card : ℝ)) ≤ (Fintype.card G : ℝ) := by
  let u : AddChar G ℂ → ℂ := fun ψ ↦
    fourierCoeff (muSet B) ψ / (‖fourierCoeff (muSet B) ψ‖ : ℂ)
  let t : ℝ := η / 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hu_norm : ∀ ψ : AddChar G ℂ, ‖u ψ‖ ≤ 1 := by
    intro ψ
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h0 : ‖fourierCoeff (muSet B) ψ‖ = 0
    · simp [h0]
    · exact le_of_eq (div_self h0)
  have hu_re_le : ∀ (ψ : AddChar G ℂ) (a : G), |(u ψ * ψ a).re| ≤ 1 := by
    intro ψ a
    refine (abs_re_le_norm (u ψ * ψ a)).trans ?_
    rw [norm_mul, ψ.norm_apply, mul_one]
    exact hu_norm ψ
  have hu_expect : ∀ ψ ∈ S, η ≤ 𝔼 a ∈ B, (u ψ * ψ a).re := by
    intro ψ hψ
    have h_norm_ge : η ≤ ‖fourierCoeff (muSet B) ψ‖ := hS_spec ψ hψ
    have h_norm_pos : 0 < ‖fourierCoeff (muSet B) ψ‖ := lt_of_lt_of_le hη0 h_norm_ge
    have h_pt : ∀ a : G,
        (u ψ * ψ a).re = (fourierCoeff (muSet B) ψ * ψ a).re / ‖fourierCoeff (muSet B) ψ‖ := by
      intro a
      dsimp [u]
      rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp_rw [h_pt, ← Finset.expect_div, expect_re_fourierCoeff_mul, sq,
      mul_div_cancel_right₀ _ h_norm_pos.ne']
    exact h_norm_ge
  let Z : G → ℝ := fun a ↦ ∑ ψ ∈ S, t * (u ψ * ψ a).re
  have hZ_expect : (η ^ 2 / 2) * (S.card : ℝ) ≤ 𝔼 a ∈ B, Z a := by
    dsimp [Z]
    rw [Finset.expect_sum_comm]
    calc
      (η ^ 2 / 2) * (S.card : ℝ)
        = ∑ _ψ ∈ S, (t * η) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          dsimp [t]
          ring
      _ ≤ ∑ ψ ∈ S, 𝔼 a ∈ B, t * (u ψ * ψ a).re := by
          refine Finset.sum_le_sum fun ψ hψ ↦ ?_
          rw [← Finset.mul_expect]
          gcongr
          exact hu_expect ψ hψ
  let c : AddChar G ℂ → ℝ := fun ψ ↦ if ψ ∈ S then 1 + t ^ 2 else 1
  let d : AddChar G ℂ → ℂ := fun ψ ↦ if ψ ∈ S then (t : ℂ) * u ψ else 0
  have hd_supp : {ψ : AddChar G ℂ | d ψ ≠ 0} ⊆ (S : Set (AddChar G ℂ)) := by
    intro ψ hψ
    by_contra hnot
    exact hψ (if_neg hnot)
  have hd_diss : AddDissociated {ψ : AddChar G ℂ | d ψ ≠ 0} := hS_diss.subset hd_supp
  have h_rand := AddDissociated.randomisation c d hd_diss
  have h_prod_c : (∏ ψ : AddChar G ℂ, c ψ) = (1 + t ^ 2) ^ S.card := by
    dsimp [c]
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
      Finset.prod_const_one, mul_one]
  have h_pt_exp : ∀ a : G,
      Real.exp (Z a) ≤ ∏ ψ : AddChar G ℂ, (c ψ + (d ψ * ψ a).re) := by
    intro a
    have h_split : (∏ ψ : AddChar G ℂ, (c ψ + (d ψ * ψ a).re)) =
        ∏ ψ ∈ S, ((1 + t ^ 2) + t * (u ψ * ψ a).re) := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun ψ hψ ↦ ?_
        simp [c, d, hψ, mul_assoc]
      · intro ψ _ hψ
        simp [c, d, hψ]
    dsimp [Z]
    rw [h_split, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ ↦ Real.exp_nonneg _) (fun ψ _ ↦ ?_)
    exact exp_le_one_add_sq_add (hu_re_le ψ a) ht0 ht1
  have h_exp_G : (𝔼 a : G, Real.exp (Z a)) ≤ Real.exp (t ^ 2 * (S.card : ℝ)) := by
    calc
      (𝔼 a : G, Real.exp (Z a))
        ≤ 𝔼 a : G, ∏ ψ : AddChar G ℂ, (c ψ + (d ψ * ψ a).re) :=
          expect_le_expect_of_forall fun a _ ↦ h_pt_exp a
      _ = ∏ ψ : AddChar G ℂ, c ψ := h_rand
      _ = (1 + t ^ 2) ^ S.card := h_prod_c
      _ ≤ (Real.exp (t ^ 2)) ^ S.card := by
          gcongr
          linarith [Real.add_one_le_exp (t ^ 2)]
      _ = Real.exp (t ^ 2 * (S.card : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_comm]
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨hB.choose⟩
    positivity
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have h_lhs_le : ((B.card : ℝ) / (Fintype.card G : ℝ)) *
      Real.exp ((η ^ 2 / 2) * (S.card : ℝ)) ≤ Real.exp (t ^ 2 * (S.card : ℝ)) := by
    calc
      ((B.card : ℝ) / (Fintype.card G : ℝ)) * Real.exp ((η ^ 2 / 2) * (S.card : ℝ))
        ≤ ((B.card : ℝ) / (Fintype.card G : ℝ)) * Real.exp (𝔼 a ∈ B, Z a) := by
          gcongr
      _ ≤ ((B.card : ℝ) / (Fintype.card G : ℝ)) * (𝔼 a ∈ B, Real.exp (Z a)) := by
          gcongr
          exact expect_exp_le hB Z
      _ = (∑ a ∈ B, Real.exp (Z a)) / (Fintype.card G : ℝ) := by
          rw [Finset.expect_eq_sum_div_card]
          field_simp [hG_pos.ne', hB_pos.ne']
      _ ≤ (∑ a : G, Real.exp (Z a)) / (Fintype.card G : ℝ) := by
          gcongr
          exact Finset.subset_univ B
      _ = 𝔼 a : G, Real.exp (Z a) := (Fintype.expect_eq_sum_div_card _).symm
      _ ≤ Real.exp (t ^ 2 * (S.card : ℝ)) := h_exp_G
  rw [div_mul_eq_mul_div, div_le_iff₀ hG_pos] at h_lhs_le
  have h_exp_split : Real.exp ((η ^ 2 / 2) * (S.card : ℝ)) =
      Real.exp ((η ^ 2 / 4) * (S.card : ℝ)) * Real.exp (t ^ 2 * (S.card : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  rw [h_exp_split, ← mul_assoc] at h_lhs_le
  have h_exp_pos : 0 < Real.exp (t ^ 2 * (S.card : ℝ)) := Real.exp_pos _
  exact le_of_mul_le_mul_right (by linarith) h_exp_pos

/- ### 4. Bohr Sets, Spanning Dimension of Large Spectra, and Pigeonhole Size Bound -/

/-- The `η`-large spectrum of `muSet B`: the set of characters `ψ` with
`η ≤ ‖fourierCoeff (muSet B) ψ‖`. -/
noncomputable def largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (η : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter (fun ψ ↦ η ≤ ‖fourierCoeff (muSet B) ψ‖)

/-- By Chang's Lemma and `Finset.exists_subset_addSpan_card_le_of_forall_addDissociated`,
for any nonempty `B : Finset G` and `0 < η ≤ 1`, there exists a dissociated subset
`Λ ⊆ largeSpectrum B η` such that `largeSpectrum B η ⊆ Finset.addSpan Λ` and
`(B.card : ℝ) * Real.exp ((η ^ 2 / 4) * (Λ.card : ℝ)) ≤ (Fintype.card G : ℝ)`. -/
theorem exists_addSpan_largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ Λ ⊆ largeSpectrum B η,
      largeSpectrum B η ⊆ Finset.addSpan Λ ∧
      (B.card : ℝ) * Real.exp ((η ^ 2 / 4) * (Λ.card : ℝ)) ≤ (Fintype.card G : ℝ) := by
  let S₀ := largeSpectrum B η
  let d : ℕ := ⌊(4 / η ^ 2) * Real.log ((Fintype.card G : ℝ) / (B.card : ℝ))⌋₊
  have h_diss_le : ∀ S' ⊆ S₀, AddDissociated (S' : Set (AddChar G ℂ)) → S'.card ≤ d := by
    intro S' hS' h_diss
    have h_spec : ∀ ψ ∈ S', η ≤ ‖fourierCoeff (muSet B) ψ‖ :=
      fun ψ hψ ↦ (Finset.mem_filter.mp (hS' hψ)).2
    have h_chang := chang_dissociated_bound hB h_diss hη0 hη1 h_spec
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
    have h_exp_le : Real.exp ((η ^ 2 / 4) * (S'.card : ℝ)) ≤
        (Fintype.card G : ℝ) / (B.card : ℝ) := by
      rw [le_div_iff₀ hB_pos, mul_comm]
      exact h_chang
    have h_log_le : (η ^ 2 / 4) * (S'.card : ℝ) ≤
        Real.log ((Fintype.card G : ℝ) / (B.card : ℝ)) := by
      rw [← Real.log_exp ((η ^ 2 / 4) * (S'.card : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) h_exp_le
    have h_card_real : (S'.card : ℝ) ≤
        (4 / η ^ 2) * Real.log ((Fintype.card G : ℝ) / (B.card : ℝ)) := by
      have hη2_pos : 0 < η ^ 2 / 4 := by positivity
      have h_inv : 4 / η ^ 2 = (η ^ 2 / 4)⁻¹ := by ring
      rw [h_inv, ← div_eq_inv_mul, le_div_iff₀ hη2_pos, mul_comm]
      exact h_log_le
    exact Nat.le_floor h_card_real
  obtain ⟨Λ, hΛ_sub, hΛ_card, hΛ_span⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated h_diss_le
  -- We can also directly take a maximal dissociated subset, or deduce the exp bound from `hΛ_card`:
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hG_ge_B : (B.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast Finset.card_le_univ B
  have h_div_ge_one : 1 ≤ (Fintype.card G : ℝ) / (B.card : ℝ) :=
    (one_le_div hB_pos).mpr hG_ge_B
  have h_log_nonneg : 0 ≤ Real.log ((Fintype.card G : ℝ) / (B.card : ℝ)) :=
    Real.log_nonneg h_div_ge_one
  have h_d_real : (Λ.card : ℝ) ≤
      (4 / η ^ 2) * Real.log ((Fintype.card G : ℝ) / (B.card : ℝ)) := by
    refine (Nat.cast_le.mpr hΛ_card).trans ?_
    exact Nat.floor_le (by positivity)
  have h_exp_arg : (η ^ 2 / 4) * (Λ.card : ℝ) ≤
      Real.log ((Fintype.card G : ℝ) / (B.card : ℝ)) := by
    calc
      (η ^ 2 / 4) * (Λ.card : ℝ)
        ≤ (η ^ 2 / 4) * ((4 / η ^ 2) * Real.log ((Fintype.card G : ℝ) / (B.card : ℝ))) := by
          gcongr
      _ = Real.log ((Fintype.card G : ℝ) / (B.card : ℝ)) := by
          field_simp [hη0.ne']
  have h_exp_le : (B.card : ℝ) * Real.exp ((η ^ 2 / 4) * (Λ.card : ℝ)) ≤
      (Fintype.card G : ℝ) := by
    calc
      (B.card : ℝ) * Real.exp ((η ^ 2 / 4) * (Λ.card : ℝ))
        ≤ (B.card : ℝ) * Real.exp (Real.log ((Fintype.card G : ℝ) / (B.card : ℝ))) := by
          gcongr
      _ = (B.card : ℝ) * ((Fintype.card G : ℝ) / (B.card : ℝ)) := by
          rw [Real.exp_log (lt_of_lt_of_le zero_lt_one h_div_ge_one)]
      _ = (Fintype.card G : ℝ) := mul_div_cancel₀ _ hB_pos.ne'
  exact ⟨Λ, hΛ_sub, hΛ_span, h_exp_le⟩

/-- The Bohr set `bohrSet Λ ρ = {x ∈ G | ∀ γ ∈ Λ, ‖γ x - 1‖ ≤ ρ}`. -/
noncomputable def bohrSet {G : Type*} [AddCommGroup G] [Fintype G]
    (Λ : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G :=
  Finset.univ.filter (fun x : G ↦ ∀ γ ∈ Λ, ‖γ x - 1‖ ≤ ρ)

lemma zero_mem_bohrSet {G : Type*} [AddCommGroup G] [Fintype G]
    (Λ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : G) ∈ bohrSet Λ ρ := by
  simp [bohrSet, hρ]

lemma bohrSet_nonempty {G : Type*} [AddCommGroup G] [Fintype G]
    (Λ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (bohrSet Λ ρ).Nonempty :=
  ⟨0, zero_mem_bohrSet Λ hρ⟩

/-- Binning function mapping `t ∈ [-1, 1]` into `Fin M` (for `M ≥ 1`) by partitioning
`t + 1 ∈ [0, 2]` into `M` intervals of width `2 / M`. -/
noncomputable def binIndex (M : ℕ) (hM : 0 < M) (t : ℝ) : Fin M :=
  ⟨min (M - 1) ⌊(M : ℝ) * (t + 1) / 2⌋₊, by omega⟩

lemma abs_sub_le_of_binIndex_eq {M : ℕ} (hM : 0 < M) {s t : ℝ}
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (h_eq : binIndex M hM s = binIndex M hM t) :
    |s - t| ≤ 2 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let k : ℕ := (binIndex M hM s).val
  have hk_s : k = min (M - 1) ⌊(M : ℝ) * (s + 1) / 2⌋₊ := rfl
  have hk_t : k = min (M - 1) ⌊(M : ℝ) * (t + 1) / 2⌋₊ := congr_arg Fin.val h_eq
  have h_bounds : ∀ u : ℝ, |u| ≤ 1 → min (M - 1) ⌊(M : ℝ) * (u + 1) / 2⌋₊ = k →
      2 * (k : ℝ) / (M : ℝ) ≤ u + 1 ∧ u + 1 ≤ 2 * ((k : ℝ) + 1) / (M : ℝ) := by
    intro u hu hku
    have hu0 : 0 ≤ u + 1 := by linarith [abs_le.mp hu]
    have hu2 : u + 1 ≤ 2 := by linarith [abs_le.mp hu]
    let q : ℕ := ⌊(M : ℝ) * (u + 1) / 2⌋₊
    have hkq : k ≤ q := by
      rw [← hku]
      exact Nat.min_le_right (M - 1) q
    have hq_le : (q : ℝ) ≤ (M : ℝ) * (u + 1) / 2 :=
      Nat.floor_le (by positivity)
    have h_low : 2 * (k : ℝ) / (M : ℝ) ≤ u + 1 := by
      rw [div_le_iff₀ hM_pos]
      have hk_le_q : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkq
      linarith
    have h_high : u + 1 ≤ 2 * ((k : ℝ) + 1) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      by_cases hqM : M - 1 ≤ q
      · have hk_eq : k = M - 1 := by
          rw [← hku]
          exact Nat.min_eq_left hqM
        have hk1 : (k : ℝ) + 1 = (M : ℝ) := by
          have : k + 1 = M := by omega
          exact_mod_cast this
        nlinarith
      · push Not at hqM
        have hk_eq : k = q := by
          rw [← hku]
          exact Nat.min_eq_right hqM.le
        have h_lt : (M : ℝ) * (u + 1) / 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        have hk_real : (k : ℝ) = (q : ℝ) := by exact_mod_cast hk_eq
        linarith
    exact ⟨h_low, h_high⟩
  obtain ⟨hs_low, hs_high⟩ := h_bounds s hs hk_s.symm
  obtain ⟨ht_low, ht_high⟩ := h_bounds t ht hk_t.symm
  have h_step : 2 * ((k : ℝ) + 1) / (M : ℝ) = 2 * (k : ℝ) / (M : ℝ) + 2 / (M : ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith

/-- Pigeonhole lower bound on the cardinality of a Bohr set:
for any `Λ : Finset (AddChar G ℂ)`, `M ≥ 1`, and `ρ ≥ 4 / M`,
`Fintype.card G ≤ M ^ (2 * Λ.card) * (bohrSet Λ ρ).card`. -/
theorem card_bohrSet_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Λ : Finset (AddChar G ℂ)) {M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ : 4 / (M : ℝ) ≤ ρ) :
    Fintype.card G ≤ M ^ (2 * Λ.card) * (bohrSet Λ ρ).card := by
  let BoxType := Λ → Fin M × Fin M
  let boxMap : G → BoxType := fun x γ ↦
    (binIndex M hM (γ.val x).re, binIndex M hM (γ.val x).im)
  let fiber : BoxType → Finset G := fun b ↦ Finset.univ.filter (fun x : G ↦ boxMap x = b)
  have h_sum_fibers : (∑ b : BoxType, (fiber b).card) = Fintype.card G := by
    simp only [fiber, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have h_fiber_le : ∀ b : BoxType, (fiber b).card ≤ (bohrSet Λ ρ).card := by
    intro b
    obtain h_empty | h_nonempty := (fiber b).eq_empty_or_nonempty
    · simp [h_empty]
    rcases h_nonempty with ⟨y₀, hy₀⟩
    have hy₀_box : boxMap y₀ = b := (Finset.mem_filter.mp hy₀).2
    let shiftSub : G → G := fun x ↦ x - y₀
    have h_sub : (fiber b).image shiftSub ⊆ bohrSet Λ ρ := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hx_box : boxMap x = b := (Finset.mem_filter.mp hx).2
      have h_xy_box : boxMap x = boxMap y₀ := hx_box.trans hy₀_box.symm
      simp only [bohrSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro γ hγ
      have h_pair := congr_fun h_xy_box ⟨γ, hγ⟩
      have h_re_eq : binIndex M hM (γ x).re = binIndex M hM (γ y₀).re :=
        congr_arg Prod.fst h_pair
      have h_im_eq : binIndex M hM (γ x).im = binIndex M hM (γ y₀).im :=
        congr_arg Prod.snd h_pair
      have h_re_x : |(γ x).re| ≤ 1 := (abs_re_le_norm (γ x)).trans (le_of_eq (γ.norm_apply x))
      have h_re_y : |(γ y₀).re| ≤ 1 := (abs_re_le_norm (γ y₀)).trans (le_of_eq (γ.norm_apply y₀))
      have h_im_x : |(γ x).im| ≤ 1 := (abs_im_le_norm (γ x)).trans (le_of_eq (γ.norm_apply x))
      have h_im_y : |(γ y₀).im| ≤ 1 := (abs_im_le_norm (γ y₀)).trans (le_of_eq (γ.norm_apply y₀))
      have h_re_diff := abs_sub_le_of_binIndex_eq hM h_re_x h_re_y h_re_eq
      have h_im_diff := abs_sub_le_of_binIndex_eq hM h_im_x h_im_y h_im_eq
      have h_char_diff : ‖γ (x - y₀) - 1‖ = ‖γ x - γ y₀‖ := by
        have h_mul : γ (x - y₀) - 1 = (γ x - γ y₀) * conj (γ y₀) := by
          simp_rw [sub_mul, ← γ.map_neg_eq_conj, ← γ.map_add_eq_mul, ← sub_eq_add_neg,
            sub_self, γ.map_zero_eq_one]
        rw [h_mul, norm_mul, RCLike.norm_conj, γ.norm_apply, mul_one]
      rw [h_char_diff]
      calc
        ‖γ x - γ y₀‖
          ≤ |(γ x - γ y₀).re| + |(γ x - γ y₀).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |(γ x).re - (γ y₀).re| + |(γ x).im - (γ y₀).im| := by simp
        _ ≤ 2 / (M : ℝ) + 2 / (M : ℝ) := add_le_add h_re_diff h_im_diff
        _ = 4 / (M : ℝ) := by ring
        _ ≤ ρ := hρ
    calc
      (fiber b).card
        = ((fiber b).image shiftSub).card :=
          (Finset.card_image_of_injective _ sub_left_injective).symm
      _ ≤ (bohrSet Λ ρ).card := Finset.card_le_card h_sub
  calc
    Fintype.card G
      = ∑ b : BoxType, (fiber b).card := h_sum_fibers.symm
    _ ≤ ∑ _b : BoxType, (bohrSet Λ ρ).card := Finset.sum_le_sum (fun b _ ↦ h_fiber_le b)
    _ = Fintype.card BoxType * (bohrSet Λ ρ).card := by simp
    _ = M ^ (2 * Λ.card) * (bohrSet Λ ρ).card := by
        congr 1
        simp [BoxType, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin]
        ring

/- ### 5. Character Approximation on `addSpan Λ` and Bohr-Set Smoothing Perturbation -/

/-- For any finite product of unit-norm complex numbers `z γ` (`‖z γ‖ = 1`),
`‖(∏ γ ∈ Λ, z γ) - 1‖ ≤ ∑ γ ∈ Λ, ‖z γ - 1‖`. -/
lemma norm_prod_sub_one_le_sum {ι : Type*} [DecidableEq ι] (Λ : Finset ι) (z : ι → ℂ)
    (hz : ∀ γ ∈ Λ, ‖z γ‖ = 1) :
    ‖(∏ γ ∈ Λ, z γ) - 1‖ ≤ ∑ γ ∈ Λ, ‖z γ - 1‖ := by
  induction Λ using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_norm : ‖z a‖ = 1 := hz a (Finset.mem_insert_self a s)
    have hs_norm : ∀ γ ∈ s, ‖z γ‖ = 1 := fun γ hγ ↦ hz γ (Finset.mem_insert_of_mem hγ)
    have h_split : z a * (∏ γ ∈ s, z γ) - 1 =
        (z a - 1) + z a * ((∏ γ ∈ s, z γ) - 1) := by ring
    rw [h_split]
    calc
      ‖(z a - 1) + z a * ((∏ γ ∈ s, z γ) - 1)‖
        ≤ ‖z a - 1‖ + ‖z a * ((∏ γ ∈ s, z γ) - 1)‖ := norm_add_le _ _
      _ = ‖z a - 1‖ + ‖(∏ γ ∈ s, z γ) - 1‖ := by rw [norm_mul, ha_norm, one_mul]
      _ ≤ ‖z a - 1‖ + ∑ γ ∈ s, ‖z γ - 1‖ := by
          gcongr
          exact ih hs_norm

/-- For `e ∈ {-1, 0, 1}` and `γ : AddChar G ℂ`, `‖(e • γ) x - 1‖ ≤ ‖γ x - 1‖`. -/
lemma norm_zsmul_apply_sub_one_le {G : Type*} [AddCommGroup G] [Fintype G]
    (γ : AddChar G ℂ) (x : G) {e : ℤ} (he : e = -1 ∨ e = 0 ∨ e = 1) :
    ‖(e • γ) x - 1‖ ≤ ‖γ x - 1‖ := by
  rcases he with rfl | rfl | rfl
  · rw [neg_one_zsmul, AddChar.neg_apply, γ.map_neg_eq_conj]
    have h_conj : conj (γ x) - 1 = conj (γ x - 1) := by simp
    rw [h_conj, RCLike.norm_conj]
  · rw [zero_zsmul, AddChar.zero_apply, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [one_zsmul]

/-- Every character `ψ ∈ Finset.addSpan Λ` satisfies `‖ψ x - 1‖ ≤ (Λ.card : ℝ) * ρ`
for all `x ∈ bohrSet Λ ρ`. -/
lemma norm_apply_sub_one_le_of_mem_addSpan {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Λ : Finset (AddChar G ℂ)} {ρ : ℝ} {ψ : AddChar G ℂ} (hψ : ψ ∈ Finset.addSpan Λ)
    {x : G} (hx : x ∈ bohrSet Λ ρ) :
    ‖ψ x - 1‖ ≤ (Λ.card : ℝ) * ρ := by
  rcases Finset.mem_addSpan.mp hψ with ⟨ε, hε, rfl⟩
  have hx_bohr : ∀ γ ∈ Λ, ‖γ x - 1‖ ≤ ρ := (Finset.mem_filter.mp hx).2
  rw [AddChar.sum_apply]
  have h_unit : ∀ γ ∈ Λ, ‖(ε γ • γ) x‖ = 1 := fun γ _ ↦ (ε γ • γ).norm_apply x
  calc
    ‖(∏ γ ∈ Λ, (ε γ • γ) x) - 1‖
      ≤ ∑ γ ∈ Λ, ‖(ε γ • γ) x - 1‖ := norm_prod_sub_one_le_sum Λ (fun γ ↦ (ε γ • γ) x) h_unit
    _ ≤ ∑ γ ∈ Λ, ‖γ x - 1‖ :=
        Finset.sum_le_sum (fun γ _ ↦ norm_zsmul_apply_sub_one_le γ x (hε γ))
    _ ≤ ∑ _γ ∈ Λ, ρ := Finset.sum_le_sum hx_bohr
    _ = (Λ.card : ℝ) * ρ := by simp

lemma fourierCoeff_muSet {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (V : Finset G) (ψ : AddChar G ℂ) :
    fourierCoeff (muSet V) ψ = 𝔼 x ∈ V, conj (ψ x) := by
  unfold fourierCoeff
  have h_re := expect_muSet_mul V (fun x ↦ (conj (ψ x)).re)
  have h_im := expect_muSet_mul V (fun x ↦ (conj (ψ x)).im)
  simp only [Finset.expect_eq_sum_div_card] at h_re h_im ⊢
  apply Complex.ext
  · simp only [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum,
      Complex.re_ofReal_mul]
    exact h_re
  · simp only [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.im_sum,
      Complex.im_ofReal_mul]
    exact h_im

/-- For `ψ ∈ Finset.addSpan Λ` and `0 ≤ ρ`, the Bohr set `V = bohrSet Λ ρ` satisfies
`‖1 - fourierCoeff (muSet V) ψ‖ ≤ (Λ.card : ℝ) * ρ`. -/
lemma norm_one_sub_fourierCoeff_bohrSet_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Λ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {ψ : AddChar G ℂ} (hψ : ψ ∈ Finset.addSpan Λ) :
    ‖1 - fourierCoeff (muSet (bohrSet Λ ρ)) ψ‖ ≤ (Λ.card : ℝ) * ρ := by
  let V := bohrSet Λ ρ
  have hV : V.Nonempty := bohrSet_nonempty Λ hρ
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  have h_fc : fourierCoeff (muSet V) ψ = 𝔼 x ∈ V, conj (ψ x) := fourierCoeff_muSet V ψ
  have h_one : (1 : ℂ) = 𝔼 _x ∈ V, (1 : ℂ) := (Finset.expect_const hV (1 : ℂ)).symm
  rw [h_fc, h_one, ← Finset.expect_sub_distrib, Finset.expect_eq_sum_div_card,
    norm_div, RCLike.norm_natCast, div_le_iff₀ hV_pos]
  calc
    ‖∑ x ∈ V, (1 - conj (ψ x))‖
      ≤ ∑ x ∈ V, ‖1 - conj (ψ x)‖ := norm_sum_le _ _
    _ = ∑ x ∈ V, ‖ψ x - 1‖ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have h_eq : 1 - conj (ψ x) = -conj (ψ x - 1) := by simp
        rw [h_eq, norm_neg, RCLike.norm_conj]
    _ ≤ ∑ _x ∈ V, ((Λ.card : ℝ) * ρ) :=
        Finset.sum_le_sum (fun x hx ↦ norm_apply_sub_one_le_of_mem_addSpan hψ hx)
    _ = ((Λ.card : ℝ) * ρ) * (V.card : ℝ) := by simp [mul_comm]

/-- Uniform pointwise spectral multiplier bound across ALL characters `ψ : AddChar G ℂ`:
if `largeSpectrum X (1 / 2) ⊆ Finset.addSpan Λ` and `0 ≤ ρ`, then for every `ψ : AddChar G ℂ`
and every `t : ℕ`,
`‖fourierCoeff (muSet X) (-ψ)‖ ^ t * ‖1 - fourierCoeff (muSet (bohrSet Λ ρ)) ψ‖ ≤
  (Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t`. -/
lemma norm_pow_mul_one_sub_fourierCoeff_bohrSet_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (Λ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hΛ : largeSpectrum X (1 / 2) ⊆ Finset.addSpan Λ)
    (t : ℕ) (ψ : AddChar G ℂ) :
    ‖fourierCoeff (muSet X) (-ψ)‖ ^ t * ‖1 - fourierCoeff (muSet (bohrSet Λ ρ)) ψ‖ ≤
      (Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t := by
  rw [norm_fourierCoeff_neg]
  have h_pos_two : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ t := by positivity
  have h_pos_rho : (0 : ℝ) ≤ (Λ.card : ℝ) * ρ := by positivity
  by_cases hψ : ψ ∈ largeSpectrum X (1 / 2)
  · have h_span : ψ ∈ Finset.addSpan Λ := hΛ hψ
    have h_bohr := norm_one_sub_fourierCoeff_bohrSet_le Λ hρ h_span
    have h_pow_le : ‖fourierCoeff (muSet X) ψ‖ ^ t ≤ 1 := by
      calc
        ‖fourierCoeff (muSet X) ψ‖ ^ t ≤ 1 ^ t :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_fourierCoeff_muSet_le_one X ψ) t
        _ = 1 := one_pow t
    calc
      ‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet (bohrSet Λ ρ)) ψ‖
        ≤ 1 * ((Λ.card : ℝ) * ρ) :=
          mul_le_mul h_pow_le h_bohr (norm_nonneg _) zero_le_one
      _ = (Λ.card : ℝ) * ρ := one_mul _
      _ ≤ (Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t := le_add_of_nonneg_right h_pos_two
  · have h_lt : ‖fourierCoeff (muSet X) ψ‖ < 1 / 2 := by
      simp only [largeSpectrum, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hψ
      exact hψ
    have h_pow_le : ‖fourierCoeff (muSet X) ψ‖ ^ t ≤ (1 / 2 : ℝ) ^ t :=
      pow_le_pow_left₀ (norm_nonneg _) h_lt.le t
    have h_one_sub : ‖1 - fourierCoeff (muSet (bohrSet Λ ρ)) ψ‖ ≤ 2 := by
      calc
        ‖1 - fourierCoeff (muSet (bohrSet Λ ρ)) ψ‖
          ≤ ‖(1 : ℂ)‖ + ‖fourierCoeff (muSet (bohrSet Λ ρ)) ψ‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
            rw [norm_one]
            linarith [norm_fourierCoeff_muSet_le_one (bohrSet Λ ρ) ψ]
        _ = 2 := by ring
    calc
      ‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet (bohrSet Λ ρ)) ψ‖
        ≤ (1 / 2 : ℝ) ^ t * 2 :=
          mul_le_mul h_pow_le h_one_sub (norm_nonneg _) (by positivity)
      _ = 2 / (2 : ℝ) ^ t := by rw [one_div_pow]; ring
      _ ≤ (Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t := le_add_of_nonneg_left h_pos_rho

/- ### 6. Iterated Convolution Contraction and the 4-Step Sifted Bogolyubov Theorem -/

/-- `n`-fold iterated normalized convolution with a kernel `K : G → ℝ`. -/
noncomputable def iterConv {G : Type*} [AddCommGroup G] [Fintype G]
    (K : G → ℝ) : ℕ → (G → ℝ) → (G → ℝ)
  | 0, F => F
  | n + 1, F => nConv K (iterConv K n F)

lemma iterConv_zero {G : Type*} [AddCommGroup G] [Fintype G] (K F : G → ℝ) :
    iterConv K 0 F = F := rfl

lemma iterConv_succ {G : Type*} [AddCommGroup G] [Fintype G] (K : G → ℝ) (n : ℕ) (F : G → ℝ) :
    iterConv K (n + 1) F = nConv K (iterConv K n F) := rfl

lemma iterConv_succ_right {G : Type*} [AddCommGroup G] [Fintype G] (K : G → ℝ) (n : ℕ) (F : G → ℝ) :
    iterConv K (n + 1) F = iterConv K n (nConv K F) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congr_arg (nConv K) ih

lemma nConv_sub {G : Type*} [AddCommGroup G] [Fintype G] (K f g : G → ℝ) (y : G) :
    nConv K (f - g) y = nConv K f y - nConv K g y := by
  dsimp [nConv]
  rw [← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  simp [mul_sub]

lemma iterConv_sub {G : Type*} [AddCommGroup G] [Fintype G] (K : G → ℝ) (n : ℕ) (f g : G → ℝ) :
    iterConv K n (f - g) = iterConv K n f - iterConv K n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext y
    rw [iterConv_succ, ih, nConv_sub]
    rfl

lemma fourierCoeff_sub {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℝ) (ψ : AddChar G ℂ) :
    fourierCoeff (f - g) ψ = fourierCoeff f ψ - fourierCoeff g ψ := by
  unfold fourierCoeff
  rw [← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [Pi.sub_apply, Complex.ofReal_sub, sub_mul]

lemma fourierCoeff_iterConv {G : Type*} [AddCommGroup G] [Fintype G]
    (K : G → ℝ) (n : ℕ) (F : G → ℝ) (ψ : AddChar G ℂ) :
    fourierCoeff (iterConv K n F) ψ = (fourierCoeff K ψ) ^ n * fourierCoeff F ψ := by
  induction n with
  | zero => simp [iterConv]
  | succ n ih =>
    rw [iterConv_succ, fourierCoeff_nConv, ih, pow_succ', mul_assoc]

lemma sum_norm_fourierCoeff_muSet_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) :
    (∑ ψ : AddChar G ℂ, ‖fourierCoeff (muSet X) ψ‖ ^ 2) = 1 / dens X := by
  rw [sum_norm_fourierCoeff_sq]
  simp_rw [muSet_sq_eq, ← Finset.mul_expect, expect_muSet hX, mul_one]
  dsimp [Finset.dens]
  push_cast
  rw [one_div_div]

/-- Normalized convolution with `muSet A` is a contraction in `L^{2m}(G)`. -/
lemma expect_nConv_muSet_pow_two_mul_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : G → ℝ) (m : ℕ) :
    (𝔼 y : G, (nConv (muSet A) H y) ^ (2 * m)) ≤ 𝔼 y : G, H y ^ (2 * m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have h_zero : ∀ y : G, (nConv (muSet (∅ : Finset G)) H y) ^ (2 * m) = 0 := by
      intro y
      have h0 : nConv (muSet (∅ : Finset G)) H y = 0 := by
        dsimp [nConv, muSet]
        simp
      rw [h0, zero_pow (by positivity)]
    simp only [h_zero, Fintype.expect_const]
    exact Finset.expect_nonneg fun y _ ↦ Even.pow_nonneg (even_two_mul m) (H y)
  · have h_step : ∀ y : G, (nConv (muSet A) H y) ^ (2 * m) ≤ 𝔼 z ∈ A, H (y - z) ^ (2 * m) := by
      intro y
      have h_eq : nConv (muSet A) H y = 𝔼 z ∈ A, H (y - z) := by
        dsimp [nConv]
        exact expect_muSet_mul A (fun z ↦ H (y - z))
      rw [h_eq]
      exact expect_pow_two_mul_le hA (fun z ↦ H (y - z)) m
    calc
      (𝔼 y : G, (nConv (muSet A) H y) ^ (2 * m))
        ≤ 𝔼 y : G, 𝔼 z ∈ A, H (y - z) ^ (2 * m) :=
          Finset.expect_le_expect fun y _ ↦ h_step y
      _ = 𝔼 z ∈ A, 𝔼 y : G, H (y - z) ^ (2 * m) := Finset.expect_comm _ _ _
      _ = 𝔼 _z ∈ A, 𝔼 y : G, H y ^ (2 * m) := by
          refine Finset.expect_congr rfl fun z _ ↦ ?_
          exact expect_sub_right (fun y ↦ H y ^ (2 * m)) z
      _ = 𝔼 y : G, H y ^ (2 * m) := Finset.expect_const hA _

/-- `n`-fold iterated convolution with `muSet A` is a contraction in `L^{2m}(G)`. -/
lemma expect_iterConv_muSet_pow_two_mul_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (n : ℕ) (H : G → ℝ) (m : ℕ) :
    (𝔼 y : G, (iterConv (muSet A) n H y) ^ (2 * m)) ≤ 𝔼 y : G, H y ^ (2 * m) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
     exact (expect_nConv_muSet_pow_two_mul_le A (iterConv (muSet A) n H) m).trans ih

/-- If `X` is a set of `L^{2m}` almost-periods of `F` with error `B₀`, then `nConv (muSet X) F`
differs from `F` in `L^{2m}(G)` by at most `B₀`. -/
lemma expect_nConv_muSet_sub_pow_two_mul_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) (F : G → ℝ) (m : ℕ) {B₀ : ℝ}
    (hF : ∀ z ∈ X, (𝔼 y : G, (F (y - z) - F y) ^ (2 * m)) ≤ B₀) :
    (𝔼 y : G, (nConv (muSet X) F y - F y) ^ (2 * m)) ≤ B₀ := by
  have h_pt : ∀ y : G,
      (nConv (muSet X) F y - F y) ^ (2 * m) ≤ 𝔼 z ∈ X, (F (y - z) - F y) ^ (2 * m) := by
    intro y
    have h_eq : nConv (muSet X) F y - F y = 𝔼 z ∈ X, (F (y - z) - F y) := by
      have h1 : nConv (muSet X) F y = 𝔼 z ∈ X, F (y - z) := by
        dsimp [nConv]
        exact expect_muSet_mul X (fun z ↦ F (y - z))
      rw [h1, Finset.expect_sub_distrib, Finset.expect_const hX]
    rw [h_eq]
    exact expect_pow_two_mul_le hX (fun z ↦ F (y - z) - F y) m
  calc
    (𝔼 y : G, (nConv (muSet X) F y - F y) ^ (2 * m))
      ≤ 𝔼 y : G, 𝔼 z ∈ X, (F (y - z) - F y) ^ (2 * m) :=
        Finset.expect_le_expect fun y _ ↦ h_pt y
    _ = 𝔼 z ∈ X, 𝔼 y : G, (F (y - z) - F y) ^ (2 * m) := Finset.expect_comm _ _ _
    _ ≤ 𝔼 _z ∈ X, B₀ := Finset.expect_le_expect fun z hz ↦ hF z hz
    _ = B₀ := Finset.expect_const hX B₀

/-- Telescoping bound for `N`-fold iterated convolution with `muSet X`:
if `∀ z ∈ X, (𝔼 y : G, (F (y - z) - F y) ^ (2 * m)) ≤ B₀`, then
`(𝔼 y : G, (iterConv (muSet X) N F y - F y) ^ (2 * m)) ≤ (N : ℝ) ^ (2 * m) * B₀`. -/
theorem expect_iterConv_muSet_sub_pow_two_mul_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) (F : G → ℝ) {m : ℕ} (hm : 0 < m) (N : ℕ) {B₀ : ℝ}
    (hF : ∀ z ∈ X, (𝔼 y : G, (F (y - z) - F y) ^ (2 * m)) ≤ B₀) :
    (𝔼 y : G, (iterConv (muSet X) N F y - F y) ^ (2 * m)) ≤ (N : ℝ) ^ (2 * m) * B₀ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h2m : 2 * m ≠ 0 := by positivity
    simp [iterConv, zero_pow h2m]
  have hrange : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN.ne'
  have h_one := expect_nConv_muSet_sub_pow_two_mul_le hX F m hF
  have h_step : ∀ n : ℕ,
      (𝔼 y : G, (iterConv (muSet X) (n + 1) F y - iterConv (muSet X) n F y) ^ (2 * m)) ≤ B₀ := by
    intro n
    have h_eq : ∀ y : G,
        iterConv (muSet X) (n + 1) F y - iterConv (muSet X) n F y =
          iterConv (muSet X) n (nConv (muSet X) F - F) y := by
      intro y
      rw [iterConv_succ_right, iterConv_sub]
      rfl
    simp_rw [h_eq]
    exact (expect_iterConv_muSet_pow_two_mul_le X n (nConv (muSet X) F - F) m).trans h_one
  have h_tele : ∀ y : G,
      (iterConv (muSet X) N F y - F y) ^ (2 * m) ≤
        (N : ℝ) ^ (2 * m) *
          𝔼 n ∈ Finset.range N, (iterConv (muSet X) (n + 1) F y - iterConv (muSet X) n F y) ^ (2 * m) := by
    intro y
    have h_sum := Finset.sum_range_sub (fun n ↦ iterConv (muSet X) n F y) N
    have h_exp :
        𝔼 n ∈ Finset.range N, (iterConv (muSet X) (n + 1) F y - iterConv (muSet X) n F y) =
          (iterConv (muSet X) N F y - F y) / (N : ℝ) := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_range, h_sum]
      rfl
    have h_jensen := expect_pow_two_mul_le hrange
      (fun n ↦ iterConv (muSet X) (n + 1) F y - iterConv (muSet X) n F y) m
    rw [h_exp, div_pow] at h_jensen
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ (2 * m) := by positivity
    linarith [(div_le_iff₀ hN_pos).mp h_jensen]
  calc
    (𝔼 y : G, (iterConv (muSet X) N F y - F y) ^ (2 * m))
      ≤ 𝔼 y : G, (N : ℝ) ^ (2 * m) *
          𝔼 n ∈ Finset.range N, (iterConv (muSet X) (n + 1) F y - iterConv (muSet X) n F y) ^ (2 * m) :=
        Finset.expect_le_expect fun y _ ↦ h_tele y
    _ = (N : ℝ) ^ (2 * m) *
          𝔼 n ∈ Finset.range N, 𝔼 y : G, (iterConv (muSet X) (n + 1) F y - iterConv (muSet X) n F y) ^ (2 * m) := by
        rw [← Finset.mul_expect, Finset.expect_comm]
    _ ≤ (N : ℝ) ^ (2 * m) * 𝔼 _n ∈ Finset.range N, B₀ := by
        gcongr with n _
        exact h_step n
    _ = (N : ℝ) ^ (2 * m) * B₀ := by rw [Finset.expect_const hrange]

/-- Pointwise Fourier-multiplier perturbation bound on `iterConv (muSet X) (t + 2) F` under
convolution with `muSet (bohrSet Λ ρ)`: the `(t + 2)`-nd power supplies `‖fourierCoeff (muSet X) ψ‖ ^ t`
to annihilate characters outside `largeSpectrum X (1 / 2)` and `‖fourierCoeff (muSet X) ψ‖ ^ 2`
to sum over all characters via Parseval's identity `sum_norm_fourierCoeff_muSet_sq`. -/
lemma abs_nConv_bohrSet_iterConv_sub_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) (Λ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hΛ : largeSpectrum X (1 / 2) ⊆ Finset.addSpan Λ)
    (t : ℕ) (F : G → ℝ) (y : G) :
    |nConv (muSet (bohrSet Λ ρ)) (iterConv (muSet X) (t + 2) F) y -
        iterConv (muSet X) (t + 2) F y| ≤
      ((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * (𝔼 x : G, |F x|) / dens X := by
  let V := bohrSet Λ ρ
  let F_t := iterConv (muSet X) (t + 2) F
  have h_inv := sum_fourierCoeff_mul_apply (nConv (muSet V) F_t - F_t) y
  have h_norm :
      |nConv (muSet V) F_t y - F_t y| =
        ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ := by
    rw [h_inv, Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [h_norm]
  have h_term : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ ≤
        (((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * (𝔼 x : G, |F x|)) *
          ‖fourierCoeff (muSet X) ψ‖ ^ 2 := by
    intro ψ
    have h_fc :
        fourierCoeff (nConv (muSet V) F_t - F_t) ψ =
          (fourierCoeff (muSet V) ψ - 1) * (fourierCoeff (muSet X) ψ) ^ (t + 2) *
            fourierCoeff F ψ := by
      dsimp [F_t]
      rw [fourierCoeff_sub, fourierCoeff_nConv, fourierCoeff_iterConv]
      ring
    rw [h_fc, norm_mul, norm_mul, norm_mul, ψ.norm_apply, mul_one, norm_pow, pow_add,
      norm_sub_rev]
    have h_mult := norm_pow_mul_one_sub_fourierCoeff_bohrSet_le X Λ hρ hΛ t ψ
    have h_F := norm_fourierCoeff_le_expect_abs F ψ
    have h_rearrange :
        ‖1 - fourierCoeff (muSet V) ψ‖ *
            (‖fourierCoeff (muSet X) ψ‖ ^ t * ‖fourierCoeff (muSet X) ψ‖ ^ 2) *
            ‖fourierCoeff F ψ‖ =
          ((‖fourierCoeff (muSet X) (-ψ)‖ ^ t * ‖1 - fourierCoeff (muSet V) ψ‖) *
            ‖fourierCoeff F ψ‖) * ‖fourierCoeff (muSet X) ψ‖ ^ 2 := by
      rw [norm_fourierCoeff_neg]
      ring
    rw [h_rearrange]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine mul_le_mul h_mult h_F (norm_nonneg _) ?_
    positivity
  calc
    ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖
      ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ψ : AddChar G ℂ,
          (((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * (𝔼 x : G, |F x|)) *
            ‖fourierCoeff (muSet X) ψ‖ ^ 2 :=
        Finset.sum_le_sum fun ψ _ ↦ h_term ψ
    _ = (((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * (𝔼 x : G, |F x|)) *
          ∑ ψ : AddChar G ℂ, ‖fourierCoeff (muSet X) ψ‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = ((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * (𝔼 x : G, |F x|) / dens X := by
        rw [sum_norm_fourierCoeff_muSet_sq hX, mul_one_div]

/-- Three-term even-power inequality:
`(u - w) ^ (2 * m) ≤ (4 : ℝ) ^ (2 * m) * ((u - u₀) ^ (2 * m) + (u₀ - w₀) ^ (2 * m) + (w₀ - w) ^ (2 * m))`. -/
lemma sub_pow_two_mul_three_le (u u₀ w₀ w : ℝ) (m : ℕ) :
    (u - w) ^ (2 * m) ≤
      (4 : ℝ) ^ (2 * m) *
        ((u - u₀) ^ (2 * m) + (u₀ - w₀) ^ (2 * m) + (w₀ - w) ^ (2 * m)) := by
  have h1 : (u - w) ^ (2 * m) ≤
      (2 : ℝ) ^ (2 * m) * ((u - u₀) ^ (2 * m) + (w - u₀) ^ (2 * m)) := by
    have h_eq : u - w = (u - u₀) - (w - u₀) := by ring
    rw [h_eq]
    exact sub_pow_two_mul_le (u - u₀) (w - u₀) m
  have h2 : (w - u₀) ^ (2 * m) ≤
      (2 : ℝ) ^ (2 * m) * ((w₀ - u₀) ^ (2 * m) + (w - w₀) ^ (2 * m)) := by
    have h_eq : w - u₀ = (w - w₀) - (u₀ - w₀) := by ring
    have h_sym1 : (w₀ - u₀) ^ (2 * m) = (u₀ - w₀) ^ (2 * m) := by
      have : w₀ - u₀ = -(u₀ - w₀) := by ring
      rw [this, Even.neg_pow (even_two_mul m)]
    rw [h_eq, h_sym1, add_comm ((u₀ - w₀) ^ (2 * m))]
    exact sub_pow_two_mul_le (w - w₀) (u₀ - w₀) m
  have h_sym2 : (w₀ - u₀) ^ (2 * m) = (u₀ - w₀) ^ (2 * m) := by
    have : w₀ - u₀ = -(u₀ - w₀) := by ring
    rw [this, Even.neg_pow (even_two_mul m)]
  have h_sym3 : (w - w₀) ^ (2 * m) = (w₀ - w) ^ (2 * m) := by
    have : w - w₀ = -(w₀ - w) := by ring
    rw [this, Even.neg_pow (even_two_mul m)]
  rw [h_sym2, h_sym3] at h2
  have h_nonneg : 0 ≤ (u - u₀) ^ (2 * m) := Even.pow_nonneg (even_two_mul m) _
  have h_pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
  have h_four : (4 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m) := by
    rw [← mul_pow]
    norm_num
  calc
    (u - w) ^ (2 * m)
      ≤ (2 : ℝ) ^ (2 * m) * ((u - u₀) ^ (2 * m) + (w - u₀) ^ (2 * m)) := h1
    _ ≤ (2 : ℝ) ^ (2 * m) *
          ((2 : ℝ) ^ (2 * m) * (u - u₀) ^ (2 * m) +
            (2 : ℝ) ^ (2 * m) * ((u₀ - w₀) ^ (2 * m) + (w₀ - w) ^ (2 * m))) := by
        gcongr
        exact le_mul_of_one_le_left h_nonneg h_pow_ge
    _ = (4 : ℝ) ^ (2 * m) *
          ((u - u₀) ^ (2 * m) + (u₀ - w₀) ^ (2 * m) + (w₀ - w) ^ (2 * m)) := by
        rw [h_four]
        ring

/-- Bohr-set smoothing perturbation bound in `L^{2m}(G)`:
if `X` is a set of `L^{2m}` almost-periods of `F` with error `B₀` and
`largeSpectrum X (1 / 2) ⊆ Finset.addSpan Λ`, then convolving `F` with `muSet (bohrSet Λ ρ)`
changes `F` in `L^{2m}(G)` by at most
`(4 : ℝ) ^ (2 * m) * (2 * ((t + 2 : ℕ) : ℝ) ^ (2 * m) * B₀ + (((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * (𝔼 x : G, |F x|) / dens X) ^ (2 * m))`. -/
theorem expect_nConv_bohrSet_sub_pow_two_mul_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) (Λ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hΛ : largeSpectrum X (1 / 2) ⊆ Finset.addSpan Λ)
    {m : ℕ} (hm : 0 < m) (t : ℕ) (F : G → ℝ) {B₀ : ℝ}
    (hF : ∀ z ∈ X, (𝔼 y : G, (F (y - z) - F y) ^ (2 * m)) ≤ B₀) :
    (𝔼 y : G, (nConv (muSet (bohrSet Λ ρ)) F y - F y) ^ (2 * m)) ≤
      (4 : ℝ) ^ (2 * m) *
        (2 * ((t + 2 : ℕ) : ℝ) ^ (2 * m) * B₀ +
          (((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * (𝔼 x : G, |F x|) / dens X) ^ (2 * m)) := by
  let V := bohrSet Λ ρ
  let F_t := iterConv (muSet X) (t + 2) F
  let E_mid := ((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * (𝔼 x : G, |F x|) / dens X
  have h_pt : ∀ y : G,
      (nConv (muSet V) F y - F y) ^ (2 * m) ≤
        (4 : ℝ) ^ (2 * m) *
          ((nConv (muSet V) (F - F_t) y) ^ (2 * m) +
            E_mid ^ (2 * m) +
            (F_t y - F y) ^ (2 * m)) := by
    intro y
    have h3 := sub_pow_two_mul_three_le
      (nConv (muSet V) F y) (nConv (muSet V) F_t y) (F_t y) (F y) m
    have h_sub : nConv (muSet V) F y - nConv (muSet V) F_t y = nConv (muSet V) (F - F_t) y :=
      (nConv_sub (muSet V) F F_t y).symm
    have h_mid : (nConv (muSet V) F_t y - F_t y) ^ (2 * m) ≤ E_mid ^ (2 * m) := by
      have h_abs_pow :
          (nConv (muSet V) F_t y - F_t y) ^ (2 * m) =
            |nConv (muSet V) F_t y - F_t y| ^ (2 * m) := by
        rw [pow_mul, pow_mul, ← sq_abs]
      rw [h_abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_nConv_bohrSet_iterConv_sub_le hX Λ hρ hΛ t F y) (2 * m)
    rw [h_sub] at h3
    refine h3.trans ?_
    gcongr
  have h_iter := expect_iterConv_muSet_sub_pow_two_mul_le hX F hm (t + 2) hF
  have h_contr :
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) ≤
        ((t + 2 : ℕ) : ℝ) ^ (2 * m) * B₀ := by
    have h_sym : ∀ y : G, (F y - F_t y) ^ (2 * m) = (F_t y - F y) ^ (2 * m) := by
      intro y
      have : F y - F_t y = -(F_t y - F y) := by ring
      rw [this, Even.neg_pow (even_two_mul m)]
    calc
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m))
        ≤ 𝔼 y : G, ((F - F_t) y) ^ (2 * m) :=
          expect_nConv_muSet_pow_two_mul_le V (F - F_t) m
      _ = 𝔼 y : G, (F_t y - F y) ^ (2 * m) :=
          Finset.expect_congr rfl fun y _ ↦ h_sym y
      _ ≤ ((t + 2 : ℕ) : ℝ) ^ (2 * m) * B₀ := h_iter
  calc
    (𝔼 y : G, (nConv (muSet V) F y - F y) ^ (2 * m))
      ≤ 𝔼 y : G, (4 : ℝ) ^ (2 * m) *
          ((nConv (muSet V) (F - F_t) y) ^ (2 * m) +
            E_mid ^ (2 * m) +
            (F_t y - F y) ^ (2 * m)) :=
        Finset.expect_le_expect fun y _ ↦ h_pt y
    _ = (4 : ℝ) ^ (2 * m) *
          ((𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) +
            E_mid ^ (2 * m) +
            (𝔼 y : G, (F_t y - F y) ^ (2 * m))) := by
        rw [← Finset.mul_expect, Finset.expect_add_distrib, Finset.expect_add_distrib,
          Fintype.expect_const]
    _ ≤ (4 : ℝ) ^ (2 * m) *
          (((t + 2 : ℕ) : ℝ) ^ (2 * m) * B₀ +
            E_mid ^ (2 * m) +
            ((t + 2 : ℕ) : ℝ) ^ (2 * m) * B₀) := by
        gcongr
    _ = (4 : ℝ) ^ (2 * m) *
          (2 * ((t + 2 : ℕ) : ℝ) ^ (2 * m) * B₀ + E_mid ^ (2 * m)) := by
        ring

/-- **4-Step Sifted Bogolyubov Theorem in `L^{2m}(G)`:**
Combines:
1. Translation-invariant `L^{2m}(G)` Croot-Sisask shift-set construction (`croot_sisask_shift_set`),
2. Chang's Lemma via Rudin randomisation (`exists_addSpan_largeSpectrum`),
3. Pigeonhole Bohr-set lower bound (`card_bohrSet_ge`), and
4. Iterated-convolution contraction and Parseval Fourier-multiplier smoothing
   (`expect_nConv_bohrSet_sub_pow_two_mul_le`). -/
theorem sifted_bogolyubov_L2m
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) (ψ : G → ℝ)
    {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) (t : ℕ) {M : ℕ} (hM : 0 < M) {ρ : ℝ}
    (hρ : 4 / (M : ℝ) ≤ ρ) :
    ∃ (X : Finset G) (Λ : Finset (AddChar G ℂ)),
      0 ∈ X ∧
      Fintype.card G * B.card ^ ℓ ≤ 2 * (Fintype.card G) ^ ℓ * X.card ∧
      (X.card : ℝ) * Real.exp ((1 / 2 : ℝ) ^ 2 / 4 * (Λ.card : ℝ)) ≤ (Fintype.card G : ℝ) ∧
      Fintype.card G ≤ M ^ (2 * Λ.card) * (bohrSet Λ ρ).card ∧
      (𝔼 y : G,
          (nConv (muSet (bohrSet Λ ρ)) (nConv (muSet B) ψ) y -
            nConv (muSet B) ψ y) ^ (2 * m)) ≤
        (4 : ℝ) ^ (2 * m) *
          (2 * ((t + 2 : ℕ) : ℝ) ^ (2 * m) *
              (8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m *
                (𝔼 y : G, ψ y ^ (2 * m))) +
            (((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) *
              (𝔼 x : G, |nConv (muSet B) ψ x|) / dens X) ^ (2 * m)) := by
  obtain ⟨X, h0X, hX_card, hX_shift⟩ := croot_sisask_shift_set hB ψ hm hℓ
  have hX_ne : X.Nonempty := ⟨0, h0X⟩
  obtain ⟨Λ, _hΛ_sub, hΛ_span, hΛ_card⟩ :=
    exists_addSpan_largeSpectrum hX_ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hρ_nonneg : 0 ≤ ρ := by
    have : (0 : ℝ) ≤ 4 / (M : ℝ) := by positivity
    linarith
  refine ⟨X, Λ, h0X, hX_card, hΛ_card, card_bohrSet_ge Λ hM hρ, ?_⟩
  exact expect_nConv_bohrSet_sub_pow_two_mul_le hX_ne Λ hρ_nonneg hΛ_span hm t
    (nConv (muSet B) ψ) hX_shift

/-- For a 2-set convolution `nConv (muSet B₁) (muSet B₂)`, the `ℓ¹` sum of its Fourier coefficients
over all characters `ψ : AddChar G ℂ` is bounded by `(1 / dens B₁ + 1 / dens B₂) / 2` via AM-GM
and Parseval's identity, completely independent of any shift set `X`. -/
lemma sum_norm_fourierCoeff_nConv_muSet_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) :
    (∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet B₁) (muSet B₂)) ψ‖) ≤
      (1 / dens B₁ + 1 / dens B₂) / 2 := by
  have h_pt : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (nConv (muSet B₁) (muSet B₂)) ψ‖ ≤
        (‖fourierCoeff (muSet B₁) ψ‖ ^ 2 + ‖fourierCoeff (muSet B₂) ψ‖ ^ 2) / 2 := by
    intro ψ
    rw [fourierCoeff_nConv, norm_mul]
    linarith [sq_nonneg (‖fourierCoeff (muSet B₁) ψ‖ - ‖fourierCoeff (muSet B₂) ψ‖)]
  calc
    (∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet B₁) (muSet B₂)) ψ‖)
      ≤ ∑ ψ : AddChar G ℂ,
          (‖fourierCoeff (muSet B₁) ψ‖ ^ 2 + ‖fourierCoeff (muSet B₂) ψ‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun ψ _ ↦ h_pt ψ
    _ = ((∑ ψ : AddChar G ℂ, ‖fourierCoeff (muSet B₁) ψ‖ ^ 2) +
          (∑ ψ : AddChar G ℂ, ‖fourierCoeff (muSet B₂) ψ‖ ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = (1 / dens B₁ + 1 / dens B₂) / 2 := by
        rw [sum_norm_fourierCoeff_muSet_sq hB₁, sum_norm_fourierCoeff_muSet_sq hB₂]

/-- Pointwise Fourier-multiplier perturbation bound for `iterConv (muSet X) t (nConv (muSet B₁) (muSet B₂))`
whose error is proportional to `(1 / dens B₁ + 1 / dens B₂) / 2` instead of `1 / dens X`. -/
lemma abs_nConv_bohrSet_iterConv_nConv_muSet_sub_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (Λ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hΛ : largeSpectrum X (1 / 2) ⊆ Finset.addSpan Λ)
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (t : ℕ) (y : G) :
    |nConv (muSet (bohrSet Λ ρ)) (iterConv (muSet X) t (nConv (muSet B₁) (muSet B₂))) y -
        iterConv (muSet X) t (nConv (muSet B₁) (muSet B₂)) y| ≤
      ((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * ((1 / dens B₁ + 1 / dens B₂) / 2) := by
  let V := bohrSet Λ ρ
  let F := nConv (muSet B₁) (muSet B₂)
  let F_t := iterConv (muSet X) t F
  have h_inv := sum_fourierCoeff_mul_apply (nConv (muSet V) F_t - F_t) y
  have h_norm :
      |nConv (muSet V) F_t y - F_t y| =
        ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ := by
    rw [h_inv, Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [h_norm]
  have h_term : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ ≤
        ((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * ‖fourierCoeff F ψ‖ := by
    intro ψ
    have h_fc :
        fourierCoeff (nConv (muSet V) F_t - F_t) ψ =
          (fourierCoeff (muSet V) ψ - 1) * (fourierCoeff (muSet X) ψ) ^ t *
            fourierCoeff F ψ := by
      dsimp [F_t]
      rw [fourierCoeff_sub, fourierCoeff_nConv, fourierCoeff_iterConv]
      ring
    rw [h_fc, norm_mul, norm_mul, norm_mul, ψ.norm_apply, mul_one, norm_pow, norm_sub_rev]
    have h_mult := norm_pow_mul_one_sub_fourierCoeff_bohrSet_le X Λ hρ hΛ t ψ
    have h_rearrange :
        ‖1 - fourierCoeff (muSet V) ψ‖ * ‖fourierCoeff (muSet X) ψ‖ ^ t * ‖fourierCoeff F ψ‖ =
          (‖fourierCoeff (muSet X) (-ψ)‖ ^ t * ‖1 - fourierCoeff (muSet V) ψ‖) *
            ‖fourierCoeff F ψ‖ := by
      rw [norm_fourierCoeff_neg]
      ring
    rw [h_rearrange]
    exact mul_le_mul_of_nonneg_right h_mult (norm_nonneg _)
  have h_pos : 0 ≤ (Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t := by positivity
  calc
    ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖
      ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ψ : AddChar G ℂ, ((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * ‖fourierCoeff F ψ‖ :=
        Finset.sum_le_sum fun ψ _ ↦ h_term ψ
    _ = ((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * ∑ ψ : AddChar G ℂ, ‖fourierCoeff F ψ‖ := by
        rw [← Finset.mul_sum]
    _ ≤ ((Λ.card : ℝ) * ρ + 2 / (2 : ℝ) ^ t) * ((1 / dens B₁ + 1 / dens B₂) / 2) :=
        mul_le_mul_of_nonneg_left (sum_norm_fourierCoeff_nConv_muSet_le hB₁ hB₂) h_pos

end Erdos3
