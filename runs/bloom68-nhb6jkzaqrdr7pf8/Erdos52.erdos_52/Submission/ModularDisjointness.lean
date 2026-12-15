import FormalConjecturesUtil
import Submission.BasicReductions

/-!
# Modular Disjointness, Sum-LCM Reconstruction, and Archimedean-Modular Injectivity

Contains:
1. Universal Sum-LCM identity `gcd(x + y, lcm(x, y)) = gcd(x, y)` and reconstruction of `{x, y}`
   from `(x + y, x * y)` and from `(x + y, lcm(x, y))`.
2. Modular residue class disjointness for sumsets.
3. The Universal Gap Principle `|X + W| = |X| * |W|` when `X` is `L`-separated and `diam(W) < L`.
4. Coprime Archimedean-Modular injectivity on `M_1 * X + M_2 * Y`.
-/

open scoped Pointwise

namespace Erdos52

/-- For any two natural numbers `x, y`, `gcd(x + y, lcm(x, y)) = gcd(x, y)`. -/
theorem gcd_add_lcm_eq_gcd (x y : ℕ) :
    Nat.gcd (x + y) (Nat.lcm x y) = Nat.gcd x y := by
  rcases eq_or_ne (Nat.gcd x y) 0 with hg | hg
  · have hx : x = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg
    have hy : y = 0 := Nat.eq_zero_of_gcd_eq_zero_right hg
    subst hx hy
    simp
  · have hg_pos : 0 < Nat.gcd x y := Nat.pos_of_ne_zero hg
    let g := Nat.gcd x y
    let u := x / g
    let v := y / g
    have hx : x = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
    have hy : y = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
    have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
    have hlcm : Nat.lcm x y = g * (u * v) := by
      rw [hx, hy, Nat.lcm_mul_left, hcop.lcm_eq_mul]
    have hadd : x + y = g * (u + v) := by rw [hx, hy, ← Nat.mul_add]
    have hcop_uv : Nat.Coprime (u + v) (u * v) := by
      have h1 : Nat.Coprime (u + v) u := by
        rw [Nat.coprime_self_add_left]
        exact hcop.symm
      have h2 : Nat.Coprime (u + v) v := by
        rw [Nat.coprime_add_self_left]
        exact hcop
      exact h1.mul_right h2
    rw [hadd, hlcm, Nat.gcd_mul_left, hcop_uv.gcd_eq_one, mul_one]

/-- Universal product reconstruction from sum and LCM:
`gcd(x + y, lcm(x, y)) * lcm(x, y) = x * y`. -/
theorem mul_eq_gcd_add_lcm_mul_lcm (x y : ℕ) :
    Nat.gcd (x + y) (Nat.lcm x y) * Nat.lcm x y = x * y := by
  rw [gcd_add_lcm_eq_gcd, Nat.gcd_mul_lcm]

/-- Sum-Product Uniqueness: if `x₁ + x₂ = y₁ + y₂` and `x₁ * x₂ = y₁ * y₂`, then
`{x₁, x₂} = {y₁, y₂}`. -/
theorem eq_of_add_eq_and_mul_eq {x₁ x₂ y₁ y₂ : ℕ}
    (hadd : x₁ + x₂ = y₁ + y₂) (hmul : x₁ * x₂ = y₁ * y₂) :
    (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁) := by
  have h_quad : ((x₁ : ℤ) - y₁) * ((x₁ : ℤ) - y₂) = 0 := by
    have ha : (x₁ : ℤ) + x₂ = y₁ + y₂ := by exact_mod_cast hadd
    have hm : (x₁ : ℤ) * x₂ = y₁ * y₂ := by exact_mod_cast hmul
    linear_combination (x₁ : ℤ) * ha - hm
  rcases mul_eq_zero.mp h_quad with h1 | h2
  · left
    omega
  · right
    omega

/-- Sum-LCM Uniqueness: if `x₁ + x₂ = y₁ + y₂` and `lcm(x₁, x₂) = lcm(y₁, y₂)`, then
`{x₁, x₂} = {y₁, y₂}`. -/
theorem eq_of_add_eq_and_lcm_eq {x₁ x₂ y₁ y₂ : ℕ}
    (hadd : x₁ + x₂ = y₁ + y₂) (hlcm : Nat.lcm x₁ x₂ = Nat.lcm y₁ y₂) :
    (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁) := by
  have hmul : x₁ * x₂ = y₁ * y₂ := by
    rw [← mul_eq_gcd_add_lcm_mul_lcm x₁ x₂, ← mul_eq_gcd_add_lcm_mul_lcm y₁ y₂, hadd, hlcm]
  exact eq_of_add_eq_and_mul_eq hadd hmul

/-- Modular Disjointness: if `S r ⊆ U` has all elements congruent to `r.val (mod M)`,
then `∑ r, (S r).card ≤ U.card`. -/
lemma sum_card_le_of_mod_eq {M : ℕ} (U : Finset ℕ) (S : Fin M → Finset ℕ)
    (hsub : ∀ r : Fin M, S r ⊆ U)
    (hmod : ∀ (r : Fin M) (z : ℕ), z ∈ S r → z % M = r.val) :
    ∑ r : Fin M, (S r).card ≤ U.card := by
  have hdisj : ∀ r1 r2 : Fin M, r1 ≠ r2 → Disjoint (S r1) (S r2) := by
    intro r1 r2 hr12
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    apply hr12
    ext
    rw [← hmod r1 z hz1, ← hmod r2 z hz2]
  calc
    ∑ r : Fin M, (S r).card = (Finset.univ.biUnion S).card :=
      (Finset.card_biUnion (by intro a _ b _ hab; exact hdisj a b hab)).symm
    _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun r _ => hsub r))

/-- Universal Gap Principle: if `X` is `L`-separated and `W` has diameter `< L`,
then the addition map on `X ×ˢ W` is injective, so `(X + W).card = X.card * W.card`. -/
theorem card_add_eq_mul_of_sep (X W : Finset ℤ) (L : ℤ)
    (hX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → L ≤ |x₁ - x₂|)
    (hW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, |w₁ - w₂| < L) :
    (X + W).card = X.card * W.card := by
  have himg : (X ×ˢ W).image (fun p => p.1 + p.2) = X + W := by
    ext z
    simp [Finset.mem_add, Prod.exists, and_assoc]
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 + p.2) (X ×ˢ W : Finset (ℤ × ℤ)) := by
    intro ⟨x₁, w₁⟩ h1 ⟨x₂, w₂⟩ h2 heq
    dsimp at heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hx₁, hw₁⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hx₂, hw₂⟩
    by_cases hx : x₁ = x₂
    · subst hx
      have hw : w₁ = w₂ := by omega
      subst hw
      rfl
    · have hge : L ≤ |x₁ - x₂| := hX x₁ hx₁ x₂ hx₂ hx
      have hlt : |w₂ - w₁| < L := hW w₂ hw₂ w₁ hw₁
      have heq' : x₁ - x₂ = w₂ - w₁ := by omega
      rw [heq'] at hge
      omega
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product]

/-- Coprime Archimedean-Modular Injectivity: if `gcd(M₁, M₂) = 1` and `X` has diameter `< M₂`,
then `(x, y) ↦ M₁ * x + M₂ * y` is injective on `X ×ˢ Y`. -/
theorem card_image_linear_comb_eq_mul (X Y : Finset ℕ) (M₁ M₂ : ℕ)
    (hcop : Nat.Coprime M₁ M₂)
    (hdiam : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≤ x₂ → x₂ - x₁ < M₂) :
    ((X ×ˢ Y).image (fun p => M₁ * p.1 + M₂ * p.2)).card = X.card * Y.card := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => M₁ * p.1 + M₂ * p.2) (X ×ˢ Y : Finset (ℕ × ℕ)) := by
    intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    dsimp at heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hx₁, _⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hx₂, _⟩
    have hx_eq : x₁ = x₂ := by
      rcases le_total x₁ x₂ with hle | hle
      · have h_mul : M₁ * (x₂ - x₁) = M₂ * (y₁ - y₂) := by
          rw [Nat.mul_sub, Nat.mul_sub]
          omega
        have hdvd : M₂ ∣ M₁ * (x₂ - x₁) := ⟨y₁ - y₂, h_mul⟩
        have hdvd' : M₂ ∣ x₂ - x₁ := hcop.symm.dvd_of_dvd_mul_left hdvd
        have hlt : x₂ - x₁ < M₂ := hdiam x₁ hx₁ x₂ hx₂ hle
        have hzero : x₂ - x₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
        omega
      · have h_mul : M₁ * (x₁ - x₂) = M₂ * (y₂ - y₁) := by
          rw [Nat.mul_sub, Nat.mul_sub]
          omega
        have hdvd : M₂ ∣ M₁ * (x₁ - x₂) := ⟨y₂ - y₁, h_mul⟩
        have hdvd' : M₂ ∣ x₁ - x₂ := hcop.symm.dvd_of_dvd_mul_left hdvd
        have hlt : x₁ - x₂ < M₂ := hdiam x₂ hx₂ x₁ hx₁ hle
        have hzero : x₁ - x₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
        omega
    subst hx_eq
    have hy_eq : y₁ = y₂ := by
      have hM₂ : 0 < M₂ := by
        by_contra h0
        have hM₂0 : M₂ = 0 := by omega
        subst hM₂0
        have hlt := hdiam x₁ hx₁ x₁ hx₁ le_rfl
        omega
      have h_mul : M₂ * y₁ = M₂ * y₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left hM₂ h_mul
    subst hy_eq
    rfl
  rw [Finset.card_image_of_injOn hinj, Finset.card_product]

/-- General fiber counting bound for any `P : Finset α` and map `f : α → β`:
if every fiber of `f` in `P` has size at most `K`, then `P.card ≤ (P.image f).card * K`. -/
lemma card_le_card_image_mul_of_fiber_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α → β) (K : ℕ)
    (hfiber : ∀ z ∈ P.image f, (P.filter (fun p => f p = z)).card ≤ K) :
    P.card ≤ (P.image f).card * K := by
  calc
    P.card = ∑ z ∈ P.image f, (P.filter (fun p => f p = z)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hp
          exact ⟨f p, ⟨p, hp, rfl⟩, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩
          exact hp
      · intro z1 _ z2 _ hz12
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        apply hz12
        rw [← (Finset.mem_filter.mp hp1).2, ← (Finset.mem_filter.mp hp2).2]
    _ ≤ ∑ _z ∈ P.image f, K := Finset.sum_le_sum hfiber
    _ = (P.image f).card * K := by rw [Finset.sum_const, smul_eq_mul]

/-- Universal Sum-Product Subset Bound: for any `P : Finset (ℕ × ℕ)`,
`P.card ≤ (P.image (fun p => p.1 + p.2)).card * (P.image (fun p => p.1 * p.2)).card * 2`. -/
theorem card_le_card_add_mul_card_mul_mul_two (P : Finset (ℕ × ℕ)) :
    P.card ≤ (P.image (fun p => p.1 + p.2)).card * (P.image (fun p => p.1 * p.2)).card * 2 := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + p.2, p.1 * p.2)
  have hfiber : ∀ z ∈ P.image f, (P.filter (fun p => f p = z)).card ≤ 2 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨y₁, y₂⟩, _, rfl⟩
    have hsub : P.filter (fun p => f p = f (y₁, y₂)) ⊆ {(y₁, y₂), (y₂, y₁)} := by
      intro ⟨x₁, x₂⟩ hx
      have heq : f (x₁, x₂) = f (y₁, y₂) := (Finset.mem_filter.mp hx).2
      have hadd : x₁ + x₂ = y₁ + y₂ := congrArg Prod.fst heq
      have hmul : x₁ * x₂ = y₁ * y₂ := congrArg Prod.snd heq
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases eq_of_add_eq_and_mul_eq hadd hmul with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rfl
      · right; rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have himg : P.image f ⊆ (P.image (fun p => p.1 + p.2)) ×ˢ (P.image (fun p => p.1 * p.2)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    P.card ≤ (P.image f).card * 2 := card_le_card_image_mul_of_fiber_le P f 2 hfiber
    _ ≤ ((P.image (fun p => p.1 + p.2)) ×ˢ (P.image (fun p => p.1 * p.2))).card * 2 :=
      Nat.mul_le_mul_right 2 (Finset.card_le_card himg)
    _ = (P.image (fun p => p.1 + p.2)).card * (P.image (fun p => p.1 * p.2)).card * 2 := by
      rw [Finset.card_product]

/-- Universal Sum-LCM Subset Bound: for any `P : Finset (ℕ × ℕ)`,
`P.card ≤ (P.image (fun p => p.1 + p.2)).card * (P.image (fun p => Nat.lcm p.1 p.2)).card * 2`. -/
theorem card_le_card_add_mul_card_lcm_mul_two (P : Finset (ℕ × ℕ)) :
    P.card ≤ (P.image (fun p => p.1 + p.2)).card * (P.image (fun p => Nat.lcm p.1 p.2)).card * 2 := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + p.2, Nat.lcm p.1 p.2)
  have hfiber : ∀ z ∈ P.image f, (P.filter (fun p => f p = z)).card ≤ 2 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨y₁, y₂⟩, _, rfl⟩
    have hsub : P.filter (fun p => f p = f (y₁, y₂)) ⊆ {(y₁, y₂), (y₂, y₁)} := by
      intro ⟨x₁, x₂⟩ hx
      have heq : f (x₁, x₂) = f (y₁, y₂) := (Finset.mem_filter.mp hx).2
      have hadd : x₁ + x₂ = y₁ + y₂ := congrArg Prod.fst heq
      have hlcm : Nat.lcm x₁ x₂ = Nat.lcm y₁ y₂ := congrArg Prod.snd heq
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases eq_of_add_eq_and_lcm_eq hadd hlcm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rfl
      · right; rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have himg : P.image f ⊆ (P.image (fun p => p.1 + p.2)) ×ˢ (P.image (fun p => Nat.lcm p.1 p.2)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    P.card ≤ (P.image f).card * 2 := card_le_card_image_mul_of_fiber_le P f 2 hfiber
    _ ≤ ((P.image (fun p => p.1 + p.2)) ×ˢ (P.image (fun p => Nat.lcm p.1 p.2))).card * 2 :=
      Nat.mul_le_mul_right 2 (Finset.card_le_card himg)
    _ = (P.image (fun p => p.1 + p.2)).card * (P.image (fun p => Nat.lcm p.1 p.2)).card * 2 := by
      rw [Finset.card_product]

/-- Dyadic LCM Injectivity: if all `x ∈ X` are multiples of `d₁`, all `y ∈ Y` are multiples of `d₂`,
and `X` has diameter `< lcm(d₁, d₂)`, then `(X + Y).card = X.card * Y.card`. -/
theorem card_add_eq_mul_of_dvd_and_diam_lt_lcm (X Y : Finset ℕ) (d₁ d₂ : ℕ)
    (hd₁ : ∀ x ∈ X, d₁ ∣ x) (hd₂ : ∀ y ∈ Y, d₂ ∣ y)
    (hdiam : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≤ x₂ → x₂ - x₁ < Nat.lcm d₁ d₂) :
    (X + Y).card = X.card * Y.card := by
  have himg : (X ×ˢ Y).image (fun p => p.1 + p.2) = X + Y := by
    ext z
    simp [Finset.mem_add, Prod.exists, and_assoc]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (X ×ˢ Y : Finset (ℕ × ℕ)) := by
    intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    dsimp at heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hx₂, hy₂⟩
    have hx_eq : x₁ = x₂ := by
      rcases le_total x₁ x₂ with hle | hle
      · have h_sub : x₂ - x₁ = y₁ - y₂ := by omega
        have hdvd1 : d₁ ∣ x₂ - x₁ := Nat.dvd_sub (hd₁ x₂ hx₂) (hd₁ x₁ hx₁)
        have hdvd2 : d₂ ∣ x₂ - x₁ := by
          rw [h_sub]
          exact Nat.dvd_sub (hd₂ y₁ hy₁) (hd₂ y₂ hy₂)
        have hlcm : Nat.lcm d₁ d₂ ∣ x₂ - x₁ := Nat.lcm_dvd hdvd1 hdvd2
        have hlt : x₂ - x₁ < Nat.lcm d₁ d₂ := hdiam x₁ hx₁ x₂ hx₂ hle
        have hzero : x₂ - x₁ = 0 := Nat.eq_zero_of_dvd_of_lt hlcm hlt
        omega
      · have h_sub : x₁ - x₂ = y₂ - y₁ := by omega
        have hdvd1 : d₁ ∣ x₁ - x₂ := Nat.dvd_sub (hd₁ x₁ hx₁) (hd₁ x₂ hx₂)
        have hdvd2 : d₂ ∣ x₁ - x₂ := by
          rw [h_sub]
          exact Nat.dvd_sub (hd₂ y₂ hy₂) (hd₂ y₁ hy₁)
        have hlcm : Nat.lcm d₁ d₂ ∣ x₁ - x₂ := Nat.lcm_dvd hdvd1 hdvd2
        have hlt : x₁ - x₂ < Nat.lcm d₁ d₂ := hdiam x₂ hx₂ x₁ hx₁ hle
        have hzero : x₁ - x₂ = 0 := Nat.eq_zero_of_dvd_of_lt hlcm hlt
        omega
    subst hx_eq
    have hy_eq : y₁ = y₂ := by omega
    subst hy_eq
    rfl
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product]

/-- Universal Stopping-Time Theorem: for any finite sets `X, Y : Finset ℕ`, any divisibility
chain `M : ℕ → ℕ` (`∀ i j, i ≤ j → M i ∣ M j`), and any stopping time `k : ℕ → ℕ` such that
`∀ x ∈ X, ∀ x' ∈ X, x' % M (k x) = x % M (k x) → x' = x`, the translated multiples
`{x} + (Y.filter (fun y => M (k x) ∣ y))` are pairwise disjoint in `X + Y`, yielding
`∑ x ∈ X, (Y.filter (fun y => M (k x) ∣ y)).card ≤ (X + Y).card`. -/
theorem sum_card_dvd_le_card_add (X Y : Finset ℕ) (M : ℕ → ℕ) (k : ℕ → ℕ)
    (hchain : ∀ i j : ℕ, i ≤ j → M i ∣ M j)
    (hstop : ∀ x ∈ X, ∀ x' ∈ X, x' % M (k x) = x % M (k x) → x' = x) :
    ∑ x ∈ X, (Y.filter (fun y => M (k x) ∣ y)).card ≤ (X + Y).card := by
  let S : ℕ → Finset ℕ := fun x => (Y.filter (fun y => M (k x) ∣ y)).image (fun y => x + y)
  have hcard : ∀ x ∈ X, (Y.filter (fun y => M (k x) ∣ y)).card = (S x).card := by
    intro x _
    symm
    apply Finset.card_image_of_injective
    intro y1 y2 h12
    dsimp at h12
    omega
  have hdisj : ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 → Disjoint (S x1) (S x2) := by
    intro x1 hx1 x2 hx2 hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨y1, hy1, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y2, hy2, heq⟩
    have hd1 : M (k x1) ∣ y1 := (Finset.mem_filter.mp hy1).2
    have hd2 : M (k x2) ∣ y2 := (Finset.mem_filter.mp hy2).2
    rcases le_total (k x1) (k x2) with hle | hle
    · have hd2' : M (k x1) ∣ y2 := dvd_trans (hchain (k x1) (k x2) hle) hd2
      rcases hd1 with ⟨q1, rfl⟩
      rcases hd2' with ⟨q2, rfl⟩
      have hmod : x2 % M (k x1) = x1 % M (k x1) := by
        have h1 : (x1 + M (k x1) * q1) % M (k x1) = x1 % M (k x1) :=
          Nat.add_mul_mod_self_left x1 (M (k x1)) q1
        have h2 : (x2 + M (k x1) * q2) % M (k x1) = x2 % M (k x1) :=
          Nat.add_mul_mod_self_left x2 (M (k x1)) q2
        rw [← h1, ← h2, heq]
      exact hne (hstop x1 hx1 x2 hx2 hmod).symm
    · have hd1' : M (k x2) ∣ y1 := dvd_trans (hchain (k x2) (k x1) hle) hd1
      rcases hd1' with ⟨q1, rfl⟩
      rcases hd2 with ⟨q2, rfl⟩
      have hmod : x1 % M (k x2) = x2 % M (k x2) := by
        have h1 : (x1 + M (k x2) * q1) % M (k x2) = x1 % M (k x2) :=
          Nat.add_mul_mod_self_left x1 (M (k x2)) q1
        have h2 : (x2 + M (k x2) * q2) % M (k x2) = x2 % M (k x2) :=
          Nat.add_mul_mod_self_left x2 (M (k x2)) q2
        rw [← h1, ← h2, heq]
      exact hne (hstop x2 hx2 x1 hx1 hmod)
  have hsub : X.biUnion S ⊆ X + Y := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hzS⟩
    rcases Finset.mem_image.mp hzS with ⟨y, hy, rfl⟩
    exact Finset.add_mem_add hx (Finset.mem_filter.mp hy).1
  calc
    ∑ x ∈ X, (Y.filter (fun y => M (k x) ∣ y)).card
      = ∑ x ∈ X, (S x).card := Finset.sum_congr rfl hcard
    _ = (X.biUnion S).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (X + Y).card := Finset.card_le_card hsub

/-- The K-Core Dichotomy for any finite set `P : Finset α` and two maps `f₁ : α → β₁`, `f₂ : α → β₂`:
either `P.card ≤ ((P.image f₁).card + (P.image f₂).card) * K`, or there exists a nonempty subset
`P' ⊆ P` in which every element has fiber size `> K` under both `f₁` and `f₂`. -/
theorem kcore_dichotomy {α β₁ β₂ : Type*} [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]
    (P : Finset α) (f₁ : α → β₁) (f₂ : α → β₂) (K : ℕ) :
    P.card ≤ ((P.image f₁).card + (P.image f₂).card) * K ∨
      ∃ P' ⊆ P, P'.Nonempty ∧
        (∀ p ∈ P', K < (P'.filter (fun q => f₁ q = f₁ p)).card) ∧
        (∀ p ∈ P', K < (P'.filter (fun q => f₂ q = f₂ p)).card) := by
  suffices h : ∀ n : ℕ, ∀ Q : Finset α, Q.card = n →
      (Q.card ≤ ((Q.image f₁).card + (Q.image f₂).card) * K ∨
        ∃ P' ⊆ Q, P'.Nonempty ∧
          (∀ p ∈ P', K < (P'.filter (fun q => f₁ q = f₁ p)).card) ∧
          (∀ p ∈ P', K < (P'.filter (fun q => f₂ q = f₂ p)).card)) from
    h P.card P rfl
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro Q hQ_card
  by_cases hQ : Q.Nonempty
  · by_cases h1 : ∃ p ∈ Q, (Q.filter (fun q => f₁ q = f₁ p)).card ≤ K
    · rcases h1 with ⟨p₀, hp₀, hle₁⟩
      let Q₁ := Q.filter (fun q => ¬(f₁ q = f₁ p₀))
      have hQ₁_sub : Q₁ ⊆ Q := Finset.filter_subset _ _
      have h_part : (Q.filter (fun q => f₁ q = f₁ p₀)).card + Q₁.card = Q.card :=
        Finset.card_filter_add_card_filter_not _
      have hp₀_mem : p₀ ∈ Q.filter (fun q => f₁ q = f₁ p₀) :=
        Finset.mem_filter.mpr ⟨hp₀, rfl⟩
      have h_pos : 0 < (Q.filter (fun q => f₁ q = f₁ p₀)).card :=
        Finset.card_pos.mpr ⟨p₀, hp₀_mem⟩
      have hQ₁_lt : Q₁.card < n := by omega
      have h_img1_sub : Q₁.image f₁ ⊆ (Q.image f₁).erase (f₁ p₀) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp hq with ⟨hqQ, hq_ne⟩
        exact Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_image_of_mem f₁ hqQ⟩
      have h_img1_card : (Q₁.image f₁).card + 1 ≤ (Q.image f₁).card := by
        calc
          (Q₁.image f₁).card + 1 ≤ ((Q.image f₁).erase (f₁ p₀)).card + 1 :=
            Nat.add_le_add_right (Finset.card_le_card h_img1_sub) 1
          _ = (Q.image f₁).card :=
            Finset.card_erase_add_one (Finset.mem_image_of_mem f₁ hp₀)
      have h_img2_card : (Q₁.image f₂).card ≤ (Q.image f₂).card :=
        Finset.card_le_card (Finset.image_subset_image hQ₁_sub)
      rcases ih Q₁.card hQ₁_lt Q₁ rfl with h_left | ⟨P', hP'_sub, hP'_main⟩
      · left
        calc
          Q.card = (Q.filter (fun q => f₁ q = f₁ p₀)).card + Q₁.card := h_part.symm
          _ ≤ K + ((Q₁.image f₁).card + (Q₁.image f₂).card) * K := Nat.add_le_add hle₁ h_left
          _ = ((Q₁.image f₁).card + 1 + (Q₁.image f₂).card) * K := by ring
          _ ≤ ((Q.image f₁).card + (Q.image f₂).card) * K :=
            Nat.mul_le_mul_right K (Nat.add_le_add h_img1_card h_img2_card)
      · right
        exact ⟨P', hP'_sub.trans hQ₁_sub, hP'_main⟩
    · by_cases h2 : ∃ p ∈ Q, (Q.filter (fun q => f₂ q = f₂ p)).card ≤ K
      · rcases h2 with ⟨p₀, hp₀, hle₂⟩
        let Q₂ := Q.filter (fun q => ¬(f₂ q = f₂ p₀))
        have hQ₂_sub : Q₂ ⊆ Q := Finset.filter_subset _ _
        have h_part : (Q.filter (fun q => f₂ q = f₂ p₀)).card + Q₂.card = Q.card :=
          Finset.card_filter_add_card_filter_not _
        have hp₀_mem : p₀ ∈ Q.filter (fun q => f₂ q = f₂ p₀) :=
          Finset.mem_filter.mpr ⟨hp₀, rfl⟩
        have h_pos : 0 < (Q.filter (fun q => f₂ q = f₂ p₀)).card :=
          Finset.card_pos.mpr ⟨p₀, hp₀_mem⟩
        have hQ₂_lt : Q₂.card < n := by omega
        have h_img2_sub : Q₂.image f₂ ⊆ (Q.image f₂).erase (f₂ p₀) := by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
          rcases Finset.mem_filter.mp hq with ⟨hqQ, hq_ne⟩
          exact Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_image_of_mem f₂ hqQ⟩
        have h_img2_card : (Q₂.image f₂).card + 1 ≤ (Q.image f₂).card := by
          calc
            (Q₂.image f₂).card + 1 ≤ ((Q.image f₂).erase (f₂ p₀)).card + 1 :=
              Nat.add_le_add_right (Finset.card_le_card h_img2_sub) 1
            _ = (Q.image f₂).card :=
              Finset.card_erase_add_one (Finset.mem_image_of_mem f₂ hp₀)
        have h_img1_card : (Q₂.image f₁).card ≤ (Q.image f₁).card :=
          Finset.card_le_card (Finset.image_subset_image hQ₂_sub)
        rcases ih Q₂.card hQ₂_lt Q₂ rfl with h_left | ⟨P', hP'_sub, hP'_main⟩
        · left
          calc
            Q.card = (Q.filter (fun q => f₂ q = f₂ p₀)).card + Q₂.card := h_part.symm
            _ ≤ K + ((Q₂.image f₁).card + (Q₂.image f₂).card) * K := Nat.add_le_add hle₂ h_left
            _ = ((Q₂.image f₁).card + ((Q₂.image f₂).card + 1)) * K := by ring
            _ ≤ ((Q.image f₁).card + (Q.image f₂).card) * K :=
              Nat.mul_le_mul_right K (Nat.add_le_add h_img1_card h_img2_card)
        · right
          exact ⟨P', hP'_sub.trans hQ₂_sub, hP'_main⟩
      · right
        push Not at h1 h2
        exact ⟨Q, Finset.Subset.refl Q, hQ, h1, h2⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hQ, Finset.card_empty]
    exact Nat.zero_le _

/-- Universal 4-number GCD identity: whenever `x₁ * x₂ = a * b` and `0 < x₂`,
`x₁ * gcd(x₂, b) = gcd(x₁, a) * b`. -/
theorem mul_gcd_eq_gcd_mul_of_mul_eq (a b x₁ x₂ : ℕ) (hx₂ : 0 < x₂) (heq : x₁ * x₂ = a * b) :
    x₁ * Nat.gcd x₂ b = Nat.gcd x₁ a * b := by
  apply Nat.eq_of_mul_eq_mul_right hx₂
  calc
    x₁ * Nat.gcd x₂ b * x₂ = x₁ * x₂ * Nat.gcd x₂ b := by ring
    _ = a * b * Nat.gcd x₂ b := by rw [heq]
    _ = b * (a * Nat.gcd x₂ b) := by ring
    _ = b * Nat.gcd (a * x₂) (a * b) := by rw [Nat.gcd_mul_left]
    _ = b * Nat.gcd (a * x₂) (x₁ * x₂) := by rw [heq]
    _ = b * (Nat.gcd a x₁ * x₂) := by rw [Nat.gcd_mul_right]
    _ = Nat.gcd x₁ a * b * x₂ := by rw [Nat.gcd_comm a x₁]; ring

/-- For any `A : Finset ℕ` of positive integers and any `a, b ∈ A`, the multiplicative fiber
`{p ∈ A ×ˢ A : p.1 * p.2 = a * b}` has size bounded by the product of the internal GCD-divisor
counts `(A.image (fun x => Nat.gcd x a)).card * (A.image (fun x => Nat.gcd x b)).card`. -/
theorem mul_fiber_le_card_gcd_mul_card_gcd (A : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (a b : ℕ) (_ha : a ∈ A) (hb : b ∈ A) :
    ((A ×ˢ A).filter (fun p => p.1 * p.2 = a * b)).card ≤
      (A.image (fun x => Nat.gcd x a)).card * (A.image (fun x => Nat.gcd x b)).card := by
  let F := (A ×ˢ A).filter (fun p => p.1 * p.2 = a * b)
  let g : ℕ × ℕ → ℕ × ℕ := fun p => (Nat.gcd p.1 a, Nat.gcd p.2 b)
  have h_sub : F.image g ⊆ (A.image (fun x => Nat.gcd x a)) ×ˢ (A.image (fun x => Nat.gcd x b)) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨x₁, x₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx₁, hx₂⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx₁, Finset.mem_image_of_mem _ hx₂⟩
  have h_inj : Set.InjOn g (F : Set (ℕ × ℕ)) := by
    intro ⟨x₁, x₂⟩ hp₁ ⟨y₁, y₂⟩ hp₂ h_eq
    have h₁ : x₁ * x₂ = a * b := (Finset.mem_filter.mp hp₁).2
    have h₂ : y₁ * y₂ = a * b := (Finset.mem_filter.mp hp₂).2
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1 with ⟨hx₁, hx₂⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1 with ⟨_, hy₂⟩
    have h_fst : Nat.gcd x₁ a = Nat.gcd y₁ a := congrArg Prod.fst h_eq
    have h_snd : Nat.gcd x₂ b = Nat.gcd y₂ b := congrArg Prod.snd h_eq
    have hg₂_pos : 0 < Nat.gcd x₂ b := Nat.gcd_pos_of_pos_right x₂ (hpos b hb)
    have hx₁_eq : x₁ = y₁ := by
      apply Nat.eq_of_mul_eq_mul_right hg₂_pos
      calc
        x₁ * Nat.gcd x₂ b = Nat.gcd x₁ a * b :=
          mul_gcd_eq_gcd_mul_of_mul_eq a b x₁ x₂ (hpos x₂ hx₂) h₁
        _ = Nat.gcd y₁ a * b := by rw [h_fst]
        _ = y₁ * Nat.gcd y₂ b :=
          (mul_gcd_eq_gcd_mul_of_mul_eq a b y₁ y₂ (hpos y₂ hy₂) h₂).symm
        _ = y₁ * Nat.gcd x₂ b := by rw [h_snd]
    subst hx₁_eq
    have hx₂_eq : x₂ = y₂ :=
      Nat.eq_of_mul_eq_mul_left (hpos x₁ hx₁) (h₁.trans h₂.symm)
    subst hx₂_eq
    rfl
  calc
    F.card = (F.image g).card := (Finset.card_image_of_injOn h_inj).symm
    _ ≤ ((A.image (fun x => Nat.gcd x a)) ×ˢ (A.image (fun x => Nat.gcd x b))).card :=
      Finset.card_le_card h_sub
    _ = (A.image (fun x => Nat.gcd x a)).card * (A.image (fun x => Nat.gcd x b)).card :=
      Finset.card_product _ _

/-- Prime-free ultrametric sumset decomposition along any divisibility chain `M : ℕ → ℕ`
(`∀ i j, i ≤ j → M i ∣ M j`): the off-diagonal level sumsets
`D i + Y (i + 1)` (`i < r`), where `D i = {x ∈ X : M i ∣ x ∧ ¬(M (i + 1) ∣ x)}` and
`Y j = {y ∈ Y : M j ∣ y}`, are pairwise disjoint subsets of `X + Y`. -/
theorem sum_card_add_ge_of_dvd_chain (X Y : Finset ℕ) (M : ℕ → ℕ)
    (hdvd : ∀ i j, i ≤ j → M i ∣ M j) (r : ℕ) :
    ∑ i ∈ Finset.range r,
      ((X.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))) +
        (Y.filter (fun y => M (i + 1) ∣ y))).card ≤ (X + Y).card := by
  let S : ℕ → Finset ℕ := fun i =>
    (X.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))) + (Y.filter (fun y => M (i + 1) ∣ y))
  have h_level : ∀ i, ∀ z ∈ S i, M i ∣ z ∧ ¬(M (i + 1) ∣ z) := by
    intro i z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases (Finset.mem_filter.mp hx).2 with ⟨hxi, hxi1⟩
    have hyi1 : M (i + 1) ∣ y := (Finset.mem_filter.mp hy).2
    have hyi : M i ∣ y := dvd_trans (hdvd i (i + 1) (Nat.le_succ i)) hyi1
    refine ⟨Nat.dvd_add hxi hyi, ?_⟩
    intro h_contra
    exact hxi1 ((Nat.dvd_add_iff_left hyi1).mpr h_contra)
  have h_disj : Set.PairwiseDisjoint (Finset.range r : Set ℕ) S := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun z hzi hzj => ?_
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hi1 : ¬(M (i + 1) ∣ z) := (h_level i z hzi).2
      have hj : M j ∣ z := (h_level j z hzj).1
      exact hi1 (dvd_trans (hdvd (i + 1) j hlt) hj)
    · have hj1 : ¬(M (j + 1) ∣ z) := (h_level j z hzj).2
      have hi : M i ∣ z := (h_level i z hzi).1
      exact hj1 (dvd_trans (hdvd (j + 1) i hlt) hi)
  have h_sub : (Finset.range r).biUnion S ⊆ X + Y := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzi
  calc
    ∑ i ∈ Finset.range r, (S i).card = ((Finset.range r).biUnion S).card :=
      (Finset.card_biUnion h_disj).symm
    _ ≤ (X + Y).card := Finset.card_le_card h_sub

/-- Multiplicative GCD-projection disjointness: for any `X, Y : Finset ℕ` and `D g₀ : ℕ` (`0 < g₀`),
if every `y ∈ Y` satisfies `g₀ ∣ y` and `Nat.Coprime (y / g₀) D`, then the product sets
`{x ∈ X : gcd(x, D) = d} * Y` (`d ∈ X.image (fun x => gcd(x, D))`) are pairwise disjoint in `X * Y`. -/
theorem sum_card_mul_ge_of_coprime_div (X Y : Finset ℕ) (D g₀ : ℕ) (hg₀ : 0 < g₀)
    (hY : ∀ y ∈ Y, g₀ ∣ y ∧ Nat.Coprime (y / g₀) D) :
    ∑ d ∈ X.image (fun x => Nat.gcd x D),
      ((X.filter (fun x => Nat.gcd x D = d)) * Y).card ≤ (X * Y).card := by
  let S : ℕ → Finset ℕ := fun d => (X.filter (fun x => Nat.gcd x D = d)) * Y
  have h_sig : ∀ d, ∀ z ∈ S d, Nat.gcd z (g₀ * D) = g₀ * d := by
    intro d z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hxd : Nat.gcd x D = d := (Finset.mem_filter.mp hx).2
    rcases hY y hy with ⟨hdvd, hcop⟩
    have hy_eq : g₀ * (y / g₀) = y := Nat.mul_div_cancel' hdvd
    calc
      Nat.gcd (x * y) (g₀ * D) = Nat.gcd (g₀ * (x * (y / g₀))) (g₀ * D) := by
        rw [← mul_left_comm x g₀ (y / g₀), hy_eq]
      _ = g₀ * Nat.gcd (x * (y / g₀)) D := Nat.gcd_mul_left g₀ (x * (y / g₀)) D
      _ = g₀ * Nat.gcd x D := by rw [hcop.gcd_mul_right_cancel x]
      _ = g₀ * d := by rw [hxd]
  have h_disj : Set.PairwiseDisjoint (X.image (fun x => Nat.gcd x D) : Set ℕ) S := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    have heq : g₀ * d₁ = g₀ * d₂ := (h_sig d₁ z hz₁).symm.trans (h_sig d₂ z hz₂)
    exact hne (Nat.eq_of_mul_eq_mul_left hg₀ heq)
  have h_sub : (X.image (fun x => Nat.gcd x D)).biUnion S ⊆ X * Y := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨d, _, hzd⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.Subset.refl Y) hzd
  calc
    ∑ d ∈ X.image (fun x => Nat.gcd x D), (S d).card
      = ((X.image (fun x => Nat.gcd x D)).biUnion S).card := (Finset.card_biUnion h_disj).symm
    _ ≤ (X * Y).card := Finset.card_le_card h_sub

/-- Archimedean ultrametric sumset decomposition across dyadic scales `I s = B ∩ [2^s, 2^(s+1))`
and `B_le s = B ∩ [0, 2^(s+1))`: for any finite set of scales `S : Finset ℕ`, the sumsets
`B_le s + I s` (`s ∈ S`) have overlap at most 2 in `B + B` (pairwise disjoint on even `s` and
pairwise disjoint on odd `s`). -/
theorem sum_card_add_ge_of_dyadic_scales (B S : Finset ℕ) :
    ∑ s ∈ S,
      ((B.filter (fun x => x < 2 ^ (s + 1))) +
        (B.filter (fun y => 2 ^ s ≤ y ∧ y < 2 ^ (s + 1)))).card ≤ 2 * (B + B).card := by
  let T : ℕ → Finset ℕ := fun s =>
    (B.filter (fun x => x < 2 ^ (s + 1))) + (B.filter (fun y => 2 ^ s ≤ y ∧ y < 2 ^ (s + 1)))
  have h_bounds : ∀ s, ∀ z ∈ T s, 2 ^ s ≤ z ∧ z < 2 ^ (s + 2) := by
    intro s z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx_lt : x < 2 ^ (s + 1) := (Finset.mem_filter.mp hx).2
    rcases (Finset.mem_filter.mp hy).2 with ⟨hy_ge, hy_lt⟩
    have h_pow : 2 ^ (s + 2) = 2 ^ (s + 1) + 2 ^ (s + 1) := by ring
    omega
  have h_parity : ∀ p : ℕ → Prop, [DecidablePred p] →
      (∀ s₁ ∈ S.filter p, ∀ s₂ ∈ S.filter p, s₁ < s₂ → s₁ + 2 ≤ s₂) →
      ∑ s ∈ S.filter p, (T s).card ≤ (B + B).card := by
    intro p _ h_gap
    have h_disj : Set.PairwiseDisjoint (S.filter p : Set ℕ) T := by
      intro s₁ hs₁ s₂ hs₂ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h_step : s₁ + 2 ≤ s₂ := h_gap s₁ hs₁ s₂ hs₂ hlt
        have h_pow_le : 2 ^ (s₁ + 2) ≤ 2 ^ s₂ := Nat.pow_le_pow_right (by norm_num) h_step
        have hz_lt : z < 2 ^ (s₁ + 2) := (h_bounds s₁ z hz₁).2
        have hz_ge : 2 ^ s₂ ≤ z := (h_bounds s₂ z hz₂).1
        omega
      · have h_step : s₂ + 2 ≤ s₁ := h_gap s₂ hs₂ s₁ hs₁ hlt
        have h_pow_le : 2 ^ (s₂ + 2) ≤ 2 ^ s₁ := Nat.pow_le_pow_right (by norm_num) h_step
        have hz_lt : z < 2 ^ (s₂ + 2) := (h_bounds s₂ z hz₂).2
        have hz_ge : 2 ^ s₁ ≤ z := (h_bounds s₁ z hz₁).1
        omega
    have h_sub : (S.filter p).biUnion T ⊆ B + B := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨s, _, hzs⟩
      exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzs
    calc
      ∑ s ∈ S.filter p, (T s).card = ((S.filter p).biUnion T).card :=
        (Finset.card_biUnion h_disj).symm
      _ ≤ (B + B).card := Finset.card_le_card h_sub
  have h_even : ∑ s ∈ S.filter (fun s => s % 2 = 0), (T s).card ≤ (B + B).card := by
    refine h_parity (fun s => s % 2 = 0) fun s₁ hs₁ s₂ hs₂ hlt => ?_
    have h₁ : s₁ % 2 = 0 := (Finset.mem_filter.mp hs₁).2
    have h₂ : s₂ % 2 = 0 := (Finset.mem_filter.mp hs₂).2
    omega
  have h_odd : ∑ s ∈ S.filter (fun s => ¬(s % 2 = 0)), (T s).card ≤ (B + B).card := by
    refine h_parity (fun s => ¬(s % 2 = 0)) fun s₁ hs₁ s₂ hs₂ hlt => ?_
    have h₁ : ¬(s₁ % 2 = 0) := (Finset.mem_filter.mp hs₁).2
    have h₂ : ¬(s₂ % 2 = 0) := (Finset.mem_filter.mp hs₂).2
    omega
  have h_split : ∑ s ∈ S, (T s).card =
      ∑ s ∈ S.filter (fun s => s % 2 = 0), (T s).card +
      ∑ s ∈ S.filter (fun s => ¬(s % 2 = 0)), (T s).card :=
    (Finset.sum_filter_add_sum_filter_not S (fun s => s % 2 = 0) (fun s => (T s).card)).symm
  change ∑ s ∈ S, (T s).card ≤ 2 * (B + B).card
  omega

/-- Universal 3-Number Multiplicative GCD Identity (Equation B): for all `x, y, b : ℕ`,
`gcd(x * y, gcd(gcd(x, b), gcd(y, b)) * b) = gcd(x, b) * gcd(y, b)`. -/
theorem gcd_mul_gcd_mul_eq_gcd_mul_gcd (x y b : ℕ) :
    Nat.gcd (x * y) (Nat.gcd (Nat.gcd x b) (Nat.gcd y b) * b) = Nat.gcd x b * Nat.gcd y b := by
  have h1 : Nat.gcd (Nat.gcd x b) (Nat.gcd y b) = Nat.gcd (Nat.gcd x y) b := by
    calc
      Nat.gcd (Nat.gcd x b) (Nat.gcd y b) = Nat.gcd x (Nat.gcd b (Nat.gcd y b)) := Nat.gcd_assoc _ _ _
      _ = Nat.gcd x (Nat.gcd y (Nat.gcd b b)) := by rw [Nat.gcd_left_comm b y b]
      _ = Nat.gcd x (Nat.gcd y b) := by rw [Nat.gcd_self]
      _ = Nat.gcd (Nat.gcd x y) b := (Nat.gcd_assoc x y b).symm
  rw [h1]
  calc
    Nat.gcd (x * y) (Nat.gcd (Nat.gcd x y) b * b)
      = Nat.gcd (x * y) (Nat.gcd (Nat.gcd x y * b) (b * b)) := by
        rw [← Nat.gcd_mul_right (Nat.gcd x y) b b]
    _ = Nat.gcd (x * y) (Nat.gcd (Nat.gcd (x * b) (y * b)) (b * b)) := by
      rw [← Nat.gcd_mul_right x b y]
    _ = Nat.gcd (Nat.gcd (x * y) (x * b)) (Nat.gcd (y * b) (b * b)) := by
      rw [← Nat.gcd_assoc, ← Nat.gcd_assoc (x * y) (x * b) (y * b), Nat.gcd_assoc]
    _ = Nat.gcd (x * Nat.gcd y b) (b * Nat.gcd y b) := by
      rw [Nat.gcd_mul_left x y b, Nat.gcd_mul_right y b b, Nat.mul_comm (Nat.gcd y b) b]
    _ = Nat.gcd x b * Nat.gcd y b := Nat.gcd_mul_right x (Nat.gcd y b) b

/-- Universal 3-Number Additive GCD-LCM Identity (Equation A): for all `x, y, b : ℕ`,
`gcd(x + y, lcm(gcd(x, b), gcd(y, b))) = gcd(gcd(x, b), gcd(y, b))`. -/
theorem gcd_add_lcm_gcd_eq_gcd_gcd (x y b : ℕ) :
    Nat.gcd (x + y) (Nat.lcm (Nat.gcd x b) (Nat.gcd y b)) = Nat.gcd (Nat.gcd x b) (Nat.gcd y b) := by
  let d₁ := Nat.gcd (Nat.gcd x b) (Nat.gcd y b)
  let L := Nat.lcm (Nat.gcd x b) (Nat.gcd y b)
  have h_lcm_dvd : L ∣ Nat.lcm x y :=
    Nat.lcm_dvd (dvd_trans (Nat.gcd_dvd_left x b) (Nat.dvd_lcm_left x y))
      (dvd_trans (Nat.gcd_dvd_left y b) (Nat.dvd_lcm_right x y))
  have h_dvd1 : Nat.gcd (x + y) L ∣ d₁ := by
    have h_xy : Nat.gcd (x + y) L ∣ Nat.gcd x y := by
      rw [← gcd_add_lcm_eq_gcd x y]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left (x + y) L)
        (dvd_trans (Nat.gcd_dvd_right (x + y) L) h_lcm_dvd)
    have h_Lb : L ∣ b := Nat.lcm_dvd (Nat.gcd_dvd_right x b) (Nat.gcd_dvd_right y b)
    have h_b : Nat.gcd (x + y) L ∣ b := dvd_trans (Nat.gcd_dvd_right (x + y) L) h_Lb
    have h_d1 : d₁ = Nat.gcd (Nat.gcd x y) b := by
      calc
        Nat.gcd (Nat.gcd x b) (Nat.gcd y b) = Nat.gcd x (Nat.gcd b (Nat.gcd y b)) := Nat.gcd_assoc _ _ _
        _ = Nat.gcd x (Nat.gcd y (Nat.gcd b b)) := by rw [Nat.gcd_left_comm b y b]
        _ = Nat.gcd x (Nat.gcd y b) := by rw [Nat.gcd_self]
        _ = Nat.gcd (Nat.gcd x y) b := (Nat.gcd_assoc x y b).symm
    rw [h_d1]
    exact Nat.dvd_gcd h_xy h_b
  have h_dvd2 : d₁ ∣ Nat.gcd (x + y) L := by
    have hx : d₁ ∣ x := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left x b)
    have hy : d₁ ∣ y := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left y b)
    have hL : d₁ ∣ L := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _)
    exact Nat.dvd_gcd (Nat.dvd_add hx hy) hL
  exact Nat.dvd_antisymm h_dvd1 h_dvd2

/-- Universal Bilateral GCD Disjointness: for any `X, Y : Finset ℕ` and any `m₁, m₂ : ℕ`
(with no coprimality assumption on `m₁, m₂`) such that `∀ x ∈ X, m₁ ∣ x` and `∀ y ∈ Y, m₂ ∣ y`,
the sumsets `{x ∈ X : gcd(x, m₂) = d₂} + {y ∈ Y : gcd(y, m₁) = d₁}` are pairwise disjoint in `X + Y`. -/
theorem sum_card_add_ge_of_dvd_gcd_disjoint (X Y : Finset ℕ) (m₁ m₂ : ℕ)
    (hX : ∀ x ∈ X, m₁ ∣ x) (hY : ∀ y ∈ Y, m₂ ∣ y) :
    ∑ p ∈ (X.image (fun x => Nat.gcd x m₂)) ×ˢ (Y.image (fun y => Nat.gcd y m₁)),
      ((X.filter (fun x => Nat.gcd x m₂ = p.1)) +
        (Y.filter (fun y => Nat.gcd y m₁ = p.2))).card ≤ (X + Y).card := by
  let S : ℕ × ℕ → Finset ℕ := fun p =>
    (X.filter (fun x => Nat.gcd x m₂ = p.1)) + (Y.filter (fun y => Nat.gcd y m₁ = p.2))
  have h_gcd_add_dvd : ∀ a b m : ℕ, m ∣ b → Nat.gcd (a + b) m = Nat.gcd a m := by
    intro a b m hmb
    refine Nat.dvd_antisymm ?_ ?_
    · have h_add : Nat.gcd (a + b) m ∣ a + b := Nat.gcd_dvd_left _ _
      have h_m : Nat.gcd (a + b) m ∣ m := Nat.gcd_dvd_right _ _
      have h_b : Nat.gcd (a + b) m ∣ b := dvd_trans h_m hmb
      exact Nat.dvd_gcd ((Nat.dvd_add_left h_b).mp h_add) h_m
    · have h_a : Nat.gcd a m ∣ a := Nat.gcd_dvd_left _ _
      have h_m : Nat.gcd a m ∣ m := Nat.gcd_dvd_right _ _
      exact Nat.dvd_gcd (Nat.dvd_add h_a (dvd_trans h_m hmb)) h_m
  have h_sig : ∀ p, ∀ z ∈ S p, (Nat.gcd z m₂, Nat.gcd z m₁) = p := by
    intro ⟨d₂, d₁⟩ z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxX, hxd⟩
    rcases Finset.mem_filter.mp hy with ⟨hyY, hyd⟩
    have h1 : Nat.gcd (x + y) m₂ = d₂ := by
      rw [h_gcd_add_dvd x y m₂ (hY y hyY), hxd]
    have h2 : Nat.gcd (x + y) m₁ = d₁ := by
      rw [add_comm, h_gcd_add_dvd y x m₁ (hX x hxX), hyd]
    exact Prod.ext h1 h2
  have h_disj : Set.PairwiseDisjoint
      (((X.image (fun x => Nat.gcd x m₂)) ×ˢ (Y.image (fun y => Nat.gcd y m₁)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) S := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    exact (h_sig p₁ z hz₁).symm.trans (h_sig p₂ z hz₂)
  have h_sub : ((X.image (fun x => Nat.gcd x m₂)) ×ˢ (Y.image (fun y => Nat.gcd y m₁))).biUnion S ⊆ X + Y := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨p, _, hzp⟩
    exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzp
  calc
    ∑ p ∈ (X.image (fun x => Nat.gcd x m₂)) ×ˢ (Y.image (fun y => Nat.gcd y m₁)), (S p).card
      = (((X.image (fun x => Nat.gcd x m₂)) ×ˢ (Y.image (fun y => Nat.gcd y m₁))).biUnion S).card :=
        (Finset.card_biUnion h_disj).symm
    _ ≤ (X + Y).card := Finset.card_le_card h_sub

/-- Universal Multiplicative GCD Identity on a Fiber: whenever `x * y = a * b`,
`Nat.gcd x a * Nat.gcd y a = a * Nat.gcd (Nat.gcd x a) (Nat.gcd y b)`. -/
theorem gcd_mul_gcd_of_mul_eq {a b x y : ℕ} (hmul : x * y = a * b) :
    Nat.gcd x a * Nat.gcd y a = a * Nat.gcd (Nat.gcd x a) (Nat.gcd y b) := by
  have h_ya : Nat.gcd x a * y = a * Nat.gcd y b := by
    calc
      Nat.gcd x a * y = Nat.gcd (x * y) (a * y) := (Nat.gcd_mul_right x y a).symm
      _ = Nat.gcd (a * b) (a * y) := by rw [hmul]
      _ = a * Nat.gcd b y := Nat.gcd_mul_left a b y
      _ = a * Nat.gcd y b := by rw [Nat.gcd_comm b y]
  calc
    Nat.gcd x a * Nat.gcd y a
      = Nat.gcd (Nat.gcd x a * y) (Nat.gcd x a * a) := (Nat.gcd_mul_left (Nat.gcd x a) y a).symm
    _ = Nat.gcd (a * Nat.gcd y b) (a * Nat.gcd x a) := by rw [h_ya, Nat.mul_comm (Nat.gcd x a) a]
    _ = a * Nat.gcd (Nat.gcd y b) (Nat.gcd x a) := Nat.gcd_mul_left a (Nat.gcd y b) (Nat.gcd x a)
    _ = a * Nat.gcd (Nat.gcd x a) (Nat.gcd y b) := by rw [Nat.gcd_comm]

/-- Universal Cross-Sum GCD and Factoring Identities on a Multiplicative Fiber:
whenever `x * y = a * b` with `0 < x`, we have:
1. `(a + y) * Nat.gcd x a = a * (Nat.gcd x a + Nat.gcd y b)`
2. `(b + x) * Nat.gcd x a = x * (Nat.gcd x a + Nat.gcd y b)`
3. `Nat.gcd (a + y) (b + x) = Nat.gcd x a + Nat.gcd y b`. -/
theorem gcd_add_add_eq_gcd_add_gcd_of_mul_eq {a b x y : ℕ}
    (hx : 0 < x) (hmul : x * y = a * b) :
    (a + y) * Nat.gcd x a = a * (Nat.gcd x a + Nat.gcd y b) ∧
    (b + x) * Nat.gcd x a = x * (Nat.gcd x a + Nat.gcd y b) ∧
    Nat.gcd (a + y) (b + x) = Nat.gcd x a + Nat.gcd y b := by
  have h_ya : y * Nat.gcd x a = a * Nat.gcd y b := by
    calc
      y * Nat.gcd x a = Nat.gcd (y * x) (y * a) := (Nat.gcd_mul_left y x a).symm
      _ = Nat.gcd (a * b) (a * y) := by rw [Nat.mul_comm y x, hmul, Nat.mul_comm y a]
      _ = a * Nat.gcd b y := Nat.gcd_mul_left a b y
      _ = a * Nat.gcd y b := by rw [Nat.gcd_comm b y]
  have h_xb : b * Nat.gcd x a = x * Nat.gcd y b := by
    calc
      b * Nat.gcd x a = Nat.gcd (b * x) (b * a) := (Nat.gcd_mul_left b x a).symm
      _ = Nat.gcd (x * b) (x * y) := by rw [Nat.mul_comm b x, Nat.mul_comm b a, ← hmul]
      _ = x * Nat.gcd b y := Nat.gcd_mul_left x b y
      _ = x * Nat.gcd y b := by rw [Nat.gcd_comm b y]
  have h1 : (a + y) * Nat.gcd x a = a * (Nat.gcd x a + Nat.gcd y b) := by
    calc
      (a + y) * Nat.gcd x a = a * Nat.gcd x a + y * Nat.gcd x a := Nat.add_mul a y (Nat.gcd x a)
      _ = a * Nat.gcd x a + a * Nat.gcd y b := by rw [h_ya]
      _ = a * (Nat.gcd x a + Nat.gcd y b) := (Nat.mul_add a (Nat.gcd x a) (Nat.gcd y b)).symm
  have h2 : (b + x) * Nat.gcd x a = x * (Nat.gcd x a + Nat.gcd y b) := by
    calc
      (b + x) * Nat.gcd x a = b * Nat.gcd x a + x * Nat.gcd x a := Nat.add_mul b x (Nat.gcd x a)
      _ = x * Nat.gcd y b + x * Nat.gcd x a := by rw [h_xb]
      _ = x * (Nat.gcd x a + Nat.gcd y b) := by rw [Nat.add_comm (x * Nat.gcd y b), ← Nat.mul_add]
  refine ⟨h1, h2, ?_⟩
  have h_gcd_pos : 0 < Nat.gcd x a := Nat.gcd_pos_of_pos_left a hx
  apply Nat.eq_of_mul_eq_mul_right h_gcd_pos
  calc
    Nat.gcd (a + y) (b + x) * Nat.gcd x a
      = Nat.gcd ((a + y) * Nat.gcd x a) ((b + x) * Nat.gcd x a) :=
        (Nat.gcd_mul_right (a + y) (Nat.gcd x a) (b + x)).symm
    _ = Nat.gcd (a * (Nat.gcd x a + Nat.gcd y b)) (x * (Nat.gcd x a + Nat.gcd y b)) := by
      rw [h1, h2]
    _ = Nat.gcd a x * (Nat.gcd x a + Nat.gcd y b) :=
      Nat.gcd_mul_right a (Nat.gcd x a + Nat.gcd y b) x
    _ = (Nat.gcd x a + Nat.gcd y b) * Nat.gcd x a := by
      rw [Nat.gcd_comm a x, Nat.mul_comm]

/-- Helper lemma for the Shifted-Interval Quadratic Product Theorem:
if `x₁ ≤ x₂`, `y₁ ≤ y₂`, `(x₂ - x₁)^2 < x₁`, and `x₁ * x₂ = y₁ * y₂`, then `¬ (x₁ < y₁)`. -/
lemma not_lt_of_mul_eq_of_sub_sq_lt {x₁ x₂ y₁ y₂ : ℕ}
    (_hx_le : x₁ ≤ x₂) (hy_le : y₁ ≤ y₂)
    (hx_lt : (x₂ - x₁) * (x₂ - x₁) < x₁) (hmul : x₁ * x₂ = y₁ * y₂) :
    ¬ (x₁ < y₁) := by
  intro h_lt
  have hy₂_lt : y₂ < x₂ := by nlinarith
  let d₁ := y₁ - x₁
  let d₂ := y₂ - x₁
  have hd₁_eq : y₁ = x₁ + d₁ := by omega
  have hd₂_eq : y₂ = x₁ + d₂ := by omega
  have hd₁_pos : 0 < d₁ := by omega
  have hd₂_pos : 0 < d₂ := by omega
  have hd₁_le : d₁ ≤ x₂ - x₁ := by omega
  have hd₂_le : d₂ ≤ x₂ - x₁ := by omega
  have hmul' : x₁ * x₂ = x₁ * (x₁ + d₁ + d₂) + d₁ * d₂ := by
    calc
      x₁ * x₂ = y₁ * y₂ := hmul
      _ = (x₁ + d₁) * (x₁ + d₂) := by rw [hd₁_eq, hd₂_eq]
      _ = x₁ * (x₁ + d₁ + d₂) + d₁ * d₂ := by ring
  have h_sum_lt : x₁ + d₁ + d₂ < x₂ := by nlinarith
  have h_sum_le : x₁ + d₁ + d₂ + 1 ≤ x₂ := by omega
  have hx₁_le_prod : x₁ ≤ d₁ * d₂ := by nlinarith
  have h_prod_le : d₁ * d₂ ≤ (x₂ - x₁) * (x₂ - x₁) := Nat.mul_le_mul hd₁_le hd₂_le
  omega

/-- Ordered auxiliary lemma for the Shifted-Interval Quadratic Product Theorem:
if `x₁ ≤ x₂`, `y₁ ≤ y₂`, `(x₂ - x₁)^2 < x₁`, `(y₂ - y₁)^2 < y₁`, and `x₁ * x₂ = y₁ * y₂`,
then `x₁ = y₁` and `x₂ = y₂`. -/
lemma eq_and_eq_of_mul_eq_of_sub_sq_lt {x₁ x₂ y₁ y₂ : ℕ}
    (hx_le : x₁ ≤ x₂) (hy_le : y₁ ≤ y₂)
    (hx_lt : (x₂ - x₁) * (x₂ - x₁) < x₁) (hy_lt : (y₂ - y₁) * (y₂ - y₁) < y₁)
    (hmul : x₁ * x₂ = y₁ * y₂) :
    x₁ = y₁ ∧ x₂ = y₂ := by
  have hx₁_pos : 0 < x₁ := lt_of_le_of_lt (Nat.zero_le _) hx_lt
  have h_not_lt1 : ¬ (x₁ < y₁) := not_lt_of_mul_eq_of_sub_sq_lt hx_le hy_le hx_lt hmul
  have h_not_lt2 : ¬ (y₁ < x₁) := not_lt_of_mul_eq_of_sub_sq_lt hy_le hx_le hy_lt hmul.symm
  have h_eq1 : x₁ = y₁ := by omega
  subst h_eq1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hx₁_pos hmul⟩

/-- Shifted-Interval Quadratic Product Theorem: for any `J : Finset ℕ` such that
`∀ x ∈ J, ∀ y ∈ J, x ≤ y → (y - x) * (y - x) < x`, every multiplicative fiber of `J ×ˢ J`
has size at most `2`, and consequently `J.card * J.card ≤ (J * J).card * 2`. -/
theorem card_le_card_mul_mul_two_of_sub_sq_lt (J : Finset ℕ)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → (y - x) * (y - x) < x) :
    J.card * J.card ≤ (J * J).card * 2 := by
  refine card_mul_le_card_mul_of_fiber_le J J 2 fun z hz => ?_
  rcases Finset.mem_mul.mp hz with ⟨a, ha, b, hb, rfl⟩
  let F := (J ×ˢ J).filter (fun p => p.1 * p.2 = a * b)
  have h_sub : F ⊆ {(a, b), (b, a)} := by
    intro ⟨x, y⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hxyJ, hmul⟩
    rcases Finset.mem_product.mp hxyJ with ⟨hxJ, hyJ⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases le_total x y with hxy | hyx <;> rcases le_total a b with hab | hba
    · left
      exact eq_and_eq_of_mul_eq_of_sub_sq_lt hxy hab (hJ x hxJ y hyJ hxy) (hJ a ha b hb hab) hmul
    · right
      have hmul' : x * y = b * a := by rw [hmul, Nat.mul_comm]
      exact eq_and_eq_of_mul_eq_of_sub_sq_lt hxy hba (hJ x hxJ y hyJ hxy) (hJ b hb a ha hba) hmul'
    · right
      have hmul' : y * x = a * b := by rw [Nat.mul_comm, hmul]
      have h := eq_and_eq_of_mul_eq_of_sub_sq_lt hyx hab (hJ y hyJ x hxJ hyx) (hJ a ha b hb hab) hmul'
      exact ⟨h.2, h.1⟩
    · left
      have hmul' : y * x = b * a := by rw [Nat.mul_comm y x, hmul, Nat.mul_comm a b]
      have h := eq_and_eq_of_mul_eq_of_sub_sq_lt hyx hba (hJ y hyJ x hxJ hyx) (hJ b hb a ha hba) hmul'
      exact ⟨h.2, h.1⟩
  exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)

/-- Quantitative K-Core Peeling Theorem: for any finite set `P : Finset α` and two maps
`f₁ : α → β₁`, `f₂ : α → β₂`, there exists a subset `P' ⊆ P` such that
`P.card ≤ P'.card + ((P.image f₁).card + (P.image f₂).card) * K` and every element `p ∈ P'`
has fiber size `> K` in `P'` under both `f₁` and `f₂`. -/
theorem exists_kcore_subset {α β₁ β₂ : Type*} [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]
    (P : Finset α) (f₁ : α → β₁) (f₂ : α → β₂) (K : ℕ) :
    ∃ P' ⊆ P,
      P.card ≤ P'.card + ((P.image f₁).card + (P.image f₂).card) * K ∧
      (∀ p ∈ P', K < (P'.filter (fun q => f₁ q = f₁ p)).card) ∧
      (∀ p ∈ P', K < (P'.filter (fun q => f₂ q = f₂ p)).card) := by
  suffices h : ∀ n : ℕ, ∀ Q : Finset α, Q.card = n →
      ∃ P' ⊆ Q,
        Q.card ≤ P'.card + ((Q.image f₁).card + (Q.image f₂).card) * K ∧
        (∀ p ∈ P', K < (P'.filter (fun q => f₁ q = f₁ p)).card) ∧
        (∀ p ∈ P', K < (P'.filter (fun q => f₂ q = f₂ p)).card) from
    h P.card P rfl
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro Q hQ_card
  by_cases h1 : ∃ p ∈ Q, (Q.filter (fun q => f₁ q = f₁ p)).card ≤ K
  · rcases h1 with ⟨p₀, hp₀, hle₁⟩
    let Q₁ := Q.filter (fun q => ¬(f₁ q = f₁ p₀))
    have hQ₁_sub : Q₁ ⊆ Q := Finset.filter_subset _ _
    have h_part : (Q.filter (fun q => f₁ q = f₁ p₀)).card + Q₁.card = Q.card :=
      Finset.card_filter_add_card_filter_not _
    have hp₀_mem : p₀ ∈ Q.filter (fun q => f₁ q = f₁ p₀) :=
      Finset.mem_filter.mpr ⟨hp₀, rfl⟩
    have h_pos : 0 < (Q.filter (fun q => f₁ q = f₁ p₀)).card :=
      Finset.card_pos.mpr ⟨p₀, hp₀_mem⟩
    have hQ₁_lt : Q₁.card < n := by omega
    have h_img1_sub : Q₁.image f₁ ⊆ (Q.image f₁).erase (f₁ p₀) := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqQ, hq_ne⟩
      exact Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_image_of_mem f₁ hqQ⟩
    have h_img1_card : (Q₁.image f₁).card + 1 ≤ (Q.image f₁).card := by
      calc
        (Q₁.image f₁).card + 1 ≤ ((Q.image f₁).erase (f₁ p₀)).card + 1 :=
          Nat.add_le_add_right (Finset.card_le_card h_img1_sub) 1
        _ = (Q.image f₁).card :=
          Finset.card_erase_add_one (Finset.mem_image_of_mem f₁ hp₀)
    have h_img2_card : (Q₁.image f₂).card ≤ (Q.image f₂).card :=
      Finset.card_le_card (Finset.image_subset_image hQ₁_sub)
    rcases ih Q₁.card hQ₁_lt Q₁ rfl with ⟨P', hP'_sub, hP'_card, hP'_main⟩
    refine ⟨P', hP'_sub.trans hQ₁_sub, ?_, hP'_main⟩
    calc
      Q.card = (Q.filter (fun q => f₁ q = f₁ p₀)).card + Q₁.card := h_part.symm
      _ ≤ K + (P'.card + ((Q₁.image f₁).card + (Q₁.image f₂).card) * K) :=
        Nat.add_le_add hle₁ hP'_card
      _ = P'.card + ((Q₁.image f₁).card + 1 + (Q₁.image f₂).card) * K := by ring
      _ ≤ P'.card + ((Q.image f₁).card + (Q.image f₂).card) * K :=
        Nat.add_le_add_left (Nat.mul_le_mul_right K (Nat.add_le_add h_img1_card h_img2_card)) _
  · by_cases h2 : ∃ p ∈ Q, (Q.filter (fun q => f₂ q = f₂ p)).card ≤ K
    · rcases h2 with ⟨p₀, hp₀, hle₂⟩
      let Q₂ := Q.filter (fun q => ¬(f₂ q = f₂ p₀))
      have hQ₂_sub : Q₂ ⊆ Q := Finset.filter_subset _ _
      have h_part : (Q.filter (fun q => f₂ q = f₂ p₀)).card + Q₂.card = Q.card :=
        Finset.card_filter_add_card_filter_not _
      have hp₀_mem : p₀ ∈ Q.filter (fun q => f₂ q = f₂ p₀) :=
        Finset.mem_filter.mpr ⟨hp₀, rfl⟩
      have h_pos : 0 < (Q.filter (fun q => f₂ q = f₂ p₀)).card :=
        Finset.card_pos.mpr ⟨p₀, hp₀_mem⟩
      have hQ₂_lt : Q₂.card < n := by omega
      have h_img2_sub : Q₂.image f₂ ⊆ (Q.image f₂).erase (f₂ p₀) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp hq with ⟨hqQ, hq_ne⟩
        exact Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_image_of_mem f₂ hqQ⟩
      have h_img2_card : (Q₂.image f₂).card + 1 ≤ (Q.image f₂).card := by
        calc
          (Q₂.image f₂).card + 1 ≤ ((Q.image f₂).erase (f₂ p₀)).card + 1 :=
            Nat.add_le_add_right (Finset.card_le_card h_img2_sub) 1
          _ = (Q.image f₂).card :=
            Finset.card_erase_add_one (Finset.mem_image_of_mem f₂ hp₀)
      have h_img1_card : (Q₂.image f₁).card ≤ (Q.image f₁).card :=
        Finset.card_le_card (Finset.image_subset_image hQ₂_sub)
      rcases ih Q₂.card hQ₂_lt Q₂ rfl with ⟨P', hP'_sub, hP'_card, hP'_main⟩
      refine ⟨P', hP'_sub.trans hQ₂_sub, ?_, hP'_main⟩
      calc
        Q.card = (Q.filter (fun q => f₂ q = f₂ p₀)).card + Q₂.card := h_part.symm
        _ ≤ K + (P'.card + ((Q₂.image f₁).card + (Q₂.image f₂).card) * K) :=
          Nat.add_le_add hle₂ hP'_card
        _ = P'.card + ((Q₂.image f₁).card + ((Q₂.image f₂).card + 1)) * K := by ring
        _ ≤ P'.card + ((Q.image f₁).card + (Q.image f₂).card) * K :=
          Nat.add_le_add_left (Nat.mul_le_mul_right K (Nat.add_le_add h_img1_card h_img2_card)) _
    · push Not at h1 h2
      exact ⟨Q, Finset.Subset.refl Q, Nat.le_add_right _ _, h1, h2⟩

/-- Three-Point Hyperbola Curvature Lemma: there cannot be three points `(x₁, y₁)`, `(x₂, y₂)`,
`(x₃, y₃)` on the same hyperbola `x₁ * y₁ = x₂ * y₂ = x₃ * y₃` with `x₁ < x₂ < x₃`, `0 < y₁`,
and `(x₂ - x₁) * (x₃ - x₁) * (y₂ - y₃) < x₁`. -/
lemma not_lt_lt_of_mul_eq_of_cube_lt {x₁ x₂ x₃ y₁ y₂ y₃ : ℕ}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hy₁ : 0 < y₁)
    (hmul₁₂ : x₁ * y₁ = x₂ * y₂) (hmul₁₃ : x₁ * y₁ = x₃ * y₃)
    (hcube : (x₂ - x₁) * (x₃ - x₁) * (y₂ - y₃) < x₁) :
    False := by
  have hx₁_pos : 0 < x₁ := lt_of_le_of_lt (Nat.zero_le _) hcube
  have hy₂_pos : 0 < y₂ := by nlinarith
  have hy₂₁ : y₂ < y₁ := by nlinarith
  have hy₃₂ : y₃ < y₂ := by nlinarith
  let δx := x₂ - x₁
  let δx' := x₃ - x₁
  let δy := y₁ - y₂
  let δy' := y₁ - y₃
  have hδx_pos : 0 < δx := by omega
  have hδx'_pos : 0 < δx' := by omega
  have hy₂₃_pos : 0 < y₂ - y₃ := by omega
  have h_prod_pos : 0 < δx * δx' * (y₂ - y₃) :=
    Nat.mul_pos (Nat.mul_pos hδx_pos hδx'_pos) hy₂₃_pos
  have h_lin₁ : x₁ * δy = y₂ * δx := by
    have hx₂ : x₂ = x₁ + δx := by omega
    have hy₁' : y₁ = y₂ + δy := by omega
    nlinarith
  have h_lin₂ : x₁ * δy' = y₃ * δx' := by
    have hx₃ : x₃ = x₁ + δx' := by omega
    have hy₁' : y₁ = y₃ + δy' := by omega
    nlinarith
  have hy₂_eq : y₃ + (y₂ - y₃) = y₂ := by omega
  have h_id : (δx' * δy) * x₁ = (δx * δy') * x₁ + δx * δx' * (y₂ - y₃) := by
    calc
      (δx' * δy) * x₁ = δx' * (x₁ * δy) := by ring
      _ = δx' * (y₂ * δx) := by rw [h_lin₁]
      _ = δx * δx' * y₂ := by ring
      _ = δx * δx' * (y₃ + (y₂ - y₃)) := by rw [hy₂_eq]
      _ = δx * (y₃ * δx') + δx * δx' * (y₂ - y₃) := by ring
      _ = δx * (x₁ * δy') + δx * δx' * (y₂ - y₃) := by rw [← h_lin₂]
      _ = (δx * δy') * x₁ + δx * δx' * (y₂ - y₃) := by ring
  have h_lt_det : δx * δy' < δx' * δy := by nlinarith
  have h_le_det : δx * δy' + 1 ≤ δx' * δy := by omega
  have hx₁_le : x₁ ≤ δx * δx' * (y₂ - y₃) := by nlinarith
  exact not_lt_of_ge hx₁_le hcube

/-- Universal Off-Diagonal Cubic Product Theorem: for any finite sets `X, Y : Finset ℕ` of
positive integers such that `∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, x₁ ≤ x₂ → y₁ ≤ y₂ →
(x₂ - x₁) * (x₂ - x₁) * (y₂ - y₁) < x₁`, every multiplicative fiber of `X ×ˢ Y` has size at
most `2`, and consequently `X.card * Y.card ≤ (X * Y).card * 2`. -/
theorem card_mul_le_card_mul_mul_two_of_cube_lt (X Y : Finset ℕ)
    (hY_pos : ∀ y ∈ Y, 0 < y)
    (hXY : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      x₁ ≤ x₂ → y₁ ≤ y₂ → (x₂ - x₁) * (x₂ - x₁) * (y₂ - y₁) < x₁) :
    X.card * Y.card ≤ (X * Y).card * 2 := by
  refine card_mul_le_card_mul_of_fiber_le X Y 2 fun z hz => ?_
  let F := (X ×ˢ Y).filter (fun p => p.1 * p.2 = z)
  let S := F.image Prod.fst
  have h_inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ h_fst
    dsimp at h_fst
    subst h_fst
    rcases Finset.mem_filter.mp h₁ with ⟨hxy₁, hmul₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨hxy₂, hmul₂⟩
    rcases Finset.mem_product.mp hxy₁ with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp hxy₂ with ⟨_, hy₂⟩
    have hx₁_pos : 0 < x₁ := lt_of_le_of_lt (Nat.zero_le _) (hXY x₁ hx₁ x₁ hx₁ y₁ hy₁ y₁ hy₁ le_rfl le_rfl)
    have hy_eq : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left hx₁_pos (hmul₁.trans hmul₂.symm)
    subst hy_eq
    rfl
  rw [← Finset.card_image_of_injOn h_inj]
  change S.card ≤ 2
  by_contra h_gt
  have h_ge3 : 3 ≤ S.card := by omega
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  let x₁ := S.min' hS_nonempty
  let x₃ := S.max' hS_nonempty
  have hx₁S : x₁ ∈ S := Finset.min'_mem S hS_nonempty
  have hx₃S : x₃ ∈ S := Finset.max'_mem S hS_nonempty
  let S' := (S.erase x₁).erase x₃
  have hS'_card : 1 ≤ S'.card := by
    have h1 : (S.erase x₁).card = S.card - 1 := Finset.card_erase_of_mem hx₁S
    have h2 : S'.card ≥ (S.erase x₁).card - 1 := Finset.pred_card_le_card_erase
    omega
  rcases Finset.card_pos.mp hS'_card with ⟨x₂, hx₂S'⟩
  have hx₂_ne_x₃ : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₂S').1
  have hx₂_ne_x₁ : x₂ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂S').2).1
  have hx₂S : x₂ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂S').2).2
  have hx₁₂ : x₁ < x₂ := lt_of_le_of_ne (Finset.min'_le S x₂ hx₂S) hx₂_ne_x₁.symm
  have hx₂₃ : x₂ < x₃ := lt_of_le_of_ne (Finset.le_max' S x₂ hx₂S) hx₂_ne_x₃
  rcases Finset.mem_image.mp hx₁S with ⟨⟨x₁', y₁⟩, hp₁, hfst₁⟩
  rcases Finset.mem_image.mp hx₂S with ⟨⟨x₂', y₂⟩, hp₂, hfst₂⟩
  rcases Finset.mem_image.mp hx₃S with ⟨⟨x₃', y₃⟩, hp₃, hfst₃⟩
  dsimp at hfst₁ hfst₂ hfst₃
  rw [hfst₁] at hp₁
  rw [hfst₂] at hp₂
  rw [hfst₃] at hp₃
  rcases Finset.mem_filter.mp hp₁ with ⟨hxy₁, hmul₁⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨hxy₂, hmul₂⟩
  rcases Finset.mem_filter.mp hp₃ with ⟨hxy₃, hmul₃⟩
  rcases Finset.mem_product.mp hxy₁ with ⟨hx₁X, hy₁Y⟩
  rcases Finset.mem_product.mp hxy₂ with ⟨hx₂X, hy₂Y⟩
  rcases Finset.mem_product.mp hxy₃ with ⟨hx₃X, hy₃Y⟩
  have hy₁_pos : 0 < y₁ := hY_pos y₁ hy₁Y
  have hmul₁₂ : x₁ * y₁ = x₂ * y₂ := hmul₁.trans hmul₂.symm
  have hmul₁₃ : x₁ * y₁ = x₃ * y₃ := hmul₁.trans hmul₃.symm
  have hy₃₂ : y₃ ≤ y₂ := by nlinarith
  have h_le_sub : (x₂ - x₁) * (x₃ - x₁) * (y₂ - y₃) ≤ (x₃ - x₁) * (x₃ - x₁) * (y₂ - y₃) := by
    refine Nat.mul_le_mul_right (y₂ - y₃) (Nat.mul_le_mul_right (x₃ - x₁) ?_)
    omega
  have hcube : (x₂ - x₁) * (x₃ - x₁) * (y₂ - y₃) < x₁ :=
    lt_of_le_of_lt h_le_sub (hXY x₁ hx₁X x₃ hx₃X y₃ hy₃Y y₂ hy₂Y (by omega) hy₃₂)
  exact not_lt_lt_of_mul_eq_of_cube_lt hx₁₂ hx₂₃ hy₁_pos hmul₁₂ hmul₁₃ hcube

/-- Universal GCD-Square Identity: for any `x, y, M, d : ℕ`, if `Nat.gcd x M = d` and
`Nat.gcd y M = d`, then `Nat.gcd (x * y) (M * M) = d * d`. -/
theorem gcd_mul_sq_eq_gcd_sq_of_gcd_eq {x y M d : ℕ}
    (hx : Nat.gcd x M = d) (hy : Nat.gcd y M = d) :
    Nat.gcd (x * y) (M * M) = d * d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.gcd_eq_zero_iff.mp hx with ⟨rfl, rfl⟩
    simp
  · have hcop_x : Nat.Coprime (x / d) (M / d) := by
      rw [← hx]
      exact Nat.coprime_div_gcd_div_gcd (hx ▸ hd)
    have hcop_y : Nat.Coprime (y / d) (M / d) := by
      rw [← hy]
      exact Nat.coprime_div_gcd_div_gcd (hy ▸ hd)
    have hcop : Nat.Coprime ((x / d) * (y / d)) ((M / d) * (M / d)) :=
      (hcop_x.mul_left hcop_y).mul_right (hcop_x.mul_left hcop_y)
    have hx_eq : d * (x / d) = x := Nat.mul_div_cancel' (hx ▸ Nat.gcd_dvd_left x M)
    have hy_eq : d * (y / d) = y := Nat.mul_div_cancel' (hy ▸ Nat.gcd_dvd_left y M)
    have hM_eq : d * (M / d) = M := Nat.mul_div_cancel' (hx ▸ Nat.gcd_dvd_right x M)
    have hxy_eq : (d * d) * ((x / d) * (y / d)) = x * y := by
      calc
        (d * d) * ((x / d) * (y / d)) = (d * (x / d)) * (d * (y / d)) := by ring
        _ = x * y := by rw [hx_eq, hy_eq]
    have hMM_eq : (d * d) * ((M / d) * (M / d)) = M * M := by
      calc
        (d * d) * ((M / d) * (M / d)) = (d * (M / d)) * (d * (M / d)) := by ring
        _ = M * M := by rw [hM_eq]
    rw [← hxy_eq, ← hMM_eq, Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]

/-- Universal GCD-Square Product Disjointness: for any `B : Finset ℕ` and any modulus `M : ℕ`,
the diagonal product sets `(B.filter (fun x => Nat.gcd x M = d)) * (B.filter (fun x => Nat.gcd x M = d))`
(`d ∈ B.image (fun x => Nat.gcd x M)`) are pairwise disjoint in `B * B`. -/
theorem sum_card_mul_ge_of_gcd_sq_disjoint (B : Finset ℕ) (M : ℕ) :
    ∑ d ∈ B.image (fun x => Nat.gcd x M),
      ((B.filter (fun x => Nat.gcd x M = d)) *
        (B.filter (fun x => Nat.gcd x M = d))).card ≤ (B * B).card := by
  let S : ℕ → Finset ℕ := fun d =>
    (B.filter (fun x => Nat.gcd x M = d)) * (B.filter (fun x => Nat.gcd x M = d))
  have h_sig : ∀ d, ∀ z ∈ S d, Nat.gcd z (M * M) = d * d := by
    intro d z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact gcd_mul_sq_eq_gcd_sq_of_gcd_eq (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have h_disj : Set.PairwiseDisjoint (B.image (fun x => Nat.gcd x M) : Set ℕ) S := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have h_sq : d₁ * d₁ = d₂ * d₂ := (h_sig d₁ z hz₁).symm.trans (h_sig d₂ z hz₂)
    exact Nat.mul_self_inj.mp h_sq
  have h_sub : (B.image (fun x => Nat.gcd x M)).biUnion S ⊆ B * B := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨d, _, hzd⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzd
  calc
    ∑ d ∈ B.image (fun x => Nat.gcd x M), (S d).card
      = ((B.image (fun x => Nat.gcd x M)).biUnion S).card := (Finset.card_biUnion h_disj).symm
    _ ≤ (B * B).card := Finset.card_le_card h_sub

/-- Two-Point Hyperbola GCD-Difference Inequality: for any `(x₁, y₁)` and `(x₂, y₂)` on the same
hyperbola `x₁ * y₁ = x₂ * y₂` with `x₁ < x₂` and `0 < y₁`, we have
`x₁ ≤ (x₂ - x₁) * Nat.gcd x₁ y₂` (and `0 < x₁ → x₁ ≤ (x₂ - x₁) * Nat.gcd x₁ y₂`). -/
lemma le_sub_mul_gcd_of_mul_eq {x₁ x₂ y₁ y₂ : ℕ}
    (hx : x₁ < x₂) (hy₁ : 0 < y₁) (hmul : x₁ * y₁ = x₂ * y₂) :
    x₁ ≤ (x₂ - x₁) * Nat.gcd x₁ y₂ := by
  rcases Nat.eq_zero_or_pos x₁ with rfl | hx₁_pos
  · exact Nat.zero_le _
  · have h_gcd : x₁ * Nat.gcd y₁ x₂ = Nat.gcd x₁ y₂ * x₂ :=
      mul_gcd_eq_gcd_mul_of_mul_eq y₂ x₂ x₁ y₁ hy₁ (by linarith)
    have hy₂_pos : 0 < y₂ := by nlinarith
    have hg_pos : 0 < Nat.gcd x₁ y₂ := Nat.gcd_pos_of_pos_left y₂ hx₁_pos
    have hg_lt : Nat.gcd x₁ y₂ < Nat.gcd y₁ x₂ := by nlinarith
    have hg_le : Nat.gcd x₁ y₂ + 1 ≤ Nat.gcd y₁ x₂ := by omega
    have hx₂_eq : x₂ = x₁ + (x₂ - x₁) := by omega
    nlinarith

/-- Multiplicative GCD-Difference Injectivity Theorem: for any `X, Y : Finset ℕ` with `∀ y ∈ Y, 0 < y`,
if `∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y, x₁ ≤ x₂ → (x₂ - x₁) * Nat.gcd x₁ y < x₁`, then the multiplication
map is injective on `X ×ˢ Y`, so `(X * Y).card = X.card * Y.card`. -/
theorem card_mul_eq_mul_of_sub_mul_gcd_lt (X Y : Finset ℕ)
    (hY : ∀ y ∈ Y, 0 < y)
    (hXY : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y, x₁ ≤ x₂ → (x₂ - x₁) * Nat.gcd x₁ y < x₁) :
    (X * Y).card = X.card * Y.card := by
  have himg : (X ×ˢ Y).image (fun p => p.1 * p.2) = X * Y := by
    ext z
    simp [Finset.mem_mul, Prod.exists, and_assoc]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (X ×ˢ Y : Finset (ℕ × ℕ)) := by
    intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    dsimp at heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hx₂, hy₂⟩
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · exfalso
      exact not_lt_of_ge (le_sub_mul_gcd_of_mul_eq hlt (hY y₁ hy₁) heq)
        (hXY x₁ hx₁ x₂ hx₂ y₂ hy₂ hlt.le)
    · have hx₁_pos : 0 < x₁ := lt_of_le_of_lt (Nat.zero_le _) (hXY x₁ hx₁ x₁ hx₁ y₁ hy₁ le_rfl)
      have hy_eq : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left hx₁_pos heq
      subst hy_eq
      rfl
    · exfalso
      exact not_lt_of_ge (le_sub_mul_gcd_of_mul_eq hgt (hY y₂ hy₂) heq.symm)
        (hXY x₂ hx₂ x₁ hx₁ y₁ hy₁ hgt.le)
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product]

/-- Auxiliary lemma for the Modular Shifted-Interval Quadratic Product Theorem:
if `x₁ ≤ x₂`, `y₁ ≤ y₂`, `y₁ % M = x₁ % M`, `y₂ % M = x₁ % M`, `x₂ % M = x₁ % M`,
`(x₂ - x₁)^2 * Nat.gcd x₁ M < x₁ * (M * M)`, and `x₁ * x₂ = y₁ * y₂`, then `¬ (x₁ < y₁)`. -/
lemma not_lt_of_mul_eq_of_mod_eq_and_sub_sq_lt {x₁ x₂ y₁ y₂ M : ℕ}
    (_hx_le : x₁ ≤ x₂) (hy_le : y₁ ≤ y₂)
    (hmod₁ : y₁ % M = x₁ % M) (hmod₂ : y₂ % M = x₁ % M) (hmod_x : x₂ % M = x₁ % M)
    (hx_lt : (x₂ - x₁) * (x₂ - x₁) * Nat.gcd x₁ M < x₁ * (M * M))
    (hmul : x₁ * x₂ = y₁ * y₂) :
    ¬ (x₁ < y₁) := by
  intro h_lt
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp at hx_lt
  have hx₁_pos : 0 < x₁ := by nlinarith
  have hy₂_lt : y₂ < x₂ := by nlinarith
  let d₁ := y₁ - x₁
  let d₂ := y₂ - x₁
  have hd₁_eq : y₁ = x₁ + d₁ := by omega
  have hd₂_eq : y₂ = x₁ + d₂ := by omega
  have hd₁_le : d₁ ≤ x₂ - x₁ := by omega
  have hd₂_le : d₂ ≤ x₂ - x₁ := by omega
  have hmul' : x₁ * x₂ = x₁ * (x₁ + d₁ + d₂) + d₁ * d₂ := by
    calc
      x₁ * x₂ = y₁ * y₂ := hmul
      _ = (x₁ + d₁) * (x₁ + d₂) := by rw [hd₁_eq, hd₂_eq]
      _ = x₁ * (x₁ + d₁ + d₂) + d₁ * d₂ := by ring
  have h_sum_lt : x₁ + d₁ + d₂ < x₂ := by nlinarith
  let Δs := x₂ - (x₁ + d₁ + d₂)
  have hΔs_pos : 0 < Δs := by omega
  have hΔs_eq : x₂ = x₁ + d₁ + d₂ + Δs := by omega
  have h_id : d₁ * d₂ = Δs * x₁ := by nlinarith
  have h_dvd_of_mod : ∀ a b : ℕ, a ≤ b → b % M = a % M → M ∣ b - a := by
    intro a b _ hmod
    refine ⟨b / M - a / M, ?_⟩
    rw [Nat.mul_sub]
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    omega
  have hdvd₁ : M ∣ d₁ := h_dvd_of_mod x₁ y₁ (by omega) hmod₁
  have hdvd₂ : M ∣ d₂ := h_dvd_of_mod x₁ y₂ (by omega) hmod₂
  have hdvd_x : M ∣ x₂ - x₁ := h_dvd_of_mod x₁ x₂ (by omega) hmod_x
  have h_sub_eq : x₂ - x₁ = Δs + (d₁ + d₂) := by omega
  rw [h_sub_eq] at hdvd_x
  have hdvd_Δs : M ∣ Δs := (Nat.dvd_add_iff_left (Nat.dvd_add hdvd₁ hdvd₂)).mpr hdvd_x
  have hdvd_prod : M * M ∣ Δs * x₁ := by
    rw [← h_id]
    exact mul_dvd_mul hdvd₁ hdvd₂
  have hdvd_ΔsM : M * M ∣ Δs * M := mul_dvd_mul_right hdvd_Δs M
  have hdvd_gcd : M * M ∣ Δs * Nat.gcd x₁ M := by
    rw [← Nat.gcd_mul_left Δs x₁ M]
    exact Nat.dvd_gcd hdvd_prod hdvd_ΔsM
  have hg_pos : 0 < Nat.gcd x₁ M := Nat.gcd_pos_of_pos_left M hx₁_pos
  have h_le_gcd : M * M ≤ Δs * Nat.gcd x₁ M :=
    Nat.le_of_dvd (Nat.mul_pos hΔs_pos hg_pos) hdvd_gcd
  have h_prod_le : d₁ * d₂ ≤ (x₂ - x₁) * (x₂ - x₁) := Nat.mul_le_mul hd₁_le hd₂_le
  have h_contra : x₁ * (M * M) ≤ (x₂ - x₁) * (x₂ - x₁) * Nat.gcd x₁ M := by
    calc
      x₁ * (M * M) ≤ x₁ * (Δs * Nat.gcd x₁ M) := Nat.mul_le_mul_left x₁ h_le_gcd
      _ = (Δs * x₁) * Nat.gcd x₁ M := by ring
      _ = (d₁ * d₂) * Nat.gcd x₁ M := by rw [← h_id]
      _ ≤ (x₂ - x₁) * (x₂ - x₁) * Nat.gcd x₁ M := Nat.mul_le_mul_right _ h_prod_le
  exact not_lt_of_ge h_contra hx_lt

/-- Modular Shifted-Interval Quadratic Product Theorem: for any `J : Finset ℕ` and `M : ℕ` such that
all elements of `J` lie in the same residue class modulo `M` (`∀ x ∈ J, ∀ y ∈ J, x % M = y % M`) and
`∀ x ∈ J, ∀ y ∈ J, x ≤ y → (y - x) * (y - x) * Nat.gcd x M < x * (M * M)`, every multiplicative
fiber of `J ×ˢ J` has size at most `2`, and consequently `J.card * J.card ≤ (J * J).card * 2`. -/
theorem card_le_card_mul_mul_two_of_mod_eq_and_sub_sq_lt (J : Finset ℕ) (M : ℕ)
    (hmod : ∀ x ∈ J, ∀ y ∈ J, x % M = y % M)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → (y - x) * (y - x) * Nat.gcd x M < x * (M * M)) :
    J.card * J.card ≤ (J * J).card * 2 := by
  refine card_mul_le_card_mul_of_fiber_le J J 2 fun z hz => ?_
  rcases Finset.mem_mul.mp hz with ⟨a, ha, b, hb, rfl⟩
  let F := (J ×ˢ J).filter (fun p => p.1 * p.2 = a * b)
  have h_eq_pair : ∀ x₁ x₂ y₁ y₂ : ℕ, x₁ ∈ J → x₂ ∈ J → y₁ ∈ J → y₂ ∈ J →
      x₁ ≤ x₂ → y₁ ≤ y₂ → x₁ * x₂ = y₁ * y₂ → x₁ = y₁ ∧ x₂ = y₂ := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hx_le hy_le hmul
    have hx_lt := hJ x₁ hx₁ x₂ hx₂ hx_le
    have hy_lt := hJ y₁ hy₁ y₂ hy₂ hy_le
    have hx₁_pos : 0 < x₁ := by nlinarith
    have h_not_lt1 : ¬ (x₁ < y₁) :=
      not_lt_of_mul_eq_of_mod_eq_and_sub_sq_lt hx_le hy_le
        (hmod y₁ hy₁ x₁ hx₁) (hmod y₂ hy₂ x₁ hx₁) (hmod x₂ hx₂ x₁ hx₁) hx_lt hmul
    have h_not_lt2 : ¬ (y₁ < x₁) :=
      not_lt_of_mul_eq_of_mod_eq_and_sub_sq_lt hy_le hx_le
        (hmod x₁ hx₁ y₁ hy₁) (hmod x₂ hx₂ y₁ hy₁) (hmod y₂ hy₂ y₁ hy₁) hy_lt hmul.symm
    have h_eq1 : x₁ = y₁ := by omega
    subst h_eq1
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hx₁_pos hmul⟩
  have h_sub : F ⊆ {(a, b), (b, a)} := by
    intro ⟨x, y⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hxyJ, hmul⟩
    rcases Finset.mem_product.mp hxyJ with ⟨hxJ, hyJ⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases le_total x y with hxy | hyx <;> rcases le_total a b with hab | hba
    · left
      exact h_eq_pair x y a b hxJ hyJ ha hb hxy hab hmul
    · right
      have hmul' : x * y = b * a := by rw [hmul, Nat.mul_comm]
      exact h_eq_pair x y b a hxJ hyJ hb ha hxy hba hmul'
    · right
      have hmul' : y * x = a * b := by rw [Nat.mul_comm, hmul]
      have h := h_eq_pair y x a b hyJ hxJ ha hb hyx hab hmul'
      exact ⟨h.2, h.1⟩
    · left
      have hmul' : y * x = b * a := by rw [Nat.mul_comm y x, hmul, Nat.mul_comm a b]
      have h := h_eq_pair y x b a hyJ hxJ hb ha hyx hba hmul'
      exact ⟨h.2, h.1⟩
  exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)

/-- Canonical Prime-Step GCD Binary Split Theorem: for any `B : Finset ℕ` of positive integers
with `2 ≤ B.card`, there exists a partition `B = B₀ ⊔ B₁` into two nonempty subsets `B₀, B₁` such that:
1. `(B₀ + B₁).card + (B₁ + B₁).card ≤ (B + B).card`,
2. `(B₀ * B₀).card + (B₁ * B₁).card ≤ (B * B).card`, and
3. `(B₀ * B₀).card + (B₀ * B₁).card ≤ (B * B).card`. -/
theorem exists_gcd_binary_split (B : Finset ℕ) (hpos : ∀ b ∈ B, 0 < b) (hB : 2 ≤ B.card) :
    ∃ B₀ B₁ : Finset ℕ,
      B₀ ⊆ B ∧ B₁ ⊆ B ∧ B₀.Nonempty ∧ B₁.Nonempty ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = B ∧
      B₀.card + B₁.card = B.card ∧
      (B₀ + B₁).card + (B₁ + B₁).card ≤ (B + B).card ∧
      (B₀ * B₀).card + (B₁ * B₁).card ≤ (B * B).card ∧
      (B₀ * B₀).card + (B₀ * B₁).card ≤ (B * B).card := by
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let g₀ := B.gcd id
  have hg₀_dvd : ∀ x ∈ B, g₀ ∣ x := fun x hx => Finset.gcd_dvd hx
  let x₀ := B.min' hB_ne
  let y₀ := B.max' hB_ne
  have hx₀B : x₀ ∈ B := Finset.min'_mem B hB_ne
  have hy₀B : y₀ ∈ B := Finset.max'_mem B hB_ne
  have hx₀_pos : 0 < x₀ := hpos x₀ hx₀B
  have hg₀_pos : 0 < g₀ := Nat.pos_of_dvd_of_pos (hg₀_dvd x₀ hx₀B) hx₀_pos
  have hx₀_lt_y₀ : x₀ < y₀ := by
    by_contra h_ge
    have h_eq : x₀ = y₀ := le_antisymm (Finset.min'_le B y₀ hy₀B) (not_lt.mp h_ge)
    have h_sub : B ⊆ {x₀} := by
      intro x hx
      rw [Finset.mem_singleton]
      exact le_antisymm (h_eq ▸ Finset.le_max' B x hx) (Finset.min'_le B x hx)
    have h_card : B.card ≤ 1 := (Finset.card_le_card h_sub).trans (Finset.card_singleton x₀).le
    omega
  have hg₀_le_x₀ : g₀ ≤ x₀ := Nat.le_of_dvd hx₀_pos (hg₀_dvd x₀ hx₀B)
  have hg₀_lt_y₀ : g₀ < y₀ := lt_of_le_of_lt hg₀_le_x₀ hx₀_lt_y₀
  have hy₀_eq : g₀ * (y₀ / g₀) = y₀ := Nat.mul_div_cancel' (hg₀_dvd y₀ hy₀B)
  have hq_gt1 : 1 < y₀ / g₀ := by nlinarith
  let p := (y₀ / g₀).minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp_dvd : p ∣ y₀ / g₀ := Nat.minFac_dvd (y₀ / g₀)
  let d₁ := g₀ * p
  have hd₁_dvd_y₀ : d₁ ∣ y₀ := by
    rw [← hy₀_eq]
    exact mul_dvd_mul_left g₀ hp_dvd
  let B₀ := B.filter (fun x => ¬(d₁ ∣ x))
  let B₁ := B.filter (fun x => d₁ ∣ x)
  have hB₀_sub : B₀ ⊆ B := Finset.filter_subset _ _
  have hB₁_sub : B₁ ⊆ B := Finset.filter_subset _ _
  have hB₁_ne : B₁.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀B, hd₁_dvd_y₀⟩⟩
  have hB₀_ne : B₀.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h_empty
    have hd₁_dvd_all : ∀ x ∈ B, d₁ ∣ x := fun x hx => not_not.mp (h_empty hx)
    have hd₁_dvd_g₀ : d₁ ∣ g₀ := Finset.dvd_gcd hd₁_dvd_all
    have hd₁_le_g₀ : g₀ * p ≤ g₀ := Nat.le_of_dvd hg₀_pos hd₁_dvd_g₀
    nlinarith
  have h_disj : Disjoint B₀ B₁ :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ => h₁ h₂
  have h_union : B₀ ∪ B₁ = B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, B₀, B₁]
    tauto
  have h_card : B₀.card + B₁.card = B.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have h_gcd_B₀ : ∀ x ∈ B₀, Nat.gcd x d₁ = g₀ := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, hndvd⟩
    have hx_eq : g₀ * (x / g₀) = x := Nat.mul_div_cancel' (hg₀_dvd x hxB)
    have hnp : ¬(p ∣ x / g₀) := by
      intro hp_x
      apply hndvd
      rw [← hx_eq]
      exact mul_dvd_mul_left g₀ hp_x
    have hcop : Nat.Coprime (x / g₀) p := (hp_prime.coprime_iff_not_dvd.mpr hnp).symm
    calc
      Nat.gcd x d₁ = Nat.gcd (g₀ * (x / g₀)) (g₀ * p) := by rw [hx_eq]
      _ = g₀ * Nat.gcd (x / g₀) p := Nat.gcd_mul_left g₀ (x / g₀) p
      _ = g₀ * 1 := by rw [hcop.gcd_eq_one]
      _ = g₀ := Nat.mul_one g₀
  have h_add_disj : Disjoint (B₀ + B₁) (B₁ + B₁) := by
    refine Finset.disjoint_left.mpr fun z hz₀₁ hz₁₁ => ?_
    rcases Finset.mem_add.mp hz₀₁ with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_add.mp hz₁₁ with ⟨y₁, hy₁, y₂, hy₂, h_eq⟩
    have hx_ndvd : ¬(d₁ ∣ x) := (Finset.mem_filter.mp hx).2
    have hy_dvd : d₁ ∣ y := (Finset.mem_filter.mp hy).2
    have hy₁_dvd : d₁ ∣ y₁ := (Finset.mem_filter.mp hy₁).2
    have hy₂_dvd : d₁ ∣ y₂ := (Finset.mem_filter.mp hy₂).2
    have hz_dvd : d₁ ∣ x + y := h_eq ▸ Nat.dvd_add hy₁_dvd hy₂_dvd
    exact hx_ndvd ((Nat.dvd_add_iff_left hy_dvd).mpr hz_dvd)
  have h_add_sub : (B₀ + B₁) ∪ (B₁ + B₁) ⊆ B + B :=
    Finset.union_subset (Finset.add_subset_add hB₀_sub hB₁_sub) (Finset.add_subset_add hB₁_sub hB₁_sub)
  have h_add_card : (B₀ + B₁).card + (B₁ + B₁).card ≤ (B + B).card := by
    rw [← Finset.card_union_of_disjoint h_add_disj]
    exact Finset.card_le_card h_add_sub
  have h_mul₀₀_gcd : ∀ z ∈ B₀ * B₀, Nat.gcd z (d₁ * d₁) = g₀ * g₀ := by
    intro z hz
    rcases Finset.mem_mul.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    exact gcd_mul_sq_eq_gcd_sq_of_gcd_eq (h_gcd_B₀ x₁ hx₁) (h_gcd_B₀ x₂ hx₂)
  have h_mul_not_mem : ∀ z ∈ B₀ * B₀, ¬(g₀ * d₁ ∣ z) := by
    intro z hz hdvd_z
    have hdvd_d₁ : g₀ * d₁ ∣ d₁ * d₁ := mul_dvd_mul_right ( dvd_mul_right g₀ p ) d₁
    have hdvd_gcd : g₀ * d₁ ∣ Nat.gcd z (d₁ * d₁) := Nat.dvd_gcd hdvd_z hdvd_d₁
    rw [h_mul₀₀_gcd z hz] at hdvd_gcd
    have h_le : g₀ * (g₀ * p) ≤ g₀ * g₀ :=
      Nat.le_of_dvd (Nat.mul_pos hg₀_pos hg₀_pos) hdvd_gcd
    nlinarith
  have h_mul₁₁_disj : Disjoint (B₀ * B₀) (B₁ * B₁) := by
    refine Finset.disjoint_left.mpr fun z hz₀₀ hz₁₁ => ?_
    rcases Finset.mem_mul.mp hz₁₁ with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    have hy₁_dvd : g₀ ∣ y₁ := hg₀_dvd y₁ (hB₁_sub hy₁)
    have hy₂_dvd : d₁ ∣ y₂ := (Finset.mem_filter.mp hy₂).2
    exact h_mul_not_mem (y₁ * y₂) hz₀₀ (mul_dvd_mul hy₁_dvd hy₂_dvd)
  have h_mul₀₁_disj : Disjoint (B₀ * B₀) (B₀ * B₁) := by
    refine Finset.disjoint_left.mpr fun z hz₀₀ hz₀₁ => ?_
    rcases Finset.mem_mul.mp hz₀₁ with ⟨x, hx, y, hy, rfl⟩
    have hx_dvd : g₀ ∣ x := hg₀_dvd x (hB₀_sub hx)
    have hy_dvd : d₁ ∣ y := (Finset.mem_filter.mp hy).2
    exact h_mul_not_mem (x * y) hz₀₀ (mul_dvd_mul hx_dvd hy_dvd)
  have h_mul₁₁_card : (B₀ * B₀).card + (B₁ * B₁).card ≤ (B * B).card := by
    rw [← Finset.card_union_of_disjoint h_mul₁₁_disj]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.mul_subset_mul hB₀_sub hB₀_sub) (Finset.mul_subset_mul hB₁_sub hB₁_sub))
  have h_mul₀₁_card : (B₀ * B₀).card + (B₀ * B₁).card ≤ (B * B).card := by
    rw [← Finset.card_union_of_disjoint h_mul₀₁_disj]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.mul_subset_mul hB₀_sub hB₀_sub) (Finset.mul_subset_mul hB₀_sub hB₁_sub))
  exact ⟨B₀, B₁, hB₀_sub, hB₁_sub, hB₀_ne, hB₁_ne, h_disj, h_union, h_card,
    h_add_card, h_mul₁₁_card, h_mul₀₁_card⟩

/-- Modular Three-Point Hyperbola Curvature Lemma: there cannot be three points `(x₁, y₁)`, `(x₂, y₂)`,
`(x₃, y₃)` on the same hyperbola `x₁ * y₁ = x₂ * y₂ = x₃ * y₃` with `x₁ < x₂ < x₃`, `0 < y₁`,
`x₁ ≡ x₂ ≡ x₃ (mod M)`, `y₁ ≡ y₂ ≡ y₃ (mod M)`, and
`(x₂ - x₁) * (x₃ - x₁) * (y₂ - y₃) * Nat.gcd x₁ M < x₁ * (M * M * M)`. -/
lemma not_lt_lt_of_mul_eq_of_mod_eq_and_cube_lt {x₁ x₂ x₃ y₁ y₂ y₃ M : ℕ}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hy₁ : 0 < y₁)
    (hmod_x₂ : x₂ % M = x₁ % M) (hmod_x₃ : x₃ % M = x₁ % M)
    (hmod_y₂ : y₂ % M = y₁ % M) (hmod_y₃ : y₃ % M = y₁ % M)
    (hmul₁₂ : x₁ * y₁ = x₂ * y₂) (hmul₁₃ : x₁ * y₁ = x₃ * y₃)
    (hcube : (x₂ - x₁) * (x₃ - x₁) * (y₂ - y₃) * Nat.gcd x₁ M < x₁ * (M * M * M)) :
    False := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp at hcube
  have hx₁_pos : 0 < x₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hcube)
  have hy₂_pos : 0 < y₂ := by nlinarith
  have hy₂₁ : y₂ < y₁ := by nlinarith
  have hy₃₂ : y₃ < y₂ := by nlinarith
  let δx := x₂ - x₁
  let δx' := x₃ - x₁
  let δy := y₁ - y₂
  let δy' := y₁ - y₃
  have h_lin₁ : x₁ * δy = y₂ * δx := by
    dsimp [δx, δy]
    rw [Nat.mul_sub, Nat.mul_sub, hmul₁₂, mul_comm y₂ x₂, mul_comm y₂ x₁]
  have h_lin₂ : x₁ * δy' = y₃ * δx' := by
    dsimp [δx', δy']
    rw [Nat.mul_sub, Nat.mul_sub, hmul₁₃, mul_comm y₃ x₃, mul_comm y₃ x₁]
  have hy₂_eq : y₃ + (y₂ - y₃) = y₂ := by omega
  have h_id : (δx' * δy) * x₁ = (δx * δy') * x₁ + δx * δx' * (y₂ - y₃) := by
    calc
      (δx' * δy) * x₁ = δx' * (x₁ * δy) := by ring
      _ = δx' * (y₂ * δx) := by rw [h_lin₁]
      _ = δx * δx' * y₂ := by ring
      _ = δx * δx' * (y₃ + (y₂ - y₃)) := by rw [hy₂_eq]
      _ = δx * (y₃ * δx') + δx * δx' * (y₂ - y₃) := by ring
      _ = δx * (x₁ * δy') + δx * δx' * (y₂ - y₃) := by rw [← h_lin₂]
      _ = (δx * δy') * x₁ + δx * δx' * (y₂ - y₃) := by ring
  have h_lt_det : δx * δy' < δx' * δy := by
    have hδx_pos : 0 < δx := by omega
    have hδx'_pos : 0 < δx' := by omega
    have hy₂₃_pos : 0 < y₂ - y₃ := by omega
    have h_prod_pos : 0 < δx * δx' * (y₂ - y₃) :=
      Nat.mul_pos (Nat.mul_pos hδx_pos hδx'_pos) hy₂₃_pos
    have h_lt_mul : (δx * δy') * x₁ < (δx' * δy) * x₁ := by omega
    exact Nat.lt_of_mul_lt_mul_right h_lt_mul
  let D := δx' * δy - δx * δy'
  have hD_pos : 0 < D := by omega
  have h_id_D : D * x₁ = δx * δx' * (y₂ - y₃) := by
    rw [Nat.sub_mul]
    omega
  have h_dvd_of_mod : ∀ a b : ℕ, a ≤ b → b % M = a % M → M ∣ b - a := by
    intro a b _ hmod
    refine ⟨b / M - a / M, ?_⟩
    rw [Nat.mul_sub]
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    omega
  have hdvd_δx : M ∣ δx := h_dvd_of_mod x₁ x₂ (by omega) hmod_x₂
  have hdvd_δx' : M ∣ δx' := h_dvd_of_mod x₁ x₃ (by omega) hmod_x₃
  have hdvd_δy : M ∣ δy := h_dvd_of_mod y₂ y₁ (by omega) hmod_y₂.symm
  have hdvd_δy' : M ∣ δy' := h_dvd_of_mod y₃ y₁ (by omega) hmod_y₃.symm
  have hdvd_y₂₃ : M ∣ y₂ - y₃ := h_dvd_of_mod y₃ y₂ (by omega) (hmod_y₂.trans hmod_y₃.symm)
  have hdvd_D : M * M ∣ D :=
    Nat.dvd_sub (mul_dvd_mul hdvd_δx' hdvd_δy) (mul_dvd_mul hdvd_δx hdvd_δy')
  have hdvd_DM : M * M * M ∣ D * M := mul_dvd_mul_right hdvd_D M
  have hdvd_Dx₁ : M * M * M ∣ D * x₁ := by
    rw [h_id_D]
    exact mul_dvd_mul (mul_dvd_mul hdvd_δx hdvd_δx') hdvd_y₂₃
  have hdvd_gcd : M * M * M ∣ D * Nat.gcd x₁ M := by
    rw [← Nat.gcd_mul_left D x₁ M]
    exact Nat.dvd_gcd hdvd_Dx₁ hdvd_DM
  have hg_pos : 0 < Nat.gcd x₁ M := Nat.gcd_pos_of_pos_left M hx₁_pos
  have h_le_gcd : M * M * M ≤ D * Nat.gcd x₁ M :=
    Nat.le_of_dvd (Nat.mul_pos hD_pos hg_pos) hdvd_gcd
  have h_contra : x₁ * (M * M * M) ≤ (x₂ - x₁) * (x₃ - x₁) * (y₂ - y₃) * Nat.gcd x₁ M := by
    calc
      x₁ * (M * M * M) ≤ x₁ * (D * Nat.gcd x₁ M) := Nat.mul_le_mul_left x₁ h_le_gcd
      _ = (D * x₁) * Nat.gcd x₁ M := by ring
      _ = (x₂ - x₁) * (x₃ - x₁) * (y₂ - y₃) * Nat.gcd x₁ M := by rw [h_id_D]
  exact not_lt_of_ge h_contra hcube

/-- Modular Off-Diagonal Cubic Product Theorem: for any finite sets `X, Y : Finset ℕ` of positive
integers and modulus `M : ℕ` such that `X` lies in a single residue class modulo `M`, `Y` lies in a
single residue class modulo `M`, and `∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, x₁ ≤ x₂ → y₁ ≤ y₂ →
(x₂ - x₁) * (x₂ - x₁) * (y₂ - y₁) * Nat.gcd x₁ M < x₁ * (M * M * M)`, every multiplicative fiber of
`X ×ˢ Y` has size at most `2`, and consequently `X.card * Y.card ≤ (X * Y).card * 2`. -/
theorem card_mul_le_card_mul_mul_two_of_mod_eq_and_cube_lt (X Y : Finset ℕ) (M : ℕ)
    (hY_pos : ∀ y ∈ Y, 0 < y)
    (hmod_X : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ % M = x₂ % M)
    (hmod_Y : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ % M = y₂ % M)
    (hXY : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      x₁ ≤ x₂ → y₁ ≤ y₂ → (x₂ - x₁) * (x₂ - x₁) * (y₂ - y₁) * Nat.gcd x₁ M < x₁ * (M * M * M)) :
    X.card * Y.card ≤ (X * Y).card * 2 := by
  refine card_mul_le_card_mul_of_fiber_le X Y 2 fun z hz => ?_
  let F := (X ×ˢ Y).filter (fun p => p.1 * p.2 = z)
  let S := F.image Prod.fst
  have h_inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ h_fst
    dsimp at h_fst
    subst h_fst
    rcases Finset.mem_filter.mp h₁ with ⟨hxy₁, hmul₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨hxy₂, hmul₂⟩
    rcases Finset.mem_product.mp hxy₁ with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp hxy₂ with ⟨_, hy₂⟩
    have hlt := hXY x₁ hx₁ x₁ hx₁ y₁ hy₁ y₁ hy₁ le_rfl le_rfl
    have hx₁_pos : 0 < x₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
    have hy_eq : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left hx₁_pos (hmul₁.trans hmul₂.symm)
    subst hy_eq
    rfl
  rw [← Finset.card_image_of_injOn h_inj]
  change S.card ≤ 2
  by_contra h_gt
  have h_ge3 : 3 ≤ S.card := by omega
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  let x₁ := S.min' hS_nonempty
  let x₃ := S.max' hS_nonempty
  have hx₁S : x₁ ∈ S := Finset.min'_mem S hS_nonempty
  have hx₃S : x₃ ∈ S := Finset.max'_mem S hS_nonempty
  let S' := (S.erase x₁).erase x₃
  have hS'_card : 1 ≤ S'.card := by
    have h1 : (S.erase x₁).card = S.card - 1 := Finset.card_erase_of_mem hx₁S
    have h2 : S'.card ≥ (S.erase x₁).card - 1 := Finset.pred_card_le_card_erase
    omega
  rcases Finset.card_pos.mp hS'_card with ⟨x₂, hx₂S'⟩
  have hx₂_ne_x₃ : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₂S').1
  have hx₂_ne_x₁ : x₂ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂S').2).1
  have hx₂S : x₂ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂S').2).2
  have hx₁₂ : x₁ < x₂ := lt_of_le_of_ne (Finset.min'_le S x₂ hx₂S) hx₂_ne_x₁.symm
  have hx₂₃ : x₂ < x₃ := lt_of_le_of_ne (Finset.le_max' S x₂ hx₂S) hx₂_ne_x₃
  rcases Finset.mem_image.mp hx₁S with ⟨⟨x₁', y₁⟩, hp₁, hfst₁⟩
  rcases Finset.mem_image.mp hx₂S with ⟨⟨x₂', y₂⟩, hp₂, hfst₂⟩
  rcases Finset.mem_image.mp hx₃S with ⟨⟨x₃', y₃⟩, hp₃, hfst₃⟩
  dsimp at hfst₁ hfst₂ hfst₃
  rw [hfst₁] at hp₁
  rw [hfst₂] at hp₂
  rw [hfst₃] at hp₃
  rcases Finset.mem_filter.mp hp₁ with ⟨hxy₁, hmul₁⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨hxy₂, hmul₂⟩
  rcases Finset.mem_filter.mp hp₃ with ⟨hxy₃, hmul₃⟩
  rcases Finset.mem_product.mp hxy₁ with ⟨hx₁X, hy₁Y⟩
  rcases Finset.mem_product.mp hxy₂ with ⟨hx₂X, hy₂Y⟩
  rcases Finset.mem_product.mp hxy₃ with ⟨hx₃X, hy₃Y⟩
  have hy₁_pos : 0 < y₁ := hY_pos y₁ hy₁Y
  have hmul₁₂ : x₁ * y₁ = x₂ * y₂ := hmul₁.trans hmul₂.symm
  have hmul₁₃ : x₁ * y₁ = x₃ * y₃ := hmul₁.trans hmul₃.symm
  have hy₃₂ : y₃ ≤ y₂ := by nlinarith
  have h_le_sub : (x₂ - x₁) * (x₃ - x₁) * (y₂ - y₃) * Nat.gcd x₁ M ≤
      (x₃ - x₁) * (x₃ - x₁) * (y₂ - y₃) * Nat.gcd x₁ M := by
    refine Nat.mul_le_mul_right (Nat.gcd x₁ M)
      (Nat.mul_le_mul_right (y₂ - y₃) (Nat.mul_le_mul_right (x₃ - x₁) ?_))
    omega
  have hcube : (x₂ - x₁) * (x₃ - x₁) * (y₂ - y₃) * Nat.gcd x₁ M < x₁ * (M * M * M) :=
    lt_of_le_of_lt h_le_sub (hXY x₁ hx₁X x₃ hx₃X y₃ hy₃Y y₂ hy₂Y (by omega) hy₃₂)
  exact not_lt_lt_of_mul_eq_of_mod_eq_and_cube_lt hx₁₂ hx₂₃ hy₁_pos
    (hmod_X x₂ hx₂X x₁ hx₁X) (hmod_X x₃ hx₃X x₁ hx₁X)
    (hmod_Y y₂ hy₂Y y₁ hy₁Y) (hmod_Y y₃ hy₃Y y₁ hy₁Y)
    hmul₁₂ hmul₁₃ hcube

/-- Prime-free smooth-part coprimality lemma: for any `x, a, m : ℕ` with `0 < x` and `x < 2 ^ m`,
the quotient `x / Nat.gcd x (a ^ m)` is coprime to `a ^ m` (and to `a`). -/
lemma coprime_div_gcd_pow_of_lt_two_pow {x a m : ℕ} (hx_pos : 0 < x) (hx_lt : x < 2 ^ m) :
    Nat.Coprime (x / Nat.gcd x (a ^ m)) (a ^ m) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp at hx_lt
      omega
    · rw [zero_pow hm_pos.ne', Nat.gcd_zero_right, Nat.div_self hx_pos]
      exact Nat.coprime_one_left _
  have h_cop_a : Nat.Coprime (x / Nat.gcd x (a ^ m)) a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra h_ne1
    let g := Nat.gcd (x / Nat.gcd x (a ^ m)) a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ ha_pos
    have hg_ge2 : 2 ≤ g := by omega
    have h_step : ∀ k ≤ m, 2 ^ k ≤ Nat.gcd x (a ^ k) := by
      intro k hk
      induction' k with k ih
      · simp
      · have hk_le : k ≤ m := Nat.le_of_succ_le hk
        have ih_k := ih hk_le
        let d_k := Nat.gcd x (a ^ k)
        let d_m := Nat.gcd x (a ^ m)
        have hd_k_pos : 0 < d_k := Nat.gcd_pos_of_pos_left _ hx_pos
        have hd_k_dvd_d_m : d_k ∣ d_m :=
          Nat.dvd_gcd (Nat.gcd_dvd_left x (a ^ k))
            (dvd_trans (Nat.gcd_dvd_right x (a ^ k)) (pow_dvd_pow a hk_le))
        have hu_m_dvd_u_k : x / d_m ∣ x / d_k := by
          rcases hd_k_dvd_d_m with ⟨c, hc⟩
          have hx_m : d_m * (x / d_m) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x (a ^ m))
          have hx_k : d_k * (x / d_k) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x (a ^ k))
          refine ⟨c, ?_⟩
          apply Nat.eq_of_mul_eq_mul_left hd_k_pos
          calc
            d_k * (x / d_k) = x := hx_k
            _ = d_m * (x / d_m) := hx_m.symm
            _ = (d_k * c) * (x / d_m) := by rw [hc]
            _ = d_k * (x / d_m * c) := by ring
        have hg_dvd_uk : g ∣ x / d_k := dvd_trans (Nat.gcd_dvd_left _ a) hu_m_dvd_u_k
        have hg_dvd_a : g ∣ a := Nat.gcd_dvd_right _ a
        have hg_dvd_mul : d_k * g ∣ Nat.gcd x (a ^ (k + 1)) := by
          have h1 : d_k * g ∣ d_k * (x / d_k) := mul_dvd_mul_left d_k hg_dvd_uk
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x (a ^ k))] at h1
          have h2 : d_k * g ∣ a ^ k * a := mul_dvd_mul (Nat.gcd_dvd_right x (a ^ k)) hg_dvd_a
          rw [← pow_succ] at h2
          exact Nat.dvd_gcd h1 h2
        have h_le : d_k * 2 ≤ Nat.gcd x (a ^ (k + 1)) := by
          calc
            d_k * 2 ≤ d_k * g := Nat.mul_le_mul_left d_k hg_ge2
            _ ≤ Nat.gcd x (a ^ (k + 1)) :=
              Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx_pos) hg_dvd_mul
        calc
          2 ^ (k + 1) = 2 ^ k * 2 := by ring
          _ ≤ d_k * 2 := Nat.mul_le_mul_right 2 ih_k
          _ ≤ Nat.gcd x (a ^ (k + 1)) := h_le
    have h_m : 2 ^ m ≤ Nat.gcd x (a ^ m) := h_step m le_rfl
    have h_le_x : Nat.gcd x (a ^ m) ≤ x := Nat.le_of_dvd hx_pos (Nat.gcd_dvd_left x (a ^ m))
    omega
  exact h_cop_a.pow_right m

/-- Exact Multiplicative Homomorphism of Smooth GCDs: for any `x, y, M : ℕ` such that
`Nat.Coprime (x / Nat.gcd x M) M` and `Nat.Coprime (y / Nat.gcd y M) M`, we have
`Nat.gcd (x * y) (M * M) = Nat.gcd x M * Nat.gcd y M`. -/
theorem gcd_mul_sq_eq_gcd_mul_gcd_of_coprime_div {x y M : ℕ}
    (hx : Nat.Coprime (x / Nat.gcd x M) M) (hy : Nat.Coprime (y / Nat.gcd y M) M) :
    Nat.gcd (x * y) (M * M) = Nat.gcd x M * Nat.gcd y M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp
  let d_x := Nat.gcd x M
  let d_y := Nat.gcd y M
  let u_x := x / d_x
  let u_y := y / d_y
  let m_x := M / d_x
  let m_y := M / d_y
  have hx_eq : d_x * u_x = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x M)
  have hy_eq : d_y * u_y = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y M)
  have hMx_eq : d_x * m_x = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right x M)
  have hMy_eq : d_y * m_y = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right y M)
  have hxy_eq : x * y = (d_x * d_y) * (u_x * u_y) := by
    calc
      x * y = (d_x * u_x) * (d_y * u_y) := by rw [hx_eq, hy_eq]
      _ = (d_x * d_y) * (u_x * u_y) := by ring
  have hMM_eq : M * M = (d_x * d_y) * (m_x * m_y) := by
    calc
      M * M = (d_x * m_x) * (d_y * m_y) := by rw [hMx_eq, hMy_eq]
      _ = (d_x * d_y) * (m_x * m_y) := by ring
  have h_cop_MM : Nat.Coprime (u_x * u_y) (M * M) :=
    (hx.mul_left hy).mul_right (hx.mul_left hy)
  have h_dvd_MM : m_x * m_y ∣ M * M :=
    mul_dvd_mul (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x M))
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right y M))
  have h_cop_mm : Nat.Coprime (u_x * u_y) (m_x * m_y) :=
    h_cop_MM.coprime_dvd_right h_dvd_MM
  rw [hxy_eq, hMM_eq, Nat.gcd_mul_left, h_cop_mm.gcd_eq_one, Nat.mul_one]

/-- Cross-level smooth GCD product disjointness: for any `B : Finset ℕ` with `∀ y ∈ B, 0 < y ∧ y < 2 ^ m`
and any anchor divisor `d₀ > 0`, the cross-product sets
`{x ∈ B : gcd(x, a^m) = d} * {y ∈ B : gcd(y, a^m) = d₀}` (`d ∈ B.image (fun x => gcd(x, a^m))`)
are pairwise disjoint subsets of `B * B`. -/
theorem sum_card_mul_ge_of_gcd_pow_mode (B : Finset ℕ) (a m d₀ : ℕ) (hd₀ : 0 < d₀)
    (hB : ∀ y ∈ B, 0 < y ∧ y < 2 ^ m) :
    ∑ d ∈ B.image (fun x => Nat.gcd x (a ^ m)),
      ((B.filter (fun x => Nat.gcd x (a ^ m) = d)) *
        (B.filter (fun y => Nat.gcd y (a ^ m) = d₀))).card ≤ (B * B).card := by
  have h_sub : (B.filter (fun y => Nat.gcd y (a ^ m) = d₀)) ⊆ B := Finset.filter_subset _ _
  have h_le : (B * (B.filter (fun y => Nat.gcd y (a ^ m) = d₀))).card ≤ (B * B).card :=
    Finset.card_le_card (Finset.mul_subset_mul (Finset.Subset.refl B) h_sub)
  refine le_trans (sum_card_mul_ge_of_coprime_div B
    (B.filter (fun y => Nat.gcd y (a ^ m) = d₀)) (a ^ m) d₀ hd₀ ?_) h_le
  intro y hy
  rcases Finset.mem_filter.mp hy with ⟨hyB, rfl⟩
  exact ⟨Nat.gcd_dvd_left y (a ^ m),
    coprime_div_gcd_pow_of_lt_two_pow (hB y hyB).1 (hB y hyB).2⟩

/-- Partition of a finite set `X : Finset ℕ` into residue classes modulo `M > 0`. -/
lemma sum_card_filter_mod_eq (X : Finset ℕ) (M : ℕ) (hM : 0 < M) :
    ∑ c ∈ Finset.range M, (X.filter (fun x => x % M = c)).card = X.card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨x % M, Nat.mod_lt x hM, hx, rfl⟩⟩
  · intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    exact (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2

/-- Universal Modular Slice Additive Disjointness: if every `y ∈ Y` lies in a single residue class
`c₀ % M` modulo `M`, then the sumsets `{x ∈ X : x % M = c} + Y` (`c < M`) are pairwise disjoint
subsets of `X + Y`. -/
theorem sum_card_add_ge_of_mod_eq_right (X Y : Finset ℕ) (M c₀ : ℕ)
    (hY : ∀ y ∈ Y, y % M = c₀ % M) :
    ∑ c ∈ Finset.range M,
      ((X.filter (fun x => x % M = c)) + Y).card ≤ (X + Y).card := by
  let S : ℕ → Finset ℕ := fun c => (X.filter (fun x => x % M = c)) + Y
  have h_sig : ∀ c ∈ Finset.range M, ∀ z ∈ S c, z % M = (c + c₀ % M) % M := by
    intro c _ z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hxc : x % M = c := (Finset.mem_filter.mp hx).2
    have hyc : y % M = c₀ % M := hY y hy
    rw [Nat.add_mod, hxc, hyc]
  have h_disj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) S := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have h_mod : (c₁ + c₀ % M) % M = (c₂ + c₀ % M) % M :=
      (h_sig c₁ hc₁ z hz₁).symm.trans (h_sig c₂ hc₂ z hz₂)
    have hc₁_lt : c₁ < M := Finset.mem_range.mp (Finset.mem_coe.mp hc₁)
    have hc₂_lt : c₂ < M := Finset.mem_range.mp (Finset.mem_coe.mp hc₂)
    rcases le_total c₁ c₂ with hle | hle
    · have h_dvd : M ∣ c₂ - c₁ := by
        have h₁ := Nat.div_add_mod (c₁ + c₀ % M) M
        have h₂ := Nat.div_add_mod (c₂ + c₀ % M) M
        refine ⟨(c₂ + c₀ % M) / M - (c₁ + c₀ % M) / M, ?_⟩
        rw [Nat.mul_sub]
        omega
      have h_zero : c₂ - c₁ = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd (by omega)
      omega
    · have h_dvd : M ∣ c₁ - c₂ := by
        have h₁ := Nat.div_add_mod (c₁ + c₀ % M) M
        have h₂ := Nat.div_add_mod (c₂ + c₀ % M) M
        refine ⟨(c₁ + c₀ % M) / M - (c₂ + c₀ % M) / M, ?_⟩
        rw [Nat.mul_sub]
        omega
      have h_zero : c₁ - c₂ = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd (by omega)
      omega
  have h_sub : (Finset.range M).biUnion S ⊆ X + Y := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.Subset.refl Y) hzc
  calc
    ∑ c ∈ Finset.range M, (S c).card
      = ((Finset.range M).biUnion S).card := (Finset.card_biUnion h_disj).symm
    _ ≤ (X + Y).card := Finset.card_le_card h_sub

/-- Universal Modular Slice Multiplicative Disjointness: if `Nat.Coprime c₀ M` and every `y ∈ Y`
lies in the residue class `c₀ % M` modulo `M`, then the product sets
`{x ∈ X : x % M = c} * Y` (`c < M`) are pairwise disjoint subsets of `X * Y`. -/
theorem sum_card_mul_ge_of_mod_eq_right (X Y : Finset ℕ) (M c₀ : ℕ)
    (hcop : Nat.Coprime c₀ M)
    (hY : ∀ y ∈ Y, y % M = c₀ % M) :
    ∑ c ∈ Finset.range M,
      ((X.filter (fun x => x % M = c)) * Y).card ≤ (X * Y).card := by
  let S : ℕ → Finset ℕ := fun c => (X.filter (fun x => x % M = c)) * Y
  have h_sig : ∀ c ∈ Finset.range M, ∀ z ∈ S c, z % M = (c * c₀) % M := by
    intro c hc z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hxc : x % M = c := (Finset.mem_filter.mp hx).2
    have hyc : y % M = c₀ % M := hY y hy
    have hc_mod : c % M = c := Nat.mod_eq_of_lt (Finset.mem_range.mp hc)
    calc
      (x * y) % M = ((x % M) * (y % M)) % M := Nat.mul_mod x y M
      _ = ((c % M) * (c₀ % M)) % M := by rw [hxc, hyc, hc_mod]
      _ = (c * c₀) % M := (Nat.mul_mod c c₀ M).symm
  have h_disj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) S := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have h_mod : (c₁ * c₀) % M = (c₂ * c₀) % M :=
      (h_sig c₁ hc₁ z hz₁).symm.trans (h_sig c₂ hc₂ z hz₂)
    have hc₁_lt : c₁ < M := Finset.mem_range.mp (Finset.mem_coe.mp hc₁)
    have hc₂_lt : c₂ < M := Finset.mem_range.mp (Finset.mem_coe.mp hc₂)
    rcases le_total c₁ c₂ with hle | hle
    · have h_sub_mul : (c₂ - c₁) * c₀ = c₂ * c₀ - c₁ * c₀ := Nat.sub_mul c₂ c₁ c₀
      have h_dvd_prod : M ∣ (c₂ - c₁) * c₀ := by
        have h₁ := Nat.div_add_mod (c₁ * c₀) M
        have h₂ := Nat.div_add_mod (c₂ * c₀) M
        have h_le_mul : c₁ * c₀ ≤ c₂ * c₀ := Nat.mul_le_mul_right c₀ hle
        refine ⟨c₂ * c₀ / M - c₁ * c₀ / M, ?_⟩
        rw [h_sub_mul, Nat.mul_sub]
        omega
      have h_dvd : M ∣ c₂ - c₁ := hcop.symm.dvd_of_dvd_mul_right h_dvd_prod
      have h_zero : c₂ - c₁ = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd (by omega)
      omega
    · have h_sub_mul : (c₁ - c₂) * c₀ = c₁ * c₀ - c₂ * c₀ := Nat.sub_mul c₁ c₂ c₀
      have h_dvd_prod : M ∣ (c₁ - c₂) * c₀ := by
        have h₁ := Nat.div_add_mod (c₁ * c₀) M
        have h₂ := Nat.div_add_mod (c₂ * c₀) M
        have h_le_mul : c₂ * c₀ ≤ c₁ * c₀ := Nat.mul_le_mul_right c₀ hle
        refine ⟨c₁ * c₀ / M - c₂ * c₀ / M, ?_⟩
        rw [h_sub_mul, Nat.mul_sub]
        omega
      have h_dvd : M ∣ c₁ - c₂ := hcop.symm.dvd_of_dvd_mul_right h_dvd_prod
      have h_zero : c₁ - c₂ = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd (by omega)
      omega
  have h_sub : (Finset.range M).biUnion S ⊆ X * Y := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.Subset.refl Y) hzc
  calc
    ∑ c ∈ Finset.range M, (S c).card
      = ((Finset.range M).biUnion S).card := (Finset.card_biUnion h_disj).symm
    _ ≤ (X * Y).card := Finset.card_le_card h_sub

/-- Prime-free divisibility-chain quadratic sumset lower bound: for any divisibility chain
`M : ℕ → ℕ` (`∀ i j, i ≤ j → M i ∣ M j`) such that `M 0` divides every `x ∈ B` and `M r` divides
no `x ∈ B`, if every level `{x ∈ B : M i ∣ x ∧ ¬(M (i + 1) ∣ x)}` (`i < r`) has size at most `K`,
then `B.card * B.card ≤ K * (B.card + 2 * (B + B).card)`. -/
theorem card_sq_le_card_add_of_dvd_chain_le (B : Finset ℕ) (M : ℕ → ℕ)
    (hdvd : ∀ i j, i ≤ j → M i ∣ M j) (r K : ℕ)
    (hB0 : ∀ x ∈ B, M 0 ∣ x) (hBr : ∀ x ∈ B, ¬(M r ∣ x))
    (hK : ∀ i < r, (B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))).card ≤ K) :
    B.card * B.card ≤ K * (B.card + 2 * (B + B).card) := by
  let L : ℕ → Finset ℕ := fun i => B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))
  let Y : ℕ → Finset ℕ := fun i => B.filter (fun y => M i ∣ y)
  let S : ℕ → Finset ℕ := fun i => L i + Y (i + 1)
  have hY_split : ∀ i, (Y i).card = (L i).card + (Y (i + 1)).card := by
    intro i
    have h_disj : Disjoint (L i) (Y (i + 1)) := by
      refine Finset.disjoint_left.mpr fun x hxL hxY => ?_
      exact (Finset.mem_filter.mp hxL).2.2 (Finset.mem_filter.mp hxY).2
    have h_union : L i ∪ Y (i + 1) = Y i := by
      ext x
      simp only [L, Y, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hxB, h1, _⟩ | ⟨hxB, h2⟩)
        · exact ⟨hxB, h1⟩
        · exact ⟨hxB, dvd_trans (hdvd i (i + 1) (Nat.le_succ i)) h2⟩
      · rintro ⟨hxB, h1⟩
        by_cases h2 : M (i + 1) ∣ x
        · exact Or.inr ⟨hxB, h2⟩
        · exact Or.inl ⟨hxB, h1, h2⟩
    rw [← h_union, Finset.card_union_of_disjoint h_disj]
  have h_prod_le : ∀ i < r, (L i).card * (Y (i + 1)).card ≤ K * (S i).card := by
    intro i hi
    rcases (L i).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, Finset.card_empty, Nat.zero_mul]
      exact Nat.zero_le _
    · have h_sub : (Y (i + 1)).image (fun y => x₀ + y) ⊆ S i := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact Finset.add_mem_add hx₀ hy
      have h_inj : Set.InjOn (fun y => x₀ + y) (Y (i + 1) : Set ℕ) := by
        intro y₁ _ y₂ _ heq
        dsimp at heq
        omega
      have hY_le_S : (Y (i + 1)).card ≤ (S i).card := by
        rw [← Finset.card_image_of_injOn h_inj]
        exact Finset.card_le_card h_sub
      exact Nat.mul_le_mul (hK i hi) hY_le_S
  have h_ind : ∀ k ≤ r,
      (∑ i ∈ Finset.range k, (L i).card + (Y k).card = (Y 0).card) ∧
      ((Y 0).card * (Y 0).card ≤
        K * (∑ i ∈ Finset.range k, (L i).card + 2 * ∑ i ∈ Finset.range k, (S i).card) +
          (Y k).card * (Y k).card) := by
    intro k hk
    induction' k with k ih
    · simp
    · have hk_lt : k < r := hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨h_sum_L, h_sq⟩
      have hYk := hY_split k
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_range_succ, add_assoc, ← hYk, h_sum_L]
      · have h_prod := h_prod_le k hk_lt
        have h_L_le : (L k).card * (L k).card ≤ K * (L k).card :=
          Nat.mul_le_mul_right (L k).card (hK k hk_lt)
        have h_step : (Y k).card * (Y k).card ≤
            K * (L k).card + 2 * K * (S k).card + (Y (k + 1)).card * (Y (k + 1)).card := by
          rw [hYk]
          nlinarith
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        nlinarith
  rcases h_ind r le_rfl with ⟨h_sum_r, h_sq_r⟩
  have hY0_eq : Y 0 = B := by
    ext x
    simp only [Y, Finset.mem_filter, and_iff_left_iff_imp]
    exact hB0 x
  have hYr_eq : Y r = ∅ := by
    ext x
    simp only [Y, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact hBr x
  rw [hY0_eq, hYr_eq, Finset.card_empty] at h_sum_r h_sq_r
  rw [add_zero] at h_sum_r
  have h_chain := sum_card_add_ge_of_dvd_chain B B M hdvd r
  calc
    B.card * B.card
      ≤ K * (∑ i ∈ Finset.range r, (L i).card + 2 * ∑ i ∈ Finset.range r, (S i).card) + 0 * 0 := h_sq_r
    _ = K * (B.card + 2 * ∑ i ∈ Finset.range r, (S i).card) := by rw [h_sum_r, mul_zero, add_zero]
    _ ≤ K * (B.card + 2 * (B + B).card) := by
      refine Nat.mul_le_mul_left K (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h_chain) B.card)

/-- Archimedean dyadic-scale quadratic sumset lower bound: for any `B : Finset ℕ` with
`∀ x ∈ B, 0 < x ∧ x < 2 ^ r`, if every dyadic interval `B ∩ [2^s, 2^(s+1))` (`s < r`) has size
at most `K`, then `B.card * B.card ≤ 4 * K * (B + B).card`. -/
theorem card_sq_le_card_add_of_dyadic_le (B : Finset ℕ) (r K : ℕ)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ r)
    (hK : ∀ s < r, (B.filter (fun y => 2 ^ s ≤ y ∧ y < 2 ^ (s + 1))).card ≤ K) :
    B.card * B.card ≤ 4 * K * (B + B).card := by
  let U : ℕ → Finset ℕ := fun s => B.filter (fun x => x < 2 ^ s)
  let I : ℕ → Finset ℕ := fun s => B.filter (fun y => 2 ^ s ≤ y ∧ y < 2 ^ (s + 1))
  let T : ℕ → Finset ℕ := fun s => U (s + 1) + I s
  have hU_split : ∀ s, (U (s + 1)).card = (U s).card + (I s).card := by
    intro s
    have h_disj : Disjoint (U s) (I s) := by
      refine Finset.disjoint_left.mpr fun x hxU hxI => ?_
      have h1 : x < 2 ^ s := (Finset.mem_filter.mp hxU).2
      have h2 : 2 ^ s ≤ x := (Finset.mem_filter.mp hxI).2.1
      omega
    have h_union : U s ∪ I s = U (s + 1) := by
      ext x
      simp only [U, I, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hxB, h1⟩ | ⟨hxB, _, h2⟩)
        · have h_pow : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)
          exact ⟨hxB, lt_of_lt_of_le h1 h_pow⟩
        · exact ⟨hxB, h2⟩
      · rintro ⟨hxB, h2⟩
        by_cases h1 : x < 2 ^ s
        · exact Or.inl ⟨hxB, h1⟩
        · exact Or.inr ⟨hxB, Nat.le_of_not_lt h1, h2⟩
    rw [← h_union, Finset.card_union_of_disjoint h_disj]
  have h_prod_le : ∀ s < r, (I s).card * (U (s + 1)).card ≤ K * (T s).card := by
    intro s hs
    rcases (I s).eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
    · rw [hemp, Finset.card_empty, Nat.zero_mul]
      exact Nat.zero_le _
    · have h_sub : (U (s + 1)).image (fun x => x + y₀) ⊆ T s := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        exact Finset.add_mem_add hx hy₀
      have h_inj : Set.InjOn (fun x => x + y₀) (U (s + 1) : Set ℕ) := by
        intro x₁ _ x₂ _ heq
        dsimp at heq
        omega
      have hU_le_T : (U (s + 1)).card ≤ (T s).card := by
        rw [← Finset.card_image_of_injOn h_inj]
        exact Finset.card_le_card h_sub
      exact Nat.mul_le_mul (hK s hs) hU_le_T
  have h_ind : ∀ k ≤ r,
      (U k).card * (U k).card ≤
        (U 0).card * (U 0).card + 2 * K * ∑ s ∈ Finset.range k, (T s).card := by
    intro k hk
    induction' k with k ih
    · simp
    · have hk_lt : k < r := hk
      have ih_k := ih (Nat.le_of_succ_le hk)
      have hUk := hU_split k
      have h_prod := h_prod_le k hk_lt
      rw [Finset.sum_range_succ, hUk]
      nlinarith
  have h_r := h_ind r le_rfl
  have hU0_eq : U 0 = ∅ := by
    ext x
    simp only [U, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hxB
    have hx_pos : 0 < x := (hB x hxB).1
    omega
  have hUr_eq : U r = B := by
    ext x
    simp only [U, Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hxB => (hB x hxB).2
  rw [hU0_eq, hUr_eq, Finset.card_empty] at h_r
  have h_dyadic : ∑ s ∈ Finset.range r, (T s).card ≤ 2 * (B + B).card :=
    sum_card_add_ge_of_dyadic_scales B (Finset.range r)
  calc
    B.card * B.card ≤ 0 * 0 + 2 * K * ∑ s ∈ Finset.range r, (T s).card := h_r
    _ = 2 * K * ∑ s ∈ Finset.range r, (T s).card := by ring
    _ ≤ 2 * K * (2 * (B + B).card) := Nat.mul_le_mul_left (2 * K) h_dyadic
    _ = 4 * K * (B + B).card := by ring

/-- Global Modular Slice Cubic Product Theorem: for any `B : Finset ℕ` (`∀ b ∈ B, 0 < b`),
any modulus `M > 0`, and any residue class `c₀` coprime to `M` (`Nat.Coprime c₀ M`), if
`(x₂ - x₁)^2 * (y₂ - y₁) < x₁ * M^3` for all `x₁ ≤ x₂` and `y₁ ≤ y₂` in `B`, then
`B.card * (B.filter (fun x => x % M = c₀ % M)).card ≤ (B * B).card * 2`. -/
theorem card_mul_filter_mod_le_card_mul_mul_two (B : Finset ℕ) (M c₀ : ℕ)
    (hM : 0 < M) (hcop : Nat.Coprime c₀ M)
    (hB_pos : ∀ b ∈ B, 0 < b)
    (hB_cube : ∀ x₁ ∈ B, ∀ x₂ ∈ B, ∀ y₁ ∈ B, ∀ y₂ ∈ B,
      x₁ ≤ x₂ → y₁ ≤ y₂ → (x₂ - x₁) * (x₂ - x₁) * (y₂ - y₁) < x₁ * (M * M * M)) :
    B.card * (B.filter (fun x => x % M = c₀ % M)).card ≤ (B * B).card * 2 := by
  let Y := B.filter (fun x => x % M = c₀ % M)
  let B_slice : ℕ → Finset ℕ := fun c => B.filter (fun x => x % M = c)
  have h_gcd_one : ∀ x ∈ Y, Nat.gcd x M = 1 := by
    intro x hx
    have hxm : x % M = c₀ % M := (Finset.mem_filter.mp hx).2
    rw [Nat.gcd_comm x M, Nat.gcd_rec M x, hxm, ← Nat.gcd_rec M c₀,
      Nat.gcd_comm M c₀, hcop.gcd_eq_one]
  have h_slice : ∀ c ∈ Finset.range M,
      (B_slice c).card * Y.card ≤ ((B_slice c) * Y).card * 2 := by
    intro c _
    rw [Nat.mul_comm (B_slice c).card Y.card, mul_comm (B_slice c) Y]
    refine card_mul_le_card_mul_mul_two_of_mod_eq_and_cube_lt Y (B_slice c) M
      (fun y hy => hB_pos y (Finset.mem_filter.mp hy).1)
      (fun x₁ hx₁ x₂ hx₂ => (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
      (fun y₁ hy₁ y₂ hy₂ => (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm)
      (fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx_le hy_le => ?_)
    rw [h_gcd_one x₁ hx₁, Nat.mul_one]
    exact hB_cube x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
      y₁ (Finset.mem_filter.mp hy₁).1 y₂ (Finset.mem_filter.mp hy₂).1 hx_le hy_le
  have h_sum_le : ∑ c ∈ Finset.range M, (B_slice c).card * Y.card ≤
      ∑ c ∈ Finset.range M, ((B_slice c) * Y).card * 2 :=
    Finset.sum_le_sum h_slice
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_card_filter_mod_eq B M hM] at h_sum_le
  have h_disj := sum_card_mul_ge_of_mod_eq_right B Y M c₀ hcop
    (fun y hy => (Finset.mem_filter.mp hy).2)
  have h_sub : (B * Y).card ≤ (B * B).card :=
    Finset.card_le_card (Finset.mul_subset_mul (Finset.Subset.refl B) (Finset.filter_subset _ _))
  exact h_sum_le.trans (Nat.mul_le_mul_right 2 (h_disj.trans h_sub))

/-- Additive subset-chain disjointness: for any decreasing chain of finite sets
`W : ℕ → Finset ℕ` (`∀ i j, i ≤ j → W j ⊆ W i`) and multipliers `m : ℕ → ℕ`, over any set of
indices `I` where `∀ i ∈ I, ∀ y ∈ W (i + 1), m i ∣ y`, the sumsets
`((W i).filter (fun x => ¬(m i ∣ x))) + W (i + 1)` (`i ∈ I`) are pairwise disjoint subsets of
`W 0 + W 0`. -/
theorem sum_card_add_ge_of_sub_chain (W : ℕ → Finset ℕ) (m : ℕ → ℕ) (I : Finset ℕ)
    (hW : ∀ i j, i ≤ j → W j ⊆ W i)
    (hI : ∀ i ∈ I, ∀ y ∈ W (i + 1), m i ∣ y) :
    ∑ i ∈ I, (((W i).filter (fun x => ¬(m i ∣ x))) + W (i + 1)).card ≤ (W 0 + W 0).card := by
  let S : ℕ → Finset ℕ := fun i => ((W i).filter (fun x => ¬(m i ∣ x))) + W (i + 1)
  have h_not_dvd : ∀ i ∈ I, ∀ z ∈ S i, ¬(m i ∣ z) := by
    intro i hi z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx_not : ¬(m i ∣ x) := (Finset.mem_filter.mp hx).2
    have hy_dvd : m i ∣ y := hI i hi y hy
    intro h_contra
    exact hx_not ((Nat.dvd_add_iff_left hy_dvd).mpr h_contra)
  have h_dvd_gt : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ z ∈ S j, m i ∣ z := by
    intro i hi j _ hij z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hxW : x ∈ W (i + 1) := hW (i + 1) j hij (Finset.mem_filter.mp hx).1
    have hyW : y ∈ W (i + 1) := hW (i + 1) j hij (hW j (j + 1) (Nat.le_succ j) hy)
    exact Nat.dvd_add (hI i hi x hxW) (hI i hi y hyW)
  have h_disj : Set.PairwiseDisjoint (I : Set ℕ) S := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun z hzi hzj => ?_
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact h_not_dvd i hi z hzi (h_dvd_gt i hi j hj hlt z hzj)
    · exact h_not_dvd j hj z hzj (h_dvd_gt j hj i hi hlt z hzi)
  have h_sub : I.biUnion S ⊆ W 0 + W 0 := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    have h1 : (W i).filter (fun x => ¬(m i ∣ x)) ⊆ W 0 :=
      (Finset.filter_subset _ _).trans (hW 0 i (Nat.zero_le i))
    have h2 : W (i + 1) ⊆ W 0 := hW 0 (i + 1) (Nat.zero_le (i + 1))
    exact Finset.add_subset_add h1 h2 hzi
  calc
    ∑ i ∈ I, (S i).card = (I.biUnion S).card := (Finset.card_biUnion h_disj).symm
    _ ≤ (W 0 + W 0).card := Finset.card_le_card h_sub

/-- Multiplicative prime-sieve subset-chain disjointness: for any decreasing chain of finite sets
`W : ℕ → Finset ℕ` (`∀ i j, i ≤ j → W j ⊆ W i`), scale factors `g : ℕ → ℕ` (`∀ i ∈ I, ∀ x ∈ W i, g i ∣ x`),
and primes `p : ℕ → ℕ` (`∀ i ∈ I, (p i).Prime`), over any set of indices `I` where
`∀ i ∈ I, ∀ x ∈ W (i + 1), ¬(g i * p i ∣ x)`, the product sets
`W (i + 1) * ((W i).filter (fun y => g i * p i ∣ y))` (`i ∈ I`) are pairwise disjoint subsets of
`W 0 * W 0`. -/
theorem sum_card_mul_ge_of_prime_sieve_chain (W : ℕ → Finset ℕ) (g p : ℕ → ℕ) (I : Finset ℕ)
    (hW : ∀ i j, i ≤ j → W j ⊆ W i)
    (hg : ∀ i ∈ I, ∀ x ∈ W i, g i ∣ x)
    (hp : ∀ i ∈ I, (p i).Prime)
    (hI : ∀ i ∈ I, ∀ x ∈ W (i + 1), ¬(g i * p i ∣ x)) :
    ∑ i ∈ I, (W (i + 1) * ((W i).filter (fun y => g i * p i ∣ y))).card ≤ (W 0 * W 0).card := by
  let S : ℕ → Finset ℕ := fun i => W (i + 1) * ((W i).filter (fun y => g i * p i ∣ y))
  have h_dvd_self : ∀ i ∈ I, ∀ z ∈ S i, (g i * g i) * p i ∣ z := by
    intro i hi z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx_dvd : g i ∣ x := hg i hi x (hW i (i + 1) (Nat.le_succ i) hx)
    have hy_dvd : g i * p i ∣ y := (Finset.mem_filter.mp hy).2
    rw [mul_assoc]
    exact mul_dvd_mul hx_dvd hy_dvd
  have h_not_dvd_gt : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ z ∈ S j, ¬((g i * g i) * p i ∣ z) := by
    intro i hi j _ hij z hz h_contra
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hxW : x ∈ W (i + 1) := hW (i + 1) (j + 1) (Nat.succ_le_succ hij.le) hx
    have hyW : y ∈ W (i + 1) := hW (i + 1) j hij (Finset.mem_filter.mp hy).1
    have hx_not : ¬(g i * p i ∣ x) := hI i hi x hxW
    have hy_not : ¬(g i * p i ∣ y) := hI i hi y hyW
    have hx_g : g i ∣ x := hg i hi x (hW i (i + 1) (Nat.le_succ i) hxW)
    have hy_g : g i ∣ y := hg i hi y (hW i (i + 1) (Nat.le_succ i) hyW)
    have hg_pos : 0 < g i := by
      rcases Nat.eq_zero_or_pos (g i) with h0 | hpos
      · exfalso
        rw [h0, zero_mul] at hx_not
        rw [h0] at hx_g
        exact hx_not hx_g
      · exact hpos
    have hx_eq : g i * (x / g i) = x := Nat.mul_div_cancel' hx_g
    have hy_eq : g i * (y / g i) = y := Nat.mul_div_cancel' hy_g
    have hxy_eq : x * y = (g i * g i) * ((x / g i) * (y / g i)) := by
      calc
        x * y = (g i * (x / g i)) * (g i * (y / g i)) := by rw [hx_eq, hy_eq]
        _ = (g i * g i) * ((x / g i) * (y / g i)) := by ring
    rw [hxy_eq] at h_contra
    have h_p_dvd_prod : p i ∣ (x / g i) * (y / g i) :=
      ( mul_dvd_mul_iff_left (Nat.ne_of_gt (Nat.mul_pos hg_pos hg_pos)) ).mp h_contra
    rcases (hp i hi).dvd_mul.mp h_p_dvd_prod with hpx | hpy
    · have : g i * p i ∣ g i * (x / g i) := mul_dvd_mul_left (g i) hpx
      rw [hx_eq] at this
      exact hx_not this
    · have : g i * p i ∣ g i * (y / g i) := mul_dvd_mul_left (g i) hpy
      rw [hy_eq] at this
      exact hy_not this
  have h_disj : Set.PairwiseDisjoint (I : Set ℕ) S := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun z hzi hzj => ?_
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact h_not_dvd_gt i hi j hj hlt z hzj (h_dvd_self i hi z hzi)
    · exact h_not_dvd_gt j hj i hi hlt z hzi (h_dvd_self j hj z hzj)
  have h_sub : I.biUnion S ⊆ W 0 * W 0 := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    have h1 : W (i + 1) ⊆ W 0 := hW 0 (i + 1) (Nat.zero_le (i + 1))
    have h2 : (W i).filter (fun y => g i * p i ∣ y) ⊆ W 0 :=
      (Finset.filter_subset _ _).trans (hW 0 i (Nat.zero_le i))
    exact Finset.mul_subset_mul h1 h2 hzi
  calc
    ∑ i ∈ I, (S i).card = (I.biUnion S).card := (Finset.card_biUnion h_disj).symm
    _ ≤ (W 0 * W 0).card := Finset.card_le_card h_sub

/-- One-step additive peeling quadratic invariant: if `W₁ ⊆ B`, `L = B \ W₁` has `L.card ≤ K`,
and `Disjoint (L + W₁) (W₁ + W₁)`, then
`B.card^2 + E_K(W₁) ≤ W₁.card^2 + E_K(B)` where `E_K(X) = K * (X.card + 2 * (X + X).card + 2 * (X * X).card)`. -/
lemma peeling_step_add (B W₁ : Finset ℕ) (K : ℕ)
    (hW₁ : W₁ ⊆ B) (hK : (B \ W₁).card ≤ K)
    (h_disj : Disjoint ((B \ W₁) + W₁) (W₁ + W₁)) :
    B.card * B.card + K * (W₁.card + 2 * (W₁ + W₁).card + 2 * (W₁ * W₁).card) ≤
      W₁.card * W₁.card + K * (B.card + 2 * (B + B).card + 2 * (B * B).card) := by
  let L := B \ W₁
  have hB_card : B.card = L.card + W₁.card :=
    (Finset.card_sdiff_add_card_eq_card hW₁).symm
  have h_mul_mono : (W₁ * W₁).card ≤ (B * B).card :=
    Finset.card_le_card (Finset.mul_subset_mul hW₁ hW₁)
  have h_add_sub : (L + W₁) ∪ (W₁ + W₁) ⊆ B + B :=
    Finset.union_subset (Finset.add_subset_add Finset.sdiff_subset hW₁) (Finset.add_subset_add hW₁ hW₁)
  have h_add_card : (L + W₁).card + (W₁ + W₁).card ≤ (B + B).card := by
    rw [← Finset.card_union_of_disjoint h_disj]
    exact Finset.card_le_card h_add_sub
  have h_prod_le : L.card * W₁.card ≤ K * (L + W₁).card := by
    rcases L.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, Finset.card_empty, Nat.zero_mul]
      exact Nat.zero_le _
    · have h_sub : W₁.image (fun y => x₀ + y) ⊆ L + W₁ := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact Finset.add_mem_add hx₀ hy
      have h_inj : Set.InjOn (fun y => x₀ + y) (W₁ : Set ℕ) := by
        intro y₁ _ y₂ _ heq
        dsimp at heq
        omega
      have hW₁_le : W₁.card ≤ (L + W₁).card := by
        rw [← Finset.card_image_of_injOn h_inj]
        exact Finset.card_le_card h_sub
      exact Nat.mul_le_mul hK hW₁_le
  have h_L_sq : L.card * L.card ≤ K * L.card := Nat.mul_le_mul_right L.card hK
  rw [hB_card]
  nlinarith

/-- One-step multiplicative peeling quadratic invariant: if `∀ b ∈ B, 0 < b`, `W₁ ⊆ B`,
`L = B \ W₁` has `L.card ≤ K`, and `Disjoint (W₁ * L) (W₁ * W₁)`, then
`B.card^2 + E_K(W₁) ≤ W₁.card^2 + E_K(B)`. -/
lemma peeling_step_mul (B W₁ : Finset ℕ) (K : ℕ)
    (hB_pos : ∀ b ∈ B, 0 < b) (hW₁ : W₁ ⊆ B) (hK : (B \ W₁).card ≤ K)
    (h_disj : Disjoint (W₁ * (B \ W₁)) (W₁ * W₁)) :
    B.card * B.card + K * (W₁.card + 2 * (W₁ + W₁).card + 2 * (W₁ * W₁).card) ≤
      W₁.card * W₁.card + K * (B.card + 2 * (B + B).card + 2 * (B * B).card) := by
  let L := B \ W₁
  have hB_card : B.card = L.card + W₁.card :=
    (Finset.card_sdiff_add_card_eq_card hW₁).symm
  have h_add_mono : (W₁ + W₁).card ≤ (B + B).card :=
    Finset.card_le_card (Finset.add_subset_add hW₁ hW₁)
  have h_mul_sub : (W₁ * L) ∪ (W₁ * W₁) ⊆ B * B :=
    Finset.union_subset (Finset.mul_subset_mul hW₁ Finset.sdiff_subset) (Finset.mul_subset_mul hW₁ hW₁)
  have h_mul_card : (W₁ * L).card + (W₁ * W₁).card ≤ (B * B).card := by
    rw [← Finset.card_union_of_disjoint h_disj]
    exact Finset.card_le_card h_mul_sub
  have h_prod_le : L.card * W₁.card ≤ K * (W₁ * L).card := by
    rcases L.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
    · rw [hemp, Finset.card_empty, Nat.zero_mul]
      exact Nat.zero_le _
    · have hy₀_pos : 0 < y₀ := hB_pos y₀ (Finset.sdiff_subset hy₀)
      have h_sub : W₁.image (fun x => x * y₀) ⊆ W₁ * L := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        exact Finset.mul_mem_mul hx hy₀
      have h_inj : Set.InjOn (fun x => x * y₀) (W₁ : Set ℕ) := by
        intro x₁ _ x₂ _ heq
        exact Nat.eq_of_mul_eq_mul_right hy₀_pos heq
      have hW₁_le : W₁.card ≤ (W₁ * L).card := by
        rw [← Finset.card_image_of_injOn h_inj]
        exact Finset.card_le_card h_sub
      exact Nat.mul_le_mul hK hW₁_le
  have h_L_sq : L.card * L.card ≤ K * L.card := Nat.mul_le_mul_right L.card hK
  rw [hB_card]
  nlinarith

/-- Two-Sided Additive-Multiplicative Peeling Core Theorem: for any finite set `B : Finset ℕ`
(`∀ b ∈ B, 0 < b`) and any threshold `K : ℕ`, there exists a subset `W ⊆ B` such that
`B.card^2 ≤ W.card^2 + K * (B.card + 2 * (B + B).card + 2 * (B * B).card)` and for every prime `p`,
with `g = W.gcd id`, either `p` divides no element of `W / g` (`∀ x ∈ W, ¬(g * p ∣ x)`), or both
the divisible part `{x ∈ W : g * p ∣ x}` and the coprime part `{x ∈ W : ¬(g * p ∣ x)}` have
cardinality strictly greater than `K`. -/
theorem exists_two_sided_peeling_core (B : Finset ℕ) (hB_pos : ∀ b ∈ B, 0 < b) (K : ℕ) :
    ∃ W ⊆ B,
      B.card * B.card ≤ W.card * W.card + K * (B.card + 2 * (B + B).card + 2 * (B * B).card) ∧
      ∀ p : ℕ, p.Prime →
        (∀ x ∈ W, ¬(W.gcd id * p ∣ x)) ∨
        (K < (W.filter (fun x => W.gcd id * p ∣ x)).card ∧
          K < (W.filter (fun x => ¬(W.gcd id * p ∣ x))).card) := by
  suffices h_strong : ∀ n : ℕ, ∀ B : Finset ℕ, B.card = n → (∀ b ∈ B, 0 < b) →
      ∃ W ⊆ B,
        B.card * B.card + K * (W.card + 2 * (W + W).card + 2 * (W * W).card) ≤
          W.card * W.card + K * (B.card + 2 * (B + B).card + 2 * (B * B).card) ∧
        ∀ p : ℕ, p.Prime →
          (∀ x ∈ W, ¬(W.gcd id * p ∣ x)) ∨
          (K < (W.filter (fun x => W.gcd id * p ∣ x)).card ∧
            K < (W.filter (fun x => ¬(W.gcd id * p ∣ x))).card) by
    rcases h_strong B.card B rfl hB_pos with ⟨W, hWB, h_ineq, hW_prop⟩
    exact ⟨W, hWB, by omega, hW_prop⟩
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro B hBn hB_pos
  let g := B.gcd id
  by_cases h_stop : ∀ p : ℕ, p.Prime →
      (∀ x ∈ B, ¬(g * p ∣ x)) ∨
      (K < (B.filter (fun x => g * p ∣ x)).card ∧
        K < (B.filter (fun x => ¬(g * p ∣ x))).card)
  · exact ⟨B, Finset.Subset.refl B, le_rfl, h_stop⟩
  · push Not at h_stop
    rcases h_stop with ⟨p, hp_prime, ⟨x₀, hx₀B, hx₀_dvd⟩, h_le_K⟩
    have hg_pos : 0 < g := by
      have hx₀_pos : 0 < x₀ := hB_pos x₀ hx₀B
      have hg_dvd : g ∣ x₀ := Finset.gcd_dvd hx₀B
      exact Nat.pos_of_dvd_of_pos hg_dvd hx₀_pos
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    let D := B.filter (fun x => g * p ∣ x)
    let A := B.filter (fun x => ¬(g * p ∣ x))
    have hD_sub : D ⊆ B := Finset.filter_subset _ _
    have hA_sub : A ⊆ B := Finset.filter_subset _ _
    have hD_ne : D.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀B, hx₀_dvd⟩⟩
    have hA_ne : A.Nonempty := by
      by_contra hA_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hA_emp
      have h_all_dvd : ∀ x ∈ B, g * p ∣ x := by
        intro x hxB
        by_contra h_ndvd
        have : x ∈ A := Finset.mem_filter.mpr ⟨hxB, h_ndvd⟩
        rw [hA_emp] at this
        exact Finset.notMem_empty x this
      have hgp_dvd_g : g * p ∣ g := Finset.dvd_gcd h_all_dvd
      have h_le : g * p ≤ g := Nat.le_of_dvd hg_pos hgp_dvd_g
      nlinarith
    have h_sdiff_D : B \ D = A := by
      ext x
      simp only [D, A, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    have h_sdiff_A : B \ A = D := by
      ext x
      simp only [D, A, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    have h_card_AD : A.card + D.card = B.card := by
      rw [← h_sdiff_D]
      exact Finset.card_sdiff_add_card_eq_card hD_sub
    have hD_pos : 0 < D.card := Finset.card_pos.mpr hD_ne
    have hA_pos : 0 < A.card := Finset.card_pos.mpr hA_ne
    by_cases hD_le : D.card ≤ K
    · -- Multiplicative peeling step: keep W₁ = A, peel L = D
      have hA_lt : A.card < n := by omega
      have h_disj_mul : Disjoint (A * (B \ A)) (A * A) := by
        rw [h_sdiff_A]
        refine Finset.disjoint_left.mpr fun z hz_AD hz_AA => ?_
        rcases Finset.mem_mul.mp hz_AD with ⟨x, hxA, y, hyD, rfl⟩
        rcases Finset.mem_mul.mp hz_AA with ⟨x₁, hx₁A, x₂, hx₂A, h_eq⟩
        have hx_g : g ∣ x := Finset.gcd_dvd (hA_sub hxA)
        have hy_gp : g * p ∣ y := (Finset.mem_filter.mp hyD).2
        have hz_dvd : (g * g) * p ∣ x * y := by
          rw [mul_assoc]
          exact mul_dvd_mul hx_g hy_gp
        rw [← h_eq] at hz_dvd
        have hx₁_g : g ∣ x₁ := Finset.gcd_dvd (hA_sub hx₁A)
        have hx₂_g : g ∣ x₂ := Finset.gcd_dvd (hA_sub hx₂A)
        have hx₁_eq : g * (x₁ / g) = x₁ := Nat.mul_div_cancel' hx₁_g
        have hx₂_eq : g * (x₂ / g) = x₂ := Nat.mul_div_cancel' hx₂_g
        have h_prod_eq : x₁ * x₂ = (g * g) * ((x₁ / g) * (x₂ / g)) := by
          calc
            x₁ * x₂ = (g * (x₁ / g)) * (g * (x₂ / g)) := by rw [hx₁_eq, hx₂_eq]
            _ = (g * g) * ((x₁ / g) * (x₂ / g)) := by ring
        rw [h_prod_eq] at hz_dvd
        have hp_dvd_prod : p ∣ (x₁ / g) * (x₂ / g) :=
          (mul_dvd_mul_iff_left (Nat.ne_of_gt (Nat.mul_pos hg_pos hg_pos))).mp hz_dvd
        rcases hp_prime.dvd_mul.mp hp_dvd_prod with hp₁ | hp₂
        · have : g * p ∣ g * (x₁ / g) := mul_dvd_mul_left g hp₁
          rw [hx₁_eq] at this
          exact (Finset.mem_filter.mp hx₁A).2 this
        · have : g * p ∣ g * (x₂ / g) := mul_dvd_mul_left g hp₂
          rw [hx₂_eq] at this
          exact (Finset.mem_filter.mp hx₂A).2 this
      have h_step := peeling_step_mul B A K hB_pos hA_sub (by rw [h_sdiff_A]; exact hD_le) h_disj_mul
      rcases ih A.card hA_lt A rfl (fun x hx => hB_pos x (hA_sub hx)) with ⟨W, hWA, h_ih, hW_prop⟩
      exact ⟨W, hWA.trans hA_sub, by omega, hW_prop⟩
    · -- Additive peeling step: keep W₁ = D, peel L = A
      have hA_le : A.card ≤ K := h_le_K (Nat.lt_of_not_ge hD_le)
      have hD_lt : D.card < n := by omega
      have h_disj_add : Disjoint ((B \ D) + D) (D + D) := by
        rw [h_sdiff_D]
        refine Finset.disjoint_left.mpr fun z hz_AD hz_DD => ?_
        rcases Finset.mem_add.mp hz_AD with ⟨x, hxA, y, hyD, rfl⟩
        rcases Finset.mem_add.mp hz_DD with ⟨y₁, hy₁D, y₂, hy₂D, h_eq⟩
        have hx_ndvd : ¬(g * p ∣ x) := (Finset.mem_filter.mp hxA).2
        have hy_dvd : g * p ∣ y := (Finset.mem_filter.mp hyD).2
        have hy₁_dvd : g * p ∣ y₁ := (Finset.mem_filter.mp hy₁D).2
        have hy₂_dvd : g * p ∣ y₂ := (Finset.mem_filter.mp hy₂D).2
        have hz_dvd : g * p ∣ x + y := h_eq ▸ Nat.dvd_add hy₁_dvd hy₂_dvd
        exact hx_ndvd ((Nat.dvd_add_iff_left hy_dvd).mpr hz_dvd)
      have h_step := peeling_step_add B D K hD_sub (by rw [h_sdiff_D]; exact hA_le) h_disj_add
      rcases ih D.card hD_lt D rfl (fun x hx => hB_pos x (hD_sub hx)) with ⟨W, hWD, h_ih, hW_prop⟩
      exact ⟨W, hWD.trans hD_sub, by omega, hW_prop⟩

/-- Universal Sum-Square-Product Smooth GCD Identity: for all `x, y, M : ℕ`,
`gcd(gcd(x + y, M)^2, gcd(x, M) * gcd(y, M)) = gcd(gcd(x, M), gcd(y, M))^2`. -/
theorem gcd_gcd_add_sq_gcd_mul_eq_gcd_sq (x y M : ℕ) :
    Nat.gcd (Nat.gcd (x + y) M * Nat.gcd (x + y) M) (Nat.gcd x M * Nat.gcd y M) =
      Nat.gcd (Nat.gcd x M) (Nat.gcd y M) * Nat.gcd (Nat.gcd x M) (Nat.gcd y M) := by
  let s := Nat.gcd (x + y) M
  let d₁ := Nat.gcd x M
  let d₂ := Nat.gcd y M
  let g := Nat.gcd d₁ d₂
  let L := Nat.lcm d₁ d₂
  have hLM : L ∣ M := Nat.lcm_dvd (Nat.gcd_dvd_right x M) (Nat.gcd_dvd_right y M)
  have hML : Nat.gcd M L = L := Nat.gcd_eq_right hLM
  have h_gsL : Nat.gcd s L = g := by
    calc
      Nat.gcd s L = Nat.gcd (x + y) (Nat.gcd M L) := Nat.gcd_assoc (x + y) M L
      _ = Nat.gcd (x + y) L := by rw [hML]
      _ = g := gcd_add_lcm_gcd_eq_gcd_gcd x y M
  have h_g_dvd_s : g ∣ s := by
    rw [← h_gsL]
    exact Nat.gcd_dvd_left s L
  have h_gL : g * L = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
  refine Nat.dvd_antisymm ?_ ?_
  · have h_dvd_sL : Nat.gcd (s * s) (d₁ * d₂) ∣ s * L :=
      dvd_trans (Nat.gcd_dvd_right (s * s) (d₁ * d₂))
        (by rw [← h_gL]; exact mul_dvd_mul_right h_g_dvd_s L)
    have h_dvd_sg : Nat.gcd (s * s) (d₁ * d₂) ∣ s * g := by
      have h1 : Nat.gcd (s * s) (d₁ * d₂) ∣ Nat.gcd (s * s) (s * L) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h_dvd_sL
      rw [Nat.gcd_mul_left s s L, h_gsL] at h1
      exact h1
    have h_dvd_gL : Nat.gcd (s * s) (d₁ * d₂) ∣ g * L := by
      rw [h_gL]
      exact Nat.gcd_dvd_right _ _
    have h2 : Nat.gcd (s * s) (d₁ * d₂) ∣ Nat.gcd (g * s) (g * L) := by
      rw [Nat.mul_comm g s]
      exact Nat.dvd_gcd h_dvd_sg h_dvd_gL
    rw [Nat.gcd_mul_left g s L, h_gsL] at h2
    exact h2
  · exact Nat.dvd_gcd (mul_dvd_mul h_g_dvd_s h_g_dvd_s)
      (mul_dvd_mul (Nat.gcd_dvd_left d₁ d₂) (Nat.gcd_dvd_right d₁ d₂))

end Erdos52
