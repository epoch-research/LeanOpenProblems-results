import Mathlib

/-!
# A dense relation has a large common neighbourhood

Manuscript Lemma 1, for arbitrary finite vertex sets (possibly overlapping).
The proof double-counts `M`-subsets and uses Mathlib's binomial Jensen theorem.
In particular, the selected vertices are **distinct**. No probabilistic or
asymptotic assumption is hidden in the statement.
-/

open Finset
open Classical

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Paths.Density

variable {A B : Type*}

/-- The neighbours of `y` in the left vertex set. -/
noncomputable def neighbors (R : A → B → Prop) (X : Finset A) (y : B) : Finset A :=
  X.filter fun x => R x y

/-- The right vertices adjacent to every member of `S`. -/
noncomputable def common (R : A → B → Prop) (S : Finset A) (Y : Finset B) : Finset B :=
  Y.filter fun y => ∀ x ∈ S, R x y

/-- Number of ordered pairs in a bipartite relation restricted to `X × Y`. -/
noncomputable def mass (R : A → B → Prop) (X : Finset A) (Y : Finset B) : ℕ :=
  ∑ y ∈ Y, (neighbors R X y).card

@[simp] theorem mem_neighbors (R : A → B → Prop) (X : Finset A) (x : A) (y : B) :
    x ∈ neighbors R X y ↔ x ∈ X ∧ R x y := by simp [neighbors]
@[simp] theorem mem_common (R : A → B → Prop) (S : Finset A) (Y : Finset B) (y : B) :
    y ∈ common R S Y ↔ y ∈ Y ∧ ∀ x ∈ S, R x y := by simp [common]

theorem mass_eq_card_pairs (R : A → B → Prop) (X : Finset A) (Y : Finset B) :
    mass R X Y = ((X ×ˢ Y).filter fun p => R p.1 p.2).card := by
  simp only [mass, neighbors, Finset.card_filter, Finset.sum_product]
  rw [Finset.sum_comm]

/-- The exact `M`-subset double count. -/
theorem sum_common_eq_sum_choose (R : A → B → Prop) (X : Finset A) (Y : Finset B) (M : ℕ) :
    ∑ S ∈ X.powersetCard M, (common R S Y).card =
      ∑ y ∈ Y, ((neighbors R X y).card).choose M := by
  simp only [common, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have hfilter : (X.powersetCard M).filter (fun S => ∀ x ∈ S, R x y) =
      (neighbors R X y).powersetCard M := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSX, hcard⟩, hR⟩
      exact ⟨fun x hx => (mem_neighbors R X x y).mpr ⟨hSX hx, hR x hx⟩, hcard⟩
    · rintro ⟨hSN, hcard⟩
      exact ⟨⟨fun x hx => ((mem_neighbors R X x y).mp (hSN hx)).1, hcard⟩,
        fun x hx => ((mem_neighbors R X x y).mp (hSN hx)).2⟩
  rw [← Finset.card_filter, hfilter, Finset.card_powersetCard]

/-- A useful elementary lower bound for the falling-factorial polynomial. -/
theorem pow_le_descPochhammer (M : ℕ) (a b : ℝ) (hb : 0 ≤ b)
    (h : b + (M : ℝ) - 1 ≤ a) : b ^ M ≤ (descPochhammer ℝ M).eval a := by
  rw [descPochhammer_eval_eq_prod_range]
  calc
    b ^ M = ∏ _i ∈ Finset.range M, b := by simp
    _ ≤ ∏ i ∈ Finset.range M, (a - i) := by
      apply Finset.prod_le_prod (fun _ _ => hb)
      intro i hi
      have hi' : (i : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast (Finset.mem_range.mp hi)
      linarith

/-- **Manuscript Lemma 1.** Density at least `p`, together with
`p |X| ≥ 2(M-1)` and `|X| ≥ M`, yields `M` distinct left vertices with at least
`(p/2)^M |Y|` common right neighbours. The empty right side is allowed. -/
theorem exists_common_neighborhood (R : A → B → Prop) (X : Finset A) (Y : Finset B)
    (p : ℝ) (M : ℕ) (hp : 0 ≤ p) (hM : 0 < M) (hXM : M ≤ X.card)
    (hdensity : p * (X.card : ℝ) * (Y.card : ℝ) ≤ (mass R X Y : ℝ))
    (hthreshold : 2 * ((M : ℝ) - 1) ≤ p * (X.card : ℝ)) :
    ∃ S ⊆ X, S.card = M ∧ (p / 2) ^ M * (Y.card : ℝ) ≤ (common R S Y).card := by
  have hsubsets : (X.powersetCard M).Nonempty := Finset.powersetCard_nonempty.mpr hXM
  by_cases hY : Y = ∅
  · obtain ⟨S, hS⟩ := hsubsets
    obtain ⟨hSX, hSM⟩ := Finset.mem_powersetCard.mp hS
    exact ⟨S, hSX, hSM, by simp [hY, common]⟩
  have hYpos : 0 < (Y.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hY)
  have hYne : (Y.card : ℝ) ≠ 0 := ne_of_gt hYpos
  let avg : ℝ := ∑ y ∈ Y, (1 / (Y.card : ℝ)) * ((neighbors R X y).card : ℝ)
  have havg_eq : avg = (∑ y ∈ Y, ((neighbors R X y).card : ℝ)) / (Y.card : ℝ) := by
    dsimp [avg]
    rw [← Finset.mul_sum]
    ring
  have havg : p * (X.card : ℝ) ≤ avg := by
    rw [havg_eq]
    apply (le_div_iff₀ hYpos).mpr
    simpa only [mass, Nat.cast_sum] using hdensity
  have hMreal : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hJavg : (M : ℝ) - 1 ≤ avg := by linarith
  have hweights : ∑ _y ∈ Y, (1 / (Y.card : ℝ)) = 1 := by
    simp [hYne]
  have hJ := descPochhammer_eval_div_factorial_le_sum_choose (ne_of_gt hM)
    (t := Y) (fun y => (neighbors R X y).card) (fun _ => 1 / (Y.card : ℝ))
    (fun _ _ => by positivity) hweights hJavg
  have hJ' : (Y.card : ℝ) * ((descPochhammer ℝ M).eval avg / (M.factorial : ℝ)) ≤
      ∑ y ∈ Y, (((neighbors R X y).card).choose M : ℝ) := by
    calc
      _ ≤ (Y.card : ℝ) * ∑ y ∈ Y,
          (1 / (Y.card : ℝ)) * (((neighbors R X y).card).choose M : ℝ) :=
        mul_le_mul_of_nonneg_left hJ hYpos.le
      _ = _ := by rw [← Finset.mul_sum]; field_simp
  have hprod : ((p / 2) * (X.card : ℝ)) ^ M ≤ (descPochhammer ℝ M).eval avg := by
    apply pow_le_descPochhammer M avg _ (by positivity)
    nlinarith
  have hfac : 0 < (M.factorial : ℝ) := by exact_mod_cast M.factorial_pos
  have hsum : ∑ _S ∈ X.powersetCard M, ((p / 2) ^ M * (Y.card : ℝ)) ≤
      ∑ S ∈ X.powersetCard M, ((common R S Y).card : ℝ) := by
    calc
      _ = (X.card.choose M : ℝ) * ((p / 2) ^ M * (Y.card : ℝ)) := by
        simp [Finset.card_powersetCard]
      _ ≤ ((X.card : ℝ) ^ M / (M.factorial : ℝ)) * ((p / 2) ^ M * (Y.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div M X.card) (by positivity)
      _ = (Y.card : ℝ) * (((p / 2) * (X.card : ℝ)) ^ M / (M.factorial : ℝ)) := by
        rw [mul_pow]
        ring
      _ ≤ (Y.card : ℝ) * ((descPochhammer ℝ M).eval avg / (M.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod hfac.le) hYpos.le
      _ ≤ ∑ y ∈ Y, (((neighbors R X y).card).choose M : ℝ) := hJ'
      _ = _ := by exact_mod_cast (sum_common_eq_sum_choose R X Y M).symm
  obtain ⟨S, hS, hlarge⟩ := Finset.exists_le_of_sum_le hsubsets hsum
  obtain ⟨hSX, hSM⟩ := Finset.mem_powersetCard.mp hS
  exact ⟨S, hSX, hSM, hlarge⟩

end Erdos571Proof.Paths.Density
