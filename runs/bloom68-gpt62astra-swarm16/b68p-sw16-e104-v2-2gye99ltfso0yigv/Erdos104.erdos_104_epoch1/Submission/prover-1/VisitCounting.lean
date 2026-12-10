import Mathlib

/-!
# Three pins with many simple ordinary visits

`sites` is the finite set on which multiplicities are counted; it can be `Finset.univ`
when the place type is finite. A repeated visit of multiplicity `n ≥ 2` costs at most
`2 * (n - 1)` to discard. The exceptional sites cost at most `bad.card` per pin,
whereas the poles outside `bad` cost at most `RP.card` over **all** pins.

`exists_three_good_of_budget` uses the resulting additive loss budget directly;
`exists_three_good` gives sufficient bounds in terms of `A, B, C, e`. Neither needs
the upper bound `total sites z i ≤ H + A`: we bound the shortfall of each *good count*
from `H`, so an unusually large count cannot cancel another pin's shortfall.
Ordinary-site uniqueness is used separately by `good_disjoint` and `card_biUnion_good`.
-/

set_option autoImplicit false

namespace Erdos104.VisitCounting

variable {V : Type*} {m : ℕ}

/-- The total multiplicity at a pin. -/
def total (sites : Finset V) (z : Fin m → V → ℕ) (i : Fin m) : ℕ :=
  ∑ v ∈ sites, z i v

/-- Total excess, with truncated subtraction (in particular a missing visit costs zero). -/
def excess (sites : Finset V) (z : Fin m → V → ℕ) : ℕ :=
  ∑ i, ∑ v ∈ sites, (z i v - 1)

/-- At a counted pole outside `bad`, at most one pin has positive multiplicity. -/
def PoleUnique (sites bad RP : Finset V) (z : Fin m → V → ℕ) : Prop :=
  ∀ v ∈ sites, v ∉ bad → v ∈ RP → ∀ {i j : Fin m}, 0 < z i v → 0 < z j v → i = j

/-- A counted ordinary site can be a simple visit of at most one pin. -/
def SimpleUnique (sites bad RP : Finset V) (z : Fin m → V → ℕ) : Prop :=
  ∀ v ∈ sites, v ∉ bad → v ∉ RP → ∀ {i j : Fin m}, z i v = 1 → z j v = 1 → i = j

variable [DecidableEq V]

/-- Simple visits of pin `i` that are neither exceptional nor poles. -/
def good (sites bad RP : Finset V) (z : Fin m → V → ℕ) (i : Fin m) : Finset V :=
  sites.filter fun v => v ∉ bad ∧ v ∉ RP ∧ z i v = 1

variable {sites bad RP : Finset V} {z : Fin m → V → ℕ}

@[simp] theorem mem_good {i : Fin m} {v : V} :
    v ∈ good sites bad RP z i ↔ v ∈ sites ∧ v ∉ bad ∧ v ∉ RP ∧ z i v = 1 :=
  Finset.mem_filter

/-- Good sites of distinct pins are disjoint under ordinary-site uniqueness. -/
theorem good_disjoint (h : SimpleUnique sites bad RP z) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (good sites bad RP z i) (good sites bad RP z j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  obtain ⟨hv, hb, hr, h₁⟩ := mem_good.mp hi
  exact hij (h v hv hb hr h₁ (mem_good.mp hj).2.2.2)

/-- Thus a sum of good counts counts that many *distinct* sites. -/
theorem card_biUnion_good (h : SimpleUnique sites bad RP z) (p : Finset (Fin m)) :
    (p.biUnion (good sites bad RP z)).card = ∑ i ∈ p, (good sites bad RP z i).card := by
  apply Finset.card_biUnion
  intro i _ j _ hij
  exact good_disjoint h hij

private def poleVisits (sites bad RP : Finset V) (z : Fin m → V → ℕ) (i : Fin m) : Finset V :=
  sites.filter fun v => v ∉ bad ∧ v ∈ RP ∧ 0 < z i v

private theorem sum_poleVisits_le (h : PoleUnique sites bad RP z) :
    ∑ i, (poleVisits sites bad RP z i).card ≤ RP.card := by
  calc
    _ = (Finset.univ.biUnion (poleVisits sites bad RP z)).card := by
      symm
      apply Finset.card_biUnion
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro v hi hj
      obtain ⟨hv, hb, hr, h₁⟩ := Finset.mem_filter.mp hi
      exact hij (h v hv hb hr h₁ (Finset.mem_filter.mp hj).2.2.2)
    _ ≤ _ := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hi).2.2.1

private theorem total_le_good_add_losses (i : Fin m) :
    total sites z i ≤ (good sites bad RP z i).card + bad.card + (poleVisits sites bad RP z i).card +
      2 * ∑ v ∈ sites, (z i v - 1) := by
  have hbad : (sites.filter fun v => v ∈ bad).card ≤ bad.card :=
    Finset.card_le_card fun _ hv => (Finset.mem_filter.mp hv).2
  calc
    _ ≤ (good sites bad RP z i).card + (sites.filter fun v => v ∈ bad).card +
          (poleVisits sites bad RP z i).card + 2 * ∑ v ∈ sites, (z i v - 1) := by
      simp only [total, good, poleVisits, Finset.card_filter, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro v _
      by_cases h : z i v = 1
      · by_cases hb : v ∈ bad <;> by_cases hr : v ∈ RP <;> simp [h, hb, hr]
      · have : z i v ≤ 2 * (z i v - 1) := by omega
        omega
    _ ≤ _ := by omega

/-- Aggregate loss of good visits relative to `H`, counting no negative shortfalls. -/
theorem sum_shortfall_le {H A : ℕ} (hlow : ∀ i, H - A ≤ total sites z i)
    (hpole : PoleUnique sites bad RP z) :
    ∑ i, (H - (good sites bad RP z i).card) ≤
      m * (A + bad.card) + RP.card + 2 * excess sites z := by
  calc
    _ ≤ ∑ i, (A + bad.card + (poleVisits sites bad RP z i).card +
          2 * ∑ v ∈ sites, (z i v - 1)) := by
      apply Finset.sum_le_sum
      intro i _
      have h₁ := hlow i
      have h₂ := total_le_good_add_losses (sites := sites) (bad := bad) (RP := RP) (z := z) i
      omega
    _ = m * (A + bad.card) + (∑ i, (poleVisits sites bad RP z i).card) + 2 * excess sites z := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, excess]
    _ ≤ _ := by have := sum_poleVisits_le hpole; omega

/-- Three distinct pins, each strictly above three quarters (no rounding), whose
combined count also beats the specified coefficient error. -/
def ThreeLarge (g : Fin m → ℕ) (H coeffErr : ℕ) : Prop :=
  ∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    3 * H < 4 * g i ∧ 3 * H < 4 * g j ∧ 3 * H < 4 * g k ∧
    2 * H + coeffErr < g i + g j + g k

private theorem threeLarge_of_shortfall (g : Fin m → ℕ) {H coeffErr : ℕ}
    (hgap : 4 * (∑ i, (H - g i)) + 2 * H < m * H) (herr : 4 * coeffErr ≤ H) :
    ThreeLarge g H coeffErr := by
  let large := Finset.univ.filter fun i => 3 * H < 4 * g i
  have hcard : 2 < large.card := by
    by_contra! hfew
    -- A pin not in `large` contributes at least a quarter of `H` in shortfall.
    have h : m * H ≤ large.card * H + 4 * ∑ i, (H - g i) := calc
      _ = ∑ _i : Fin m, H := by simp
      _ ≤ ∑ i, ((if 3 * H < 4 * g i then H else 0) + 4 * (H - g i)) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> omega
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter _ (fun _ => H)]
        simp [large]
    have := Nat.mul_le_mul_right H hfew
    omega
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hcard
  simp only [large, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  exact ⟨i, j, k, hij, hik, hjk, hi, hj, hk, by omega⟩

/-- Constant-free version: even two large pins cannot account for the good counts
if four times the loss budget plus `2 * H` is strictly less than `m * H`. -/
theorem exists_three_good_of_budget {H A coeffErr : ℕ}
    (hlow : ∀ i, H - A ≤ total sites z i) (hpole : PoleUnique sites bad RP z)
    (hgap : 4 * (m * (A + bad.card) + RP.card + 2 * excess sites z) + 2 * H < m * H)
    (herr : 4 * coeffErr ≤ H) :
    ThreeLarge (fun i => (good sites bad RP z i).card) H coeffErr := by
  apply threeLarge_of_shortfall _ _ herr
  have := sum_shortfall_le hlow hpole
  omega

/-- A convenient large-parameter regime. In particular `e` need not be an absolute
constant: `16 * e ≤ m` suffices once `m ≥ 64`. No disjointness of `bad` and `RP`
or uniqueness on `bad` is assumed. -/
theorem exists_three_good {H A B C e coeffErr : ℕ}
    (hlow : ∀ i, H - A ≤ total sites z i) (hpole : PoleUnique sites bad RP z)
    (hbad : bad.card ≤ B) (hrp : RP.card ≤ H) (hexcess : excess sites z ≤ e * H + C)
    (hm : 64 ≤ m) (he : 16 * e ≤ m) (hH : 0 < H) (hAB : 16 * (A + B) ≤ H)
    (hC : C ≤ H) (herr : 4 * coeffErr ≤ H) :
    ThreeLarge (fun i => (good sites bad RP z i).card) H coeffErr := by
  apply exists_three_good_of_budget hlow hpole _ herr
  have hfixed : 16 * (A + bad.card) ≤ H :=
    (Nat.mul_le_mul_left 16 (Nat.add_le_add_left hbad A)).trans hAB
  nlinarith only [Nat.mul_le_mul_left m hfixed, Nat.mul_le_mul_right H he,
    Nat.mul_le_mul_right H hm, hH, hrp, hexcess, hC]

end Erdos104.VisitCounting
