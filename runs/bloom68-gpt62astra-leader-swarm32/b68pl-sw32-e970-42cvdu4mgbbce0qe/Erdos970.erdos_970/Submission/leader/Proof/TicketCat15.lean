import Submission.Proof.Norm15
import Submission.Proof.ThinCore16
import Submission.Proof.ActualCost16

/-!
# Actual catalog tests for priced tickets

The model bin bound is obtained on the sampled natural primes before coloring.
The tiny period is the primorial at the lower edge of the actual medium shelf.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.SlotCost15
open Finset Filter HistLink15 Row15 PrimeBank15
open ThinJoin16 (BinsOK charge recip)
open scoped Classical
noncomputable section

/-- Every raw medium bin is bounded by the harmonic mass of the whole medium band,
which tends to `log 2 < 3/4`. The bound is uniform even in unoccupied bins. -/
theorem cat_rawcap : ∀ᶠ w : ℝ in atTop, ∀ k : ℕ,
    (∑ p ∈ medium w, charge (primeCost w) k p) ≤ 3/4 := by
  have h := (power_mass 1 2 (by norm_num) (by norm_num)).eventually_lt_const
    (show Real.log (2/1 : ℝ) < 3/4 by rw [div_one]; linarith [Real.log_two_lt_d9])
  filter_upwards [h] with w hw k
  calc
    _ ≤ ∑ p ∈ medium w, (p : ℝ)⁻¹ := by
      apply sum_le_sum; intro p _
      by_cases e : primeCost w p = k <;> simp [charge, recip, e, one_div]
    _ ≤ _ := by simpa only [medium, Real.rpow_one, Real.rpow_two] using hw.le

-- Relabeling the selected natural primes in the ambient label subtype preserves
-- the uncolored bin mass exactly (the selected_mass identity of BudgetThin16).
private theorem cat_selected (P S : Finset ℕ) (c : ℕ → ℕ) (k : ℕ) (hS : S ⊆ P) :
    Center16.bin (fun p : P ↦ c p) (Catalog16.mark P S recip) k = ∑ p ∈ S, charge c k p := by
  unfold Center16.bin
  calc
    _ = ∑ p : P, if (p : ℕ) ∈ S then charge c k p else 0 := by
      apply sum_congr rfl; intro p _
      by_cases hs : (p : ℕ) ∈ S <;> by_cases hk : c p = k <;> simp [Catalog16.mark, charge, hs, hk]
    _ = ∑ p ∈ P, if p ∈ S then charge c k p else 0 :=
      sum_coe_sort P (fun p : ℕ ↦ if p ∈ S then charge c k p else 0)
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hS]

/-- The tiny-wheel modulus is nonzero; no such premise is needed on a ticket. -/
scoped instance catPrimorialNeZero (z : ℕ) : NeZero (primorial z) := ⟨primorial_ne_zero z⟩

private structure CatBudget (w : ℝ) (K n : ℕ) (r : List ℕ) (S : Finset ℕ) : Prop where
  row : (n + 1 : ℝ) ≤ w ^ ((K + 2 : ℕ) : ℝ)
  primeSize : ∀ p ∈ S, (p : ℝ) ≤ w ^ ((K + 2 : ℕ) : ℝ)
  prime : ∀ p ∈ S, p.Prime
  rough : ∀ p ∈ S, (primorial ⌊w⌋₊).Coprime p
  rates : ∀ k ∈ r, rate w k ∈ Set.Ioc 0 1
  density : ∀ k ∈ r, Center16.bin (lc w)
    (Catalog16.mark (medium w) S (fun p ↦ 1 / (p : ℝ))) k ≤ rate w k
  safe : ∀ p : medium w, w ^ ((1 : ℝ) / 1000) ≤ rate w (lc w p) * (p : ℕ)

private theorem cat_budget {w η : ℝ} {K n t : ℕ} {r : List ℕ} {S : Finset ℕ}
    (hw₂ : 2 ≤ w) (hraw : ∀ k, (∑ p ∈ medium w, charge (primeCost w) k p) ≤ 3/4)
    (tk : Ticket w n K t r) (hn : (n : ℝ) ≤ w ^ (K+1)) (hs : S ⊆ medium w)
    (hη : η ≤ 1/4) (hg : BinsOK (medium w) S (primeCost w) r (rate w) η) :
    CatBudget w K n r S := by
  have hw : 1 ≤ w := by linarith
  have hw₀ := zero_le_one.trans hw
  have band (p : ℕ) (hp : p ∈ S) := (Mertens10.mem_primeBand hw₀ (sq_nonneg w)).mp (hs hp)
  have rates (k : ℕ) (hk : k ∈ r) : rate w k ∈ Set.Ioc 0 1 := by
    obtain ⟨p, hp, rfl⟩ := coords tk.actual k hk
    have h := atom w hw hp
    exact ⟨h.1, h.2.1⟩
  refine ⟨?_, ?_, fun p hp ↦ (band p hp).1, ?_, rates, ?_, ?_⟩
  · calc
      (n : ℝ) + 1 ≤ w^(K+1) + w^(K+1) := add_le_add hn (one_le_pow₀ hw)
      _ = w^(K+1) * 2 := (mul_two _).symm
      _ ≤ w^(K+1) * w := mul_le_mul_of_nonneg_left hw₂ (pow_nonneg hw₀ _)
      _ = _ := by rw [Real.rpow_natCast, pow_succ w (K+1)]
  · intro p hp
    rw [Real.rpow_natCast]
    exact (band p hp).2.2.trans (pow_le_pow_right₀ hw (by omega))
  · intro p hp
    have prime := (band p hp).1
    -- The lower edge of the ticket's true cost cell lies at or above w.
    obtain ⟨hlo, _, hc⟩ := cost_power w hw (hs hp)
    have hr : w < (p : ℝ) := calc
      w = w ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hw (le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hc)) (Nat.cast_nonneg _)))
      _ < _ := hlo
    exact (prime.coprime_iff_not_dvd.mpr (fun d ↦ (not_le.mpr ((Nat.floor_lt hw₀).mpr hr))
      (prime.dvd_primorial_iff.mp d))).symm
  · intro k hk
    change Center16.bin (fun p : medium w ↦ primeCost w p) (Catalog16.mark (medium w) S recip) k ≤ _
    rw [cat_selected _ _ _ _ hs]
    have h := (abs_le.mp (hg k hk)).2
    have hfull : (∑ p ∈ medium w, charge (primeCost w) k p) + η ≤ 1 := by linarith [hraw k]
    linarith only [h, mul_le_mul_of_nonneg_left hfull (rates k hk).1.le]
  · intro p
    exact (Real.rpow_le_rpow_of_exponent_le hw (by norm_num : (1 : ℝ)/1000 ≤ 997/1000)).trans
      (atom w hw p.property).2.2.2.1

/-- Uniform rarity of the actual affine catalog for every signed weight template
of size at most the same power that determines the test threshold. -/
theorem ticket_catalog_weighted (K : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ R : ℝ, ∀ᶠ w : ℝ in atTop,
      ∀ (n t : ℕ) (r : List ℕ), Ticket w n K t r → (n : ℝ) ≤ w ^ (K+1) →
      ∀ (S : Finset ℕ) (η : ℝ), S ⊆ medium w → η ≤ 1/4 →
        BinsOK (medium w) S (primeCost w) r (rate w) η →
      ∀ T : ℕ, 0 < T → primorial ⌊w⌋₊ * (∏ p ∈ S, p) ≤ T →
      ∀ (A : Fin (primorial ⌊w⌋₊) → ∀ p, Panel21.Arc p)
        (J : Fin (primorial ⌊w⌋₊) → Finset ℕ) (u : Fin (primorial ⌊w⌋₊) → ℕ → ℝ),
        (∀ x, J x ⊆ range n) → (∀ x j, j ∈ J x → |u x j| ≤ w^ν) →
        ((univ.filter (fun i : Fin T ↦ n * (r.map (rate w)).prod / w^ν ≤
          |ActualCost16.dev (medium w) S (lc w) (labels w) r A J u i|)).card : ℝ) ≤ T * w^(-R) := by
  obtain ⟨ν, hν, H⟩ := ActualCost16.sparse_catalog K ((1 : ℝ)/1000) (by norm_num)
  refine ⟨ν, hν, fun R ↦ ?_⟩
  filter_upwards [H R (K+2 : ℕ), cat_rawcap, eventually_ge_atTop (2 : ℝ)] with w h hraw hw
  intro n t r tk hn S η hs hη hg T hT hperiod A J u hJ hu
  let : NeZero T := NeZero.of_pos hT
  let : Nonempty (Fin r.length) := Fin.pos_iff_nonempty.mp (List.length_pos_iff.mpr tk.nonempty)
  have b := cat_budget hw hraw tk hn hs hη hg
  obtain ⟨hl, hf, ho⟩ := labels_data w (by linarith)
  exact h (primorial ⌊w⌋₊) T n (medium w) S (lc w) (labels w) r (rate w) A J u
    hl hf ho tk.order tk.length (by linarith only [b.row]) b.primeSize hperiod b.prime b.rough
    b.rates b.density (fun p _ ↦ b.safe p) tk.observation hJ hu

/-- A nominated ticket gives the actual (unit-weight) small-period arc test.
The exponent is fixed before the rarity power, the row, the paid mask, and
both the arc and slot templates are chosen. -/
theorem ticket_catalog (K : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ R : ℝ, ∀ᶠ w : ℝ in atTop,
      ∀ (n t : ℕ) (r : List ℕ), Ticket w n K t r → (n : ℝ) ≤ w ^ (K+1) →
      ∀ (S : Finset ℕ) (η : ℝ), S ⊆ medium w → η ≤ 1/4 →
        BinsOK (medium w) S (primeCost w) r (rate w) η →
      ∀ T : ℕ, 0 < T → primorial ⌊w⌋₊ * (∏ p ∈ S, p) ≤ T →
      ∀ (A : Fin (primorial ⌊w⌋₊) → ∀ p, Panel21.Arc p) (J : Fin (primorial ⌊w⌋₊) → Finset ℕ),
        (∀ x, J x ⊆ range n) →
        ((univ.filter (fun i : Fin T ↦ n * (r.map (rate w)).prod / w^ν ≤
          |ActualCost16.dev (medium w) S (lc w) (labels w) r A J (fun _ _ ↦ 1) i|)).card : ℝ)
          ≤ T * w^(-R) := by
  obtain ⟨ν, hν, H⟩ := ticket_catalog_weighted K
  refine ⟨ν, hν, fun R ↦ ?_⟩
  filter_upwards [H R, eventually_ge_atTop (1 : ℝ)] with w h hw
  intro n t r tk hn S η hs hη hg T hT hperiod A J hJ
  exact h n t r tk hn S η hs hη hg T hT hperiod A J (fun _ _ ↦ 1) hJ
    (fun _ _ _ ↦ by simpa only [abs_one] using Real.one_le_rpow hw hν.le)

/-- The union over all cuts of the slot template satisfies the same rarity
conclusion, even if the two endpoints are selected after seeing the full start. -/
theorem ticket_catalog_with_cut (K : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ R : ℝ, ∀ᶠ w : ℝ in atTop,
      ∀ (n t : ℕ) (r : List ℕ), Ticket w n K t r → (n : ℝ) ≤ w ^ (K+1) →
      ∀ (S : Finset ℕ) (η : ℝ), S ⊆ medium w → η ≤ 1/4 →
        BinsOK (medium w) S (primeCost w) r (rate w) η →
      ∀ T : ℕ, 0 < T → primorial ⌊w⌋₊ * (∏ p ∈ S, p) ≤ T →
      ∀ (A : Fin (primorial ⌊w⌋₊) → ∀ p, Panel21.Arc p)
        (J : Fin (primorial ⌊w⌋₊) → Finset ℕ) (u : Fin (primorial ⌊w⌋₊) → ℕ → ℝ),
        (∀ x, J x ⊆ range n) → (∀ x j, j ∈ J x → |u x j| ≤ w^ν) →
        ((univ.filter (fun i : Fin T ↦ ∃ a b : Fin (n+1), n * (r.map (rate w)).prod / w^ν ≤
          |ActualCost16.dev (medium w) S (lc w) (labels w) r A (Panel21.cut J a b) u i|)).card : ℝ)
          ≤ T * w^(-R) := by
  obtain ⟨ν, hν, H⟩ := ActualCost16.with_cut K ((1 : ℝ)/1000) (by norm_num)
  refine ⟨ν, hν, fun R ↦ ?_⟩
  filter_upwards [H R (K+2 : ℕ), cat_rawcap, eventually_ge_atTop (2 : ℝ)] with w h hraw hw
  intro n t r tk hn S η hs hη hg T hT hperiod A J u hJ hu
  let : NeZero T := NeZero.of_pos hT
  let : Nonempty (Fin r.length) := Fin.pos_iff_nonempty.mp (List.length_pos_iff.mpr tk.nonempty)
  have b := cat_budget hw hraw tk hn hs hη hg
  obtain ⟨hl, hf, ho⟩ := labels_data w (by linarith)
  exact h (primorial ⌊w⌋₊) T n (medium w) S (lc w) (labels w) r (rate w) A J u
    hl hf ho tk.order tk.length b.row b.primeSize hperiod b.prime b.rough
    b.rates b.density (fun p _ ↦ b.safe p) tk.observation hJ hu

end
end Erdos970.SlotCost15
