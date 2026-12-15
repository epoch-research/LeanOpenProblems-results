import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary consequences of an asymptotic sumset representation

Keep the original summands (including 0 if present). This allows the estimates to be used
simultaneously at different truncation heights.
-/

open Finset Filter
open scoped Pointwise

namespace Erdos431

/-- The two implications of the eventual equality, with a common threshold. -/
structure Decomposition (A B : Set ℕ) (k : ℕ) : Prop where
  sums : ∀ ⦃a b⦄, a ∈ A → b ∈ B → k ≤ a + b → (a + b).Prime
  covers : ∀ ⦃p : ℕ⦄, k ≤ p → p.Prime → ∃ a ∈ A, ∃ b ∈ B, a + b = p

variable {A B : Set ℕ} {k : ℕ}

theorem decomposition_of_eventualEq
    (h : (A + B : Set ℕ) =ᶠ[cofinite] {p | p.Prime}) : ∃ k, Decomposition A B k := by
  rw [Nat.cofinite_eq_atTop] at h
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  have he (n : ℕ) (hn : k ≤ n) : n ∈ A + B ↔ n.Prime := Iff.of_eq (hk n hn)
  refine ⟨k, ?_, ?_⟩
  · exact fun a b ha hb hab ↦ (he (a + b) hab).1 (Set.mem_add.mpr ⟨a, ha, b, hb, rfl⟩)
  · exact fun p hp hprime ↦ Set.mem_add.mp ((he p hp).2 hprime)

theorem Decomposition.symm (h : Decomposition A B k) : Decomposition B A k where
  sums a b ha hb hk := by rw [add_comm] at hk ⊢; exact h.sums hb ha hk
  covers p hk hp := by
    obtain ⟨a, ha, b, hb, hab⟩ := h.covers hk hp
    exact ⟨b, hb, a, ha, (add_comm _ _).trans hab⟩

/-- Finite section through `x`, inclusive. -/
noncomputable def sectionLe (S : Set ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (range (x + 1)).filter (· ∈ S)

@[simp] theorem mem_sectionLe {S : Set ℕ} {x n : ℕ} :
    n ∈ sectionLe S x ↔ n ≤ x ∧ n ∈ S := by
  classical
  simp [sectionLe]

theorem Decomposition.count (h : Decomposition A B k) (x : ℕ) :
    Nat.primeCounting x ≤ k + #(sectionLe A x) * #(sectionLe B x) := by
  let s := sectionLe A x ×ˢ sectionLe B x
  have hsub : Nat.primesLE x ⊆ range k ∪ s.image (fun z ↦ z.1 + z.2) := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    by_cases hpk : k ≤ p
    · obtain ⟨a, ha, b, hb, hab⟩ := h.covers hpk hpr
      have hm : (a,b) ∈ s := mem_product.mpr
        ⟨mem_sectionLe.mpr ⟨by omega, ha⟩, mem_sectionLe.mpr ⟨by omega, hb⟩⟩
      exact mem_union.mpr (.inr (mem_image.mpr ⟨(a,b), hm, hab⟩))
    · exact mem_union.mpr (.inl (mem_range.mpr (lt_of_not_ge hpk)))
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_range]
  exact Nat.add_le_add_left (card_image_le.trans (card_product _ _).le) _


open Real in
/-- The prime number lower bound forces many pairs at *every* sufficiently large scale. -/
theorem Decomposition.many_pairs (h : Decomposition A B k) :
    ∀ᶠ n : ℕ in atTop, log 2 / 2 * n ≤
      (#(sectionLe A n) : ℝ) * #(sectionLe B n) * log n := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  let c : ℝ := log 2 / 2 / ((k : ℝ) + 2)
  have hc : 0 < c := by unfold c; positivity
  have ho := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (isLittleO_log_id_atTop.def hc)
  filter_upwards [ho, eventually_ge_atTop 2] with n hlog hn
  change ‖log (n : ℝ)‖ ≤ c * ‖(n : ℝ)‖ at hlog
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hnl : 0 ≤ log n := log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hnl, Real.norm_of_nonneg hn0.le] at hlog
  have h1 : ((k : ℝ) + 2) * log n ≤ log 2 / 2 * n := by
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (k : ℝ) + 2 by positivity)
    have hc2 : ((k : ℝ) + 2) * c = log 2 / 2 := by
      unfold c
      exact mul_div_cancel₀ _ (by positivity)
    rwa [← mul_assoc, hc2] at hmul
  have h2 : log ((n : ℝ) + 1) ≤ log n + log n := by
    rw [← log_mul hn0.ne' hn0.ne']
    exact log_le_log (by positivity) (by nlinarith)
  have h3 := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  have h4 : (n.primeCounting : ℝ) ≤ (k : ℝ) +
      (#(sectionLe A n) : ℝ) * #(sectionLe B n) := by exact_mod_cast h.count n
  linarith only [h1, h2, h3, mul_le_mul_of_nonneg_right h4 hnl]

/-- No sum with at least one large summand can vanish modulo a smaller modulus. -/
theorem Decomposition.avoid (h : Decomposition A B k) {a b m : ℕ}
    (ha : a ∈ A) (hb : b ∈ B) (hm : 1 < m) (hn : k ≤ a + b) (hgt : m < a + b) :
    ¬ m ∣ a + b := by
  intro hd
  exact ((Nat.dvd_prime (h.sums ha hb hn)).mp hd).elim hm.ne' hgt.ne

theorem Decomposition.tail_disjoint (h : Decomposition A B k) {m : ℕ} (hm : 1 < m) :
    Disjoint ((fun a : ℕ ↦ (a : ZMod m)) '' A)
      ((fun b : ℕ ↦ -(b : ZMod m)) '' {b | b ∈ B ∧ k ≤ b ∧ m < b}) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, ⟨hb, hbk, hbm⟩, he⟩
  apply h.avoid ha hb hm (by omega) (by omega)
  dsimp only at he
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← he, neg_add_cancel]

/-- In particular every element of one summand has parity opposite to every element of
    the other summand, even in the exceptional initial interval. -/
theorem Decomposition.parity (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) : ¬ 2 ∣ a + b := by
  obtain ⟨x, hx, hx'⟩ := hA.exists_gt (k + 2)
  obtain ⟨y, hy, hy'⟩ := hB.exists_gt (k + 2)
  have hxy := h.avoid hx hy (show 1 < 2 by decide) (by omega) (by omega)
  have hxb := h.avoid hx hb (show 1 < 2 by decide) (by omega) (by omega)
  have hay := h.avoid ha hy (show 1 < 2 by decide) (by omega) (by omega)
  omega

theorem Decomposition.eq_of_dvd (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite)
    {a b m : ℕ} (ha : a ∈ A) (hb : b ∈ B) (hm : 1 < m) (hk : k ≤ m) (hd : m ∣ a + b) :
    a + b = m := by
  have hpos : 0 < a + b := Nat.pos_of_ne_zero (fun he ↦ h.parity hA hB ha hb (he ▸ dvd_zero _))
  have hle := Nat.le_of_dvd hpos hd
  exact ((Nat.dvd_prime (h.sums ha hb (hk.trans hle))).mp hd).resolve_left hm.ne' |>.symm

/-- Every prime representation creates a residue class in which no other element of either
    summand is possible on the corresponding side. -/
theorem Decomposition.private_classes (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite)
    {p a b : ℕ} (hp : p.Prime) (hk : k ≤ p) (ha : a ∈ A) (hb : b ∈ B) (hab : a + b = p) :
    (∀ a' ∈ A, a' ≡ a [MOD p] → a' = a) ∧ (∀ b' ∈ B, b' ≡ b [MOD p] → b' = b) := by
  have he : a + b ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (hab.symm ▸ dvd_rfl)
  constructor
  · intro a' ha' hmod
    have hd := Nat.modEq_zero_iff_dvd.mp ((hmod.add_right b).trans he)
    exact Nat.add_right_cancel ((h.eq_of_dvd hA hB ha' hb hp.one_lt hk hd).trans hab.symm)
  · intro b' hb' hmod
    have hd := Nat.modEq_zero_iff_dvd.mp ((hmod.add_left a).trans he)
    exact Nat.add_left_cancel ((h.eq_of_dvd hA hB ha hb' hp.one_lt hk hd).trans hab.symm)

end Erdos431
