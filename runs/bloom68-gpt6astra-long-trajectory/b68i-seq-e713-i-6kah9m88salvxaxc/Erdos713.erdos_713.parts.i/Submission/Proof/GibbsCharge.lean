import Submission.Proof.GibbsDual

/-! Rank-four saturation charge. The old weights need not be positive and need
not have the same support as the new (strictly positive) weighting. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Gibbs713.FiniteDual
open Finset
noncomputable section
universe u v
variable {Q : Type u} {E : Type v} [Fintype Q] [Fintype E] [DecidableEq E]

def activeCount (I : Q → Finset E) (lam : E → ℝ) (q : Q) : ℕ :=
  ((I q).filter (fun e => 0 < lam e)).card

def freeMass (I : Q → Finset E) (lam : E → ℝ) (w : Q → ℝ) : ℝ :=
  ∑ q, if activeCount I lam q = 0 then w q else 0

theorem activeCount_eq_zero (I : Q → Finset E) (lam : E → ℝ)
    (hlam : ∀ e, 0 ≤ lam e) (q : Q) :
    activeCount I lam q = 0 ↔ ∀ e ∈ I q, lam e = 0 := by
  simp only [activeCount, card_eq_zero, filter_eq_empty_iff, not_lt]
  exact ⟨fun h e he => le_antisymm (h he) (hlam e), fun h e he => (h e he).le⟩

theorem expWeight_pos {b : ℝ} (hb : 0 < b) (I : Q → Finset E) (lam : E → ℝ) (q : Q) :
    0 < expWeight I b lam q := mul_pos hb (Real.exp_pos _)

theorem expWeight_le {b : ℝ} (hb : 0 ≤ b) (I : Q → Finset E) (lam : E → ℝ)
    (hlam : ∀ e, 0 ≤ lam e) (q : Q) : expWeight I b lam q ≤ b := by
  apply mul_le_of_le_one_right hb
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg (fun e _ => hlam e)))

theorem expWeight_eq_prod (I : Q → Finset E) (b : ℝ) (lam : E → ℝ) (q : Q) :
    expWeight I b lam q = b * ∏ e ∈ I q, Real.exp (-lam e) := by
  rw [expWeight, price, ← sum_neg_distrib, Real.exp_sum]

theorem expWeight_eq_cap_of_free (I : Q → Finset E) (b : ℝ) (lam : E → ℝ)
    (hlam : ∀ e, 0 ≤ lam e) (q : Q) (h : activeCount I lam q = 0) :
    expWeight I b lam q = b := by
  have he := (activeCount_eq_zero I lam hlam q).mp h
  have hs : price I lam q = 0 := sum_eq_zero he
  simp [expWeight, hs]

theorem active_load_recount (I : Q → Finset E) (lam : E → ℝ) (w : Q → ℝ) :
    (∑ e, if 0 < lam e then load I w e else 0) =
      ∑ q, (activeCount I lam q : ℝ) * w q := by
  classical
  calc
    _ = ∑ e, ∑ q, if e ∈ (I q).filter (fun e => 0 < lam e) then w q else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases he : 0 < lam e <;> simp [load, he]
    _ = ∑ q, ∑ e, if e ∈ (I q).filter (fun e => 0 < lam e) then w q else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro q _
      rw [← sum_filter]
      have hf : univ.filter (fun e => e ∈ (I q).filter (fun e => 0 < lam e)) =
          (I q).filter (fun e => 0 < lam e) := by ext e; simp
      rw [hf, sum_const, nsmul_eq_mul]
      rfl

/-- The sharpened charge: old mass ≤ 4 new mass − 3 free mass.
Only saturated positive-multiplier edges are charged. -/
theorem rank_four_charge (I : Q → Finset E) (hI : ∀ q, (I q).card ≤ 4)
    {b : ℝ} (hb : 0 ≤ b) (w0 : Q → ℝ)
    (hw0 : ∀ q, 0 ≤ w0 q) (hcap : ∀ q, w0 q ≤ b)
    (lam : E → ℝ) (hlam : ∀ e, 0 ≤ lam e)
    (hsat : ∀ e, 0 < lam e → load I (expWeight I b lam) e = load I w0 e) :
    (∑ q, w0 q) ≤ 4 * (∑ q, expWeight I b lam q) -
      3 * freeMass I lam (expWeight I b lam) := by
  classical
  let w := expWeight I b lam
  have hfree (q : Q) (hq : activeCount I lam q = 0) : w q = b :=
    expWeight_eq_cap_of_free I b lam hlam q hq
  have hp (q : Q) : w0 q ≤ (if activeCount I lam q = 0 then w q else 0) +
      (activeCount I lam q : ℝ) * w0 q := by
    by_cases hq : activeCount I lam q = 0
    · simpa [hq, hfree q hq] using hcap q
    · have hc : (1 : ℝ) ≤ activeCount I lam q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
      simpa [hq] using (mul_le_mul_of_nonneg_right hc (hw0 q))
  have heq : (∑ q, (activeCount I lam q : ℝ) * w0 q) =
      ∑ q, (activeCount I lam q : ℝ) * w q := by
    rw [← active_load_recount I lam w0, ← active_load_recount I lam w]
    apply sum_congr rfl
    intro e _
    by_cases he : 0 < lam e
    · simp [he, hsat e he, w]
    · simp [he]
  have hcount (q : Q) : (if activeCount I lam q = 0 then w q else 0) +
      (activeCount I lam q : ℝ) * w q ≤
        4 * w q - 3 * (if activeCount I lam q = 0 then w q else 0) := by
    by_cases hq : activeCount I lam q = 0
    · simp only [hq, if_true, Nat.cast_zero, zero_mul, add_zero]
      linarith
    · have hc : (activeCount I lam q : ℝ) ≤ 4 := by
        exact_mod_cast (card_filter_le (I q) (fun e => 0 < lam e)).trans (hI q)
      have hw : 0 ≤ w q := mul_nonneg hb (Real.exp_pos _).le
      simpa only [if_neg hq, zero_add, mul_zero, sub_zero] using mul_le_mul_of_nonneg_right hc hw
  calc
    (∑ q, w0 q) ≤ ∑ q, ((if activeCount I lam q = 0 then w q else 0) +
        (activeCount I lam q : ℝ) * w0 q) := sum_le_sum (fun q _ => hp q)
    _ = ∑ q, ((if activeCount I lam q = 0 then w q else 0) +
        (activeCount I lam q : ℝ) * w q) := by rw [sum_add_distrib, sum_add_distrib, heq]
    _ ≤ ∑ q, (4 * w q - 3 * (if activeCount I lam q = 0 then w q else 0)) :=
      sum_le_sum (fun q _ => hcount q)
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum]; rfl

/-- Unconditional finite rank-four bounded-factor construction. Capacities are
the actual old loads. Neither a factorization nor a multiplier is an input. -/
theorem exists_bounded_product (I : Q → Finset E) (hI : ∀ q, (I q).card ≤ 4)
    {b : ℝ} (hb : 0 < b) (w0 : Q → ℝ)
    (hw0 : ∀ q, 0 ≤ w0 q) (hcap : ∀ q, w0 q ≤ b)
    (hC : ∀ e, 0 < load I w0 e) :
    ∃ (t lam : E → ℝ) (w : Q → ℝ),
      (∀ e, 0 < t e ∧ t e ≤ 1 ∧ 0 ≤ lam e ∧ t e = Real.exp (-lam e)) ∧
      (∀ q, w q = b * ∏ e ∈ I q, t e) ∧
      (∀ q, 0 < w q ∧ w q ≤ b) ∧
      (∀ e, load I w e ≤ load I w0 e ∧ lam e * (load I w0 e - load I w e) = 0) ∧
      (∑ q, w0 q) ≤ 4 * (∑ q, w q) - 3 * freeMass I lam w ∧
      (∑ q, w0 q) / 4 ≤ ∑ q, w q := by
  classical
  obtain ⟨lam,hlam,hload,hsat⟩ := exists_dual_solution I hb.le (load I w0) hC
  have hcharge := rank_four_charge I hI hb.le w0 hw0 hcap lam hlam hsat
  have hf : 0 ≤ freeMass I lam (expWeight I b lam) := by
    apply sum_nonneg
    intro q _
    split_ifs <;> first | exact (expWeight_pos hb I lam q).le | exact le_rfl
  refine ⟨fun e => Real.exp (-lam e), lam, expWeight I b lam, ?_,
    expWeight_eq_prod I b lam, ?_, ?_, hcharge, by linarith⟩
  · intro e
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hlam e)), hlam e, rfl⟩
  · intro q
    exact ⟨expWeight_pos hb I lam q, expWeight_le hb.le I lam hlam q⟩
  · intro e
    refine ⟨hload e, ?_⟩
    by_cases he : lam e = 0
    · simp [he]
    · rw [hsat e (lt_of_le_of_ne (hlam e) (Ne.symm he)), sub_self, mul_zero]

/-- Unused edge coordinates do not require positive capacities. This is the
version that includes isolated host vertices and nonedges without a fake budget. -/
theorem exists_dual_solution_on_support (I : Q → Finset E) {b : ℝ} (hb : 0 ≤ b)
    (w0 : Q → ℝ) (hC : ∀ e, (∃ q, e ∈ I q) → 0 < load I w0 e) :
    ∃ lam : E → ℝ, (∀ e, 0 ≤ lam e) ∧
      (∀ e, load I (expWeight I b lam) e ≤ load I w0 e) ∧
      (∀ e, 0 < lam e → load I (expWeight I b lam) e = load I w0 e) := by
  classical
  let C : E → ℝ := fun e => if ∃ q, e ∈ I q then load I w0 e else 1
  have hpos : ∀ e, 0 < C e := by
    intro e
    dsimp [C]
    split_ifs with he
    · exact hC e he
    · norm_num
  obtain ⟨lam,hlam,hl,hs⟩ := exists_dual_solution I hb C hpos
  have hz (e : E) (he : ¬∃ q, e ∈ I q) (w : Q → ℝ) : load I w e = 0 := by
    unfold load
    apply sum_eq_zero
    intro q _
    exact if_neg (fun h => he ⟨q,h⟩)
  refine ⟨lam,hlam,fun e => ?_,fun e he => ?_⟩
  · by_cases he : ∃ q, e ∈ I q
    · simpa [C,he] using hl e
    · rw [hz e he, hz e he]
  · by_cases hu : ∃ q, e ∈ I q
    · simpa [C,hu] using hs e he
    · rw [hz e hu, hz e hu]

/-- Rank-four product completion on every allowed coordinate, allowing unused
physical coordinates. Positive old loads are required only where incidence exists. -/
theorem exists_bounded_product_supported (I : Q → Finset E) (hI : ∀ q, (I q).card ≤ 4)
    {b : ℝ} (hb : 0 < b) (w0 : Q → ℝ)
    (hw0 : ∀ q, 0 ≤ w0 q) (hcap : ∀ q, w0 q ≤ b)
    (hC : ∀ e, (∃ q, e ∈ I q) → 0 < load I w0 e) :
    ∃ (t lam : E → ℝ) (w : Q → ℝ),
      (∀ e, 0 < t e ∧ t e ≤ 1 ∧ 0 ≤ lam e ∧ t e = Real.exp (-lam e)) ∧
      (∀ q, w q = b * ∏ e ∈ I q, t e) ∧
      (∀ q, 0 < w q ∧ w q ≤ b) ∧
      (∀ e, load I w e ≤ load I w0 e ∧ lam e * (load I w0 e - load I w e) = 0) ∧
      (∑ q, w0 q) ≤ 4 * (∑ q, w q) - 3 * freeMass I lam w ∧
      (∑ q, w0 q) / 4 ≤ ∑ q, w q := by
  classical
  obtain ⟨lam,hlam,hload,hsat⟩ := exists_dual_solution_on_support I hb.le w0 hC
  have hcharge := rank_four_charge I hI hb.le w0 hw0 hcap lam hlam hsat
  have hf : 0 ≤ freeMass I lam (expWeight I b lam) := by
    apply sum_nonneg
    intro q _
    split_ifs <;> first | exact (expWeight_pos hb I lam q).le | exact le_rfl
  refine ⟨fun e => Real.exp (-lam e), lam, expWeight I b lam, ?_,
    expWeight_eq_prod I b lam, ?_, ?_, hcharge, by linarith⟩
  · intro e
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hlam e)), hlam e, rfl⟩
  · intro q
    exact ⟨expWeight_pos hb I lam q, expWeight_le hb.le I lam hlam q⟩
  · intro e
    refine ⟨hload e, ?_⟩
    by_cases he : lam e = 0
    · simp [he]
    · rw [hsat e (lt_of_le_of_ne (hlam e) (Ne.symm he)), sub_self, mul_zero]

end
end Gibbs713.FiniteDual
