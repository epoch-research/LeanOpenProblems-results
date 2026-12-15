import Submission.GridDefs

/-!
# Simultaneous selection by exponential potentials

Sum over all functions on the finite set of coordinates. For each test, its
potential factors over the coordinates and has average at most one. Hence one
function controls the sum of the potentials of all tests.
-/

namespace Erdos172.Grid

namespace SelectAux

variable {E : Type} [Fintype E]

open scoped Classical in
/-- When `old` holds, at least one choice saves at least `1/2` in the sum of
`exp (-hit)`. This pays for the factor `exp r` charged in that case. -/
private lemma coordinate (r : ℝ) (hr : r * Fintype.card E = 1 / 2)
    (old : Prop) (test : E → Prop) (h : old → ∃ e, test e) :
    (∑ e, Real.exp (r * (if old then 1 else 0) - (if test e then 1 else 0))) ≤
      (Fintype.card E : ℝ) := by
  let z := r * (if old then 1 else 0)
  let f (e : E) := Real.exp (-(if test e then 1 else 0))
  have hf (e : E) : 0 ≤ 1 - f e := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    split <;> norm_num
  have hsave : z * Fintype.card E ≤ ∑ e, (1 - f e) := by
    by_cases ho : old
    · obtain ⟨e, he⟩ := h ho
      refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ 1 - f i)
        (fun i _ ↦ hf i) (Finset.mem_univ e))
      simp only [z, if_pos ho, mul_one, hr, f, if_pos he, Real.exp_neg]
      have htwo : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hi := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr htwo
      linarith
    · simp only [z, if_neg ho, mul_zero, zero_mul]
      exact Finset.sum_nonneg fun e _ ↦ hf e
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hsave
  have hsum : ∑ e, f e ≤ Real.exp (-z) * Fintype.card E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg z)
      (Nat.cast_nonneg (Fintype.card E)))
    rw [sub_mul, one_mul]
    linarith only [hsave]
  simp only [sub_eq_add_neg, Real.exp_add, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg z)).trans ?_
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Factor the sum of each potential over the space of choices, then average
its sum over the tests. -/
private lemma simultaneous [Nonempty E] {I T : Type} [Fintype I] (A : Finset T)
    (d : T → I → E → ℝ)
    (hd : ∀ a ∈ A, ∀ i, ∑ e, Real.exp (d a i e) ≤ (Fintype.card E : ℝ)) :
    ∃ p : I → E, ∀ a ∈ A, Real.exp (∑ i, d a i (p i)) ≤ (A.card : ℝ) := by
  classical
  let w (a : T) (p : I → E) := Real.exp (∑ i, d a i (p i))
  have hw (a : T) (ha : a ∈ A) : ∑ p, w a p ≤ ∑ _ : I → E, (1 : ℝ) := by
    calc
      ∑ p, w a p = ∏ i, ∑ e, Real.exp (d a i e) := by
        simp only [w, Real.exp_sum]
        exact (Fintype.prod_sum (fun (i : I) (e : E) ↦ Real.exp (d a i e))).symm
      _ ≤ ∏ _ : I, (Fintype.card E : ℝ) :=
        Finset.prod_le_prod (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
          (fun i _ ↦ hd a ha i)
      _ = ∑ _ : I → E, (1 : ℝ) := by simp
  have htotal : (∑ p, ∑ a ∈ A, w a p) ≤ ∑ _ : I → E, (A.card : ℝ) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hw).trans ?_
    simp [mul_comm]
  obtain ⟨p, -, hp⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htotal
  refine ⟨p, fun a ha ↦ ?_⟩
  exact (Finset.single_le_sum (f := fun u ↦ w u p) (fun _ _ ↦ Real.exp_nonneg _) ha).trans hp

/-- A linear lower bound on the number of coordinates suffices to absorb the
exponential bound on the number of tests. -/
private lemma growth (b : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ m : ℕ, ∀ L N : ℕ, m * L ≤ N → (b : ℝ) ^ L ≤ Real.exp (c * N) := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((b : ℝ) / c)
  have hb : (b : ℝ) ≤ Real.exp (c * m) := by
    refine ((div_le_iff₀' hc).mp hm).trans ?_
    linarith [Real.add_one_le_exp (c * m)]
  refine ⟨m, fun L N hN ↦ ?_⟩
  calc
    (b : ℝ) ^ L ≤ Real.exp (c * m) ^ L := pow_le_pow_left₀ (by positivity) hb _
    _ = Real.exp (c * ((m : ℝ) * L)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (c * N) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) hc.le)

end SelectAux

open scoped Classical in
/-- Universal derandomization on a small family of tests. -/
theorem select (E : Type) [Fintype E] [Nonempty E] (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ {Y T : Type} (V : Finset Y) (A : Finset T) (L : ℕ),
      0 < L → m * L ≤ V.card → A.card ≤ b ^ L →
      ∀ (old : T → Y → Prop) (test : T → Y → E → Prop)
        (_ : ∀ a ∈ A, ∀ y ∈ V, old a y → ∃ e, test a y e),
      ∃ P : Y → E, ∀ a ∈ A,
        (∑ y ∈ V, if old a y then (1:ℝ) else 0) ≤
          2 * (Fintype.card E : ℝ) * (∑ y ∈ V, if test a y (P y) then (1:ℝ) else 0) +
          ε * (V.card : ℝ) := by
  have hq : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let r := (2 * (Fintype.card E : ℝ))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hcoef : r * (2 * Fintype.card E) = 1 := inv_mul_cancel₀ (by positivity)
  have hrq : r * Fintype.card E = 1 / 2 := by linarith only [hcoef]
  obtain ⟨m, hm⟩ := SelectAux.growth b (mul_pos hr hε)
  refine ⟨m, ?_⟩
  intro Y T V A L _ hV hA old test htest
  let d (a : T) (y : Y) (e : E) :=
    r * (if old a y then 1 else 0) - (if test a y e then 1 else 0)
  obtain ⟨p, hp⟩ := SelectAux.simultaneous A (fun a (y : V) ↦ d a y)
    (fun a ha y ↦ SelectAux.coordinate r hrq (old a y) (test a y) (htest a ha y y.property))
  let P := Function.extend Subtype.val p (fun _ : Y ↦ Classical.arbitrary E)
  have hP (y : V) : P y = p y := Subtype.val_injective.extend_apply _ _ y
  refine ⟨P, fun a ha ↦ ?_⟩
  have h : (∑ y ∈ V, d a y (P y)) ≤ r * ε * V.card := by
    rw [← Finset.sum_coe_sort V (fun y ↦ d a y (P y))]
    simp_rw [hP]
    have hcard : (A.card : ℝ) ≤ (b : ℝ) ^ L := by exact_mod_cast hA
    exact Real.exp_le_exp.mp ((hp a ha).trans (hcard.trans (hm L _ hV)))
  simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [mul_add, ← mul_assoc, hcoef, one_mul, ← mul_assoc]
  exact sub_le_iff_le_add'.mp h

end Erdos172.Grid
