import Mathlib

/-!
# Subpower sequences and a two-stage error budget

`Slow N x` permits arbitrary initial values: all its estimates are eventual along `k → ∞`.
Products and fixed powers cost only a subdivision of the exponent. For polynomial savings,
subdividing the exponent also leaves a positive power that tends to infinity.

The budget lemma first fixes `T, S`, calls the threshold rule on `S`, and only then fixes
`D`. Thus the size of the returned threshold need not be controlled by any *particular*
polynomial in `S`. At the second call the loss `D₁²` is already known to be slow.
-/

namespace Erdos773

open Filter
open scoped Topology

/-- Eventually at least one and bounded eventually by every positive real power of `N`. -/
def Slow (N : ℕ → ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ᶠ k : ℕ in atTop, 1 ≤ x k) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, x k ≤ (N k : ℝ) ^ ε

variable {N : ℕ → ℕ} {x y : ℕ → ℝ}

/-- Every positive power of a divergent sequence of natural cutoffs diverges. -/
theorem tendsto_cutoff_rpow (hN : Tendsto N atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (N k : ℝ) ^ ε) atTop atTop :=
  (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop.comp hN)

namespace Slow

theorem one_le (hx : Slow N x) : ∀ᶠ k in atTop, 1 ≤ x k := hx.1

theorem pos (hx : Slow N x) : ∀ᶠ k in atTop, 0 < x k :=
  hx.one_le.mono fun _ h => zero_lt_one.trans_le h

theorem bound (hx : Slow N x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, x k ≤ (N k : ℝ) ^ ε := hx.2 ε hε

theorem const (hN : Tendsto N atTop atTop) {c : ℝ} (hc : 1 ≤ c) :
    Slow N (fun _ => c) :=
  ⟨Eventually.of_forall fun _ => hc, fun _ hε => (tendsto_cutoff_rpow hN hε).eventually_ge_atTop c⟩

theorem of_le (hx : Slow N x) (hy : ∀ᶠ k in atTop, 1 ≤ y k)
    (hle : ∀ᶠ k in atTop, y k ≤ x k) : Slow N y := by
  refine ⟨hy, fun ε hε => ?_⟩
  filter_upwards [hle, hx.bound hε] with k hyx hxb using hyx.trans hxb

theorem mul (hx : Slow N x) (hy : Slow N y) : Slow N (fun k => x k * y k) := by
  constructor
  · filter_upwards [hx.one_le, hy.one_le] with k h1 h2 using one_le_mul_of_one_le_of_one_le h1 h2
  · intro ε hε
    have hp := half_pos hε
    filter_upwards [hx.bound hp, hy.bound hp, hy.pos] with k h1 h2 h3
    calc x k * y k ≤ (N k : ℝ) ^ (ε / 2) * (N k : ℝ) ^ (ε / 2) :=
          mul_le_mul h1 h2 h3.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (N k : ℝ) ^ ε := by
          rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) hp.le hp.le, add_halves]

theorem pow (hx : Slow N x) (n : ℕ) : Slow N (fun k => x k ^ n) := by
  induction n with
  | zero =>
    simpa only [pow_zero] using
      hx.of_le (y := fun _ => 1) (Eventually.of_forall fun _ => le_rfl) hx.one_le
  | succ n ih => simpa only [pow_succ] using ih.mul hx

theorem max (hx : Slow N x) (hy : Slow N y) : Slow N (fun k => max (x k) (y k)) := by
  refine ⟨hx.one_le.mono (fun k hk => hk.trans (le_max_left _ _)), fun ε hε => ?_⟩
  filter_upwards [hx.bound hε, hy.bound hε] with k h1 h2 using max_le h1 h2

/-- In particular one may take a product over any *fixed* finite index set. -/
theorem finset_prod {ι : Type*} (hN : Tendsto N atTop atTop) (s : Finset ι)
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Slow N (f i)) : Slow N (fun k => ∏ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const hN (le_refl (1 : ℝ))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- A polynomial saving dominates any slow loss. Only divergence of positive powers is
needed, and only the half-power is used in the squeeze. -/
theorem tendsto_div_rpow_of_powers (hx : Slow N x)
    (hpowers : ∀ σ > (0 : ℝ), Tendsto (fun k => (N k : ℝ) ^ σ) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun k => x k / (N k : ℝ) ^ ε) atTop (𝓝 0) := by
  have hp := half_pos hε
  let d : ℕ → ℝ := fun k => (N k : ℝ) ^ (ε / 2)
  have hd : Tendsto d atTop atTop := hpowers _ hp
  refine squeeze_zero' ?_ ?_ hd.inv_tendsto_atTop
  · filter_upwards [hx.pos] with k hk
    exact div_nonneg hk.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [hd.eventually_gt_atTop 0, hx.bound hp] with k hk hle
    have heq : (N k : ℝ) ^ ε = d k * d k := by
      dsimp [d]
      rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) hp.le hp.le, add_halves]
    change x k / (N k : ℝ) ^ ε ≤ (d k)⁻¹
    rwa [heq, div_le_iff₀ (mul_pos hk hk), ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]

theorem tendsto_div_rpow (hx : Slow N x) (hN : Tendsto N atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => x k / (N k : ℝ) ^ ε) atTop (𝓝 0) :=
  hx.tendsto_div_rpow_of_powers (fun _ => tendsto_cutoff_rpow hN) hε

/-- A fixed multiple of a polynomial saving is eventually strictly less than `1 / x`. -/
theorem eventually_const_div_rpow_lt_inv (hx : Slow N x) (hN : Tendsto N atTop atTop)
    {ε : ℝ} (hε : 0 < ε) (c : ℝ) : ∀ᶠ k in atTop, c / (N k : ℝ) ^ ε < 1 / x k := by
  have ht : Tendsto (fun k => c * (x k / (N k : ℝ) ^ ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hx.tendsto_div_rpow hN hε).const_mul c
  filter_upwards [ht.eventually_lt_const zero_lt_one, hx.pos] with k hk hkpos
  apply (lt_div_iff₀ hkpos).2
  calc c / (N k : ℝ) ^ ε * x k = c * (x k / (N k : ℝ) ^ ε) := by ring
    _ < 1 := hk

end Slow

/-- Pointwise error for one use of the threshold rule. -/
noncomputable def slowBudgetErr (K S T : ℝ) : ℝ :=
  (2 * T + T ^ 2) / S + K * (4 / (2 * T) + (1 / (2 * T)) ^ 2)

/-- Separate the `S` error and the `T` error; each costs at most `1 / (8 P)`. -/
private theorem slowBudgetErr_lt_half {P K S T : ℝ} (hP : 0 < P) (hK : 0 ≤ K)
    (hT : 1 ≤ T) (hTK : 1000 * P * K ≤ T) (hS : 1000 * P * T ^ 2 ≤ S) :
    slowBudgetErr K S T < 1 / (2 * P) := by
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hnum : 2 * T + T ^ 2 ≤ 3 * T ^ 2 := by
    nlinarith only [mul_nonneg hTpos.le (sub_nonneg.mpr hT)]
  have hfirst : (2 * T + T ^ 2) / S ≤ 1 / (8 * P) := by
    apply (div_le_div_iff₀ hSpos (by positivity)).2
    nlinarith only [hS, mul_le_mul_of_nonneg_right hnum (show 0 ≤ 8 * P by positivity),
      mul_nonneg hP.le (sq_nonneg T)]
  have hz : 1 / (2 * T) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hsq : (1 / (2 * T)) ^ 2 ≤ 1 / (2 * T) := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 / (2 * T) by positivity) (sub_nonneg.mpr hz)]
  have hsecond : K * (4 / (2 * T) + (1 / (2 * T)) ^ 2) ≤ 1 / (8 * P) := calc
    _ ≤ K * (4 / (2 * T) + 1 / (2 * T)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hK
    _ = 5 * K / (2 * T) := by ring
    _ ≤ 1 / (8 * P) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [hTK, mul_nonneg hP.le hK]
  calc slowBudgetErr K S T ≤ 1 / (8 * P) + 1 / (8 * P) := add_le_add hfirst hsecond
    _ < 1 / (2 * P) := by
      rw [← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith

private theorem slowBudget_density_loss {A T D : ℝ} (hA : 0 < A)
    (hT : 1000 * A ≤ T) (hD : 1000 * A ≤ D) :
    1 / D + 1 / (2 * T) ≤ 1 / (100 * A) := calc
  _ ≤ 1 / (200 * A) + 1 / (200 * A) := add_le_add
    (one_div_le_one_div_of_le (by positivity) (by linarith))
    (one_div_le_one_div_of_le (by positivity) (by linarith))
  _ = _ := by ring

/-- Choose `T, S` before applying `choose`. After obtaining `B`, enlarge `D` to dominate it.
The arbitrary slow weight `W` is paid for in the error bound, but does not multiply either
density loss. In a second application `W` can thus depend on the *first* threshold. -/
theorem exists_slow_budget_stage {K A W : ℕ → ℝ} {C : ℝ} (hN : Tendsto N atTop atTop)
    (hK : Slow N K) (hA : Slow N A) (hW : Slow N W) (hC : 1 ≤ C)
    (rule : (ℕ → ℝ) → (ℕ → ℝ) → Prop)
    (choose : ∀ S, Slow N S → ∃ B, Slow N B ∧ rule S B) :
    ∃ T D S B : ℕ → ℝ, Slow N T ∧ Slow N D ∧ Slow N S ∧ Slow N B ∧ rule S B ∧
      ∀ᶠ k in atTop, 1 / (D k * T k) ≤ 1 / B k ∧
        1 / D k + 1 / (2 * T k) ≤ 1 / (100 * A k) ∧
        slowBudgetErr (K k) (S k) (T k) * W k < 1 / (2 * (C * A k ^ 4)) := by
  let P : ℕ → ℝ := fun k => C * A k ^ 4 * W k
  have hP : Slow N P := ((Slow.const hN hC).mul (hA.pow 4)).mul hW
  have h1000 : Slow N (fun _ => (1000 : ℝ)) := Slow.const hN (by norm_num)
  let T : ℕ → ℝ := fun k => max (1000 * A k) (1000 * P k * K k)
  have hT : Slow N T := (h1000.mul hA).max ((h1000.mul hP).mul hK)
  let S : ℕ → ℝ := fun k => 1000 * P k * T k ^ 2
  have hS : Slow N S := (h1000.mul hP).mul (hT.pow 2)
  obtain ⟨B, hB, hr⟩ := choose S hS
  let D : ℕ → ℝ := fun k => max (1000 * A k) (B k)
  have hD : Slow N D := (h1000.mul hA).max hB
  refine ⟨T, D, S, B, hT, hD, hS, hB, hr, ?_⟩
  filter_upwards [hA.pos, hT.one_le, hB.pos, hD.pos, hK.pos, hP.pos, hW.pos]
    with k ha ht hb hd hk hp hw
  have hBD : B k ≤ D k := le_max_right ..
  refine ⟨one_div_le_one_div_of_le hb (hBD.trans (le_mul_of_one_le_right hd.le ht)),
    slowBudget_density_loss ha (le_max_left ..) (le_max_left ..), ?_⟩
  have he : slowBudgetErr (K k) (S k) (T k) < 1 / (2 * P k) :=
    slowBudgetErr_lt_half hp hk.le ht (le_max_right ..) le_rfl
  apply (lt_div_iff₀ hw).1
  simpa only [div_div, P, mul_assoc] using he

/-- Two-stage choice for an arbitrary slow threshold rule. The weight of stage one is `1`;
the weight of stage two is `D₁²`, chosen *after* the first invocation of the rule. -/
theorem exists_slow_budget_two_stage {K A : ℕ → ℝ} {C : ℝ} (hN : Tendsto N atTop atTop)
    (hK : Slow N K) (hA : Slow N A) (hC : 1 ≤ C)
    (rule : (ℕ → ℝ) → (ℕ → ℝ) → Prop)
    (choose : ∀ S, Slow N S → ∃ B, Slow N B ∧ rule S B) :
    ∃ T₁ T₂ D₁ D₂ S₁ S₂ B₁ B₂ : ℕ → ℝ,
      Slow N T₁ ∧ Slow N T₂ ∧ Slow N D₁ ∧ Slow N D₂ ∧
      Slow N S₁ ∧ Slow N S₂ ∧ Slow N B₁ ∧ Slow N B₂ ∧ rule S₁ B₁ ∧ rule S₂ B₂ ∧
      ∀ᶠ k in atTop, 1 / (D₁ k * T₁ k) ≤ 1 / B₁ k ∧ 1 / (D₂ k * T₂ k) ≤ 1 / B₂ k ∧
        1 / D₁ k + 1 / (2 * T₁ k) ≤ 1 / (100 * A k) ∧
        1 / D₂ k + 1 / (2 * T₂ k) ≤ 1 / (100 * A k) ∧
        slowBudgetErr (K k) (S₁ k) (T₁ k) + slowBudgetErr (K k) (S₂ k) (T₂ k) * D₁ k ^ 2
          < 1 / (C * A k ^ 4) := by
  have hone : Slow N (fun _ => (1 : ℝ)) := Slow.const hN le_rfl
  obtain ⟨T₁, D₁, S₁, B₁, hT₁, hD₁, hS₁, hB₁, hr₁, he₁⟩ :=
    exists_slow_budget_stage hN hK hA hone hC rule choose
  obtain ⟨T₂, D₂, S₂, B₂, hT₂, hD₂, hS₂, hB₂, hr₂, he₂⟩ :=
    exists_slow_budget_stage hN hK hA (hD₁.pow 2) hC rule choose
  refine ⟨T₁, T₂, D₁, D₂, S₁, S₂, B₁, B₂, hT₁, hT₂, hD₁, hD₂, hS₁, hS₂, hB₁, hB₂, hr₁, hr₂, ?_⟩
  filter_upwards [he₁, he₂] with k h1 h2
  refine ⟨h1.1, h2.1, h1.2.1, h2.2.1, ?_⟩
  calc _ < 1 / (2 * (C * A k ^ 4)) + 1 / (2 * (C * A k ^ 4)) :=
        add_lt_add (by simpa only [mul_one] using h1.2.2) h2.2.2
    _ = _ := by ring

end Erdos773
