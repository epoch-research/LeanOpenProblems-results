import Submission.Proof.FiscF0Aux5
import Submission.Proof.RareMGF12

/-!
# Finite-phase concentration of a sieve-row survivor count

A phase is sampled uniformly and independently at each index. The statistic is
counted on any fixed subset of the row; the only distributional hypothesis on
the tags is an upper bound on the size of each individual fiber in the row.
No assumption on the arithmetic relations between the moduli is needed.

`mean_T` computes the unconditional mean. For `mgf_T`, the conditional mean after
revealing a finset of phases is the number of current survivors times the product
of the remaining survival factors. The loss at the next modulus `q` has average
at most `n/q` and maximum at most `1+n/q`, so this step costs `(1+n/q)*(n/q)` in
the variance budget. `tail_laplace` gives the resulting two-sided fiscal bound.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.TailF0Aux5

open Finset
open RareMGF12 (av av_const av_add av_sub av_mul av_mono)

noncomputable section

/-- The full independent phase space, also for an empty index type. -/
abbrev Phase {I : Type*} (p : I → ℕ) := (i : I) → ZMod (p i)

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℕ} [∀ i, NeZero (p i)]

/-- Number of slots in `S` surviving every phase test. -/
def T (S : Finset ℕ) (tag : (i : I) → ℕ → ZMod (p i)) (θ : Phase p) : ℝ :=
  (S.filter fun j => ∀ i, tag i j ≠ θ i).card

/-- Swapping a fresh uniform label with coordinate `i` is a permutation.
Consequently, averaging after resampling that coordinate preserves the full mean. -/
private lemma av_resample {A : I → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (i : I) (f : ((k : I) → A k) → ℝ) :
    av f = av (fun θ => av (fun r => f (Function.update θ i r))) := by
  let X := (k : I) → A k
  let swap (x : X × A i) : X × A i := (Function.update x.1 i x.2, x.1 i)
  have inv : Function.Involutive swap := by rintro ⟨θ, r⟩; simp [swap]
  let e : X × A i ≃ X × A i := inv.toPerm swap
  have prod_av (g : X × A i → ℝ) : av g = av (fun θ => av (fun r => g (θ, r))) := by
    simp [av, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div]; ring
  calc
    av f = av (fun x : X × A i => f x.1) := by rw [prod_av]; simp
    _ = av (fun x => (fun z : X × A i => f z.1) (e x)) := by
      simp only [av, e.sum_comp (fun z => f z.1)]
    _ = _ := prod_av _

/-- Loss on revealing a particular label, amongst the currently surviving slots `A`. -/
private def loss {q : ℕ} (A : Finset ℕ) (row : ℕ → ZMod q) (r : ZMod q) : ℝ :=
  (A.filter fun j => row j = r).card

private lemma av_loss {q : ℕ} [NeZero q] (A : Finset ℕ) (row : ℕ → ZMod q) :
    av (loss A row) = A.card / (q : ℝ) := by
  simp [av, loss, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, ZMod.card]

/-- Slots still alive after revealing `s`. -/
private def alive (S : Finset ℕ) (tag : (i : I) → ℕ → ZMod (p i))
    (s : Finset I) (θ : Phase p) : Finset ℕ :=
  S.filter fun j => ∀ i ∈ s, tag i j ≠ θ i

private def survival (p : I → ℕ) (s : Finset I) : ℝ := ∏ i ∈ s, (1 - 1 / (p i : ℝ))

/-- Partial survivor count, multiplied by the survival probability of the
unrevealed coordinates. This convention never divides by a survival factor. -/
private def forecast (S : Finset ℕ) (tag : (i : I) → ℕ → ZMod (p i))
    (s : Finset I) (θ : Phase p) : ℝ := (alive S tag s θ).card * survival p sᶜ

omit [Fintype I] [DecidableEq I] in
private lemma survival_unit (s : Finset I) : survival p s ∈ Set.Icc 0 1 := by
  have h (i : I) : 0 ≤ 1 - 1 / (p i : ℝ) := by
    have h₁ : (1 : ℝ) ≤ p i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (p i))
    exact sub_nonneg.mpr (div_le_one_of_le₀ h₁ (by positivity))
  exact ⟨prod_nonneg (fun i _ => h i), prod_le_one (fun i _ => h i)
    (fun i _ => sub_le_self _ (by positivity))⟩

omit [∀ i, NeZero (p i)] in
private lemma forecast_empty (S : Finset ℕ) (tag : (i : I) → ℕ → ZMod (p i)) (θ : Phase p) :
    forecast S tag ∅ θ = S.card * ∏ i, (1 - 1 / (p i : ℝ)) := by
  simp [forecast, alive, survival]

omit [∀ i, NeZero (p i)] in
private lemma forecast_univ (S : Finset ℕ) (tag : (i : I) → ℕ → ZMod (p i)) (θ : Phase p) :
    forecast S tag univ θ = T S tag θ := by simp [forecast, alive, survival, T]

/-- The next forecast minus the old one is exactly the scaled, centered loss. -/
private lemma forecast_insert (S : Finset ℕ) (tag : (i : I) → ℕ → ZMod (p i))
    {s : Finset I} {i : I} (hi : i ∉ s) (θ : Phase p) (r : ZMod (p i)) :
    forecast S tag (insert i s) (Function.update θ i r) = forecast S tag s θ +
      survival p (insert i s)ᶜ * (av (loss (alive S tag s θ) (tag i)) -
        loss (alive S tag s θ) (tag i) r) := by
  let A := alive S tag s θ
  have hset : alive S tag (insert i s) (Function.update θ i r) =
      A.filter (fun j => tag i j ≠ r) := by
    ext j
    simp only [A, alive, mem_filter, forall_mem_insert, Function.update_self]
    have away (k : I) (hk : k ∈ s) : Function.update θ i r k = θ k :=
      Function.update_of_ne (ne_of_mem_of_not_mem hk hi) _ _
    simp +contextual only [away]
    tauto
  have hcard : loss A (tag i) r + ((A.filter fun j => tag i j ≠ r).card : ℝ) = A.card := by
    unfold loss
    exact_mod_cast A.card_filter_add_card_filter_not (fun j => tag i j = r)
  have hsurv : survival p sᶜ = (1 - 1 / (p i : ℝ)) * survival p (insert i s)ᶜ := by
    simpa only [survival, compl_insert, mul_comm] using
      (prod_erase_mul sᶜ (fun k => 1 - 1 / (p k : ℝ)) (mem_compl.mpr hi)).symm
  rw [forecast, hset, forecast, hsurv, av_loss]
  change _ = (A.card : ℝ) * _ + _ * (A.card / (p i : ℝ) - loss A (tag i) r)
  linear_combination (survival p (insert i s)ᶜ) * hcard

/-- Unconditional uniform mean. Neither a fiber-size bound nor a row length is needed. -/
theorem mean_T (S : Finset ℕ) (tag : (i : I) → ℕ → ZMod (p i)) :
    av (T S tag) = S.card * ∏ i, (1 - 1 / (p i : ℝ)) := by
  have h (s : Finset I) : av (fun θ => forecast S tag s θ) =
      S.card * ∏ i, (1 - 1 / (p i : ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simp only [forecast_empty, av_const]
    | @insert i s hi ih =>
      rw [av_resample i]
      simpa only [forecast_insert S tag hi, av_add, av_mul, av_sub, av_const, sub_self,
        mul_zero, add_zero] using ih
  simpa only [forecast_univ] using h univ

/-- With `0 ≤ L ≤ b`, the variance of the loss is at most `b * av L`.
Multiplying the centered increment by a remaining survival probability `v` can
only decrease both its oscillation about zero and its second moment. -/
private lemma loss_mgf {α : Type*} [Fintype α] [Nonempty α] (L : α → ℝ)
    {v b m t : ℝ} (hv : v ∈ Set.Icc 0 1) (hL : ∀ r, L r ∈ Set.Icc 0 b)
    (hm : av L ≤ m) (ht : |t| * b ≤ 1) :
    av (fun r => Real.exp (t * (v * (av L - L r)))) ≤ Real.exp (t ^ 2 * (b * m)) := by
  let D (r : α) := v * (av L - L r)
  have h₀ : 0 ≤ av L := (av_const (α := α) 0).symm.trans_le (av_mono fun r => (hL r).1)
  have h₁ : av L ≤ b := (av_mono fun r => (hL r).2).trans_eq (av_const b)
  have hmean : av D = 0 := by simp only [D, av_mul, av_sub, av_const, sub_self, mul_zero]
  have hbound (r) : |D r| ≤ b := by
    simp only [D, abs_mul, abs_of_nonneg hv.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith only [h₀, (hL r).2]
    · linarith only [h₁, (hL r).1]
  have hvar : av (fun r => (D r) ^ 2) ≤ b * m := calc
    _ ≤ av (fun r => (av L - L r) ^ 2) := by
      apply av_mono; intro r
      simp only [D, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_one₀ hv.1 hv.2 (n := 2))
    _ = av (fun r => L r ^ 2) - (av L) ^ 2 := by
      have expand (r) : (av L - L r) ^ 2 = (L r ^ 2 - (2 * av L) * L r) + (av L) ^ 2 := by ring
      simp_rw [expand]; rw [av_add, av_sub, av_mul, av_const]; ring
    _ ≤ av (fun r => b * L r) := by
      have h := av_mono (fun r => show L r ^ 2 ≤ b * L r by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hL r).2 (hL r).1)
      linarith only [h, sq_nonneg (av L)]
    _ ≤ b * m := by rw [av_mul]; exact mul_le_mul_of_nonneg_left hm (h₀.trans h₁)
  have small (r) : |t * D r| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hbound r) (abs_nonneg t)).trans ht
  have h := av_mono (fun r => show Real.exp (t * D r) ≤ (1 + t * D r) + t ^ 2 * D r ^ 2 by
    nlinarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (small r))).2])
  rw [av_add, av_add, av_const, av_mul, hmean, mul_zero, add_zero, av_mul] at h
  refine h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hvar (sq_nonneg t)) _).trans ?_)
  linarith only [Real.add_one_le_exp (t ^ 2 * (b * m))]

/-- The only test-family assumption: each label has a bounded fiber in the entire row. -/
abbrev FiberBound (n : ℕ) (tag : (i : I) → ℕ → ZMod (p i)) : Prop :=
  ∀ i (r : ZMod (p i)), (((range n).filter fun j => tag i j = r).card : ℝ) ≤ 1 + n / (p i : ℝ)

omit [Fintype I] [DecidableEq I] in
private lemma reveal_mgf {n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n)
    {tag : (i : I) → ℕ → ZMod (p i)} (hrow : FiberBound n tag) (i : I) {v t : ℝ}
    (hv : v ∈ Set.Icc 0 1) (ht : |t| * (1 + n / (p i : ℝ)) ≤ 1) :
    av (fun r => Real.exp (t * (v * (av (loss A (tag i)) - loss A (tag i) r)))) ≤
      Real.exp (t ^ 2 * ((1 + n / (p i : ℝ)) * (n / (p i : ℝ)))) := by
  apply loss_mgf (loss A (tag i)) hv _ _ ht
  · intro r
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter (fun j => tag i j = r) hA))).trans
      (hrow i r)
  · rw [av_loss]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card hA).trans_eq (card_range n))) (Nat.cast_nonneg _)

/-- Signed MGF bound retaining the separate coordinate variances. -/
theorem mgf_T {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n)
    (tag : (i : I) → ℕ → ZMod (p i)) (hrow : FiberBound n tag)
    (t : ℝ) (ht : ∀ i, |t| * (1 + n / (p i : ℝ)) ≤ 1) :
    av (fun θ => Real.exp (t * (T S tag θ - S.card * ∏ i, (1 - 1 / (p i : ℝ))))) ≤
      Real.exp (t ^ 2 * ∑ i, (1 + n / (p i : ℝ)) * (n / (p i : ℝ))) := by
  let μ := (S.card : ℝ) * ∏ i, (1 - 1 / (p i : ℝ))
  let c (i : I) := (1 + n / (p i : ℝ)) * (n / (p i : ℝ))
  have h (s : Finset I) : av (fun θ => Real.exp (t * (forecast S tag s θ - μ))) ≤
      Real.exp (t ^ 2 * ∑ i ∈ s, c i) := by
    induction s using Finset.induction_on with
    | empty => simp [forecast_empty, μ]
    | @insert i s hi ih =>
      have step (θ : Phase p) :
          av (fun r => Real.exp (t * (forecast S tag (insert i s) (Function.update θ i r) - μ))) ≤
            Real.exp (t ^ 2 * c i) * Real.exp (t * (forecast S tag s θ - μ)) := by
        let A := alive S tag s θ
        let L := loss A (tag i)
        let v := survival p (insert i s)ᶜ
        have split_exp (r) :
            Real.exp (t * (forecast S tag (insert i s) (Function.update θ i r) - μ)) =
            Real.exp (t * (forecast S tag s θ - μ)) * Real.exp (t * (v * (av L - L r))) := by
          rw [forecast_insert S tag hi, ← Real.exp_add]; congr 1; dsimp [v, L, A]; ring
        simp_rw [split_exp]
        rw [av_mul, mul_comm (Real.exp (t ^ 2 * c i))]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact reveal_mgf (A := A) ((filter_subset ..).trans hS) hrow i (survival_unit _) (ht i)
      rw [av_resample i]
      refine (av_mono step).trans ?_
      rw [av_mul, sum_insert hi, mul_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
  simpa only [forecast_univ] using h univ

omit [DecidableEq I] [∀ i, NeZero (p i)] in
private lemma variance_sum_le (n : ℕ) {w y : ℝ} (hy : 0 < y) (hp : ∀ i, y ≤ (p i : ℝ))
    (hsum : (∑ i, 1 / (p i : ℝ)) ≤ 1 + Real.log w) :
    (∑ i, (1 + n / (p i : ℝ)) * (n / (p i : ℝ))) ≤ FiscF0Aux5.varianceBound w n y := by
  have hlog : 0 ≤ 1 + Real.log w := (sum_nonneg fun i _ => by positivity).trans hsum
  calc
    _ ≤ ∑ i, ((1 + n / y) * n) * (1 / (p i : ℝ)) := by
      apply sum_le_sum; intro i _
      calc
        _ ≤ (1 + n / y) * (n / (p i : ℝ)) := by
          gcongr
          exact hp i
        _ = _ := by ring
    _ = ((1 + n / y) * n) * ∑ i, 1 / (p i : ℝ) := (mul_sum ..).symm
    _ ≤ ((1 + n / y) * n) * (1 + Real.log w) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 4 * (((1 + n / y) * n) * (1 + Real.log w)) :=
      le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = _ := by unfold FiscF0Aux5.varianceBound; ring

/-- Two-sided uniform tail in the fiscal Laplace interface, for any real tolerance `u`.
`av` is the uniform sum over the entire dependent product divided by its cardinality. -/
theorem tail_laplace {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n)
    (tag : (i : I) → ℕ → ZMod (p i)) (hrow : FiberBound n tag)
    {w y : ℝ} (hy : 0 < y) (hp : ∀ i, y ≤ (p i : ℝ))
    (hsum : (∑ i, 1 / (p i : ℝ)) ≤ 1 + Real.log w) (u : ℝ) :
    FiscF0Aux5.Laplace (2 * (1 + n / y)) (FiscF0Aux5.varianceBound w n y) u
      (av (fun θ => if u ≤ |T S tag θ - S.card * ∏ i, (1 - 1 / (p i : ℝ))| then 1 else 0)) := by
  intro t ht hb
  let X (θ : Phase p) := T S tag θ - (S.card : ℝ) * ∏ i, (1 - 1 / (p i : ℝ))
  let W := ∑ i, (1 + n / (p i : ℝ)) * (n / (p i : ℝ))
  have hcap (i : I) : t * (1 + n / (p i : ℝ)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ ht).trans hb
    have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hy (hp i)
    linarith only [hdiv, div_nonneg (Nat.cast_nonneg n) hy.le]
  have hpos : av (fun θ => Real.exp (t * X θ)) ≤ Real.exp (t ^ 2 * W) :=
    mgf_T hS tag hrow t (by simpa only [abs_of_nonneg ht] using hcap)
  have hneg : av (fun θ => Real.exp ((-t) * X θ)) ≤ Real.exp (t ^ 2 * W) := by
    simpa only [neg_sq] using
      mgf_T hS tag hrow (-t) (by simpa only [abs_neg, abs_of_nonneg ht] using hcap)
  have point (θ : Phase p) : Real.exp (t * u) * (if u ≤ |X θ| then (1 : ℝ) else 0) ≤
      Real.exp (t * X θ) + Real.exp ((-t) * X θ) := by
    split_ifs with h
    · rw [mul_one]
      apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)).trans
      rcases le_total 0 (X θ) with hθ | hθ
      · rw [abs_of_nonneg hθ]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hθ, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [mul_zero]; positivity
  have h := av_mono point
  rw [av_mul, av_add] at h
  calc
    _ ≤ _ := h
    _ ≤ 2 * Real.exp (t ^ 2 * W) := by linarith only [hpos, hneg]
    _ ≤ _ := by gcongr; exact variance_sum_le n hy hp hsum

/-- Exact counting form: the probability is the cardinality of the exceptional
subtype divided by the cardinality of the full phase space. -/
theorem tail_laplace_card {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n)
    (tag : (i : I) → ℕ → ZMod (p i)) (hrow : FiberBound n tag)
    {w y : ℝ} (hy : 0 < y) (hp : ∀ i, y ≤ (p i : ℝ))
    (hsum : (∑ i, 1 / (p i : ℝ)) ≤ 1 + Real.log w) (u : ℝ) :
    FiscF0Aux5.Laplace (2 * (1 + n / y)) (FiscF0Aux5.varianceBound w n y) u
      ((Fintype.card {θ : Phase p // u ≤ |T S tag θ - S.card * ∏ i, (1 - 1 / (p i : ℝ))|} : ℝ) /
        Fintype.card (Phase p)) := by
  simpa only [av, sum_boole, Fintype.card_subtype] using tail_laplace hS tag hrow hy hp hsum u

omit [Fintype I] [DecidableEq I] [∀ i, NeZero (p i)] in
/-- The natural-count formulation (with integer division) implies the real fiber bound. -/
theorem FiberBound.of_nat {n : ℕ} {tag : (i : I) → ℕ → ZMod (p i)}
    (h : ∀ i (r : ZMod (p i)), ((range n).filter fun j => tag i j = r).card ≤ 1 + n / p i) :
    FiberBound n tag := by
  intro i r
  calc
    _ ≤ ((1 + n / p i : ℕ) : ℝ) := Nat.cast_le.mpr (h i r)
    _ ≤ _ := by push_cast; gcongr; exact Nat.cast_div_le

/-- Natural moduli indexed by a finset `P`. Both the fiber hypothesis and the
probability numerator are natural counts, and the denominator is exactly `∏ q ∈ P, q`. -/
theorem tail_laplace_finset (P : Finset ℕ) [∀ q : P, NeZero q.val]
    {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) (tag : (q : P) → ℕ → ZMod q.val)
    (hrow : ∀ q (r : ZMod q.val), ((range n).filter fun j => tag q j = r).card ≤ 1 + n / q.val)
    {w y : ℝ} (hy : 0 < y) (hp : ∀ q ∈ P, y ≤ (q : ℝ))
    (hsum : (∑ q ∈ P, 1 / (q : ℝ)) ≤ 1 + Real.log w) (u : ℝ) :
    FiscF0Aux5.Laplace (2 * (1 + n / y)) (FiscF0Aux5.varianceBound w n y) u
      ((Fintype.card {θ : (q : P) → ZMod q.val //
        u ≤ |T S tag θ - S.card * ∏ q ∈ P, (1 - 1 / (q : ℝ))|} : ℝ) / (∏ q ∈ P, q : ℕ)) := by
  have hsum' : (∑ q : P, 1 / (q.val : ℝ)) ≤ 1 + Real.log w := by
    rwa [← P.sum_subtype (p := (· ∈ P)) (fun _ => Iff.rfl) (fun q => 1 / (q : ℝ))]
  have hprod : (∏ q : P, (1 - 1 / (q.val : ℝ))) = ∏ q ∈ P, (1 - 1 / (q : ℝ)) :=
    (P.prod_subtype (p := (· ∈ P)) (fun _ => Iff.rfl) (fun q => 1 - 1 / (q : ℝ))).symm
  have hden : Fintype.card ((q : P) → ZMod q.val) = ∏ q ∈ P, q := by
    rw [Fintype.card_pi]; simp only [ZMod.card]
    exact (P.prod_subtype (p := (· ∈ P)) (fun _ => Iff.rfl) id).symm
  simpa only [Phase, hprod, hden] using
    tail_laplace_card (p := fun q : P => q.val) hS tag (FiberBound.of_nat hrow) hy
      (fun q => hp q.val q.property) hsum' u

end
end Erdos970.TailF0Aux5
