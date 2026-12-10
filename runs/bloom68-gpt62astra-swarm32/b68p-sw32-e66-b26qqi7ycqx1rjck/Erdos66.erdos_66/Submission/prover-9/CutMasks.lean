import Submission.GatedLaplace
import Submission.CutJensen

/-! # Reassembling independent masked cuts of a finite quadratic row -/

namespace Erdos66.CutMasks

open Finset Real GatedLaplace CutJensen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combine two independent masks by retaining one on the cut, the other on its complement. -/
def merge (c a b : V → Bool) : V → Bool := fun i => if c i then a i else b i

private def swapMask (c : V→Bool) : (V→Bool) × (V→Bool) ≃ (V→Bool) × (V→Bool) where
  toFun x := (merge c x.1 x.2, merge c x.2 x.1)
  invFun x := (merge c x.1 x.2, merge c x.2 x.1)
  left_inv x := by ext i <;> cases h : c i <;> simp [merge,h]
  right_inv x := by ext i <;> cases h : c i <;> simp [merge,h]

omit [DecidableEq V] in
theorem mass_merge (c a b : V→Bool) (p : V→ℝ) :
    mass p (merge c a b) * mass p (merge c b a) = mass p a * mass p b := by
  simp only [mass, ← prod_mul_distrib]
  apply prod_congr rfl; intro i _; cases h : c i <;> simp [merge,h,mul_comm]

private theorem mass_sum (p : V→ℝ) : ∑ a, mass p a = 1 := by
  simpa using linear_exact p (fun _ => 0)

/-- Averaging after a cutwise two-mask resampling does not change any test of the merged mask. -/
theorem average_merge (p : V→ℝ) (c : V→Bool) (F : (V→Bool)→ℝ) :
    ∑ a, ∑ b, mass p a * mass p b * F (merge c a b) = ∑ x, mass p x * F x := by
  let g (x : (V→Bool) × (V→Bool)) := mass p x.1 * mass p x.2 * F x.1
  have hg (a b : V→Bool) : mass p a * mass p b * F (merge c a b) = g (swapMask c (a,b)) := by
    change _ = mass p (merge c a b) * mass p (merge c b a) * F (merge c a b)
    rw [mass_merge]
  simp_rw [hg]
  rw [← Fintype.sum_prod_type (fun x => g (swapMask c x)), Equiv.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl; intro a _
  simp only [g, mul_right_comm (mass p a) _ (F a), ← mul_sum, mass_sum, mul_one]

/-- Directed matrix of the edges crossing from `true` to `false`. -/
noncomputable def cut (c : V→Bool) (w : V→V→ℝ) (i j : V) : ℝ :=
  if c i = true ∧ c j = false then w i j else 0

/-- Deterministic quadratic form. Use a zero diagonal; nonsymmetric weights are allowed. -/
noncomputable def form (w : V→V→ℝ) (p : V→ℝ) := ∑ j, ∑ i, w i j * p i * p j

def val (b : Bool) : ℝ := if b then 1 else 0

omit [DecidableEq V] in
theorem self_score (w : V→V→ℝ) (x : V→Bool) : score w x x = form w (fun i => val (x i)) := by
  apply sum_congr rfl; intro j _
  by_cases hj : x j = true
  · simp [hj,val]
  · simp [hj,val]

omit [DecidableEq V] in
theorem cut_score (c a b : V→Bool) (w : V→V→ℝ) :
    score (cut c w) (merge c a b) (merge c a b) = score (cut c w) a b := by
  apply sum_congr rfl; intro j _
  cases hj : c j
  · simp only [merge,hj, Bool.false_eq_true,↓reduceIte]
    split_ifs
    · apply sum_congr rfl; intro i _; by_cases hi : c i = true <;> simp [cut,hj,hi]
    · rfl
  · simp [cut,hj]

/-- One-cut MGF using the two-reveal inequality on independent copies. -/
theorem one_cut_bound (p : V→ℝ) (w : V→V→ℝ) (G : (V→Bool)→Prop) [DecidablePred G]
    (m : ℕ) (t M : ℝ) (hm : 0 < m) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hG : ∀ x, G x → ∀ j, (univ.filter (fun i => x i = true ∧ w i j ≠ 0)).card ≤ m)
    (c : V→Bool) :
    (∑ x : V→Bool, if G x then mass p x * exp (t * (score (cut c w) x x - M)) else 0) ≤
      exp ((∑ i, p i * (exp (reveal p (cut c w) m t i)-1)) - t*M) := by
  let F x := if G x then exp (t*(score (cut c w) x x-M)) else 0
  have hG' (a b : V→Bool) (h : G (merge c a b)) (j) :
      (univ.filter (fun i => a i = true ∧ cut c w i j ≠ 0)).card ≤ m := by
    apply le_trans (card_le_card ?_) (hG _ h j)
    intro i hi
    obtain ⟨ha,hw⟩ := (mem_filter.mp hi).2
    have H : c i = true ∧ c j = false := by by_contra H; simp [cut,H] at hw
    exact mem_filter.mpr ⟨mem_univ _,by simpa [merge,H.1] using ha,by simpa [cut,H] using hw⟩
  refine (le_of_eq ?_).trans (gated_centered_le p p (cut c w) (fun a b => G (merge c a b)) m t M hm hp hp hG')
  calc
    _ = ∑ x, mass p x * F x := by simp [F, mul_ite]
    _ = _ := (average_merge p c F).symm
    _ = _ := by simp [F, mul_ite, cut_score]

private theorem avg_nested {α β : Type*} [Fintype α] [Fintype β] (b : α→β→ℝ) :
    uniformAvg (fun i => ∑ j, b i j) = ∑ j, uniformAvg (fun i => b i j) := by
  rw [uniformAvg,sum_comm,sum_div]; rfl

/-- Directed random-cut Jensen for centered quadratic forms. -/
theorem exp_center_le_avg (w : V→V→ℝ) (hw : ∀ i, w i i=0) (p z : V→ℝ) (t : ℝ) :
    exp (t*(form w z - form w p)) ≤ uniformAvg (fun c : V→Bool =>
      exp (4*t*(form (cut c w) z - form (cut c w) p))) := by
  have h (a : V→ℝ) : uniformAvg (fun c : V→Bool => form (cut c w) a) = form w a / 4 := by
    unfold form
    simp only [avg_nested, sum_div]
    apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
    by_cases he : i=j
    · subst j; simp [cut,hw,uniformAvg]
    · simpa [cut, ite_mul] using uniformAvg_oriented he (w i j*a i*a j)
  have heq : uniformAvg (fun c : V→Bool => 4*t*(form (cut c w) z - form (cut c w) p)) =
      t*(form w z - form w p) := by
    rw [uniformAvg]
    simp only [mul_sub, sum_sub_distrib, ← mul_sum]
    rw [sub_div, mul_div_assoc, mul_div_assoc]
    change (4*t)*uniformAvg (fun c => form (cut c w) z) -
      (4*t)*uniformAvg (fun c => form (cut c w) p) = _
    rw [h,h]; ring
  rw [← heq]; exact exp_uniformAvg_le _

/-- For a general loop-free weighted graph a cut-uniform upper bound on the numerical MGF
exponent suffices. `G` may be any subevent of the active degree truncation. -/
theorem centered_le (p : V→ℝ) (w : V→V→ℝ) (G : (V→Bool)→Prop) [DecidablePred G]
    (m : ℕ) (t B : ℝ) (hm : 0 < m) (hp : ∀ i, p i ∈ Set.Icc 0 1) (hw : ∀i,w i i=0)
    (hG : ∀ x, G x → ∀j, (univ.filter (fun i => x i=true ∧ w i j≠0)).card ≤ m)
    (hB : ∀c, ((∑ i, p i*(exp (reveal p (cut c w) m (4*t) i)-1)) - (4*t)*form (cut c w) p) ≤ B) :
    (∑x : V→Bool, if G x then mass p x * exp (t*(form w (fun i=>val (x i)) - form w p)) else 0) ≤ exp B := by
  classical
  let f (x c : V→Bool) := if G x then mass p x *
    exp ((4*t)*(form (cut c w) (fun i=>val (x i)) - form (cut c w) p)) else 0
  have hf (c) : (∑x, f x c) ≤ exp B := by
    simpa only [f, ← self_score] using (one_cut_bound p w G m (4*t) (form (cut c w) p) hm hp hG c).trans
      (Real.exp_le_exp.mpr (hB c))
  calc
    _ ≤ ∑ x, uniformAvg (f x) := by
      apply sum_le_sum; intro x _
      by_cases hg : G x
      · simp only [f,hg,if_true]
        refine (mul_le_mul_of_nonneg_left (exp_center_le_avg w hw p (fun i=>val (x i)) t) (mass_nonneg p hp x)).trans_eq ?_
        simp only [uniformAvg, ← mul_sum, mul_div_assoc]
      · simp [f, hg, uniformAvg]
    _ = uniformAvg (fun c => ∑ x, f x c) := (avg_nested (fun c x => f x c)).symm
    _ ≤ exp B := by
      unfold uniformAvg
      apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
      refine (sum_le_sum (s := univ) (fun c _ => hf c)).trans_eq ?_; simp [mul_comm]

/-- Two-sided threshold bound from the cut-uniform numerical costs for the two signed tilts. -/
theorem abs_tail_le (p : V→ℝ) (w : V→V→ℝ) (G : (V→Bool)→Prop) [DecidablePred G]
    (m : ℕ) (t a B : ℝ) (ht : 0 ≤ t) (hm : 0 < m) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hw : ∀i,w i i=0)
    (hG : ∀ x, G x → ∀j, (univ.filter (fun i => x i=true ∧ w i j≠0)).card ≤ m)
    (hB : ∀s : ℝ, (s=t ∨ s= -t) → ∀c,
      ((∑ i, p i*(exp (reveal p (cut c w) m (4*s) i)-1)) - (4*s)*form (cut c w) p) ≤ B) :
    (∑x : V→Bool, if G x ∧ a ≤ |form w (fun i=>val (x i)) - form w p| then mass p x else 0) ≤
      2 * exp (B-t*a) := by
  classical
  let Z (x : V→Bool) := form w (fun i=>val (x i)) - form w p
  let F (s : ℝ) (x : V→Bool) := if G x then mass p x * exp (s * Z x) else 0
  have hsum (s : ℝ) (hs : s=t ∨ s= -t) : (∑ x, F s x) ≤ exp B :=
    centered_le p w G m s B hm hp hw hG (hB s hs)
  have hF (s x) : 0 ≤ F s x := by dsimp [F]; split_ifs <;> have := mass_nonneg p hp x <;> positivity
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _), sum_mul]
  change (∑x, (if G x ∧ a ≤ |Z x| then mass p x else 0) * exp (t*a)) ≤ _
  calc
    _ ≤ ∑ x, (F t x + F (-t) x) := by
      apply sum_le_sum; intro x _; split_ifs with hx
      · rcases (le_abs.mp hx.2) with hx'|hx'
        · refine (le_add_of_le_of_nonneg ?_ (hF (-t) x))
          dsimp only [F]; rw [if_pos hx.1]
          gcongr
          exact mass_nonneg p hp x
        · refine (le_add_of_nonneg_of_le (hF t x) ?_)
          dsimp only [F]; rw [if_pos hx.1, neg_mul, ← mul_neg]
          gcongr
          exact mass_nonneg p hp x
      · rw [zero_mul]; exact add_nonneg (hF t x) (hF (-t) x)
    _ ≤ _ := by rw [sum_add_distrib]; linarith [hsum t (.inl rfl), hsum (-t) (.inr rfl)]

end Erdos66.CutMasks
