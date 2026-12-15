import Submission.Power

/-! ## A multi-order obstruction from intersection matrices

For a non-integral power the intersection matrix admits a strictly negative
quadratic form on a fixed Boolean cube. This persists for any sequence with
that asymptotic, including under small perturbations of its entries.
-/

open Finset Filter Asymptotics Topology

namespace Erdos713.Intersection

noncomputable def diff {R : Type*} [Add R] [One R] (f : R → ℝ) : ℕ → R → ℝ
  | 0 => f
  | k+1 => fun x => diff f k (x+1) - diff f k x

noncomputable def change (a : ℝ) := diff (fun x : ℝ => x ^ a)

lemma change_deriv (a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (change a k) (a * change (a-1) k x) x := by
  induction k generalizing x with
  | zero => exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  | succ k ih =>
    have h := (ih (show 0 < x+1 by linarith)).comp x
      ((hasDerivAt_id' x).add_const (1 : ℝ))
    rw [mul_one] at h
    change HasDerivAt (fun x => change a k (x+1) - change a k x)
      (a * (change (a-1) k (x+1) - change (a-1) k x)) x
    rw [mul_sub]
    exact h.sub (ih hx)

lemma change_negative {a : ℝ} (k : ℕ) (ha : (k:ℝ)-1 < a) (hb : a < k)
    {x : ℝ} (hx : 0 < x) : change a (k+1) x < 0 := by
  induction k generalizing a x with
  | zero =>
    replace hb : a < 0 := by simpa using hb
    change (x+1)^a - x^a < 0
    rw [sub_neg]
    apply strictAntiOn_of_deriv_neg (f := fun x : ℝ => x^a) (convex_Ioi 0) _ _
      (Set.mem_Ioi.mpr hx) (by simp; linarith) (by linarith)
    · intro y hy
      exact (Real.hasDerivAt_rpow_const (p := a) (Or.inl hy.out.ne')).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : 0 < y := interior_subset hy
      rw [(Real.hasDerivAt_rpow_const (p := a) (Or.inl hy'.ne')).deriv]
      exact mul_neg_of_neg_of_pos hb (by positivity)
  | succ k ih =>
    push_cast at ha hb
    have ha' : 0 < a := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    have hm : StrictAntiOn (change a (k+1)) (Set.Ioi 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi _)
      · exact fun y hy => (change_deriv _ _ hy).continuousAt.continuousWithinAt
      · intro y hy
        have hy' : 0 < y := interior_subset hy
        rw [(change_deriv _ _ hy').deriv]
        exact mul_neg_of_pos_of_neg ha' (ih (a := a-1) (by linarith) (by linarith) hy')
    exact sub_neg.mpr (hm hx (show 0 < x+1 by linarith) (by linarith))

variable {V : Type*} [DecidableEq V]

/-- Quadratic form on the subsets of `S` with an alternating sign vector. -/
noncomputable def cube (g : ℕ → ℝ) (S : Finset V) (r : ℕ) : ℝ :=
  ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
    (-1:ℝ)^A.card * (-1:ℝ)^B.card * g (r + (A ∩ B).card)

lemma cube_add {S : Finset V} {z : V} (hz : z ∉ S) (g : ℕ → ℝ) (r : ℕ) :
    cube g (insert z S) r = cube g S (r+1) - cube g S r := by
  unfold cube
  rw [sum_powerset_insert hz, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro A ha
  rw [sum_powerset_insert hz, sum_powerset_insert hz, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro B hb
  have hA : z ∉ A := fun h => hz (mem_powerset.mp ha h)
  have hB : z ∉ B := fun h => hz (mem_powerset.mp hb h)
  have hC : z ∉ A ∩ B := fun h => hA (mem_inter.mp h).1
  have h₁ : A ∩ insert z B = A ∩ B := by
    ext i
    by_cases hi : i = z <;> simp [hi,hA]
  have h₂ : insert z A ∩ B = A ∩ B := by
    ext i
    by_cases hi : i = z <;> simp [hi,hB]
  have h₃ : insert z A ∩ insert z B = insert z (A ∩ B) := by
    ext i
    by_cases hi : i = z <;> simp [hi]
  rw [h₁,h₂,h₃,card_insert_of_notMem hA,card_insert_of_notMem hB,card_insert_of_notMem hC,
    show r + ((A ∩ B).card + 1) = r + 1 + (A ∩ B).card by omega, pow_succ,pow_succ]
  ring

lemma cube_eq_diff (g : ℕ → ℝ) (S : Finset V) (r : ℕ) : cube g S r = diff g S.card r := by
  induction S using Finset.induction_on generalizing r with
  | empty => simp [cube,diff]
  | @insert z S hz ih => rw [card_insert_of_notMem hz, cube_add hz, ih, ih, diff]

variable {f : ℕ → ℝ} {α c : ℝ}

lemma scaled_limit (hc : 0 < c) (hf : f ~[atTop] (fun n => c * (n:ℝ)^α))
    (q : ℕ) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => f (r*n)^q / (n:ℝ)^(α*q)) atTop (𝓝 (c^q * (r:ℝ)^(α*q))) := by
  have h := (((tendsto_normalize hc hf).comp (tendsto_id.const_mul_atTop' hr)).mul_const
    ((r:ℝ)^α)).pow q
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, id_eq, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg r) (Nat.cast_nonneg n)]
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg n), ← div_pow]
  congr 1
  field_simp

lemma diff_limit (hc : 0 < c) (hf : f ~[atTop] (fun n => c * (n:ℝ)^α))
    (q k : ℕ) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => diff (fun t => f (t*n)^q) k r / (n:ℝ)^(α*q)) atTop
      (𝓝 (c^q * change (α*q) k r)) := by
  induction k generalizing r with
  | zero => exact scaled_limit hc hf _ hr
  | succ k ih =>
    have h := (ih (show 0 < r+1 by omega)).sub (ih hr)
    rw [Nat.cast_add, Nat.cast_one, ← mul_sub] at h
    simp only [diff, sub_div]
    exact h

/-- Even a single negative test has the full order of the main term. -/
theorem negative_cube (hc : 0 < c) (hα : α ∈ Set.Ico 1 2)
    (hf : f ~[atTop] (fun n => c * (n:ℝ)^α)) {q : ℕ} (hq : 0 < q)
    (hi : ¬∃ z : ℕ, α*q = z) :
    ∃ k : ℕ, q + 2 ≤ k ∧ k ≤ 2*q + 1 ∧ ∃ ε > 0, ∀ᶠ n : ℕ in atTop,
      cube (fun t => f (t*n)^q) (range k) 1 < -ε * f n ^ q := by
  let j := ⌊α*q⌋₊
  have h₁ : (q : ℝ) ≤ α*q := le_mul_of_one_le_left (by positivity) hα.1
  have hj : q ≤ j := Nat.le_floor h₁
  have hl : (j:ℝ) < α*q := (Nat.floor_le ((Nat.cast_nonneg q).trans h₁)).lt_of_ne
    (fun h => hi ⟨j,h.symm⟩)
  have hu : α*q < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj' : j < 2*q := by
    have ht : α*(q:ℝ) < 2*q := mul_lt_mul_of_pos_right hα.2 (by positivity)
    exact_mod_cast hl.trans ht
  have hneg : change (α*q) (j+1+1) 1 < 0 :=
    change_negative _ (by push_cast; linarith) (by push_cast; linarith) one_pos
  let ε := -change (α*q) (j+1+1) 1 / 2
  refine ⟨j+1+1,by omega,by omega,ε,by unfold ε; linarith,?_⟩
  have hd := diff_limit hc hf q (j+1+1) (show 0 < (1:ℕ) by decide)
  have hm := scaled_limit hc hf q (show 0 < (1:ℕ) by decide)
  simp only [Nat.cast_one,one_mul,Real.one_rpow,mul_one] at hd hm
  have hcmp : c^q * change (α*q) (j+1+1) 1 < -ε * c^q := by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right (by unfold ε; linarith) (by positivity)
  filter_upwards [hd.eventually_lt (hm.const_mul (-ε)) hcmp,
    eventually_gt_atTop 0] with n hn hp
  rw [cube_eq_diff,card_range]
  rw [← mul_div_assoc] at hn
  exact (div_lt_div_iff_of_pos_right (by positivity)).mp hn

/-- It suffices that just the alternating quadratic forms on the small Boolean
cubes are asymptotically nonnegative, even on a different subsequence for
each dimension and tolerance. -/
theorem rational_of_intersections (hc : 0 < c) (hα : α ∈ Set.Ico 1 2)
    (hf : f ~[atTop] (fun n => c * (n:ℝ)^α)) {q : ℕ} (hq : 0 < q)
    (h : ∀ k : ℕ, q + 2 ≤ k → k ≤ 2*q + 1 → ∀ ε > 0, ∃ᶠ n : ℕ in atTop,
      -ε * f n ^ q ≤ cube (fun t => f (t*n)^q) (range k) 1) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  by_cases hi : ∃ z : ℕ, α*q = z
  · obtain ⟨z,hz⟩ := hi
    refine ⟨(z:ℚ)/q,?_⟩
    push_cast
    exact (div_eq_iff (by positivity)).mpr hz.symm
  obtain ⟨k,hk,hk',ε,hε,hn⟩ := negative_cube hc hα hf hq hi
  obtain ⟨n,h₁,h₂⟩ := ((h k hk hk' ε hε).and_eventually hn).exists
  exact (not_lt_of_ge h₁ h₂).elim

end Erdos713.Intersection
