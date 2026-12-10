import Mathlib

/-! # A finite balanced coloring for a small family of four-quarter blocks

The normalized generating-function calculation is over a finite cube. There is
no measure-theoretic genericity or independence hypothesis on different blocks.
-/

namespace Erdos138.GuideDetector

open Finset Filter
open scoped Topology

/-- Exact probability generating function for fair labels on a prescribed set. -/
theorem cube_moment {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (c : Fin 2) :
    ∑ h : X → Fin 2, (1/2:ℝ)^(Fintype.card X) * (1/2:ℝ)^(S.filter (h · = c)).card =
      (3/4:ℝ)^S.card := by
  classical
  let f (x : X) (b : Fin 2) : ℝ := (1/2) * if x∈S ∧ b=c then 1/2 else 1
  have hf (x : X) : ∑ b : Fin 2, f x b = if x∈S then 3/4 else 1 := by
    by_cases hx : x∈S <;> fin_cases c <;> norm_num [Fin.sum_univ_two, f, hx]
  have hp (h : X → Fin 2) : ∏ x, f x (h x) =
      (1/2:ℝ)^(Fintype.card X) * (1/2:ℝ)^(S.filter (h · = c)).card := by
    have he : univ.filter (fun x ↦ x∈S ∧ h x = c) = S.filter (h · = c) := by ext; simp
    simp only [f, prod_mul_distrib, prod_ite, prod_const, card_univ, he, one_pow, mul_one]
  simp_rw [←hp]
  rw [←Fintype.prod_sum]
  simp_rw [hf]
  simp [div_pow]

/-- A finite family of sets of size `4*t` has a coloring with at least `t` of
both bits on every set, provided its cardinality passes this explicit test. -/
theorem balanced_family {X : Type*} [Fintype X] [DecidableEq X] {t : ℕ}
    (S : Finset (Finset X)) (hs : ∀ s∈S, s.card = 4*t)
    (room : (S.card:ℝ)*2*(81/128:ℝ)^t < 1) :
    ∃ h : X → Fin 2, ∀ s∈S, ∀ c : Fin 2, t ≤ (s.filter (h · = c)).card := by
  classical
  by_contra! bad
  let mass := (1/2:ℝ)^(Fintype.card X)
  let I := S ×ˢ (univ : Finset (Fin 2))
  let W (h : X → Fin 2) (i : Finset X × Fin 2) :=
    (2:ℝ)^t * (mass * (1/2:ℝ)^(i.1.filter (h · = i.2)).card)
  have he (h : X → Fin 2) : mass ≤ ∑ i ∈ I, W h i := by
    obtain ⟨s,hs',c,hc⟩ := bad h
    have hb : (1/2:ℝ)^t ≤ (1/2:ℝ)^(s.filter (h · = c)).card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hc.le
    calc mass = (2:ℝ)^t * (mass * (1/2:ℝ)^t) := by
           rw [mul_left_comm, ←mul_pow]; norm_num
         _ ≤ W h (s,c) := by dsimp only [W]; gcongr
         _ ≤ _ := single_le_sum (fun i _ ↦ by dsimp only [W, mass]; positivity)
           (mem_product.mpr ⟨hs',mem_univ c⟩ : (s,c) ∈ I)
  have hw (i : Finset X × Fin 2) (hi : i∈I) : (∑ h : X → Fin 2, W h i) = (81/128:ℝ)^t := by
    change (∑ h : X → Fin 2, (2:ℝ)^t * ((1/2:ℝ)^_ * (1/2:ℝ)^(i.1.filter (h · = i.2)).card)) = _
    rw [←mul_sum, cube_moment, hs _ (mem_product.mp hi).1, pow_mul, ←mul_pow]
    norm_num
  apply room.not_ge
  calc 1 = ∑ _h : X → Fin 2, mass := by
         simp [mass]
       _ ≤ ∑ h : X → Fin 2, ∑ i ∈ I, W h i := sum_le_sum fun h _ ↦ he h
       _ = ∑ i ∈ I, (81/128:ℝ)^t := by rw [sum_comm]; exact sum_congr rfl hw
       _ = _ := by simp [I]

/-- Suitable block scales exist above any prescribed lower bound. -/
theorem exists_scale (n t₀ : ℕ) : ∃ t : ℕ, t₀ ≤ t ∧ 0 < t ∧
    (((2*(4*t)*(4*t+1)*(16*t+1)+1)^(2*n):ℕ):ℝ)*2*(81/128:ℝ)^t < 1 := by
  let C : ℝ := 2*681^(2*n)
  have hC : 0 < C := by dsimp [C]; positivity
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (6*n)
    (by norm_num : (1:ℝ)<128/81)).eventually (gt_mem_nhds (inv_pos.mpr hC))
  obtain ⟨t, ht, ht₀, ht'⟩ := (h.and ((eventually_ge_atTop t₀).and (eventually_ge_atTop (1:ℕ)))).exists
  refine ⟨t, ht₀, ht', ?_⟩
  have htR : (1:ℝ) ≤ t := by exact_mod_cast ht'
  have hbase : (2:ℝ)*(4*t)*(4*t+1)*(16*t+1)+1 ≤ 681*(t:ℝ)^3 := by
    have hA : (4:ℝ)*t+1 ≤ 5*t := by linarith
    have hB : (16:ℝ)*t+1 ≤ 17*t := by linarith
    have hp : (1:ℝ) ≤ (t:ℝ)^3 := one_le_pow₀ htR
    calc _ ≤ 2*(4*t)*(5*t)*(17*t)+(t:ℝ)^3 := by gcongr
         _ = _ := by ring
  have ht'' : (t:ℝ)^(6*n)*(81/128:ℝ)^t < C⁻¹ := by
    rw [show (81/128:ℝ) = (128/81:ℝ)⁻¹ by norm_num, inv_pow, ←div_eq_mul_inv]; exact ht
  push_cast
  calc _ ≤ (681*(t:ℝ)^3)^(2*n)*2*(81/128:ℝ)^t := by gcongr
       _ = C*((t:ℝ)^(6*n)*(81/128:ℝ)^t) := by
         rw [mul_pow, ←pow_mul, show 3*(2*n) = 6*n by omega]; dsimp [C]; ring
       _ < C*C⁻¹ := mul_lt_mul_of_pos_left ht'' hC
       _ = 1 := mul_inv_cancel₀ hC.ne'

end Erdos138.GuideDetector
