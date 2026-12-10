import FormalConjecturesUtil

/-! # Finite independent choices from role-dependent weights

In a pivot trial, each logical role gets a separate sample from its own finite
law. A family of forbidden pair events can be excluded simultaneously using
only the two-role marginals, even if the incidences share logical roles. -/

open scoped Classical
open Finset
namespace E713.Slots
variable {U X I P : Type*} [Fintype U] [Fintype X] [Fintype I] [Fintype P]

/-- Pair marginal for the independent role law. -/
theorem pair_occupancy (w : U → X → ℝ) (hw : ∀ u, ∑ x, w u x = 1)
    {i j : U} (hne : i ≠ j) (x y : X) :
    (∑ f : U → X, if f i = x ∧ f j = y then ∏ u, w u (f u) else 0) = w i x * w j y := by
  let z (u : U) (a : X) := if (u = i → a=x) ∧ (u = j → a=y) then w u a else 0
  have hz (f : U → X) : (if f i = x ∧ f j = y then ∏ u, w u (f u) else 0) = ∏ u, z u (f u) := by
    split_ifs with h
    · apply prod_congr rfl
      intro u _
      have H : (u = i → f u=x) ∧ (u=j → f u=y) := ⟨fun e => (congrArg f e).trans h.1,fun e => (congrArg f e).trans h.2⟩
      simp only [z,if_pos H]
    · by_cases hi : f i = x
      · have hj : f j ≠ y := fun e => h ⟨hi,e⟩
        exact (Finset.prod_eq_zero (mem_univ j) (by simp [z,hj])).symm
      · exact (Finset.prod_eq_zero (mem_univ i) (by simp [z,hi])).symm
  have hr (u : U) : (∑ a, z u a) = (if u=i then w i x else 1)*(if u=j then w j y else 1) := by
    rcases eq_or_ne u i with rfl|hi
    · simp [z,hne]
    rcases eq_or_ne u j with rfl|hj
    · simp [z,hi]
    · simp [z,hi,hj,hw]
  simp_rw [hz, ← Fintype.prod_sum, hr, Finset.prod_mul_distrib]
  simp

/-- Arbitrary real cost evaluated on one pair of distinct logical roles. -/
theorem pair_cost (w : U → X → ℝ) (hw : ∀ u, ∑ x, w u x = 1) {i j : U}
    (hne : i ≠ j) (c : X → X → ℝ) :
    (∑ f : U → X, (∏ u, w u (f u))*c (f i) (f j)) = ∑ x, ∑ y, w i x * w j y * c x y := by
  let W (f : U → X) := ∏ u, w u (f u)
  have hrow (f : U → X) : W f*c (f i) (f j) =
      ∑ x, ∑ y, (if f i=x ∧ f j=y then W f else 0)*c x y := by
    simp [ite_and, ite_mul]
  calc
    _ = ∑ f : U → X, ∑ x, ∑ y, (if f i=x ∧ f j=y then W f else 0)*c x y :=
      sum_congr rfl fun f _ => hrow f
    _ = ∑ x, ∑ y, ∑ f : U → X, (if f i=x ∧ f j=y then W f else 0)*c x y := by
      rw [sum_comm]; apply sum_congr rfl; intros; apply sum_comm
    _ = _ := by simp only [← sum_mul, W, pair_occupancy w hw hne]

/-- Pair-event union bound for a fixed pivot.  The forbidden tests on any number
of role-pairs may overlap (only the roles inside a single pair must differ). -/
theorem exists_slots (w : U → X → ℝ) (hn : ∀ u x, 0 ≤ w u x)
    (hw : ∀ u, ∑ x, w u x = 1) (l r : I → U) (hne : ∀ v, l v ≠ r v)
    (c : I → X → X → ℝ) (hc : ∀ v x y, 0 ≤ c v x y)
    (hb : (∑ v, ∑ x, ∑ y, w (l v) x*w (r v) y*c v x y) < 1) :
    ∃ f : U → X, (∀ u, 0 < w u (f u)) ∧ ∀ v, c v (f (l v)) (f (r v)) < 1 := by
  let W (f : U → X) := ∏ u, w u (f u)
  let C (f : U → X) := ∑ v, c v (f (l v)) (f (r v))
  have hW : ∑ f, W f = 1 := by simp [W, ← Fintype.prod_sum,hw]
  have hC : (∑ f, W f * C f) < 1 := by
    dsimp [W,C]
    simp only [mul_sum]
    rw [sum_comm]
    simpa only [pair_cost w hw (hne _)] using hb
  by_contra! h
  have hbad (f : U → X) : W f ≤ W f * C f := by
    by_cases hpos : ∀ u, 0 < w u (f u)
    · have ⟨v,hv⟩ := h f hpos
      apply le_mul_of_one_le_right (Finset.prod_nonneg fun u _ => hn u (f u))
      exact hv.trans (single_le_sum (fun i _ => hc i (f (l i)) (f (r i))) (mem_univ v))
    · push Not at hpos; obtain ⟨u,hu⟩ := hpos
      have hz : W f=0 := prod_eq_zero (mem_univ u) (hu.antisymm (hn u _))
      simp [hz]
  exact (not_lt_of_ge ((hW.symm.le.trans (sum_le_sum fun f _ => hbad f)))) hC

/-- Mixture version: choose a good positive-weight pivot and then the independent
slots on it. Per-pivot normalizations are required only on the weight support. -/
theorem exists_pivot_slots (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (w : P → U → X → ℝ)
    (hn : ∀ p u x, 0 ≤ w p u x) (hw : ∀ p, 0 < μ p → ∀ u, ∑ x, w p u x = 1)
    (l r : I → U) (hne : ∀ v, l v ≠ r v) (c : I → X → X → ℝ) (hc : ∀ v x y, 0 ≤ c v x y)
    (hb : ∑ p, μ p*(∑ v, ∑ x, ∑ y, w p (l v) x*w p (r v) y*c v x y) < ∑ p, μ p) :
    ∃ p, ∃ f : U → X, 0 < μ p ∧ (∀ u, 0 < w p u (f u)) ∧ ∀ v, c v (f (l v)) (f (r v)) < 1 := by
  have H : ∃ p, 0 < μ p ∧ (∑ v, ∑ x, ∑ y, w p (l v) x*w p (r v) y*c v x y) < 1 := by
    by_contra! h
    apply hb.not_ge
    refine sum_le_sum fun p _ => ?_
    have hp := hμ p
    rcases hp.eq_or_lt with he|ht
    · simp [← he]
    · exact le_mul_of_one_le_right hp (h p ht)
  obtain ⟨p,hp,hp'⟩ := H
  obtain ⟨f,hf,hh⟩ := exists_slots (w p) (hn p) (hw p hp) l r hne c hc hp'
  exact ⟨p,f,hp,hf,hh⟩

end E713.Slots
