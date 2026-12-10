import Submission.R970.FlowTilt6
import Submission.R970.LowerFlow12

namespace Flow6
open Finset
noncomputable section

structure Reg (C : ℝ) where
  Y : ℝ
  t : ℝ
  ht : threshold C ≤ t
  regular : 3*t ≤ Y

/-- Cartesian pair labels are not factored products: each ordered pair has a single entrance. -/
def choices (Y t : ℝ) : Finset (ℕ × ℕ) :=
  (band t Y).biUnion fun p => (band (ell p) ((Y+ell p)/2)).image (p, ·)

theorem mem_choices {Y t : ℝ} {pq : ℕ × ℕ} : pq ∈ choices Y t ↔
    pq.1 ∈ band t Y ∧ pq.2 ∈ band (ell pq.1) ((Y+ell pq.1)/2) := by
  rcases pq with ⟨p,q⟩; simp [choices]

theorem sum_choices (Y t : ℝ) (f : ℕ × ℕ → ℝ) : ∑ a ∈ choices Y t, f a =
    ∑ p ∈ band t Y, ∑ q ∈ band (ell p) ((Y+ell p)/2), f (p,q) := by
  rw [choices, sum_biUnion]
  · apply sum_congr rfl; intro p _; exact sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)
  · intro p _ p' _ hne
    apply disjoint_left.mpr; intro a ha ha'
    obtain ⟨q,_,rfl⟩ := mem_image.mp ha
    obtain ⟨q',_,h⟩ := mem_image.mp ha'
    exact hne (Prod.mk.inj h.symm).1

def next {C : ℝ} (x : Reg C) (pq : ℕ × ℕ) : Reg C :=
  if h : pq ∈ choices x.Y x.t then
    { Y := x.Y+ell pq.1+ell pq.2, t := ell pq.2,
      ht := x.ht.trans ((mem_band.mp (mem_choices.mp h).1).2.1.le.trans (mem_band.mp (mem_choices.mp h).2).2.1.le),
      regular := by linarith only [(mem_band.mp (mem_choices.mp h).2).2.2] }
  else x

@[simp] theorem next_Y {C : ℝ} {x : Reg C} {pq : ℕ × ℕ} (h : pq ∈ choices x.Y x.t) :
    (next x pq).Y = x.Y+ell pq.1+ell pq.2 := by simp [next,h]
@[simp] theorem next_t {C : ℝ} {x : Reg C} {pq : ℕ × ℕ} (h : pq ∈ choices x.Y x.t) :
    (next x pq).t = ell pq.2 := by simp [next,h]

def cost (pq : ℕ×ℕ) : ℝ := wt pq.1 * wt pq.2

theorem reg_pair_eq {C : ℝ} (x : Reg C) (f : ℝ → ℝ → ℝ) :
    (∑ pq ∈ choices x.Y x.t, cost pq * f (next x pq).Y (next x pq).t) = pair x.Y x.t f := by
  rw [sum_choices]; unfold pair
  apply sum_congr rfl; intro p hp; rw [mul_sum]; apply sum_congr rfl; intro q hq
  have hm : (p,q) ∈ choices x.Y x.t := mem_choices.mpr ⟨hp,hq⟩
  rw [next_Y hm,next_t hm]; dsimp [cost]; ring

def primeFlow {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) :
    LowerFlow12.Flow (Reg C) (ℕ × ℕ) where
  children x := choices x.Y x.t
  next := next
  wt := cost
  Y := Reg.Y
  t := Reg.t
  phi x := tilted C x.Y x.t
  wt_nn a := by dsimp [cost,wt]; positivity
  Y_pos x := by linarith only [x.regular, (le_max_left (1+40*C) _).trans x.ht, hC]
  t_pos x := by linarith only [(le_max_left (1+40*C) _).trans x.ht, hC]
  phi_pos x := (tilted_pair_control hC hM x.ht x.regular).1
  phi_cap x := by
    have ht : 0 < x.t := by linarith only [(le_max_left (1+40*C) _).trans x.ht,hC]
    refine (tilted_pair_control hC hM x.ht x.regular).2.2.1.trans ?_
    unfold phi
    exact (div_le_div_of_nonneg_right ((sq_le_sq₀ (by linarith only [x.regular,ht])
      (by linarith only [x.regular,ht])).2 (by linarith only [ht])) ht.le)
  subflow x := (tilted_pair_control hC hM x.ht x.regular).2.2.2.1.trans_eq (reg_pair_eq ..).symm
  advance x pq hpq := by
    rw [next_Y hpq]; obtain ⟨hp,hq⟩ := mem_choices.mp hpq
    linarith only [(mem_band.mp hp).2.1,(mem_band.mp hq).2.1,(le_max_left (1+40*C) _).trans x.ht,hC]
  triple x pq hpq := by
    rw [next_Y hpq]; obtain ⟨hp,hq⟩ := mem_choices.mp hpq
    linarith only [(mem_band.mp hp).2.2,(mem_band.mp hq).2.2]
  inc x pq hpq := by
    rw [next_Y hpq, next_t hpq]; linarith only [(mem_band.mp (mem_choices.mp hpq).2).2.1]
  mono_t x pq hpq := by
    rw [next_t hpq]; obtain ⟨hp,hq⟩ := mem_choices.mp hpq
    linarith only [(mem_band.mp hp).2.1,(mem_band.mp hq).2.1]

theorem primeFlow_K_eq {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) (x : Reg C) :
    (primeFlow hC hM).K x = pair x.Y x.t (tilted C) := reg_pair_eq x (tilted C)

theorem primeFlow_K_le {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) (x : Reg C) :
    (primeFlow hC hM).K x ≤ 2*(primeFlow hC hM).phi x := by
  rw [primeFlow_K_eq]; exact (tilted_pair_control hC hM x.ht x.regular).2.2.2.2

end
end Flow6
#print axioms Flow6.primeFlow
#print axioms Flow6.primeFlow_K_le
