import Submission.LatinBase

/-! Transport of an approximate multiplication table under the evaluation action. -/

namespace Erdos713.Latin
open Finset
variable {X : Type*} [Fintype X]

@[simp] theorem dh_refl (x : Equiv.Perm X) : dh x x = 0 := by
  classical exact hammingDist_self _

theorem dh_comm (x y : Equiv.Perm X) : dh x y = dh y x := by
  classical exact hammingDist_comm _ _

theorem dh_tri (x y z : Equiv.Perm X) : dh x z ≤ dh x y + dh y z := by
  classical exact hammingDist_triangle _ _ _

@[simp] theorem dh_left (g x y : Equiv.Perm X) : dh (g*x) (g*y) = dh x y := by
  classical exact hammingDist_comp (fun _ ↦ g) (fun _ ↦ g.injective)

@[simp] theorem dh_right (g x y : Equiv.Perm X) : dh (x*g) (y*g) = dh x y := by
  classical
  change (univ.filter fun t ↦ x (g t) ≠ y (g t)).card = (univ.filter fun t ↦ x t ≠ y t).card
  apply card_nbij g
  · intro t ht; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
  · exact g.injective.injOn
  · intro t ht
    exact ⟨g.symm t, by simpa using ht, by simp⟩

theorem dh_mul_le (x y u v : Equiv.Perm X) : dh (x*y) (u*v) ≤ dh x u + dh y v := by
  simpa using dh_tri (x*y) (u*y) (u*v)

omit [Fintype X] in
section

def tr (q g : Equiv.Perm X) : Equiv.Perm X := q⁻¹*g*q

@[simp] theorem tr_apply (q g : Equiv.Perm X) (t : X) : tr q g t = q.symm (g (q t)) := rfl
@[simp] theorem tr_one (q : Equiv.Perm X) : tr q 1 = 1 := by simp [tr]
@[simp] theorem tr_mul (q g h : Equiv.Perm X) : tr q (g*h) = tr q g * tr q h := by simp [tr, mul_assoc]
@[simp] theorem tr_inv (q g : Equiv.Perm X) : tr q g⁻¹ = (tr q g)⁻¹ := by simp [tr, mul_assoc]

end

noncomputable def item (p : X → Equiv.Perm X) (q g : Equiv.Perm X) (t : X) : ℕ :=
  dh (g * p t) (p (tr q g t))
noncomputable def cost (p : X → Equiv.Perm X) (q g : Equiv.Perm X) : ℕ := ∑ t, item p q g t

@[simp] theorem cost_one (p : X → Equiv.Perm X) (q : Equiv.Perm X) : cost p q 1 = 0 := by
  simp [cost, item, tr_one]

theorem cost_mul_le (p : X → Equiv.Perm X) (q g h : Equiv.Perm X) :
    cost p q (g*h) ≤ cost p q g + cost p q h := by
  have H t : item p q (g*h) t ≤ item p q h t + item p q g (tr q h t) := by
    simpa only [item, tr_mul, Equiv.Perm.coe_mul, Function.comp_apply, mul_assoc, dh_left] using
      dh_tri (g*(h*p t)) (g*p (tr q h t)) (p (tr q g (tr q h t)))
  calc
    _ ≤ ∑ t, (item p q h t + item p q g (tr q h t)) := sum_le_sum fun t _ ↦ H t
    _ = _ := by rw [sum_add_distrib, Equiv.sum_comp, add_comm]; rfl

theorem cost_inv (p : X → Equiv.Perm X) (q g : Equiv.Perm X) : cost p q g⁻¹ = cost p q g := by
  have H t : item p q g⁻¹ (tr q g t) = item p q g t := by
    unfold item
    rw [tr_inv]
    simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    simpa only [inv_mul_cancel_left] using (dh_left g⁻¹ (p (tr q g t)) (g*p t)).trans (dh_comm _ _)
  calc
    _ = ∑ t, item p q g⁻¹ (tr q g t) := (Equiv.sum_comp (tr q g) (item p q g⁻¹)).symm
    _ = _ := sum_congr rfl fun t _ ↦ H t

end Erdos713.Latin
