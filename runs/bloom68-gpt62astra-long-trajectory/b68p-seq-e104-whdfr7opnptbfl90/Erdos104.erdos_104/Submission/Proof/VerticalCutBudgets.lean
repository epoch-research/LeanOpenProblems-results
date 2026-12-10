import Submission.Proof.VerticalCutSystem

/-! Linear and cubic degree budgets over all the base components together.
All prices here are absolute or depend only on the rational degree. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack
open scoped Classical

def bOne : ℕ := 72*(16^2+1)
def bThree : ℕ := 1149984*(16^4+1)
def basePrice (D : ℕ) := 4000*(bOne+(2*D+1)*(16+bThree)+16^2+1)

namespace BaseData
variable {T : Table} {D t : ℕ} {C : Chart T D} (F : BaseData C t)

structure Costs (s : ℕ) : Prop where
  coarse : (∑ i,F.d i*(F.a i+1))≤ bOne*s^2
  cubic : (∑ i,F.d i*(F.L i+1)^3)≤ bThree*s^4
  linear : (∑ i,F.d i*(F.L i+1))≤ (16+bThree)*s^2
  words : (∑ i,F.V i) ≤ basePrice D * s^2
  lists : Fintype.card F.Window ≤ basePrice D * s^2
  losses : (∑ i,(T.pins.card*(2*F.d i*F.a i)+2*T.pins.card*(2*F.d i*((2*D+1)*F.L i)))) ≤ T.pins.card*(basePrice D*s^2)

theorem costs {s : ℕ} (sp : 0<s) (tp : 0<t) (sz : T.pins.card≤t*s^2) (deg : F.q.totalDegree≤16*s) : F.Costs s := by
  have sd := F.sum_d.trans deg
  have sq : (∑ i,F.d i^2)≤16^2*s^2 := (sum_sq_le_sq_sum_of_nonneg (s := univ) (f := F.d) (by simp)).trans ((Nat.pow_le_pow_left sd 2).trans_eq (mul_pow ..))
  have fourth : (∑ i,F.d i^4)≤16^4*s^4 := by
    simp_rw [show ∀ x : ℕ,x^4=(x^2)^2 by intro x; ring]
    apply (sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i ↦ F.d i^2) (by simp)).trans; exact (Nat.pow_le_pow_left sq 2).trans_eq (mul_pow ..)
  have sam := sum_le_sum (s := univ) (fun i _ ↦ F.coarseDegree i)
  simp_rw [Nat.mul_assoc t,←mul_sum,sum_add_distrib,←mul_sum] at sam
  have sa : (∑ i,F.d i*(F.a i+1))≤bOne*s^2 := by
    apply Nat.le_of_mul_le_mul_left (c := t) (by dsimp only [bOne]; nlinarith only [sam,Nat.mul_le_mul_left t sq,F.pins_sum.trans sz]) tp
  have m := F.marks_sum.trans (T.sites_le.trans (Nat.pow_le_pow_left sz 2))
  have cub := sum_le_sum (s := univ) (fun i _ ↦ F.fineDegree i)
  simp_rw [Nat.mul_assoc (t^2),←mul_sum,sum_add_distrib,←mul_sum] at cub
  have sc : (∑ i,F.d i*(F.L i+1)^3)≤bThree*s^4 := by
    apply Nat.le_of_mul_le_mul_left (c := t^2) (by dsimp only [bThree]; nlinarith only [cub,Nat.mul_le_mul_left (t^2) fourth,m]) (by positivity)
  have split (x : ℕ) : s^2*x ≤ s^3 + x^3 := by
    rcases le_total x s with small|big
    · nlinarith only [Nat.mul_le_mul_left (s^2) small,Nat.zero_le (x^3)]
    · nlinarith only [Nat.mul_le_mul_right x (Nat.pow_le_pow_left big 2),Nat.zero_le (s^3)]
  have sl : (∑ i,F.d i*(F.L i+1))≤(16+bThree)*s^2 := by
    have H (i) : s^2*(F.d i*(F.L i+1))≤ s^3*F.d i+F.d i*(F.L i+1)^3 := by nlinarith only [Nat.mul_le_mul_left (F.d i) (split (F.L i+1))]
    have h := sum_le_sum (s := univ) (fun i _ ↦ H i); simp only [←mul_sum,sum_add_distrib] at h
    apply Nat.le_of_mul_le_mul_left (c := s^2) (by nlinarith only [h,Nat.mul_le_mul_left (s^3) sd,sc]) (by positivity)
  let M := bOne+(2*D+1)*(16+bThree)+16^2
  let E (i : components F.q) := F.d i*(F.a i+1)+(2*D+1)*(F.d i*(F.L i+1))+F.d i^2
  have se : ∑ i,E i≤M*s^2 := by
    simp only [E,M,sum_add_distrib,←mul_sum]; nlinarith only [sa,Nat.mul_le_mul_left (2*D+1) sl,sq]
  have word (i) : F.V i ≤ 800*E i := by
    have := Nat.mul_le_mul_right (F.a i+(2*D+1)*F.L i+F.d i+1) (show F.d i+1≤2*F.d i by have := F.dpos i; omega)
    dsimp [V,E]; nlinarith only [this,Nat.zero_le ((2*D+1)*F.d i)]
  have wh (i) : F.W i ≤ 1600*E i := by
    have h := windows_on (F.pins i) C.base (F.cuts i).coarse (comp_ir i.property).ne_zero (F.onCurve i)
    change (windows (F.pins i) C.base (F.cuts i).coarse).card+1≤1600*E i; have g : 400*(F.d i+1)*(F.a i+F.d i+1) ≤ F.V i := by dsimp [V]; gcongr; omega
    have ep : 0<E i := by dsimp [E]; have := F.dpos i; positivity
    have small : (windows (F.pins i) C.base (F.cuts i).coarse).card ≤ 800*E i := h.trans (g.trans (word i))
    omega
  have lift {v : components F.q → ℕ} {k : ℕ} (le : ∀ i,v i≤k*E i) : ∑ i,v i≤k*(M*s^2) := (sum_le_sum (s := univ) (fun i _ ↦ le i)).trans (by rw [←mul_sum]; exact Nat.mul_le_mul_left k se)
  have hi (k : ℕ) (small : k≤4000) : k*(M*s^2) ≤ basePrice D*s^2 := by
    rw [←mul_assoc]; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul small; dsimp [M]; omega
  refine ⟨sa,sc,sl,(lift word).trans (hi _ (by decide)),F.window_card ▸ (lift wh).trans (hi _ (by decide)),?_⟩
  have each (i) : T.pins.card*(2*F.d i*F.a i)+2*T.pins.card*(2*F.d i*((2*D+1)*F.L i)) ≤ T.pins.card*(4*E i) := by dsimp [E]; ring_nf; omega
  have h := sum_le_sum (s := univ) (fun i _ ↦ each i); rw [←mul_sum,←mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ se).trans (hi _ (by decide))))

end BaseData
end
end Research104.VerticalCut
