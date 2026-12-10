import Submission.Proof.MateGateMask

/-! Coefficient degree ledger in the three-radical tower. We deliberately
allow a small additive overhead at each multiplication rather than relying
on cancellation of high-degree coefficients. -/
namespace MateGate.Degree
noncomputable section
open Finset MvPolynomial QuadraticAlgebra MateGate.Rad MateGate.Mask
open scoped Classical
structure Profile (R : Type*) [CommRing R] where
  deg : R → ℕ
  extra : ℕ
  natc : ∀ n : ℕ, deg n = 0
  add : ∀ x y, deg (x+y) ≤ max (deg x) (deg y)
  sub : ∀ x y, deg (x-y) ≤ max (deg x) (deg y)
  neg : ∀ x, deg (-x)=deg x
  mul : ∀ x y, deg (x*y) ≤ deg x + deg y + extra

def ground : Profile P where
  deg := totalDegree
  extra := 0
  natc n := by rw [← map_natCast (MvPolynomial.C : ℚ →+* P)]; exact totalDegree_C _
  add := totalDegree_add
  sub := totalDegree_sub
  neg := totalDegree_neg
  mul x y := by simpa using totalDegree_mul x y

variable {R : Type*} [CommRing R]
def quad (G : Profile R) (a : R) : Profile (Quad a) where
  deg z := max (G.deg z.re) (G.deg z.im)
  extra := G.deg a + 2*G.extra
  natc n := by simp only [re_natCast,im_natCast,G.natc,show G.deg 0=0 by simpa using G.natc 0,max_self]
  add x y := max_le ((G.add ..).trans (by omega)) ((G.add ..).trans (by omega))
  sub x y := max_le ((G.sub ..).trans (by omega)) ((G.sub ..).trans (by omega))
  neg x := by simp only [re_neg,im_neg,G.neg]
  mul x y := by
    simp only [re_mul,im_mul,zero_mul,add_zero]
    refine max_le ((G.add ..).trans (max_le ?_ ?_)) ((G.add ..).trans (max_le ?_ ?_))
    · have := G.mul x.re y.re; omega
    · have := G.mul (a*x.im) y.im; have := G.mul a x.im; omega
    · have := G.mul x.re y.im; omega
    · have := G.mul x.im y.re; omega

@[simp] theorem deg_inc (G : Profile R) (a x : R) : (quad G a).deg (inc a x)=G.deg x := by
  change max _ (G.deg 0)=_; rw [show G.deg 0=0 by simpa using G.natc 0]; exact Nat.max_zero _
@[simp] theorem deg_root (G : Profile R) (a : R) : (quad G a).deg omega=0 := by
  change max (G.deg 0) (G.deg 1)=_; rw [show G.deg 0=0 by simpa using G.natc 0,show G.deg 1=0 by simpa using G.natc 1,max_self]

def level1 := quad ground (d 0)
def level2 := quad level1 (inc (d 0) (d 1))
def ledger := quad level2 (baseB d (d 2))

private theorem extra : ledger.extra=7 := by
  change (quad _ _).deg _ + 2*((quad _ _).deg _+2*(ground.deg (d 0)+2*0))=7
  change level2.deg (inc _ (inc _ (d 2)))+2*(level1.deg (inc _ (d 1))+2*(ground.deg (d 0)+2*0))=7
  unfold level2 level1; rw [deg_inc,deg_inc,deg_inc]; simp [ground,d]

def cost (x : Alg) := ledger.deg x+7

theorem base_cost (x : P) : cost (base d x)=x.totalDegree+7 := by
  change (quad _ _).deg (inc _ (inc _ (inc _ x)))+7=_; rw [deg_inc,show level2=quad level1 _ from rfl,deg_inc,show level1=quad ground _ from rfl,deg_inc]; rfl

theorem roots_cost (i : Fin 3) : cost (roots d i)=7 := by
  fin_cases i
  · change (quad _ _).deg (inc _ (inc _ omega))+7=7
    rw [deg_inc]; unfold level2; rw [deg_inc]; unfold level1; rw [deg_root]
  · change (quad _ _).deg (inc _ omega)+7=7
    rw [deg_inc]; unfold level2; rw [deg_root]
  · change (quad _ _).deg omega+7=7; rw [deg_root]

theorem nat_cost (m : ℕ) : cost m=7 := by rw [cost,ledger.natc,zero_add]
theorem add_cost {a b : Alg} {n : ℕ} (ha : cost a ≤ n) (hb : cost b ≤ n) : cost (a+b) ≤ n := by
  have := ledger.add a b; unfold cost at *; omega
theorem sub_cost {a b : Alg} {n : ℕ} (ha : cost a ≤ n) (hb : cost b ≤ n) : cost (a-b) ≤ n := by
  have := ledger.sub a b; unfold cost at *; omega
theorem flip_cost (b : Bool) (a : Alg) : cost (Rad.flip b a)=cost a := by cases b <;> simp [cost,Rad.flip,ledger.neg]
theorem mul_cost {a b : Alg} {n m : ℕ} (ha : cost a ≤ n) (hb : cost b ≤ m) : cost (a*b) ≤ n+m := by
  have h := ledger.mul a b; rw [extra] at h; unfold cost at *; omega
theorem sq_cost {a : Alg} {n : ℕ} (ha : cost a ≤ n) : cost (a^2) ≤ 2*n := by rw [sq,two_mul]; exact mul_cost ha ha

theorem sum_cost {I : Type*} (s : Finset I) (g : I → Alg) {n : ℕ} (n7 : 7 ≤ n) (h : ∀ i ∈ s,cost (g i) ≤ n) : cost (∑ i ∈ s,g i) ≤ n := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty,show cost (0:Alg)=7 by simpa using nat_cost 0] using n7
  | insert i s hi ih => rw [sum_insert hi]; exact add_cost (h _ (mem_insert_self ..)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem prod_cost {I : Type*} (s : Finset I) (g : I → Alg) {n : ℕ} (h : ∀ i ∈ s,cost (g i) ≤ n) : cost (∏ i ∈ s,g i) ≤ 7+s.card*n := by
  induction s using Finset.induction_on with
  | empty => simp [show cost (1:Alg)=7 from nat_cost 1]
  | insert i s hi ih => rw [prod_insert hi,card_insert_of_notMem hi,Nat.add_mul]; exact (mul_cost (h _ (mem_insert_self ..)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))).trans (by omega)

theorem trace_bound (x : Alg) : (trace8 d x).totalDegree ≤ cost x := by
  apply (totalDegree_mul ..).trans; rw [show (8:P).totalDegree=0 by exact ground.natc 8,zero_add]
  change ground.deg x.re.re.re ≤ max (max (max _ _) _) _+7; omega
end
end MateGate.Degree
