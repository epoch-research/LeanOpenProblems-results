import Submission.TwinBranchGeometry
import Submission.SignRadical

/-! # Plane partition: TwinBranchTower -/
noncomputable section
open Erdos104.TwinPlane MvPolynomial SignRadical
namespace Erdos104.TwinBranch
def diffPoly (p : Plane) (i : Fin 2) : PlanePoly := X i - C (p i)
def gapPoly (p : Plane) : PlanePoly := diffPoly p 0 ^ 2 + diffPoly p 1 ^ 2
def outerPoly (p : Plane) : PlanePoly := C 4 - gapPoly p
def radPoly (p : Plane) : PlanePoly := gapPoly p * outerPoly p
def turnPoly (p : Plane) (i : Fin 2) : PlanePoly := ![-diffPoly p 1,diffPoly p 0] i
@[simp] theorem eval_gapPoly (a p : Plane) : eval a (gapPoly p) = D p a := by
  simp [gapPoly,diffPoly,D]
@[simp] theorem eval_outerPoly (a p : Plane) : eval a (outerPoly p) = 4-D p a := by
  simp [outerPoly]
@[simp] theorem eval_radPoly (a p : Plane) : eval a (radPoly p) = D p a*(4-D p a) := by
  simp [radPoly]
@[simp] theorem eval_turnPoly (a p : Plane) (i : Fin 2) : eval a (turnPoly p i) = turn p a i := by
  fin_cases i <;> simp [turnPoly,diffPoly,turn]
theorem degree_diffPoly (p : Plane) (i : Fin 2) : (diffPoly p i).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp)
theorem degree_gapPoly (p : Plane) : (gapPoly p).totalDegree ≤ 2 := by
  have hu (i : Fin 2) := (totalDegree_pow (diffPoly p i) 2).trans
    (Nat.mul_le_mul_left 2 (degree_diffPoly p i))
  exact (totalDegree_add _ _).trans (max_le (hu 0) (hu 1))
theorem degree_outerPoly (p : Plane) : (outerPoly p).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (by simp) (degree_gapPoly p))
theorem degree_radPoly (p : Plane) : (radPoly p).totalDegree ≤ 4 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (degree_gapPoly p) (degree_outerPoly p))
theorem degree_turnPoly (p : Plane) (i : Fin 2) : (turnPoly p i).totalDegree ≤ 1 := by
  fin_cases i <;> simpa [turnPoly] using degree_diffPoly p _
def ground : (n : ℕ) → Fin 2 → Vars (Fin 2) n
  | 0, i => i
  | n+1, i => some (ground n i)
def liftPoly (n : ℕ) (P : PlanePoly) : RPoly (Vars (Fin 2) n) := rename (ground n) P
theorem point_ground {n : ℕ} (T : Tower (Fin 2) n) (a : Plane) (i : Fin 2) :
    T.point a (ground n i) = a i := by
  induction T with
  | base => rfl
  | snoc T op P ih => exact ih
@[simp] theorem eval_liftPoly {n : ℕ} (T : Tower (Fin 2) n) (a : Plane) (P : PlanePoly) :
    eval (T.point a) (liftPoly n P) = eval a P := by
  rw [liftPoly, eval_rename, show T.point a ∘ ground n = a from funext (point_ground T a)]
theorem degree_liftPoly (n : ℕ) (P : PlanePoly) : (liftPoly n P).totalDegree ≤ P.totalDegree :=
  totalDegree_rename_le _ _
private def attachPin {n : ℕ} (T : Tower (Fin 2) n) (p : Plane) : Tower (Fin 2) (n+2) :=
  (T.snoc .inv (liftPoly n (gapPoly p))).snoc .sqrt (liftPoly (n+1) (radPoly p))
private theorem attach_degree {n : ℕ} {T : Tower (Fin 2) n} (hT : T.maxDegree ≤ 4) (p : Plane) :
    (attachPin T p).maxDegree ≤ 4 := by
  exact max_le (max_le hT ((degree_liftPoly ..).trans ((degree_gapPoly p).trans (by decide))))
    ((degree_liftPoly ..).trans (degree_radPoly p))
private theorem point_inv {n : ℕ} (T : Tower (Fin 2) n) (a p : Plane) :
    (attachPin T p).point a (some none) = (D p a)⁻¹ := by
  change (eval (T.point a) (liftPoly n (gapPoly p)))⁻¹ = _; simp
private theorem point_root {n : ℕ} (T : Tower (Fin 2) n) (a p : Plane) :
    (attachPin T p).point a none = Real.sqrt (D p a*(4-D p a)) := by
  change Real.sqrt (eval ((T.snoc .inv (liftPoly n (gapPoly p))).point a) (liftPoly (n+1) _)) = _
  rw [eval_liftPoly (T.snoc .inv (liftPoly n (gapPoly p))) a (radPoly p),eval_radPoly]
private theorem point_carry {n : ℕ} (T : Tower (Fin 2) n) (a p : Plane) (v : Vars (Fin 2) n) :
    (attachPin T p).point a (some (some v)) = T.point a v := rfl
def tower (c c' : Plane) : Tower (Fin 2) 4 := attachPin (attachPin .base c) c'
theorem degree_tower (c c' : Plane) : (tower c c').maxDegree ≤ 4 :=
  attach_degree (attach_degree (by decide : (Tower.base (σ := Fin 2)).maxDegree ≤ 4) c) c'
private abbrev V4 := Vars (Fin 2) 4
private def term (p : Plane) (s : Bool) (i : Fin 2) (u v : V4) : RPoly V4 :=
  liftPoly 4 (turnPoly p i) * C (ε s / 2) * X u * X v
def readout (c c' : Plane) (k : Branch) (i : Fin 2) : RPoly (Vars (Fin 2) 4) :=
  C ((c i+c' i)/2) + term c k.1 i (some (some none)) (some (some (some none))) +
    term c' k.2 i none (some none)
private theorem degree_term (p : Plane) (s : Bool) (i : Fin 2) (u v : V4) :
    (term p s i u v).totalDegree ≤ 3 := by
  let P := liftPoly 4 (turnPoly p i)
  have h := (degree_liftPoly 4 (turnPoly p i)).trans (degree_turnPoly p i)
  have h1 := totalDegree_mul P (C (ε s / 2))
  have h2 := totalDegree_mul (P * C (ε s / 2)) (X u)
  have h3 := totalDegree_mul (P * C (ε s / 2) * X u) (X v)
  simp only [totalDegree_C,totalDegree_X,add_zero] at h1 h2 h3
  change P.totalDegree ≤ 1 at h
  change (P * C (ε s / 2) * X u * X v).totalDegree ≤ 3
  omega
theorem degree_readout (c c' : Plane) (k : Branch) (i : Fin 2) :
    (readout c c' k i).totalDegree ≤ 3 :=
  (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
    (by simp) (degree_term ..))) (degree_term ..))
@[simp] theorem eval_readout (c c' : Plane) (k : Branch) (a : Plane) (i : Fin 2) :
    eval ((tower c c').point a) (readout c c' k i) = g c c' k a i := by
  let T := attachPin (Tower.base (σ := Fin 2)) c
  have r1 : (tower c c').point a (some (some none)) = _ :=
    (point_carry T a c' none).trans (point_root .base a c)
  have i1 : (tower c c').point a (some (some (some none))) = _ :=
    (point_carry T a c' (some none)).trans (point_inv .base a c)
  have r2 : (tower c c').point a none = _ := point_root T a c'
  have i2 : (tower c c').point a (some none) = _ := point_inv T a c'
  simp only [readout,term,map_add,map_mul,eval_C,eval_X,
    eval_liftPoly (tower c c') a,eval_turnPoly,r1,i1,r2,i2,g,rate,div_eq_mul_inv,mul_inv_rev]
  ring
end Erdos104.TwinBranch
