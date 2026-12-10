import Submission.Proof.FiberSweepWeights

/-! An explicit simultaneous perturbation for the vertical-strand sweep.
Variables are `(s,t,u,v)`, with `q` monic in `t`. Only `t` has weight 2.
In particular the three fiber jet equations below are NOT perturbed
independently. All the partials are taken from the SAME displayed cut. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Finset MvPolynomial
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
abbrev P4 := Pol (Fin 4)
abbrev Point := Pt (Fin 4)
def w : Fin 4 → ℕ := ![1,2,1,1]

/-- All five high monomials may have arbitrarily small coefficients. The
mixed `s^H v²` term is for the triple vertical derivative test, and `u^J v`
is for the cusp test. `p` absorbs the level and any low constant offset. -/
def force (p : P4) (h : ℕ) (a : ℝ) : P4 := p + C a*(X 0^(h+10)+X 2^(h+8)+X 3^(h+9)+
    X 2^(h+6)*X 3+X 0^(h+3)*X 3^2)

private abbrev Du (p : P4) := pderiv 2 p
private abbrev Dv (p : P4) := pderiv 3 p

private theorem value0 (p : P4) (h : ℕ) (a : ℝ) (x : Point) : eval x (force p h a) =
    a*x 0^(h+10) + (eval x p + a*(x 2^(h+8)+x 3^(h+9)+x 2^(h+6)*x 3+x 0^(h+3)*x 3^2)) := by simp [force]; ring
private theorem valueU (p : P4) (h : ℕ) (a : ℝ) (x : Point) : eval x (Du (force p h a)) =
    (a*(h+8))*x 2^(h+7) + (eval x (Du p) + (a*(h+6))*(x 2^(h+5)*x 3)) := by
  have nz₂ : (0 : Fin 4) ≠ 2 := by decide
  have nz₃ : (0 : Fin 4) ≠ 3 := by decide
  have n₂₃ : (2 : Fin 4) ≠ 3 := by decide
  have d2 : Dv (2 : P4)=0 := (pderiv 3).map_natCast 2
  have d8 : Dv (8 : P4)=0 := (pderiv 3).map_natCast 8
  have d9 : Dv (9 : P4)=0 := (pderiv 3).map_natCast 9
  norm_num [nz₂,nz₃,n₂₃,n₂₃.symm,d2,d8,d9,force,Du,pderiv_mul,pderiv_pow,pderiv_C,Pi.single_apply,Nat.add_sub_assoc]; ring
private theorem value1 (p : P4) (h : ℕ) (a : ℝ) (x : Point) : eval x (Dv (force p h a)) =
    a*(h+9)*x 3^(h+8) + (eval x (Dv p)+a*x 2^(h+6)+(2*a)*(x 0^(h+3)*x 3)) := by
  have nz₂ : (0 : Fin 4) ≠ 2 := by decide
  have nz₃ : (0 : Fin 4) ≠ 3 := by decide
  have n₂₃ : (2 : Fin 4) ≠ 3 := by decide
  have d2 : Dv (2 : P4)=0 := (pderiv 3).map_natCast 2
  have d8 : Dv (8 : P4)=0 := (pderiv 3).map_natCast 8
  have d9 : Dv (9 : P4)=0 := (pderiv 3).map_natCast 9
  norm_num [nz₂,nz₃,n₂₃,n₂₃.symm,d2,d8,d9,force,Dv,pderiv_mul,pderiv_pow,pderiv_C,Pi.single_apply,Nat.add_sub_assoc]; ring
private theorem value2 (p : P4) (h : ℕ) (a : ℝ) (x : Point) : eval x (Dv (Dv (force p h a))) =
    (a*(h+9)*(h+8))*x 3^(h+7) + (eval x (Dv (Dv p))+(2*a)*x 0^(h+3)) := by
  have nz₂ : (0 : Fin 4) ≠ 2 := by decide
  have nz₃ : (0 : Fin 4) ≠ 3 := by decide
  have n₂₃ : (2 : Fin 4) ≠ 3 := by decide
  have d2 : Dv (2 : P4)=0 := (pderiv 3).map_natCast 2
  have d8 : Dv (8 : P4)=0 := (pderiv 3).map_natCast 8
  have d9 : Dv (9 : P4)=0 := (pderiv 3).map_natCast 9
  norm_num [nz₂,nz₃,n₂₃,n₂₃.symm,d2,d8,d9,force,Dv,pderiv_mul,pderiv_pow,pderiv_C,Pi.single_apply,Nat.add_sub_assoc]; ring
private theorem value3 (p : P4) (h : ℕ) (a : ℝ) (x : Point) : eval x (Dv (Dv (Dv (force p h a)))) =
    (a*(h+9)*(h+8)*(h+7))*x 3^(h+6) + eval x (Dv (Dv (Dv p))) := by
  have nz₂ : (0 : Fin 4) ≠ 2 := by decide
  have nz₃ : (0 : Fin 4) ≠ 3 := by decide
  have n₂₃ : (2 : Fin 4) ≠ 3 := by decide
  have d2 : Dv (2 : P4)=0 := (pderiv 3).map_natCast 2
  have d8 : Dv (8 : P4)=0 := (pderiv 3).map_natCast 8
  have d9 : Dv (9 : P4)=0 := (pderiv 3).map_natCast 9
  norm_num [nz₂,nz₃,n₂₃,n₂₃.symm,d2,d8,d9,force,Dv,pderiv_mul,pderiv_pow,pderiv_C,Pi.single_apply,Nat.add_sub_assoc]; ring

variable {I : Type*} {z : I → Point}
/-- A low-weight polynomial represents a quantity on the tested solutions.
Intermediate representations can be reused: e.g. from `F_vv=0` eliminate
the high vertical power in `F_v` by multiplying the reduction by `v`. -/
private structure Rep (z : I → Point) (n : ℕ) (f : I → ℝ) where
  poly : P4
  bound : Cap w n poly
  eqn : ∀ j, eval (z j) poly=f j

private def reprP {p : P4} {n : ℕ} (h : Cap w n p) : Rep z n (fun j => eval (z j) p) := ⟨p,h,fun _ => rfl⟩
private def xp (i : Fin 4) (m : ℕ) (hi : w i=1) : Rep z m (fun j => z j i^m) :=
  ⟨X i^m,by simpa [hi] using capXp w i m,fun _ => by simp⟩
private def coord (i : Fin 4) (hi : w i=1) : Rep z 1 (fun j => z j i) := by simpa using xp (z := z) i 1 hi
private def Rep.up {f : I → ℝ} {n m : ℕ} (R : Rep z n f) (h : n ≤ m) : Rep z m f := ⟨R.poly,R.bound.mono h,R.eqn⟩
private def Rep.add {f g : I → ℝ} {n : ℕ} (R : Rep z n f) (B : Rep z n g) : Rep z n (fun j => f j+g j) :=
  ⟨R.poly+B.poly,R.bound.add B.bound,fun j => by simp only [map_add,R.eqn,B.eqn]⟩
private def Rep.mul {f g : I → ℝ} {n m : ℕ} (R : Rep z n f) (B : Rep z m g) : Rep z (n+m) (fun j => f j*g j) :=
  ⟨R.poly*B.poly,R.bound.mul B.bound,fun j => by simp only [map_mul,R.eqn,B.eqn]⟩
private def Rep.scale {f : I → ℝ} {n : ℕ} (R : Rep z n f) (c : ℝ) : Rep z n (fun j => c*f j) :=
  ⟨C c*R.poly,R.bound.scale c,fun j => by rw [map_mul,eval_C,R.eqn]⟩
private def Rep.solve {f g : I → ℝ} {n : ℕ} (R : Rep z n f) {c : ℝ} (hc : c≠0) (eq : ∀ j, c*g j+f j=0) : Rep z n g :=
  ⟨_,(R.scale (-c⁻¹)).bound,fun j => by rw [(R.scale _).eqn]; field_simp; linarith [eq j]⟩
private def Rep.rule {n m : ℕ} {i : Fin 4} (R : Rep z n (fun j => z j i^m)) (h : n < m*w i) : Rule w z i m :=
  ⟨R.poly,fun _ he => (R.bound _ he).trans_lt h,fun j => (R.eqn j).symm⟩

private abbrev sP (n : ℕ) := xp (z := z) 0 n rfl
private abbrev uP (n : ℕ) := xp (z := z) 2 n rfl
private abbrev vP (n : ℕ) := xp (z := z) 3 n rfl
private abbrev Vv := coord (z := z) 3 rfl
private def baseS {p : P4} {h : ℕ} {a : ℝ} (hp : Cap w h p) (ha : a≠0) (eq : ∀ j, eval (z j) (force p h a)=0) :
    Rep z (h+9) (fun j => z j 0^(h+10)) := by
  let r := ((((uP (z := z) (h+8)).up (by omega : h+8≤h+9)).add (vP (h+9))).add
    (((uP (h+6)).mul Vv).up (by omega))).add (((sP (h+3)).mul (vP 2)).up (by omega))
  exact (((reprP hp).up (by omega)).add (r.scale a)).solve ha (fun j => (value0 ..).symm.trans (eq j))
private def regU {p : P4} {h : ℕ} {a : ℝ} (hp : Cap w h p) (ha : a≠0) (eq : ∀ j, eval (z j) (Du (force p h a))=0) :
    Rep z (h+6) (fun j => z j 2^(h+7)) :=
  (((reprP (hp.der 2)).up (by omega)).add (((uP (h+5)).mul Vv).scale (a*(h+6)))).solve
    (mul_ne_zero ha (by positivity)) (fun j => (valueU ..).symm.trans (eq j))
private def regV {p : P4} {h : ℕ} {a : ℝ} (hp : Cap w h p) (ha : a≠0) (eq : ∀ j, eval (z j) (Dv (force p h a))=0) :
    Rep z (h+6) (fun j => z j 3^(h+8)) :=
  (((((reprP (hp.der 3)).up (by omega)).add ((uP (h+6)).scale a))).add
    ((((sP (h+3)).mul Vv).scale (2*a)).up (by omega))).solve
    (mul_ne_zero ha (by positivity)) (fun j => (value1 ..).symm.trans (eq j))
private def cuspV {p : P4} {h : ℕ} {a : ℝ} (hp : Cap w h p) (ha : a≠0) (eq : ∀ j, eval (z j) (Dv (Dv (force p h a)))=0) :
    Rep z (h+3) (fun j => z j 3^(h+7)) :=
  (((reprP ((hp.der 3).der 3)).up (by omega)).add ((sP (h+3)).scale (2*a))).solve
    (mul_ne_zero (mul_ne_zero ha (by positivity)) (by positivity)) (fun j => (value2 ..).symm.trans (eq j))
private def cuspU {p : P4} {h : ℕ} {a : ℝ} (hp : Cap w h p) (ha : a≠0)
    (V : Rep z (h+3) (fun j => z j 3^(h+7))) (eq : ∀ j, eval (z j) (Dv (force p h a))=0) :
    Rep z (h+4) (fun j => z j 2^(h+6)) := by
  let r := (((V.mul Vv).scale (a*(h+9))).add ((reprP (hp.der 3)).up (by omega))).add (((sP (h+3)).mul Vv).scale (2*a))
  apply r.solve ha; intro j; have e := (value1 ..).symm.trans (eq j)
  rw [show z j 3^(h+8)=z j 3^(h+7)*z j 3 from pow_succ ..] at e; linarith

private theorem count4 [Fintype I] (inj : Function.Injective z) {d A B C : ℕ} (Q : Rule w z 1 d)
    (S : Rule w z 0 A) (U : Rule w z 2 B) (V : Rule w z 3 C) : Fintype.card I ≤ d*A*B*C := by
  let m : Fin 4 → ℕ := ![A,d,B,C]
  have rs (i : Fin 4) : Nonempty (Rule w z i (m i)) := by fin_cases i; exact ⟨S⟩; exact ⟨Q⟩; exact ⟨U⟩; exact ⟨V⟩
  simpa [m,Fin.prod_univ_four,mul_comm,mul_assoc,mul_left_comm] using mixed_count w m z inj (fun i => (rs i).some)

/-- Interior singular points of the fiber. Distinct locations, including
several at one base; no nonsingular-isolated-solution premise. -/
theorem singular_count [Fintype I] (inj : Function.Injective z) {d h : ℕ} (Q : Rule w z 1 d) (p : P4) (hp : Cap w h p)
    {a : ℝ} (ha : a≠0) (eq : ∀ j, eval (z j) (force p h a)=0) (u : ∀ j, eval (z j) (Du (force p h a))=0)
    (v : ∀ j, eval (z j) (Dv (force p h a))=0) : Fintype.card I ≤ d*(h+10)*(h+7)*(h+8) :=
  count4 inj Q ((baseS hp ha eq).rule (by simp [w])) ((regU hp ha u).rule (by simp [w])) ((regV hp ha v).rule (by simp [w]))

/-- Degenerate vertical tangencies (`F=F_v=F_vv=0`). -/
theorem cusp_count [Fintype I] (inj : Function.Injective z) {d h : ℕ} (Q : Rule w z 1 d) (p : P4) (hp : Cap w h p)
    {a : ℝ} (ha : a≠0) (eq : ∀ j, eval (z j) (force p h a)=0) (v : ∀ j, eval (z j) (Dv (force p h a))=0)
    (vv : ∀ j, eval (z j) (Dv (Dv (force p h a)))=0) : Fintype.card I ≤ d*(h+10)*(h+6)*(h+7) := by
  let V := cuspV hp ha vv
  exact count4 inj Q ((baseS hp ha eq).rule (by simp [w])) ((cuspU hp ha V v).rule (by simp [w])) (V.rule (by simp [w]))

/-- Either clipping face in the horizontal ordinate coordinate. -/
theorem face_count [Fintype I] (inj : Function.Injective z) {d h : ℕ} (Q : Rule w z 1 d) (p : P4) (hp : Cap w h p)
    {a : ℝ} (ha : a≠0) (eq : ∀ j, eval (z j) (force p h a)=0) (v : ∀ j, eval (z j) (Dv (force p h a))=0)
    (u : ℝ) (face : ∀ j, z j 2=u) : Fintype.card I ≤ d*(h+10)*1*(h+8) := by
  let U : Rule w z 2 1 := ⟨C u,fun i hi => (capC w u i hi).trans_lt (by decide),fun j => by simp [face]⟩
  exact count4 inj Q ((baseS hp ha eq).rule (by simp [w])) U ((regV hp ha v).rule (by simp [w]))

/-- The derivative triple is already finite BEFORE choosing the final tiny
constant offset. This will exclude root multiplicities ≥4 everywhere. -/
theorem derivative_candidates [Fintype I] (inj : Function.Injective z) {d h : ℕ} (Q : Rule w z 1 d) (p : P4) (hp : Cap w h p)
    {a : ℝ} (ha : a≠0) (v : ∀ j, eval (z j) (Dv (force p h a))=0)
    (vv : ∀ j, eval (z j) (Dv (Dv (force p h a)))=0) (vvv : ∀ j, eval (z j) (Dv (Dv (Dv (force p h a))))=0) :
    Fintype.card I ≤ d*(h+3)*(h+6)*(h+6) := by
  let V : Rep z h (fun j => z j 3^(h+6)) := (reprP (((hp.der 3).der 3).der 3)).solve
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha (by positivity)) (by positivity)) (by positivity)) (fun j => (value3 ..).symm.trans (vvv j))
  let r := (((V.mul Vv).scale (a*(h+9)*(h+8))).add ((reprP ((hp.der 3).der 3)).up (by omega)))
  have S : Rep z (h+1) (fun j => z j 0^(h+3)) := by
    apply r.solve (mul_ne_zero (by norm_num : (2:ℝ)≠0) ha); intro j; have e := (value2 ..).symm.trans (vv j)
    rw [show z j 3^(h+7)=z j 3^(h+6)*z j 3 from pow_succ ..] at e; linarith
  let U := cuspU hp ha (cuspV hp ha vv) v
  exact count4 inj Q (S.rule (by simp [w])) (U.rule (by simp [w])) (V.rule (by simp [w]))

private def fixedCoord (i : Fin 4) (x : ℝ) (e : ∀ j, z j i=x) : Rule w z i 1 :=
  ⟨C x,fun b hb => (capC w x b hb).trans_lt (by fin_cases i <;> decide),fun j => by simp [e]⟩

/-- On ANY specified base fiber the polar set is finite, including fibers
over the issue list. No assumption on the original fiber discriminant. -/
theorem fiber_polar_count [Fintype I] (inj : Function.Injective z) {h : ℕ} {s t : ℝ}
    (hs : ∀ j, z j 0=s) (ht : ∀ j, z j 1=t) (p : P4) (hp : Cap w h p) {a : ℝ} (ha : a≠0)
    (eq : ∀ j, eval (z j) (force p h a)=0) (v : ∀ j, eval (z j) (Dv (force p h a))=0) :
    Fintype.card I ≤ (h+8)^2 := by
  let V := regV hp ha v
  let high : Rep z (h+7) (fun _ => a*s^(h+10)) := ⟨C (a*s^(h+10)),(capC w _).mono (Nat.zero_le _),fun _ => by simp⟩
  let r := (high.add ((reprP hp).up (by omega))).add
    (((((V.mul Vv).add ((uP (h+6)).mul Vv))).add (((sP (h+3)).mul (vP 2)).up (by omega))).scale a)
  have U : Rep z (h+7) (fun j => z j 2^(h+8)) := by
    apply r.solve ha; intro j; have e := (value0 ..).symm.trans (eq j)
    rw [show z j 3^(h+9)=z j 3^(h+8)*z j 3 from pow_succ ..,hs j] at e
    rw [hs j]; linarith
  simpa [pow_two] using count4 inj (fixedCoord _ _ ht) (fixedCoord _ _ hs) (U.rule (by simp [w])) (V.rule (by simp [w]))

/-- At a prescribed base, even BEFORE choosing a level, the stationary,
vertical inflection and clipping-face candidates have finite support. -/
theorem fixed_candidates [Fintype I] (inj : Function.Injective z) {h : ℕ} {s t : ℝ}
    (hs : ∀ j, z j 0=s) (ht : ∀ j, z j 1=t) (p : P4) (hp : Cap w h p) {a : ℝ} (ha : a≠0)
    (v : ∀ j, eval (z j) (Dv (force p h a))=0)
    (cond : (∀ j, eval (z j) (Du (force p h a))=0) ∨ (∀ j, eval (z j) (Dv (Dv (force p h a)))=0) ∨
      (∃ u, ∀ j, z j 2=u)) : Fintype.card I ≤ (h+8)^2 := by
  let S := fixedCoord _ _ hs; let Q := fixedCoord _ _ ht
  rcases cond with du|dvv|⟨u,e⟩
  · have b := count4 inj Q S ((regU hp ha du).rule (by simp [w])) ((regV hp ha v).rule (by simp [w]))
    simpa only [one_mul] using b.trans (by simp only [one_mul,pow_two]; gcongr; omega)
  · let V := cuspV hp ha dvv
    have b := count4 inj Q S ((cuspU hp ha V v).rule (by simp [w])) (V.rule (by simp [w]))
    exact b.trans (by simp only [one_mul,pow_two]; gcongr <;> omega)
  · have b := count4 inj Q S (fixedCoord _ _ e) ((regV hp ha v).rule (by simp [w]))
    exact b.trans (by simp only [one_mul,pow_two]; nlinarith only [Nat.zero_le (h*h)])

end
end Research104.FiberSweep.Polar
