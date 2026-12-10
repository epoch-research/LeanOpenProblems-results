import Submission.Proof.MixedMinorSheets
import Submission.Proof.MixedMinorConic

/-! # The inhomogeneous four-column determinant

Coordinates are `(z,w)`, with squared length `z*w`. Thus the two linear
columns are `dz,dw` and the corresponding velocity components are `w',z'`.
-/
namespace MixedMinor
noncomputable section

variable {J R : Type*} [CommRing R]
def bracket (u v : J → R) (i j : J) := u i * v j - u j * v i

def triple (u v e : J → R) (i j k : J) :=
  bracket u v i j * e k - bracket u v i k * e j + bracket u v j k * e i

def singles (u v e : Fin 4 → R) : Fin 4 → R :=
  ![triple u v e 1 2 3, -triple u v e 0 2 3, triple u v e 0 1 3, -triple u v e 0 1 2]

/-- Upper-triangular double-root coefficients; entries on and below the
 diagonal are unused. -/
def doubles (u v b : Fin 4 → R) : Fin 4 → Fin 4 → R :=
  ![![0,bracket u v 2 3*(b 0-b 1),bracket u v 1 3*(b 2-b 0),bracket u v 1 2*(b 0-b 3)],
    ![0,0,bracket u v 0 3*(b 1-b 2),bracket u v 0 2*(b 3-b 1)],
    ![0,0,0,bracket u v 0 1*(b 2-b 3)], ![0,0,0,0]]

variable {K I : Type*} [Field K]

def flux (A V : Pt K) := dx A * MvPolynomial.C V.2 + dy A * MvPolynomial.C V.1

def tr (A V : Fin 4 → Pt K) := triple (fun j ↦ dx (A j)) (fun j ↦ dy (A j))
    (fun j ↦ flux (A j) (V j))

def RowRank (P : I → Pt K) : Prop :=
  ∀ p : Plane K, p.totalDegree ≤ 96 → (∀ i, atPt (P i) p = 0) → p = 0

theorem bracket_ne (A : Fin 4 → Pt K) {i j : Fin 4} (hx : (A i).1 ≠ (A j).1)
    (hy : (A i).2 ≠ (A j).2) : bracket (fun j ↦ dx (A j)) (fun j ↦ dy (A j)) i j ≠ 0 := by
  intro h; have he := congrArg (atPt ((A j).1,(A i).2)) h
  simp [bracket,sub_ne_zero.mpr hx.symm,sub_ne_zero.mpr hy] at he

private theorem expand_at {u v e g b : Fin 4 → K} {x y a : K}
    (h : ∀ j, e j = u j * x + v j * y + g j * (a+b j)) :
    let l := singles u v e; let c := doubles u v b
    g 0*l 0 + g 1*l 1 + g 2*l 2 + g 3*l 3 + g 0*g 1*c 0 1 + g 0*g 2*c 0 2 +
    g 0*g 3*c 0 3 + g 1*g 2*c 1 2 + g 1*g 3*c 1 3 + g 2*g 3*c 2 3 = 0 := by
  simp [singles,doubles,triple,bracket,h]; ring

/-- The variable-point determinant forces equal column offsets and both
complementary triple identities required to synchronize all four velocities. -/
theorem determinant [CharZero K] (P : I → Pt K) (A V : Fin 4 → Pt K) (g : I → Fin 4 → K)
    (b : Fin 4 → K) (v : I → Pt K) (a : I → K) (rank : RowRank P)
    (hA : ∀ i j, i ≠ j → distSq (A i) (A j) ≠ 0)
    (hg : ∀ i j, g i j ^ 2 = atPt (P i) (rad (A j)))
    (hv : ∀ i j, atPt (P i) (flux (A j) (V j)) = ((P i).1 - (A j).1) * (v i).2 +
      ((P i).2 - (A j).2) * (v i).1 + g i j * (a i + b j)) :
    (∀ j, b j = b 0) ∧ tr A V 0 1 2 = 0 ∧ tr A V 0 1 3 = 0 := by
  let u := fun j ↦ dx (A j)
  let w := fun j ↦ dy (A j)
  let e := fun j ↦ flux (A j) (V j)
  let c := fun j ↦ MvPolynomial.C (σ := Fin 2) (b j)
  let f := planeFiltration K
  have Hx {i j} (h : i ≠ j) : (A i).1 ≠ (A j).1 := sub_ne_zero.mp (left_ne_zero_of_mul (hA i j h))
  have Hy {i j} (h : i ≠ j) : (A i).2 ≠ (A j).2 := sub_ne_zero.mp (right_ne_zero_of_mul (hA i j h))
  let s : Stage K I (Plane K) 4 96 := {
    f := f, v := fun i ↦ atPt (P i), q := fun j ↦ rad (A j), g := g, branches := hg,
    bound := fun j ↦ deg_rad _, indep := private_conics A (fun _ _ h ↦ by_contra fun h' ↦ Hy h' h),
    sep := fun p hp hz ↦ hp.elim id (fun hd ↦ rank p (by exact_mod_cast hd) hz) }
  have dB (j k) : f.B 2 (bracket u w j k) :=
    f.sub (f.mul (deg_dx _) (deg_dy _)) (f.mul (deg_dx _) (deg_dy _))
  have dE (j) : f.B 1 (e j) := f.add (f.mul (deg_dx _) (deg_const _)) (f.mul (deg_dy _) (deg_const _))
  have dT (i j k) : f.B 4 (triple u w e i j k) := f.mono (by decide : (3:ℤ) ≤ 4)
    (f.add (f.sub (f.mul (dB i j) (dE k)) (f.mul (dB i k) (dE j))) (f.mul (dB j k) (dE i)))
  have dP (i j k l) : f.B 2 (bracket u w i j * (c k - c l)) :=
    f.mul (dB i j) (f.sub (deg_const _) (deg_const _))
  have hl (j) : s.f.B 4 (singles u w e j) := by fin_cases j <;> first | exact dT .. | exact f.neg (dT ..)
  have hb (j k) : s.f.B 2 (doubles u w c j k) := by fin_cases j <;> fin_cases k <;> first | exact dP .. | exact f.zero _
  obtain ⟨⟨_,_,ht3,ht2⟩,hb1,hb2,hb3⟩ := separate_four s _ _ hl hb (by
    intro i
    let ev := atPt (P i)
    have he := expand_at (u := fun j ↦ ev (u j)) (v := fun j ↦ ev (w j))
      (e := fun j ↦ ev (e j)) (g := g i) (b := b) (x := (v i).2) (y := (v i).1) (a := a i)
      (fun j ↦ by simpa [ev,u,w,e] using hv i j)
    simpa [s,singles,doubles,triple,bracket,c,ev] using he)
  have nb {i j : Fin 4} (h : i ≠ j) := bracket_ne A (Hx h) (Hy h)
  have eqb {i j k l : Fin 4} (hn : i ≠ j) (h : bracket u w i j * (c k-c l) = 0) : b k = b l :=
    MvPolynomial.C_injective (Fin 2) K (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (nb hn)))
  refine ⟨?_,neg_eq_zero.mp ht2,ht3⟩
  intro j; fin_cases j
  · rfl
  · exact (eqb (i:=2) (j:=3) (by decide) hb1).symm
  · exact eqb (i:=1) (j:=3) (by decide) hb2
  · exact (eqb (i:=1) (j:=2) (by decide) hb3).symm

end
end MixedMinor
