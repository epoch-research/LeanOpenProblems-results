import Submission.Proof.HeightCalibrateRange

/-! Fitting in split coordinates. Rank is needed for the six *physical row*
monomials. The range-difference monomials may be singular at the real point. -/
namespace HeightCalibrate
open Finset Matrix MixedMinor
noncomputable section
open scoped Classical
variable {F : Type*} [Field F]
abbrev Six := Fin 6

def mon {R : Type*} [CommRing R] (x y : R) : Six → R := ![1,x,y,x^2,x*y,y^2]
def evalMat {R : Type*} [CommRing R] (x y : Six → R) : Matrix Six Six R := of fun i => mon (x i) (y i)

/-- Coefficients of the product of two affine forms in the ordered monomials. -/
def coeff (a b c d e f : F) : Six → F := ![c*f,a*f+c*d,b*f+c*e,a*d,a*e+b*d,b*e]

theorem fit_id (x y a b c d e f : F) : mon x y ⬝ᵥ coeff a b c d e f =
    (a*x+b*y+c)*(d*x+e*y+f) := by simp [dotProduct,mon,coeff,Fin.sum_univ_succ]; ring

/-- Affine substitution on monomial rows. Only the reverse substitution is
needed: invertibility of the physical matrix implies invertibility of the new one. -/
theorem affine_rank (L M : Six → F) (a b c d e f : F)
    (h : (evalMat (fun i => a*L i+b*M i+c) (fun i => d*L i+e*M i+f)).det ≠ 0) : (evalMat L M).det ≠ 0 := by
  let cols : Six → Six → F := ![coeff 0 0 1 0 0 1, coeff a b c 0 0 1,coeff d e f 0 0 1,
    coeff a b c a b c,coeff a b c d e f,coeff d e f d e f]
  have eq : evalMat (fun i => a*L i+b*M i+c) (fun i => d*L i+e*M i+f) = evalMat L M * (of cols)ᵀ := by
    ext i j; change mon _ _ j = mon (L i) (M i) ⬝ᵥ cols j
    fin_cases j <;> simp [cols,mon,← fit_id,coeff,dotProduct,Fin.sum_univ_succ] <;> ring
  rw [eq,Matrix.det_mul] at h; exact (mul_ne_zero_iff.mp h).1

variable (H : HeightLaw F)
theorem nat_free (i : ℕ) : H.H (i : F) = 0 := by
  induction i with
  | zero => simpa using H.zero
  | succ i ih => simpa [Nat.cast_succ,ih,H.one] using H.add (i:F) 1

theorem det_bound {n : Type*} [DecidableEq n] [Fintype n] (A : Matrix n n F) (B : ℕ)
    (h : ∀ i j, H.H (A i j) ≤ B) : H.H A.det ≤ (Fintype.card n).factorial * (Fintype.card n)*B := by
  have sumb (s : Finset (Equiv.Perm n)) (f : Equiv.Perm n → F) (C : ℕ) (hc : ∀ i ∈ s, H.H (f i) ≤ C) : H.H (∑ i ∈ s, f i) ≤ s.card*C := by
    induction s using cons_induction with
    | empty => simp [H.zero]
    | cons i s hi ih => rw [sum_cons,card_cons,Nat.succ_mul,add_comm (s.card*_) _]; exact (H.add ..).trans (add_le_add (hc _ (mem_cons_self ..)) (ih (fun _ hj => hc _ (mem_cons_of_mem hj))))
  have prodb (σ : Equiv.Perm n) (s : Finset n) : H.H (∏ i ∈ s, A (σ i) i) ≤ s.card*B := by
    induction s using cons_induction with
    | empty => simp [H.one]
    | cons i s hi ih => rw [prod_cons,card_cons,Nat.succ_mul,add_comm (s.card*_) _]; exact (H.mul ..).trans (add_le_add (h ..) ih)
  rw [Matrix.det_apply,mul_assoc,← Fintype.card_perm,← card_univ (α := Equiv.Perm n)]
  apply sumb; intro σ _; rcases Int.units_eq_one_or σ.sign with eq|eq <;>
    simpa [eq,Units.smul_def,H.neg] using prodb σ univ

theorem cramer_price (A : Matrix Six Six F) (v c : Six → F) (B : ℕ) (nz : A.det ≠ 0)
    (h : ∀ i j, H.H (A i j) ≤ B) (hv : ∀ i, H.H (v i) ≤ B) (eq : A *ᵥ c = v) (j : Six) :
    H.H (c j) ≤ 8640*B := by
  have re : v = fun k => ∑ i, c i • A k i := by rw [← eq]; ext k; simp [mulVec,dotProduct,mul_comm]
  have id : c j = (A.updateCol j v).det / A.det := by
    apply (eq_div_iff nz).2; rw [re,Matrix.det_updateCol_sum,smul_eq_mul]
  rw [id]; have h1 := det_bound H A B h
  have h2 := det_bound H (A.updateCol j v) B (by intro i l; rw [Matrix.updateCol_apply]; split <;> first | exact hv _ | exact h ..)
  have h3 := div_le H (A.updateCol j v).det A.det
  norm_num [Six,Nat.factorial] at h1 h2; omega

def anchorCost := 200000

/-- Prices the anchor *norm*, including the identically collinear branch. The
three distinct anchors need not have independent specializations. -/
theorem anchor_price (A B C : Pt F) (p : Six → Pt F) {j : ℕ}
    (ab : B.x ≠ A.x) (ac : C.x ≠ A.x) (bc : C.x ≠ B.x)
    (rank : (evalMat (fun i => (p i).x) (fun i => (p i).y)).det ≠ 0)
    (cheap : ∀ i, H.H (D (p i) A) ≤ j ∧ H.H (D (p i) B) ≤ j ∧ H.H (D (p i) C) ≤ j) :
    H.H (D B A) ≤ anchorCost*j := by
  let u := B.x-A.x; let v := B.y-A.y; let w := C.x-A.x; let k := C.y-A.y
  let N := D B A; let P := D C A
  let L (i : Six) := D (p i) A-D (p i) B
  let M (i : Six) := D (p i) A-D (p i) C
  have lp (i) : H.H (L i) ≤ 2*j := by have := (sub_le H ..).trans (add_le_add (cheap i).1 (cheap i).2.1); dsimp [L]; omega
  have mp (i) : H.H (M i) ≤ 2*j := by have := (sub_le H ..).trans (add_le_add (cheap i).1 (cheap i).2.2); dsimp [M]; omega
  let Δ := v*w-u*k
  have un : u ≠ 0 := sub_ne_zero.mpr ab
  by_cases zero : Δ = 0
  · let r := w/u
    have wr : w = r*u := by dsimp [r]; field_simp
    have kr : k = r*v := by dsimp [r]; field_simp; dsimp [Δ] at zero; linear_combination -zero
    have rn : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr ac) un
    have rn' : 1-r ≠ 0 := by
      intro h; have eq : r = 1 := by linear_combination -h
      apply bc; rw [eq,one_mul] at wr; exact sub_left_inj.mp wr
    have id (i) : M i = r*L i + r*(1-r)*N := by
      have e : M i = k*((p i).x-A.x)+w*((p i).y-A.y)-w*k := by dsimp [M,k,w,D]; ring
      have f : L i = v*((p i).x-A.x)+u*((p i).y-A.y)-u*v := by dsimp [L,v,u,D]; ring
      rw [e,f,kr,wr]; change _ = _ + _*(u*v); ring
    have var : ∃ i, L i ≠ L 0 := by
      by_contra! h
      let c : Six → F := ![-(v*A.x+u*A.y+N+L 0),v,u,0,0,0]
      have cn : c ≠ 0 := fun z => un (congrFun z 2)
      apply rank; apply Matrix.exists_mulVec_eq_zero_iff.mp ⟨c,cn,?_⟩
      ext i; change mon _ _ ⬝ᵥ c = 0; simp [mon,c,dotProduct,Fin.sum_univ_succ]; have hh := h i; dsimp [L,D] at hh; dsimp [v,u,N,L,D]; linear_combination hh
    obtain ⟨i,hi⟩ := var
    have rread : r = (M i-M 0)/(L i-L 0) := by apply (eq_div_iff (sub_ne_zero.mpr hi)).2; rw [id i,id 0]; ring
    have rp : H.H r ≤ 8*j := by rw [rread]; exact priceDiv (priceSub (mp _) (mp _)) (priceSub (lp _) (lp _))
    have nread : N = (M 0-r*L 0)/(r*(1-r)) := by apply (eq_div_iff (mul_ne_zero rn rn')).2; rw [id]; ring
    have h1 : H.H (1:F) ≤ 0*j := by simp [H.one]
    change H.H N ≤ _; rw [nread]; have h := priceDiv (priceSub (mp 0) (priceMul rp (lp 0))) (priceMul rp (priceSub h1 rp)); dsimp [anchorCost]; omega
  · let a := w/Δ; let b := -u/Δ; let d := -k/Δ; let e := v/Δ
    let c := (w*N-u*P)/Δ; let f := (-k*N+v*P)/Δ
    have x (i) : (p i).x = a*L i+b*M i+(c+A.x) := by
      dsimp only [a,b,c]; field_simp [zero]; dsimp [L,M,N,P,Δ,D,v,u,w,k]; ring
    have y (i) : (p i).y = d*L i+e*M i+(f+A.y) := by
      dsimp only [d,e,f]; field_simp [zero]; dsimp [L,M,N,P,Δ,D,v,u,w,k]; ring
    have rank' := affine_rank L M a b (c+A.x) d e (f+A.y) (by simpa only [← x,← y] using rank)
    let Q := coeff a b c d e f
    have fit : evalMat L M *ᵥ Q = fun i => D (p i) A := by
      ext i; change mon (L i) (M i) ⬝ᵥ coeff a b c d e f = _; rw [fit_id,D,x i,y i]; ring
    have entries (i l) : H.H (evalMat L M i l) ≤ 4*j := by
      have h := lp i; have m := mp i; have aa := H.mul (L i) (L i); have ab := H.mul (L i) (M i); have bb := H.mul (M i) (M i)
      fin_cases l <;> simp [evalMat,mon,H.one,sq] <;> omega
    have caps (i : Six) : H.H (Q i) ≤ 34560*j := by
      have h := cramer_price H _ _ _ (4*j) rank' entries (fun l => (cheap l).1.trans (by omega)) fit i; omega
    have disc : Q 4 ^2-4*Q 3*Q 5 = 1/Δ^2 := by dsimp [Q,coeff,a,b,d,e]; field_simp [zero]; dsimp [Δ]; ring
    have nread : N = -(Q 5)/(Q 4^2-4*Q 3*Q 5) := by
      rw [disc]; dsimp [Q,coeff,b,e]; change u*v = _; field_simp [zero]
    have h4 : H.H (4:F) ≤ 0*j := by simpa using (nat_free H 4).le
    change H.H N ≤ _; rw [nread,sq]; have h := priceDiv (priceNeg (caps 5)) (priceSub (priceMul (caps 4) (caps 4)) (priceMul (priceMul h4 (caps 3)) (caps 5))); dsimp [anchorCost]; omega
end
end HeightCalibrate
