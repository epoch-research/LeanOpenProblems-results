import Mathlib

/-! A finite bank of linear forms. One block of a polynomial in the bank can be
recovered from its values on distinct inputs; all other blocks remain free.
The weights in the bank are drawn from `1, ζ, …, ζ^(L-1)`. Thus the whole bank
is polynomial in a single parameter, even over the binary prime field. -/

namespace E571Lower
noncomputable section
open Finset MvPolynomial Matrix
variable {D F : Type} [Fintype D] [Field F] {A A' : Type} [CommRing A] [CommRing A'] {L m : ℕ}

def linVal (ζ : A) (l : D → Fin L) (x : D → A) : A := ∑ d, ζ ^ (l d : ℕ) * x d

/-- A nonzero polynomial of small enough degree does not vanish on a grid of distinct weights. -/
private theorem exists_grid_point (w : Fin L → F) (hw : Function.Injective w)
    (Q : MvPolynomial D F) (hQ : Q ≠ 0) (hdeg : Q.totalDegree < L) :
    ∃ l : D → Fin L, eval (fun d => w (l d)) Q ≠ 0 := by
  classical
  by_contra! hall
  let S := univ.image w
  have hs : S.card = L := by simp only [S,card_image_of_injective _ hw,card_univ,Fintype.card_fin]
  refine hQ (eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S) ?_ ?_)
  · intro d
    rw [hs]
    exact (degreeOf_le_totalDegree Q d).trans_lt hdeg
  · intro x hx
    have hp (d : D) : ∃ k, w k = x d := by
      obtain ⟨k,_,hk⟩ := mem_image.mp (hx d)
      exact ⟨k,hk⟩
    choose l hl using hp
    simpa only [hl] using hall l

/-- The product of the pairwise differences is a nonzero polynomial in the weights,
of degree at most `m*m`. A grid of `L > m*m` distinct weights therefore contains
a linear form separating all rows. -/
theorem exists_separating (ζ : F) (hw : Function.Injective (fun i : Fin L => ζ ^ (i : ℕ)))
    (hsize : m*m < L) (x : Fin m → D → F) (hx : Function.Injective x) :
    ∃ l : D → Fin L, Function.Injective (fun i => linVal ζ l (x i)) := by
  classical
  let P (i j : Fin m) : MvPolynomial D F :=
    if i = j then 1 else ∑ d, C (x i d - x j d) * X d
  have hn (i j) : P i j ≠ 0 := by
    by_cases hij : i = j
    · simp [P,hij]
    · obtain ⟨d,hd⟩ : ∃ d, x i d ≠ x j d := by
        by_contra! h
        exact hij (hx (funext h))
      intro h
      have he := congrArg (eval (fun d' => if d' = d then (1:F) else 0)) h
      apply sub_ne_zero.mpr hd
      simpa [P,hij] using he
  have hd (i j) : (P i j).totalDegree ≤ 1 := by
    by_cases hij : i = j
    · simp [P,hij]
    · simp only [P,if_neg hij]
      exact totalDegree_finsetSum_le fun d _ => (totalDegree_mul _ _).trans (by simp only
        [totalDegree_C,totalDegree_X,zero_add,le_refl])
  let Q := ∏ i, ∏ j, P i j
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => hn i j
  have hdeg : Q.totalDegree ≤ m*m := calc
    _ ≤ ∑ i, (∏ j, P i j).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i, ∑ j, (P i j).totalDegree := sum_le_sum fun i _ => totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, 1 := sum_le_sum fun i _ => sum_le_sum fun j _ => hd i j
    _ = _ := by simp
  obtain ⟨l,hl⟩ := exists_grid_point _ hw Q hQ (hdeg.trans_lt hsize)
  refine ⟨l, fun {i j} he => by
    by_contra hij
    simp only [Q, map_prod, prod_ne_zero_iff] at hl
    apply hl i (mem_univ _) j (mem_univ _)
    simpa [P,hij,linVal,sub_mul,mul_sub,sum_sub_distrib,mul_comm] using sub_eq_zero.mpr he⟩

abbrev BankCoeff (L : ℕ) (D : Type) (m : ℕ) (Y : Type) := (D → Fin L) × Fin m × Y
abbrev OtherCoeff (l : D → Fin L) (m : ℕ) (Y : Type) := {k : D → Fin L // k ≠ l} × Fin m × Y

variable {Y : Type}

def blockVal (ζ : A) (l : D → Fin L) (x : D → A) (w : Fin m → A) : A :=
  ∑ j : Fin m, linVal ζ l x ^ (j : ℕ) * w j

open scoped Classical in
def bankVal (ζ : A) (c : BankCoeff L D m Y → A) (x : D → A) (y : Y) : A :=
  ∑ l : D → Fin L, blockVal ζ l x (fun j => c (l,j,y))

def bankMatrix (ζ : A) (l : D → Fin L) (x : Fin m → D → A) := vandermonde (fun i => linVal ζ l (x i))

open scoped Classical in
def residual (ζ : A) (l : D → Fin L) (x : Fin m → D → A) (t : Fin m → Y → A)
    (w : OtherCoeff l m Y → A) (y : Y) (i : Fin m) : A :=
  t i y - ∑ k : {k : D → Fin L // k ≠ l}, blockVal ζ k.1 (x i) (fun j => w (k,j,y))

open scoped Classical in
/-- `v` is an extra parameter. At a realization it is the inverse determinant. -/
def solveBlock (ζ : A) (l : D → Fin L) (x : Fin m → D → A) (t : Fin m → Y → A)
    (w : OtherCoeff l m Y → A) (v : A) (c : BankCoeff L D m Y) : A :=
  if h : c.1 = l then v * (bankMatrix ζ l x).cramer (residual ζ l x t w c.2.2) c.2.1
  else w (⟨c.1,h⟩,c.2)

theorem map_solveBlock {K : Type} [Field K] [Algebra K A] [Algebra K A']
    (f : A →ₐ[K] A') (ζ : A) (l : D → Fin L) (x : Fin m → D → A) (t : Fin m → Y → A)
    (w : OtherCoeff l m Y → A) (v : A) (c : BankCoeff L D m Y) :
    f (solveBlock ζ l x t w v c) = solveBlock (f ζ) l (fun i d => f (x i d))
      (fun i y => f (t i y)) (f ∘ w) (f v) c := by
  classical
  by_cases h : c.1 = l
  · simp only [solveBlock,dif_pos h,map_mul,cramer_apply,AlgHom.map_det,AlgHom.mapMatrix_apply,
      Matrix.map_updateCol]
    congr 3
    · ext i j
      simp [bankMatrix, vandermonde_apply, linVal]
    · funext i
      simp [residual,blockVal,linVal]
  · simp [solveBlock,h]

theorem solveBlock_recovers (ζ : F) (c : BankCoeff L D m Y → F) (l : D → Fin L) (x : Fin m → D → F)
    (hx : Function.Injective (fun i => linVal ζ l (x i))) (t : Fin m → Y → F)
    (ht : ∀ i y, bankVal ζ c (x i) y = t i y) :
    solveBlock ζ l x t (fun q => c (q.1.1,q.2)) (bankMatrix ζ l x).det⁻¹ = c := by
  classical
  let V := bankMatrix ζ l x
  have hV : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hx
  have hr (y) : residual ζ l x t (fun q => c (q.1.1,q.2)) y = V *ᵥ (fun j => c (l,j,y)) := by
    funext i
    rw [residual, ← ht,bankVal,Fintype.sum_eq_add_sum_subtype_ne _ l,add_sub_cancel_right]
    rfl
  funext ⟨k,j,y⟩
  by_cases hk : k = l
  · subst k
    simp only [solveBlock,hr,cramer_eq_adjugate_mulVec]
    change V.det⁻¹ * (V.adjugate *ᵥ V *ᵥ (fun j => c (l,j,y))) j = _
    simp [mulVec_mulVec,adjugate_mul,smul_mulVec,hV]
  · simp [solveBlock,hk]

end
end E571Lower
