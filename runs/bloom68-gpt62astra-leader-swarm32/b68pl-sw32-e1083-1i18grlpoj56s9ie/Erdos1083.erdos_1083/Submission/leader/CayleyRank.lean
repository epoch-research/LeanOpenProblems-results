import Submission.CayleyPlane
import Submission.LowLineEdges

/-! # Hereditary section rank of the Euclidean Cayley motion-line family

At complex time `i`, the coordinates `h` and `conj h` complexified from the
real line give a Cartesian grid of the source and target sites.  Lagrange
polynomials there yield a restriction matrix whose determinant is nonzero
as a polynomial in time.  Thus multiplying the Lagrange selectors by
low powers of the time variable produces linearly independent sections.
-/
namespace Erdos1083.CayleyRank
noncomputable section
open Finset MvPolynomial CayleyPlane
open scoped ComplexConjugate

abbrev Pol := MvPolynomial (Fin 3) ℂ
abbrev Tests (D : ℕ) := restrictTotalDegree (Fin 3) ℂ D

/-- Complexified motion coordinates: time, `h`, formal conjugate of `h`. -/
def coords (g : Motion) : Fin 3 → ℂ := ![↑(g 0),coeff g,conj (coeff g)]

def cb (a b : ℂ) : Fin 3 → ℂ := ![0,b-a,conj b-conj a]
def cv (a b : ℂ) : Fin 3 → ℂ := ![1,-Complex.I*(a+b),Complex.I*(conj a+conj b)]
def lin (a b : ℂ) (t : ℂ) (j : Fin 3) : ℂ := cb a b j + cv a b j * t

private theorem denom_eq (t : ℝ) : denom t = 1 - Complex.I*t := by
  apply Complex.ext <;> simp [denom]
private theorem numer_eq (t : ℝ) : numer t = 1 + Complex.I*t := by
  apply Complex.ext <;> simp [numer]

theorem coord_pt (a b : ℂ) (t : ℝ) : coords (pt a b t) = lin a b t := by
  funext j
  fin_cases j <;> simp [coords,lin,cb,cv,pt_time,coeff_pt,denom_eq,numer_eq] <;> ring

def res (a b : ℂ) : Pol →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (cb a b i) + Polynomial.C (cv a b i) * Polynomial.X

theorem eval_res (a b t : ℂ) (p : Pol) : (res a b p).eval t = eval (lin a b t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [res]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i h => simp [h, res, lin] at *

theorem degree_res (a b : ℂ) (f : Pol) : (res a b f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [res, aeval_monomial, Polynomial.algebraMap_apply]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans <| (sum_le_sum fun i _ => ?_).trans (le_totalDegree he)
  refine (Polynomial.natDegree_pow_le_of_le _ ?_).trans (Nat.mul_one _).le
  exact Polynomial.natDegree_add_le_of_degree_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))

@[simp] theorem res_time (a b : ℂ) : res a b (X 0) = Polynomial.X := by simp [res,cb,cv]

theorem at_I (a b : ℂ) : lin a b Complex.I = ![Complex.I,2*b,-2*conj a] := by
  funext j
  fin_cases j <;> simp [lin,cb,cv] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

private def factor (i : Fin 3) (v : ℂ) : Pol := X i - C v
private theorem degree_factor (i : Fin 3) (v : ℂ) : (factor i v).totalDegree ≤ 1 :=
  (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le

/-- A single row or column selector on a coordinate of the complexified grid. -/
private def select (i : Fin 3) (A : Finset ℂ) (u : ℂ → ℂ) (a : ℂ) : Pol :=
  ∏ v ∈ A.erase a, factor i (u v)
private theorem degree_select (i : Fin 3) (A : Finset ℂ) (u : ℂ → ℂ) (a : ℂ) :
    (select i A u a).totalDegree ≤ A.card := by
  have := (totalDegree_finsetProd (A.erase a) (fun v => factor i (u v))).trans
    (sum_le_sum fun v _ => degree_factor i (u v))
  exact (by simpa [select] using this : (select i A u a).totalDegree ≤ (A.erase a).card).trans
    (card_le_card <| erase_subset ..)
private theorem eval_select {i : Fin 3} {A : Finset ℂ} {u : ℂ → ℂ} (hu : Function.Injective u)
    {a a' : ℂ} (ha' : a' ∈ A) {y : Fin 3 → ℂ} (hy : y i = u a') :
    eval y (select i A u a) ≠ 0 ↔ a' = a := by
  simp only [select,map_prod,factor,map_sub,eval_X,eval_C,hy,prod_ne_zero_iff,sub_ne_zero,ne_eq]
  constructor
  · intro h
    by_contra h'
    exact h _ (mem_erase.mpr ⟨h',ha'⟩) rfl
  · rintro rfl z hz e
    exact (ne_of_mem_erase hz) (hu e).symm

private def selector (P Q : Finset ℂ) (q : ℂ) (z : ℂ × ℂ) : Pol :=
  select 2 P (fun a => -2 * conj (q*a)) z.1 * select 1 Q (fun b => 2*b) z.2
private theorem selector_degree (P Q : Finset ℂ) (q : ℂ) (z : ℂ × ℂ) :
    (selector P Q q z).totalDegree ≤ P.card+Q.card :=
  (totalDegree_mul ..).trans <| Nat.add_le_add (degree_select ..) (degree_select ..)
private theorem diag_selector (P Q : Finset ℂ) {q : ℂ} (hq : q ≠ 0) {z w : ℂ × ℂ} (hw : w ∈ P ×ˢ Q) :
    (res (q*w.1) w.2 (selector P Q q z)).eval Complex.I ≠ 0 ↔ w=z := by
  have hi : Function.Injective (fun a : ℂ => -2 * conj (q*a)) := fun _ _ h =>
    (mul_left_cancel₀ hq <| (starRingEnd ℂ).injective <| mul_left_cancel₀ (by norm_num : (-2:ℂ) ≠ 0) h)
  have hj : Function.Injective (fun b : ℂ => 2*b) := fun _ _ h => mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h
  change _ ↔ w = z
  rw [eval_res,at_I,selector,map_mul,mul_ne_zero_iff,eval_select hi (mem_product.mp hw).1 (by rfl),
    eval_select hj (mem_product.mp hw).2 (by rfl),Prod.ext_iff]

def restr (D : ℕ) (q : ℂ) (z : ℂ × ℂ) : Tests D →ₗ[ℂ] Polynomial ℂ :=
  (res (q*z.1) z.2).toLinearMap.domRestrict (Tests D)

@[simp] theorem restr_apply (D : ℕ) (q : ℂ) (z : ℂ × ℂ) (f : Tests D) :
    restr D q z f = res (q*z.1) z.2 f.val := rfl

set_option maxHeartbeats 600000 in
/-- All subfamilies of the Cartesian label family have large section rank.
We get one independent selector per label and per power of time below `m`. -/
theorem rank_ge (P Q : Finset ℂ) {q : ℂ} (hq : q ≠ 0) (m : ℕ) (S : Finset (ℂ × ℂ)) (hS : S ⊆ P ×ˢ Q) :
    m*S.card ≤ Module.finrank ℂ (RankForcing.joint (restr (P.card+Q.card+m) q) S).range := by
  classical
  let D := P.card+Q.card+m
  let A : Matrix S S (Polynomial ℂ) := fun i j => res (q*i.val.1) i.val.2 (selector P Q q j.val)
  let ev := Polynomial.evalRingHom Complex.I
  have hval (i j : S) : ev (A i j) ≠ 0 ↔ i=j :=
    (diag_selector P Q hq (hS i.property)).trans Subtype.val_injective.eq_iff
  have hd : ev.mapMatrix A = Matrix.diagonal (fun i => ev (A i i)) := by
    ext i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.diagonal_apply]
    split_ifs with h
    · rw [h]
    · exact not_ne_iff.mp (fun he => h ((hval ..).mp he))
  have hdet : A.det ≠ 0 := by
    intro h
    have e := ev.map_det A
    rw [h,map_zero,hd,Matrix.det_diagonal] at e
    exact (prod_ne_zero_iff.mpr fun i _ => (hval i i).mpr rfl) e.symm
  let J := RankForcing.joint (restr D q) S
  let w (s : S × Fin m) : Tests D := ⟨selector P Q q s.1.val * X 0 ^ s.2.val,
    (mem_restrictTotalDegree _ D _).mpr ((totalDegree_mul ..).trans <| Nat.add_le_add
      (selector_degree ..) ((totalDegree_pow ..).trans <| by simp))⟩
  have hInd : LinearIndependent ℂ (fun i => J (w i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    let v (i : S) : Polynomial ℂ := ∑ j : Fin m, Polynomial.C (c (i,j)) * Polynomial.X ^ j.val
    have hAv : A.mulVec v = 0 := by
      funext z
      have h' := congrFun h z
      simp only [Finset.sum_apply,Pi.smul_apply,J,RankForcing.joint_apply,Fintype.sum_prod_type] at h'
      simp only [restr_apply,w,Pi.zero_apply,map_mul,map_pow,res_time,Polynomial.smul_eq_C_mul] at h'
      change ∑ i, A z i * v i = 0
      convert h' using 1
      apply sum_congr rfl
      intro i _
      dsimp [v]; rw [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [A]; ring
    have hv := Matrix.eq_zero_of_mulVec_eq_zero hdet hAv
    rintro ⟨i,j⟩
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff j.val) (congrFun hv i)
    simpa [v,Polynomial.coeff_X_pow,← Fin.ext_iff,mul_ite] using hc
  let w' (s : S × Fin m) : J.range := ⟨_,⟨w s,rfl⟩⟩
  have h' : LinearIndependent ℂ w' := LinearIndependent.of_comp J.range.subtype hInd
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,mul_comm] using h'.fintype_card_le_finrank

/-- Euclidean low-fan edge count in the actual pre-rotated real chart. -/
theorem low_edges (P : Finset ℂ) {q : ℂ} (hq : q ≠ 0) (r : ℕ) :
    (LowLineEdges.lowEdges (P ×ˢ P) (fun z t => pt (q*z.1) z.2 t) r).card ≤
      48*(r+1)*P.card^3 := by
  classical
  by_cases he : P.card = 0
  · simp [card_eq_zero.mp he, LowLineEdges.lowEdges]
  have hp : 0 < P.card := Nat.pos_of_ne_zero he
  let D := P.card+P.card+P.card
  let K := 12*(r+1)*P.card
  have hK : (D+1)*(D*r+1) ≤ P.card*K := by
    calc
      _ ≤ (4*P.card)*(3*P.card*r+3*P.card) := by dsimp [D]; gcongr <;> omega
      _ = _ := by dsimp [K]; ring
  have h := LowLineEdges.low_edges_bound (P ×ˢ P) (fun z t => pt (q*z.1) z.2 t) (restr D q)
    (fun g f => eval (coords g) f.val) hp
    (fun z _ f => (degree_res _ _ _).trans ((mem_restrictTotalDegree _ D _).mp f.property))
    (fun z _ t f => (eval_res _ _ _ _).trans (by rw [coord_pt]; rfl))
    (rank_ge P P hq P.card) hK
  apply h.trans
  simp only [card_product, K]
  nlinarith [Nat.zero_le ((r+1)*P.card^3)]
end
end Erdos1083.CayleyRank
