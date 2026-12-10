import Submission.Proof.Work3.ZoneChart

/-! .                                                    

                                                                                         
                                                                                                
                                                                                            
                                                                

                                                                                     
                                                                                                 
                                                                                             
                                                                                                
                                                                                    

                                                                                                -/

namespace Erdos1083.ZoneChart
open Matrix BareWitness
open scoped BigOperators Matrix
noncomputable section

section Sphere
variable {k : ℕ} {R : Type*} [CommRing R]

/-- .                                                        -/
def stereoDen (y : Fin k → R) : R := 1 + y ⬝ᵥ y

/-- .                                                   -/
def stereoNum (pole : Bool) (y : Fin k → R) : Fin (k+1) → R :=
  Fin.cons (if pole then -(1 - y ⬝ᵥ y) else 1 - y ⬝ᵥ y) (fun i => 2 * y i)

/-- .                                                                            -/
def stereoDir (pole : Bool) (y : Vec (Fin k)) : Vec (Fin (k+1)) :=
  (stereoDen y)⁻¹ • stereoNum pole y

theorem stereoDen_pos (y : Vec (Fin k)) : 0 < stereoDen y :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))

private lemma stereoNum_norm (pole : Bool) (y : Vec (Fin k)) :
    stereoNum pole y ⬝ᵥ stereoNum pole y = stereoDen y * stereoDen y := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [stereoNum, Fin.cons_zero, Fin.cons_succ, stereoDen]
  have h : ∑ i, (2 * y i) * (2 * y i) = 4 * (y ⬝ᵥ y) := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]; cases pole <;> simp <;> ring

theorem stereoDir_unit (pole : Bool) (y : Vec (Fin k)) :
    stereoDir pole y ⬝ᵥ stereoDir pole y = 1 := by
  simp only [stereoDir, smul_dotProduct, dotProduct_smul, smul_eq_mul, stereoNum_norm]
  field_simp [(stereoDen_pos y).ne']

/-- .                                                                                 -/
theorem stereo_cover {s : Vec (Fin (k+1))} (hs : s ⬝ᵥ s = 1) :
    ∃ pole : Bool, ∃ y : Vec (Fin k), stereoDir pole y = s := by
  let v : Vec (Fin k) := fun i => s i.succ
  have he : s 0 * s 0 + v ⬝ᵥ v = 1 := by
    simpa only [dotProduct, Fin.sum_univ_succ (n := k), v] using hs
  by_cases h : s 0 = -1
  · have hv : v = 0 := dotProduct_self_eq_zero.mp (by rw [h] at he; linarith)
    refine ⟨true, 0, funext (Fin.cases ?_ fun i => ?_)⟩
    · simp [stereoDir, stereoDen, stereoNum, h]
    · have hi : s i.succ = 0 := congrFun hv i
      simp [stereoDir, stereoDen, stereoNum, hi]
  · let d := 1 + s 0
    have hd : d ≠ 0 := by dsimp [d]; intro hz; apply h; linarith
    let y := d⁻¹ • v
    have hr : (y ⬝ᵥ y) * d = 1 - s 0 := by
      simp only [y, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      field_simp [hd]; dsimp [d]; nlinarith [he]
    have hD : stereoDen y * d = 2 := by dsimp [stereoDen]; rw [add_mul, hr]; dsimp [d]; ring
    have hn : stereoDen y ≠ 0 := (stereoDen_pos _).ne'
    refine ⟨false,y,funext (Fin.cases ?_ fun i => ?_)⟩
    · change (stereoDen y)⁻¹ * (1-y ⬝ᵥ y) = s 0
      apply (inv_mul_eq_iff_eq_mul₀ hn).2
      apply mul_right_cancel₀ hd
      calc
        (1 - y ⬝ᵥ y) * d = d - (1-s 0) := by rw [sub_mul, one_mul, hr]
        _ = (stereoDen y * s 0) * d := by rw [mul_right_comm, hD]; dsimp [d]; ring
    · change (stereoDen y)⁻¹ * (2 * (d⁻¹ * s i.succ)) = s i.succ
      rw [← hD]; field_simp

end Sphere

abbrev Aug (A : ℕ) := Option (Fin A)
abbrev Pivot (A : ℕ) := {ij : Aug A × Aug A // ij.1 ≠ ij.2}
abbrev OffPivot {A : ℕ} (d : Pivot A) := {r : Aug A // ¬(r = d.1.1 ∨ r = d.1.2)}

/-- .                                                                              
                                                      -/
abbrev ChartVar {A : ℕ} (k : ℕ) (d : Pivot A) := Fin k ⊕ OffPivot d ⊕ OffPivot d ⊕ Unit

variable {A B k : ℕ}

@[simp] theorem card_offPivot (d : Pivot A) : Fintype.card (OffPivot d) = A - 1 := by
  change Fintype.card {r : Aug A // ¬(r = d.1.1 ∨ r = d.1.2)} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq_or_eq_of_ne d.property]
  simp only [Aug, Fintype.card_option, Fintype.card_fin]; omega

theorem card_chartVar (d : Pivot A) (hA : 0 < A) :
    Fintype.card (ChartVar k d) = A + (A+k) - 1 := by
  simp only [ChartVar, Fintype.card_sum, Fintype.card_fin, card_offPivot, Fintype.card_unit]; omega

theorem chartVar_finrank (d : Pivot A) (hA : 2 ≤ A) (hAB : A ≤ B) :
    Module.finrank ℝ (Vec (ChartVar (B-A) d)) = A+B-1 := by
  rw [Module.finrank_pi, card_chartVar d (by omega)]; omega

section Pivot
variable {R : Type*} [CommRing R]

/-- .                                           -/
def pivotP (d : Pivot A) (P : OffPivot d → R) (r : Aug A) : R :=
  if hi : r = d.1.1 then 1 else if hj : r = d.1.2 then 0 else P ⟨r, fun h => h.elim hi hj⟩

/-- .                                                                                         
                             -/
def pivotW (d : Pivot A) (W : OffPivot d → R) (t : R) (r : Aug A) : R :=
  if hi : r = d.1.1 then 0 else if hj : r = d.1.2 then t else W ⟨r, fun h => h.elim hi hj⟩

private lemma pivotP_restore (d : Pivot A) (u : Aug A → R) (hi : u d.1.1 = 1)
    (hj : u d.1.2 = 0) : pivotP d (fun r => u r) = u := by
  funext r; unfold pivotP; split_ifs with h h
  · simpa only [h] using hi.symm
  · simpa only [h] using hj.symm
  · rfl

private lemma pivotW_restore (d : Pivot A) (u : Aug A → R) (hi : u d.1.1 = 0) :
    pivotW d (fun r => u r) (u d.1.2) = u := by
  funext r; unfold pivotW; split_ifs with h h
  · simpa only [h] using hi.symm
  · rw [h]
  · rfl

/-- .                                             -/
def pivotMatrix (d : Pivot A) (P W : OffPivot d → R) (t : R) : Matrix (Aug A) (Aug A) R :=
  fun r l => pivotP d P r * pivotW d W t l - pivotW d W t r * pivotP d P l

theorem pivotMatrix_simple (d : Pivot A) (P W : OffPivot d → ℝ) (t : ℝ) :
    Simple (pivotMatrix d P W t) := ⟨_,_,rfl⟩

theorem pivotMatrix_pivot {R : Type*} [CommRing R] (d : Pivot A) (P W : OffPivot d → R) (t : R) :
    pivotMatrix d P W t d.1.1 d.1.2 = t := by
  simp [pivotMatrix,pivotP,pivotW,d.property.symm]

/-- .                                                                                          -/
theorem pivotMatrix_zero {R : Type*} [CommRing R] (d : Pivot A) (P : OffPivot d → R) :
    pivotMatrix d P 0 0 = 0 := by
  have hw : pivotW d (0 : OffPivot d → R) 0 = 0 := by funext r; unfold pivotW; split_ifs <;> rfl
  ext r l; simp [pivotMatrix, hw]

theorem pivotMatrix_skew {R : Type*} [CommRing R] (d : Pivot A) (P W : OffPivot d → R) (t : R) (r l : Aug A) :
    pivotMatrix d P W t r l = -pivotMatrix d P W t l r := by unfold pivotMatrix; ring

private lemma simple_diag {M : Mat (Aug A)} (hM : Simple M) (r : Aug A) : M r r = 0 := by
  rcases hM with ⟨p,w,rfl⟩; rw [wedge_apply]; ring

/-- .                                                                                        
                                                                                       -/
theorem pivotMatrix_at {M : Mat (Aug A)} (hM : Simple M) (d : Pivot A)
    (ht : M d.1.1 d.1.2 ≠ 0) :
    M = pivotMatrix d (fun r => M r d.1.2 / M d.1.1 d.1.2) (fun r => M d.1.1 r)
      (M d.1.1 d.1.2) := by
  let p : Vec (Aug A) := fun r => M r d.1.2 / M d.1.1 d.1.2
  let w := M d.1.1
  have hp := pivotP_restore d p (div_self ht) (by simp [p, simple_diag hM])
  have hw := pivotW_restore d w (simple_diag hM _)
  ext r l
  change M r l = pivotP d (fun x => p x) r * pivotW d (fun x => w x) (w d.1.2) l -
    pivotW d (fun x => w x) (w d.1.2) r * pivotP d (fun x => p x) l
  rw [hp,hw]; dsimp only [p,w]
  field_simp [ht]; rcases hM with ⟨a,b,rfl⟩; simp only [wedge_apply]; ring

/-- .                                                                                     -/
theorem pivotMatrix_cover (hA : 0 < A) {M : Mat (Aug A)} (hM : Simple M) :
    ∃ d : Pivot A, ∃ P W : Vec (OffPivot d), ∃ t : ℝ, M = pivotMatrix d P W t := by
  by_cases hz : M = 0
  · let d : Pivot A := ⟨(none,some ⟨0,hA⟩),by simp⟩
    exact ⟨d,0,0,0,hz.trans (pivotMatrix_zero d 0).symm⟩
  · obtain ⟨i,j,ht⟩ : ∃ i j, M i j ≠ 0 := by
      by_contra! h; exact hz (Matrix.ext fun i j => h i j)
    let d : Pivot A := ⟨(i,j), by intro hij; change i = j at hij; apply ht; rw [hij, simple_diag hM]⟩
    exact ⟨d,_,_,_,pivotMatrix_at hM d ht⟩

end Pivot

/-- .                                                                                           
                         -/
structure ChartKey (A : ℕ) where
  pivot : Pivot A
  pole : Bool
  i : Aug A
  j : Aug A
  flip : Bool
  deriving DecidableEq, Fintype

private def diagEquiv (A : ℕ) : {p : Aug A × Aug A // p.1 = p.2} ≃ Aug A where
  toFun p := p.1.1
  invFun a := ⟨(a,a),rfl⟩
  left_inv := by rintro ⟨⟨a,b⟩,h⟩; change a = b at h; subst b; rfl
  right_inv _ := rfl

theorem card_pivot (A : ℕ) : Fintype.card (Pivot A) = (A+1)*A := by
  change Fintype.card {p : Aug A × Aug A // ¬ p.1 = p.2} = _
  rw [Fintype.card_subtype_compl, Fintype.card_congr (diagEquiv A)]
  simp only [Fintype.card_prod, Aug, Fintype.card_option, Fintype.card_fin, Nat.mul_succ,
    Nat.add_sub_cancel]

private def chartKeyEquiv (A : ℕ) : ChartKey A ≃ Pivot A × Bool × Aug A × Aug A × Bool where
  toFun K := (K.pivot,K.pole,K.i,K.j,K.flip)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- .                                                                     -/
theorem card_chartKey (A : ℕ) : Fintype.card (ChartKey A) = 4*(A+1)^3*A := by
  rw [Fintype.card_congr (chartKeyEquiv A)]; simp only [Fintype.card_prod, card_pivot, Aug,
    Fintype.card_option, Fintype.card_fin, Fintype.card_bool]; ring

/-- .                                                                -/
def chartMatrix {R : Type*} [CommRing R] (d : Pivot A) (x : ChartVar k d → R) :
    Matrix (Aug A) (Aug A) R :=
  pivotMatrix d (fun r => x (.inr (.inl r))) (fun r => x (.inr (.inr (.inl r))))
    (x (.inr (.inr (.inr ()))))

/-- .                                             -/
def chartDir (K : ChartKey A) (x : Vec (ChartVar k K.pivot)) : Vec (Fin (k+1)) :=
  stereoDir K.pole (fun i => x (.inl i))

theorem chartMatrix_simple (d : Pivot A) (x : Vec (ChartVar k d)) : Simple (chartMatrix d x) :=
  pivotMatrix_simple ..

/-- .                                                                                  -/
theorem chartMatrix_rank (d : Pivot A) (x : Vec (ChartVar k d)) : (chartMatrix d x).rank ≤ 2 := by
  obtain ⟨p,w,h⟩ := chartMatrix_simple d x
  let U : Matrix (Aug A) (Fin 2) ℝ := fun r => ![p r,-w r]
  let V : Matrix (Fin 2) (Aug A) ℝ := ![w,p]
  have hw : wedge p w = U * V := by
    ext r l; rw [Matrix.mul_apply, Fin.sum_univ_two,wedge_apply]
    change p r * w l - w r * p l = p r * w l + (-w r) * p l
    ring
  rw [h,hw]
  exact (rank_mul_le_left U V).trans (by simpa using rank_le_card_width U)

theorem chartDir_unit (K : ChartKey A) (x : Vec (ChartVar k K.pivot)) :
    chartDir K x ⬝ᵥ chartDir K x = 1 := stereoDir_unit ..

/-- .                                                                               -/
theorem chart_cover (hA : 0 < A) {s : Vec (Fin (k+1))} (hs : s ⬝ᵥ s = 1)
    (i j : Aug A) (c : Bool) {M : Mat (Aug A)} (hM : Simple M) :
    ∃ K : ChartKey A, ∃ x : Vec (ChartVar k K.pivot), K.i = i ∧ K.j = j ∧ K.flip = c ∧
      chartDir K x = s ∧ chartMatrix K.pivot x = M := by
  obtain ⟨pole,y,hy⟩ := stereo_cover hs
  obtain ⟨d,P,W,t,hmat⟩ := pivotMatrix_cover hA hM
  exact ⟨⟨d,pole,i,j,c⟩, Sum.elim y (Sum.elim P (Sum.elim W fun _ => t)),
    rfl,rfl,rfl,hy,hmat.symm⟩

section EliminateHeight
variable {ι κ : Type*} [Fintype ι]

/-- .                                                            -/
def redHeight (M : Mat (Option ι)) (u : Vec ι) (W : Vec (Option ι)) : ℝ :=
  (M *ᵥ (extend u 0 + W)) none + W none

/-- .                                                                                    -/
theorem eq_redHeight_of_test {M : Mat (Option ι)} (hdiag : M none none = 0)
    {u : Vec ι} {t : ℝ} {W : Vec (Option ι)} (h : Test M (extend u t) W) : t = redHeight M u W := by
  have he := congrFun h none
  simpa only [redHeight, mulVec, dotProduct, Fintype.sum_option, Pi.add_apply, Pi.sub_apply, extend_some,
    extend_none, hdiag, zero_mul, zero_add, sub_eq_iff_eq_add] using he.symm

theorem red_iff_height [DecidableEq ι] [Fintype κ] (s : Vec κ) (i j : Option ι) (c : Bool)
    {M : Mat (Option ι)} (hM : Simple M) (q : Label ι κ) :
    let W := twist i j c (extend q.2.1 (s ⬝ᵥ q.2.2))
    Red s i j c M q ↔ Test M (extend q.1 (redHeight M q.1 W)) W := by
  dsimp only; constructor
  · rintro ⟨t,ht⟩
    have hd : M none none = 0 := by rcases hM with ⟨p,w,rfl⟩; rw [wedge_apply]; ring
    rwa [← eq_redHeight_of_test hd ht]
  · exact fun ht => ⟨_,ht⟩

end EliminateHeight

abbrev ZLabel (A k : ℕ) := Label (Fin A) (Fin (k+1))
abbrev ChartPoly (k : ℕ) (d : Pivot A) := MvPolynomial (ChartVar k d) ℝ

open MvPolynomial

/-- .                                                                                             -/
def matrixPoly (k : ℕ) (d : Pivot A) : Matrix (Aug A) (Aug A) (ChartPoly k d) := chartMatrix d X

def denPoly (k : ℕ) (d : Pivot A) : ChartPoly k d := stereoDen (fun i : Fin k => X (.inl i))

def numPoly (k : ℕ) (K : ChartKey A) : Fin (k+1) → ChartPoly k K.pivot :=
  stereoNum K.pole (fun i : Fin k => X (.inl i))

/-- .                                                     -/
def angularPoly (K : ChartKey A) (g : Vec (Fin (k+1))) : ChartPoly k K.pivot :=
  numPoly k K ⬝ᵥ fun i => C (g i)

/-- .                                                 -/
def posPoly (k : ℕ) (d : Pivot A) (u : Vec (Fin A)) (T : ChartPoly k d) : Aug A → ChartPoly k d :=
  fun r => r.elim T (fun i => denPoly k d * C (u i))

private def signedCoord {R : Type*} [Neg R] (K : ChartKey A) (v : Aug A → R) (r : Aug A) : R :=
  if K.flip = true ∧ r = K.i then -v (Equiv.swap K.i K.j r) else v (Equiv.swap K.i K.j r)

/-- .                                            -/
def negPoly (K : ChartKey A) (q : ZLabel A k) : Aug A → ChartPoly k K.pivot :=
  signedCoord K (posPoly k K.pivot q.2.1 (angularPoly K q.2.2))

/-- .                                       -/
def heightPoly (K : ChartKey A) (q : ZLabel A k) : ChartPoly k K.pivot :=
  (matrixPoly k K.pivot *ᵥ (posPoly k K.pivot q.1 0 + negPoly K q)) none + negPoly K q none

/-- .                                 -/
def residualPoly (d : Pivot A) (U W : Aug A → ChartPoly k d) (r : Aug A) : ChartPoly k d :=
  (matrixPoly k d *ᵥ (U+W)) r - (U r - W r)

/-- .                                                                                   -/
def parallelPoly (K : ChartKey A) (g : Vec (Fin (k+1))) (l : Fin (k+1)) : ChartPoly k K.pivot :=
  (denPoly k K.pivot)^2 * C (g l) - angularPoly K g * numPoly k K l

/-- .                                                                                    -/
def bluePoly (K : ChartKey A) (b : ZLabel A k) : Fin (k+1) ⊕ Aug A → ChartPoly k K.pivot :=
  Sum.elim (parallelPoly K b.2.2) (residualPoly K.pivot (posPoly k K.pivot b.1 0) (negPoly K b))

/-- .                                                                             -/
def redPoly (K : ChartKey A) (q : ZLabel A k) : Aug A → ChartPoly k K.pivot :=
  residualPoly K.pivot (posPoly k K.pivot q.1 (heightPoly K q)) (negPoly K q)

/-- .                                                                   -/
def chartDen (d : Pivot A) (x : Vec (ChartVar k d)) : ℝ := stereoDen (fun i => x (.inl i))

theorem chartDen_pos (d : Pivot A) (x : Vec (ChartVar k d)) : 0 < chartDen d x := stereoDen_pos _

section Evaluation
private lemma map_pivotP {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : Pivot A)
    (P : OffPivot d → R) (r : Aug A) : f (pivotP d P r) = pivotP d (fun j => f (P j)) r := by
  by_cases hi : r = d.1.1 <;> by_cases hj : r = d.1.2 <;> simp [pivotP,hi,hj]

private lemma map_pivotW {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : Pivot A)
    (W : OffPivot d → R) (t : R) (r : Aug A) :
    f (pivotW d W t r) = pivotW d (fun j => f (W j)) (f t) r := by
  unfold pivotW; split_ifs <;> simp

theorem eval_matrixPoly (d : Pivot A) (x : Vec (ChartVar k d)) (r l : Aug A) :
    eval x (matrixPoly k d r l) = chartMatrix d x r l := by
  simp only [matrixPoly,chartMatrix,pivotMatrix,map_sub,map_mul,map_pivotP,map_pivotW,eval_X]

theorem eval_denPoly (d : Pivot A) (x : Vec (ChartVar k d)) :
    eval x (denPoly k d) = chartDen d x := by
  simp [denPoly, chartDen, stereoDen, dotProduct, map_sum]

theorem eval_numPoly (K : ChartKey A) (x : Vec (ChartVar k K.pivot)) (l : Fin (k+1)) :
    eval x (numPoly k K l) = chartDen K.pivot x * chartDir K x l := by
  have hr : eval x (numPoly k K l) = stereoNum K.pole (fun i => x (.inl i)) l := by
    cases l using Fin.cases with
    | zero => cases he : K.pole <;> simp [numPoly, stereoNum, he, dotProduct, map_sum]
    | succ i => simp [numPoly, stereoNum]
  rw [hr]
  change _ = chartDen K.pivot x * ((chartDen K.pivot x)⁻¹ * _)
  rw [mul_inv_cancel_left₀ (chartDen_pos _ _).ne']

theorem eval_angularPoly (K : ChartKey A) (x : Vec (ChartVar k K.pivot)) (g : Vec (Fin (k+1))) :
    eval x (angularPoly K g) = chartDen K.pivot x * (chartDir K x ⬝ᵥ g) := by
  simp only [angularPoly, dotProduct, map_sum, map_mul, eval_numPoly, eval_C, Finset.mul_sum, mul_assoc]

/-- .                                                              -/
def chartNeg (K : ChartKey A) (x : Vec (ChartVar k K.pivot)) (q : ZLabel A k) : Vec (Aug A) :=
  twist K.i K.j K.flip (extend q.2.1 (chartDir K x ⬝ᵥ q.2.2))

private lemma eval_pos_scaled (d : Pivot A) (x : Vec (ChartVar k d)) (u : Vec (Fin A))
    (T : ChartPoly k d) (t : ℝ) (ht : eval x T = chartDen d x * t) :
    eval x ∘ posPoly k d u T = chartDen d x • extend u t := by
  funext r; cases r with
  | none => exact ht
  | some i => simp [posPoly, eval_denPoly]

private lemma eval_pos_zero (d : Pivot A) (x : Vec (ChartVar k d)) (u : Vec (Fin A)) :
    eval x ∘ posPoly k d u 0 = chartDen d x • extend u 0 :=
  eval_pos_scaled d x u 0 0 (by simp)

private lemma eval_neg (K : ChartKey A) (x : Vec (ChartVar k K.pivot)) (b : ZLabel A k) :
    eval x ∘ negPoly K b = chartDen K.pivot x • chartNeg K x b := by
  have he : eval x ∘ negPoly K b =
      twist K.i K.j K.flip (eval x ∘ posPoly k K.pivot b.2.1 (angularPoly K b.2.2)) := by
    funext r
    by_cases h : K.flip = true ∧ r = K.i <;> simp [negPoly,signedCoord,twist,h]
  rw [he, eval_pos_scaled _ _ _ _ _ (eval_angularPoly K x b.2.2),twist_smul]; rfl

private lemma eval_matvec (d : Pivot A) (x : Vec (ChartVar k d))
    (V : Aug A → ChartPoly k d) (r : Aug A) :
    eval x ((matrixPoly k d *ᵥ V) r) = (chartMatrix d x *ᵥ (eval x ∘ V)) r := by
  simp only [mulVec, dotProduct, map_sum, map_mul, eval_matrixPoly, Function.comp_apply]

private lemma eval_addvec (d : Pivot A) (x : Vec (ChartVar k d)) (U W : Aug A → ChartPoly k d) :
    eval x ∘ (U+W) = (eval x ∘ U) + (eval x ∘ W) := by funext r; exact map_add ..

theorem eval_heightPoly (K : ChartKey A) (x : Vec (ChartVar k K.pivot)) (q : ZLabel A k) :
    eval x (heightPoly K q) = chartDen K.pivot x * redHeight (chartMatrix K.pivot x) q.1
      (chartNeg K x q) := by
  rw [heightPoly,map_add,eval_matvec,eval_addvec,eval_pos_zero,eval_neg,←smul_add,mulVec_smul]
  rw [show eval x (negPoly K q none) = _ from congrFun (eval_neg K x q) none]
  simp only [Pi.smul_apply, smul_eq_mul, redHeight, mul_add]

private lemma eval_residual_iff (d : Pivot A) (x : Vec (ChartVar k d)) (U W : Aug A → ChartPoly k d) :
    (∀ r, eval x (residualPoly d U W r) = 0) ↔ Test (chartMatrix d x) (eval x ∘ U) (eval x ∘ W) := by
  simp only [residualPoly, map_sub, sub_eq_zero, eval_matvec, eval_addvec]
  exact funext_iff.symm

end Evaluation

private lemma scaled_test_iff {ι : Type*} [Fintype ι] (M : Mat ι) {d : ℝ} (hd : d ≠ 0)
    (U W : Vec ι) : Test M (d • U) (d • W) ↔ Test M U W := by
  unfold Test; rw [← smul_add, mulVec_smul, ← smul_sub, smul_right_inj hd]

private lemma eval_parallel_iff (K : ChartKey A) (x : Vec (ChartVar k K.pivot)) (g : Vec (Fin (k+1))) :
    (∀ l, eval x (parallelPoly K g l) = 0) ↔ g = (chartDir K x ⬝ᵥ g) • chartDir K x := by
  have h (l) : eval x (parallelPoly K g l) =
      (chartDen K.pivot x)^2 * (g l - (chartDir K x ⬝ᵥ g) * chartDir K x l) := by
    simp only [parallelPoly,map_sub,map_mul,map_pow,eval_C,eval_denPoly,eval_angularPoly,eval_numPoly]
    ring
  simp only [h, mul_eq_zero, pow_ne_zero 2 (chartDen_pos _ _).ne', false_or, sub_eq_zero]
  exact funext_iff.symm

/-- .                                                                                         -/
theorem blue_poly_iff (K : ChartKey A) (x : Vec (ChartVar k K.pivot)) (b : ZLabel A k) :
    (∀ r, eval x (bluePoly K b r) = 0) ↔
      Blue (chartDir K x) K.i K.j K.flip (chartMatrix K.pivot x) b := by
  rw [Sum.forall]; apply and_congr (eval_parallel_iff K x b.2.2)
  change (∀ r, eval x (residualPoly _ _ _ r) = 0) ↔ Test _ _ (chartNeg K x b)
  rw [eval_residual_iff, eval_pos_zero, eval_neg, scaled_test_iff _ (chartDen_pos _ _).ne']

/-- .                                                                                      -/
theorem red_poly_iff (K : ChartKey A) (x : Vec (ChartVar k K.pivot)) (q : ZLabel A k) :
    (∀ r, eval x (redPoly K q r) = 0) ↔
      Red (chartDir K x) K.i K.j K.flip (chartMatrix K.pivot x) q := by
  apply Iff.trans ?_ (red_iff_height _ _ _ _ (chartMatrix_simple _ _) q).symm
  change (∀ r, eval x (residualPoly _ _ _ r) = 0) ↔ Test _ _ (chartNeg K x q)
  rw [eval_residual_iff, eval_pos_scaled _ _ _ _ _ (eval_heightPoly K x q), eval_neg,
    scaled_test_iff _ (chartDen_pos _ _).ne']
  rfl

section DegreeBounds
private lemma deg_add {σ : Type*} {p q : MvPolynomial σ ℝ} {n : ℕ} (hp : p.totalDegree ≤ n)
    (hq : q.totalDegree ≤ n) : (p+q).totalDegree ≤ n := (totalDegree_add ..).trans (max_le hp hq)
private lemma deg_sub {σ : Type*} {p q : MvPolynomial σ ℝ} {n : ℕ} (hp : p.totalDegree ≤ n)
    (hq : q.totalDegree ≤ n) : (p-q).totalDegree ≤ n := (totalDegree_sub ..).trans (max_le hp hq)
private lemma deg_mul {σ : Type*} {p q : MvPolynomial σ ℝ} {m n : ℕ} (hp : p.totalDegree ≤ m)
    (hq : q.totalDegree ≤ n) : (p*q).totalDegree ≤ m+n := (totalDegree_mul ..).trans (Nat.add_le_add hp hq)
private lemma deg_dot {σ ι : Type*} [Fintype ι] {p q : ι → MvPolynomial σ ℝ} {m n : ℕ}
    (hp : ∀ r, (p r).totalDegree ≤ m) (hq : ∀ r, (q r).totalDegree ≤ n) :
    (p ⬝ᵥ q).totalDegree ≤ m+n := totalDegree_finsetSum_le fun i _ => deg_mul (hp i) (hq i)

private lemma deg_pivotP (d : Pivot A) {P : OffPivot d → ChartPoly k d} (hP : ∀ i, (P i).totalDegree ≤ 1)
    (r : Aug A) : (pivotP d P r).totalDegree ≤ 1 := by
  unfold pivotP; split_ifs <;> first | exact hP _ | simp
private lemma deg_pivotW (d : Pivot A) {W : OffPivot d → ChartPoly k d} (hW : ∀ i, (W i).totalDegree ≤ 1)
    {t : ChartPoly k d} (ht : t.totalDegree ≤ 1) (r : Aug A) : (pivotW d W t r).totalDegree ≤ 1 := by
  unfold pivotW; split_ifs <;> first | exact hW _ | exact ht | simp

theorem matrixPoly_degree (k : ℕ) (d : Pivot A) (r l : Aug A) : (matrixPoly k d r l).totalDegree ≤ 2 := by
  dsimp only [matrixPoly,chartMatrix,pivotMatrix]
  apply deg_sub <;> apply deg_mul (m := 1) (n := 1)
  all_goals first | apply deg_pivotP <;> simp | apply deg_pivotW <;> simp

private lemma deg_angular_sq (k : ℕ) (d : Pivot A) :
    ((fun i : Fin k => (X (.inl i) : ChartPoly k d)) ⬝ᵥ (fun i : Fin k => X (.inl i))).totalDegree ≤ 2 :=
  deg_dot (m := 1) (n := 1) (by simp) (by simp)

theorem denPoly_degree (k : ℕ) (d : Pivot A) : (denPoly k d).totalDegree ≤ 2 :=
  deg_add (by simp) (deg_angular_sq k d)

theorem numPoly_degree (k : ℕ) (K : ChartKey A) (l : Fin (k+1)) : (numPoly k K l).totalDegree ≤ 2 := by
  cases l using Fin.cases with
  | zero =>
    cases h : K.pole <;> simp only [numPoly,stereoNum,Fin.cons_zero,h,ite_true,ite_false,
      Bool.false_eq_true,totalDegree_neg] <;> exact deg_sub (by simp) (deg_angular_sq k K.pivot)
  | succ i =>
    change ((2 : ChartPoly k K.pivot) * X (.inl i : ChartVar k K.pivot)).totalDegree ≤ 2
    have h : (2 : ChartPoly k K.pivot).totalDegree = 0 := by
      rw [← map_ofNat (C : ℝ →+* ChartPoly k K.pivot) 2, totalDegree_C]
    exact (deg_mul h.le (totalDegree_X _).le).trans (by decide)

theorem angularPoly_degree (K : ChartKey A) (g : Vec (Fin (k+1))) : (angularPoly K g).totalDegree ≤ 2 :=
  deg_dot (m := 2) (n := 0) (numPoly_degree k K) (fun i => (totalDegree_C (g i)).le)

private lemma posPoly_degree (k : ℕ) (d : Pivot A) (u : Vec (Fin A)) {T : ChartPoly k d} {n : ℕ}
    (hn : 2 ≤ n) (hT : T.totalDegree ≤ n) (r : Aug A) : (posPoly k d u T r).totalDegree ≤ n := by
  cases r with
  | none => exact hT
  | some i => exact (deg_mul (denPoly_degree k d) (totalDegree_C _).le).trans hn

private lemma negPoly_degree (K : ChartKey A) (q : ZLabel A k) (r : Aug A) :
    (negPoly K q r).totalDegree ≤ 2 := by
  unfold negPoly signedCoord; split_ifs <;> try rw [totalDegree_neg]
  all_goals exact posPoly_degree _ _ _ le_rfl (angularPoly_degree K q.2.2) _

private lemma matvec_degree (d : Pivot A) (V : Aug A → ChartPoly k d) {n : ℕ}
    (hV : ∀ r, (V r).totalDegree ≤ n) (r : Aug A) : ((matrixPoly k d *ᵥ V) r).totalDegree ≤ 2+n :=
  deg_dot (matrixPoly_degree k d r) hV

theorem heightPoly_degree (K : ChartKey A) (q : ZLabel A k) : (heightPoly K q).totalDegree ≤ 4 :=
  deg_add (matvec_degree K.pivot _ (n := 2) (fun r => deg_add (posPoly_degree _ _ _ le_rfl (by simp) r)
    (negPoly_degree K q r)) none) ((negPoly_degree K q none).trans (by decide))

private lemma residualPoly_degree (d : Pivot A) (U W : Aug A → ChartPoly k d) {n : ℕ}
    (hU : ∀ r, (U r).totalDegree ≤ n) (hW : ∀ r, (W r).totalDegree ≤ n) (r : Aug A) :
    (residualPoly d U W r).totalDegree ≤ 2+n :=
  deg_sub (matvec_degree d _ (fun l => deg_add (hU l) (hW l)) r) ((deg_sub (hU r) (hW r)).trans (by omega))

private lemma parallelPoly_degree (K : ChartKey A) (g : Vec (Fin (k+1))) (l : Fin (k+1)) :
    (parallelPoly K g l).totalDegree ≤ 4 :=
  deg_sub (deg_mul ((totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (denPoly_degree k K.pivot)))
    (totalDegree_C _).le) (deg_mul (angularPoly_degree K g) (numPoly_degree k K l))

/-- .                                                                                   -/
theorem bluePoly_degree (K : ChartKey A) (b : ZLabel A k) (r : Fin (k+1) ⊕ Aug A) :
    (bluePoly K b r).totalDegree ≤ 4 := by
  cases r with
  | inl l => exact parallelPoly_degree K b.2.2 l
  | inr i => exact residualPoly_degree K.pivot _ _ (posPoly_degree _ _ _ le_rfl (by simp)) (negPoly_degree K b) i

/-- .                                                                           -/
theorem redPoly_degree (K : ChartKey A) (q : ZLabel A k) (r : Aug A) : (redPoly K q r).totalDegree ≤ 6 :=
  residualPoly_degree K.pivot _ _ (posPoly_degree _ _ _ (by decide) (heightPoly_degree K q))
    (fun i => (negPoly_degree K q i).trans (by decide)) r

end DegreeBounds

/-- .                                            -/
theorem flag_iff_polys (hA : 2 ≤ A) {q b : ZLabel A k}
    (hcert : q.1 ⬝ᵥ q.1 ≤ q.2.1 ⬝ᵥ q.2.1)
    (hn : b.1 ⬝ᵥ b.1 = b.2.1 ⬝ᵥ b.2.1 + b.2.2 ⬝ᵥ b.2.2) (hx : b.1 ≠ 0) :
    b.1 ⬝ᵥ q.1 = b.2.1 ⬝ᵥ q.2.1 + b.2.2 ⬝ᵥ q.2.2 ↔
      ∃ K : ChartKey A, ∃ x : Vec (ChartVar k K.pivot),
        (∀ r, eval x (bluePoly K b r) = 0) ∧ (∀ r, eval x (redPoly K q r) = 0) := by
  rw [flag_iff hcert hn hx]
  constructor
  · rintro ⟨s,hs,i,j,c,M,hM,hb,hq⟩
    obtain ⟨K,x,hi,hj,hc,hs',hM'⟩ := chart_cover (by omega) hs i j c hM
    exact ⟨K,x,(blue_poly_iff K x b).2 (by rwa [hi,hj,hc,hs',hM']),
      (red_poly_iff K x q).2 (by rwa [hi,hj,hc,hs',hM'])⟩
  · rintro ⟨K,x,hb,hq⟩
    exact ⟨_,chartDir_unit K x,K.i,K.j,K.flip,_,chartMatrix_simple K.pivot x,
      (blue_poly_iff K x b).1 hb,(red_poly_iff K x q).1 hq⟩

/-- .                                                                                 -/
def offPivotOrder (d : Pivot A) : OffPivot d ≃ Fin (A-1) :=
  letI : LinearOrder (OffPivot d) := LinearOrder.lift'
    (fun r : OffPivot d => (_root_.finSuccEquiv A).symm r.val)
    ((_root_.finSuccEquiv A).symm.injective.comp Subtype.val_injective)
  (Fintype.orderIsoFinOfCardEq (OffPivot d) (card_offPivot d)).toEquiv.symm

/-- .                                                                                         -/
def chartOrder (hA : 2 ≤ A) (hAB : A ≤ B) (d : Pivot A) : ChartVar (B-A) d ≃ Fin (A+B-1) :=
  let e := offPivotOrder d
  let wt := (e.sumCongr finOneEquiv.symm).trans finSumFinEquiv
  let pwt := (e.sumCongr wt).trans finSumFinEquiv
  ((Equiv.sumCongr (Equiv.refl (Fin (B-A))) pwt).trans finSumFinEquiv).trans (finCongr (by omega))

/-- .                                                                                           
                                                                                            -/
theorem chart_cover_fin (hA : 2 ≤ A) (hAB : A ≤ B) {s : Vec (Fin ((B-A)+1))} (hs : s ⬝ᵥ s = 1)
    (i j : Aug A) (c : Bool) {M : Mat (Aug A)} (hM : Simple M) :
    ∃ K : ChartKey A, ∃ z : Vec (Fin (A+B-1)),
      let ev := fun p : ChartPoly (B-A) K.pivot => eval z (rename (chartOrder hA hAB K.pivot) p)
      K.i = i ∧ K.j = j ∧ K.flip = c ∧ 0 < ev (denPoly (B-A) K.pivot) ∧
      (∀ l, ev (numPoly (B-A) K l) = ev (denPoly (B-A) K.pivot) * s l) ∧
      ∀ r l, ev (matrixPoly (B-A) K.pivot r l) = M r l := by
  obtain ⟨K,x,hi,hj,hc,hs',hM'⟩ := chart_cover (by omega) hs i j c hM
  let e := chartOrder hA hAB K.pivot
  have he : (x ∘ e.symm) ∘ chartOrder hA hAB K.pivot = x := by funext r; simp [e]
  refine ⟨K,x ∘ e.symm,hi,hj,hc,?_,?_,?_⟩
  all_goals dsimp only
  · rw [eval_rename,he,eval_denPoly]; exact chartDen_pos _ _
  · intro l; rw [eval_rename,eval_rename,he,eval_numPoly,eval_denPoly,hs']
  · intro r l; rw [eval_rename,he,eval_matrixPoly,hM']

/-- .                                                                          -/
def blueFiber (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (x : Vec (Fin (A+B-1))) :
    Submodule ℝ (ZLabel A (B-A)) :=
  let y := x ∘ chartOrder hA hAB K.pivot
  blueSpace (chartDir K y) K.i K.j K.flip (chartMatrix K.pivot y)

/-- .                                                                         -/
def redFiber (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (x : Vec (Fin (A+B-1))) :
    Submodule ℝ (ZLabel A (B-A)) :=
  let y := x ∘ chartOrder hA hAB K.pivot
  redSpace (chartDir K y) K.i K.j K.flip (chartMatrix K.pivot y)

/-- .                                                                         -/
theorem chart_fiber_ranks (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (x : Vec (Fin (A+B-1))) :
    Module.finrank ℝ (blueFiber hA hAB K x) ≤ A ∧ Module.finrank ℝ (redFiber hA hAB K x) ≤ B+1 := by
  let y := x ∘ chartOrder hA hAB K.pivot
  have hm := chartMatrix_simple K.pivot y
  have hb := blueSpace_rank (chartDir K y) K.i K.j K.flip _ hm
  have hq := redSpace_rank (chartDir K y) K.i K.j K.flip _ hm
  simp only [Fintype.card_fin] at hb hq
  exact ⟨hb,hq.trans (by omega)⟩

/-- .                                                                               -/
def blueWall (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (b : ZLabel A (B-A)) :
    MvPolynomial (Fin (A+B-1)) ℝ :=
  rename (chartOrder hA hAB K.pivot) (bluePoly K b ⬝ᵥ bluePoly K b)

/-- .                                                                              -/
def redWall (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (q : ZLabel A (B-A)) :
    MvPolynomial (Fin (A+B-1)) ℝ :=
  rename (chartOrder hA hAB K.pivot) (redPoly K q ⬝ᵥ redPoly K q)

private lemma eval_wall_zero {σ ι : Type*} [Fintype ι] (F : ι → MvPolynomial σ ℝ) (x : Vec σ) :
    eval x (F ⬝ᵥ F) = 0 ↔ ∀ r, eval x (F r) = 0 := by
  rw [RingHom.map_dotProduct,dotProduct_self_eq_zero,funext_iff]; rfl

theorem blueWall_zero_iff (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (x : Vec (Fin (A+B-1)))
    (b : ZLabel A (B-A)) : eval x (blueWall hA hAB K b) = 0 ↔ b ∈ blueFiber hA hAB K x := by
  rw [blueWall, eval_rename, eval_wall_zero]; exact blue_poly_iff ..

theorem redWall_zero_iff (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (x : Vec (Fin (A+B-1)))
    (q : ZLabel A (B-A)) : eval x (redWall hA hAB K q) = 0 ↔ q ∈ redFiber hA hAB K x := by
  rw [redWall, eval_rename, eval_wall_zero]; exact red_poly_iff ..

/-- .                                                                                      
                                                                                             
                                                                                              -/
theorem flag_iff_walls (hA : 2 ≤ A) (hAB : A ≤ B) {q b : ZLabel A (B-A)}
    (hcert : q.1 ⬝ᵥ q.1 ≤ q.2.1 ⬝ᵥ q.2.1)
    (hn : b.1 ⬝ᵥ b.1 = b.2.1 ⬝ᵥ b.2.1 + b.2.2 ⬝ᵥ b.2.2) (hx : b.1 ≠ 0) :
    b.1 ⬝ᵥ q.1 = b.2.1 ⬝ᵥ q.2.1 + b.2.2 ⬝ᵥ q.2.2 ↔
      ∃ K : ChartKey A, ∃ x : Vec (Fin (A+B-1)),
        eval x (blueWall hA hAB K b) = 0 ∧ eval x (redWall hA hAB K q) = 0 := by
  rw [flag_iff_polys hA hcert hn hx]
  constructor
  · rintro ⟨K,y,hb,hq⟩
    let e := chartOrder hA hAB K.pivot
    have he : (y ∘ e.symm) ∘ chartOrder hA hAB K.pivot = y := by funext i; simp [e]
    exact ⟨K,y ∘ e.symm,by rwa [blueWall,eval_rename,he,eval_wall_zero],
      by rwa [redWall,eval_rename,he,eval_wall_zero]⟩
  · rintro ⟨K,x,hb,hq⟩
    rw [blueWall,eval_rename,eval_wall_zero] at hb
    rw [redWall,eval_rename,eval_wall_zero] at hq
    exact ⟨K,_,hb,hq⟩

/-- .                                                                                       -/
theorem blueWall_degree (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (b : ZLabel A (B-A)) :
    (blueWall hA hAB K b).totalDegree ≤ 8 :=
  (totalDegree_rename_le ..).trans (deg_dot (bluePoly_degree K b) (bluePoly_degree K b))

theorem redWall_degree (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (q : ZLabel A (B-A)) :
    (redWall hA hAB K q).totalDegree ≤ 12 :=
  (totalDegree_rename_le ..).trans (deg_dot (redPoly_degree K q) (redPoly_degree K q))

end
end Erdos1083.ZoneChart
