import Submission.PlaceSampler11

/-! LiftWords11. -/

namespace Erdos101.LevelSample
open Finset Function Matrix BigOperators NearestDet
noncomputable section
open scoped Classical Matrix
variable {F J I : Type*} [Field F] [Fintype J] [Fintype I] [DecidableEq I]

lemma word_lift {M : Type*} (D : ℕ) (word : I → Fin D → M) (T : Matrix M J F) (X : I → J → F)
    (ht : (wordMatrix word (fun i => T *ᵥ X i)).det ≠ 0) :
    ∃ rows : I → Fin D → J, (wordMatrix rows X).det ≠ 0 := by
  classical
  by_contra! no
  let raw := fun (a : Fin D → J) (i : I) => ∏ t, X i (a t)
  let f := fun j (a : Fin D → J) => ∏ t, T (word j t) (a t)
  let alt := (detRowAlternating : (I → F) [⋀^I]→ₗ[F] F).toMultilinearMap
  have cols (j : I) : (wordMatrix word (fun i => T *ᵥ X i)).transpose j = ∑ a, f j a • raw a := by
    ext i; simp only [wordMatrix,transpose_apply,of_apply,Pi.smul_apply,Finset.sum_apply,
      Matrix.mulVec, dotProduct, Fintype.prod_sum,prod_mul_distrib,smul_eq_mul,f,raw]
  apply ht; rw [←det_transpose]
  change alt _ = 0
  rw [funext cols,alt.map_sum]; apply sum_eq_zero; intro h _
  rw [alt.map_smul_univ]
  have e : alt (fun j => raw (h j)) = (wordMatrix h X).transpose.det := rfl
  rw [e,det_transpose,no h,smul_zero]

lemma word_scale (D : ℕ) {K : Type*} (word : I → Fin D → K) (y : I → K → F) (s : I → F) :
    (wordMatrix word (fun i j => s i * y i j)).det = (∏ i, (s i)^D)*(wordMatrix word y).det := by
  rw [←det_mul_column]; congr 1; ext i j
  simp [wordMatrix,prod_mul_distrib]

lemma raw_minor (d : ℕ) (ex : I → Fin (d+1) × Fin (d+1)) (x y : I → F) (X : I → J → F)
    (T : Matrix (Fin 3) J F) (s : I → F) (hs : ∀ i, s i ≠ 0)
    (mapX : ∀ i j, (T *ᵥ X i) j = s i * (![x i,y i,1] : Fin 3 → F) j)
    (hh : (Matrix.of (fun i j => (x i)^(ex j).1.val*(y i)^(ex j).2.val)).det ≠ 0) :
    ∃ rows : I → Fin (d+d) → J, (wordMatrix rows X).det ≠ 0 := by
  classical
  apply word_lift (d+d) (rectWord d ∘ ex) T X
  have eqv (i : I) : T *ᵥ X i = fun j => s i * (![x i,y i,1] : Fin 3 → F) j := funext (mapX i)
  rw [funext eqv,word_scale]
  apply mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hs i)))
  simpa only [show wordMatrix (rectWord d ∘ ex) (fun i ↦ ![x i,y i,1]) = Matrix.of (fun i j => (x i)^(ex j).1.val*(y i)^(ex j).2.val)
    from Matrix.ext (fun i j => rect_eval d ex x y i j)] using hh

open TauCeti AlgebraicGeometry
open scoped WithZero
variable {k : Type*} [Field k] [Algebra k F]

def CloseRows {B : Type*} (P : Finset (Place k F)) (X : B → J → F) (DX : B → Divisor k F)
    (c : Place k F → B → B → ℕ) : Prop :=
  ∀ p ∈ P, ∀ i j, 0 < c p i j → ∃ s : F, ∀ t, p.valuation (X i t-s*X j t) ≤
        WithZero.exp ((DX i).coeff p - (c p i j : ℤ))

omit [Fintype J] in
lemma closeRows_of_minor {B : Type*} (P : Finset (Place k F)) (X : B → J → F) (DX : B → Divisor k F)
    (c : Place k F → B → B → ℕ)
    (hp : ∀ p ∈ P, ∀ j, ∃ t, p.valuation (X j t) = WithZero.exp ((DX j).coeff p))
    (hm : ∀ p ∈ P, ∀ i j, 0 < c p i j → ∀ a b,
      p.valuation (X i a*X j b - X i b*X j a) ≤ WithZero.exp ((DX i).coeff p + (DX j).coeff p - (c p i j : ℤ))) :
    CloseRows P X DX c := by
  intro p hP i j h; exact close_of_minor p.valuation (X i) (X j) _ _ _ (hp p hP j) (hm p hP i j h)

lemma raw_score {B : Type*} (hF : IsFunctionField k F) (P : Finset (Place k F))
    (X : B → J → F) (DX : B → Divisor k F) (H : ℕ)
    (hH : ∀ i, Divisor.degree (DX i) ≤ H) (hX : ∀ i j, X i j ∈ riemannRochSpace (DX i))
    (c : Place k F → B → B → ℕ) (hclose : CloseRows P X DX c)
    (x y : B → F) (s : B → F) (hs : ∀ i, s i ≠ 0) (T : Matrix (Fin 3) J F)
    (mapX : ∀ i j, (T *ᵥ X i) j = s i * (![x i,y i,1] : Fin 3 → F) j)
    (d m : ℕ) (ex : Fin m → Fin (d+1) × Fin (d+1)) (a : Fin m → B)
    (hh : (Matrix.of (fun i => vec ex (x (a i)) (y (a i)))).det ≠ 0) :
    ∑ p ∈ P, p.degree * ∑ i, prior (fun i j => c p (a i) (a j)) i ≤ 2*d*m*H := by
  classical
  obtain ⟨rows,hr⟩ := raw_minor d ex (x ∘ a) (y ∘ a) (X ∘ a) T (s ∘ a) (fun i => hs _) (fun i => mapX _) hh
  have e := degree_bound hF P (d+d) rows (X∘a) hr (DX∘a) (fun i => hX _) (fun p i j => c p (a i) (a j))
    (fun p hp i j _ => hclose p hp (a i) (a j))
  have h : ∑ i, Divisor.degree (DX (a i)) ≤ m*H := by
    simpa using sum_le_sum (s:=univ) (g:=fun _ : Fin m => (H:ℤ)) (fun i _ => hH (a i))
  zify; push_cast at *; dsimp only [Function.comp_apply] at e
  nlinarith only [e, mul_le_mul_of_nonneg_left h (by positivity : (0:ℤ) ≤ d+d)]

omit [Fintype J] in
lemma raw_pair {B : Type*} (hF : IsFunctionField k F) (P : Finset (Place k F)) (X : B → J → F)
    (DX : B → Divisor k F) (c : Place k F → B → B → ℕ) (hclose : CloseRows P X DX c)
    (H : ℕ) (hH : ∀ i, Divisor.degree (DX i) ≤ H) (hX : ∀ i j, X i j ∈ riemannRochSpace (DX i))
    (hdiag : ∀ p ∈ P, ∀ i, c p i i = 0) (i j : B)
    (sep : i ≠ j → ∃ r s : J, X j r * X i s - X j s * X i r ≠ 0) :
    ∑ p ∈ P, p.degree * c p i j ≤ 2*H := by
  classical
  by_cases h : i=j
  · subst j; rw [sum_eq_zero (fun p hp => by simp [hdiag p hp i])]; omega
  obtain ⟨t,u,he⟩ := sep h
  let a : Fin 2 → B := ![j,i]
  let w : Fin 2 → Fin 1 → J := fun k _ => ![t,u] k
  have hh : (wordMatrix w (X ∘ a)).det ≠ 0 := by
    simpa [Matrix.det_fin_two,wordMatrix,w,a,Fin.prod_univ_one] using he
  have e := degree_bound hF P 1 w (X ∘ a) hh (DX ∘ a) (fun k => hX _) (fun p k l => c p (a k) (a l))
    (fun p hP k l _ => hclose p hP (a k) (a l))
  have eqv (p : Place k F) : (∑ k, (prior (fun k l => c p (a k) (a l)) k : ℤ)) = c p i j := by
    have s0 : (univ.filter (· < (0:Fin 2))) = ∅ := by decide
    have s1 : (univ.filter (· < (1:Fin 2))) = {0} := by decide
    simp only [Fin.sum_univ_two,prior,s0,s1]; simp [a]
  simp only [eqv,Fin.sum_univ_two,Function.comp_apply,Nat.cast_one,one_mul] at e
  zify; simpa [a] using e.trans (by change Divisor.degree (DX j) + Divisor.degree (DX i) ≤ _; linarith [hH i,hH j])


theorem uniform_lift {B A : Type*} [Fintype B] [Nonempty B] [Fintype A] (hF : IsFunctionField k F)
    (L U : ℕ) (P : Finset (Place k F)) (q : B → J → F) (DX : B → Divisor k F) (H : ℕ)
    (hH : ∀ i, Divisor.degree (DX i) ≤ H) (hX : ∀ i j, q i j ∈ riemannRochSpace (DX i))
    (T : Matrix (Fin 3) J F) (x y sc : B → F) (hsc : ∀ i, sc i ≠ 0)
    (mapX : ∀ i j, (T *ᵥ q i) j = sc i * (![x i,y i,1] : Fin 3 → F) j)
    (ind : ∀ i j, i ≠ j → ∃ t u : J, q j t*q i u - q j u*q i t ≠ 0)
    (c : Place k F → B → B → ℕ) (hclose : CloseRows P q DX c)
    (hc : Recenter (fun p : P => c p.1)) (hdiag : ∀ p ∈ P, ∀ i, c p i i = 0)
    (b u v : A → B) (hn : gate L U ≤ Fintype.card B) (sep₁ : ∀ a, b a ≠ u a) (sep₂ : ∀ a, b a ≠ v a)
    (re₁ : ∀ i j, #(univ.filter (fun a => b a = i ∧ u a = j)) ≤ U)
    (re₂ : ∀ i j, #(univ.filter (fun a => b a = i ∧ v a = j)) ≤ U)
    (rare : ∀ p ∈ P, ∀ l i, 0 < l → gate L U * (Levels.mixed b u v (cl c p l i)).card ≤ (Fintype.card B)^2)
    (curve : ∀ g : MvPolynomial (Fin 2) F, g ≠ 0 → g.totalDegree ≤ 2*deg L U →
      gate L U * #(univ.filter (fun i => MvPolynomial.eval ![x i,y i] g = 0)) ≤ Fintype.card B) :
    L * (∑ a, ∑ p ∈ P, p.degree * (c p (b a) (u a)).dist (c p (b a) (v a))) ≤ H*(Fintype.card B)^2 := by
  have sm (f : Place k F → ℕ) : ∑ p : P, f p = ∑ p ∈ P, f p := (sum_subtype _ (fun _ => Iff.rfl) f).symm
  have ub := uniform L U (fun p : P => c p.1) hc (fun p : P => p.1.degree) x y b u v H hn
    (fun p => hdiag p.1 p.2) sep₁ sep₂ re₁ re₂ (fun p => rare p.1 p.2) curve
    (fun i j => (sm (fun p => p.degree*c p i j)).le.trans (raw_pair hF P q DX c hclose H hH hX hdiag i j (ind i j)))
    (by
      intro a ha; change (∑ v : P, v.1.degree * ∑ j, prior (fun i s => c v.1 (a i) (a s)) j) ≤ _
      rw [sm (fun v => v.degree * ∑ j, prior (fun i s => c v (a i) (a s)) j)]
      exact raw_score hF P q DX H hH hX c hclose x y sc hsc T mapX (deg L U) _ _ a ha)
  rw [variation_cast] at ub
  have e (a : A) := sm (fun p => p.degree*(c p (b a) (u a)).dist (c p (b a) (v a)))
  simp_rw [e] at ub; exact_mod_cast ub


end
end Erdos101.LevelSample
