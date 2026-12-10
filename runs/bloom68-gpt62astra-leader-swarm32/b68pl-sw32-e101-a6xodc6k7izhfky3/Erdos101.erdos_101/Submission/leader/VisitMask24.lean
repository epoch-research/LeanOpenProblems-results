import Submission.MaskTest24
import Submission.MotionCommon24
/-! # Genuine finite masks for all moving rows and static sites -/
noncomputable section
namespace Erdos101.VisitMask24
open Filter MvPolynomial MotionGerm24 MaskModel24 MaskTest24 MotionCommon24
variable {I σ k L M : Type*} [Finite σ] [Field k] [Field L] [Field M] [Algebra L M]
variable {A B : I → Type*}

abbrev Params (σ : Type*) [Finite σ] (d : ℕ) := (Fin 3 × (exps σ d)) ⊕ Fin 2

def tuple (d : ℕ) (p : Fin 3 → MvPolynomial σ k) (a : k × k) : Params σ d → k := Sum.elim
  (fun z => coeff z.2.val (p z.1)) ![a.1,a.2]

def universal (σ : Type*) [Finite σ] (d : ℕ) (z : σ → M) (j : Fin 3) : MvPolynomial (Params σ d) M :=
  ∑ m : exps σ d, X (Sum.inl (j,m)) * C (mono z m.val)

/-- Evaluate one moving row of the template sequence in the curve-field
embedding of the seed chart (`z = ψ ∘ seedElt`). The chart coefficients remain
spatially internal even though z and the whole field M need not be. -/
def moving (U : Ultrafilter I) (φ : E U k →+* L) (d : ℕ) (z : σ → M)
    (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (b : ∀ i, B i) (j : Fin 3) : M :=
  eval₂Hom ((algebraMap L M).comp φ) z (chart U d (fun i => p i (b i) j))

/-- Descent to the parameter space used to key arbitrary external exceptions.
A changed sequence representative (on a U-small set) changes NO coordinates. -/
theorem moving_congr (U : Ultrafilter I) (φ : E U k →+* L) (d : ℕ) (z : σ → M)
    (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (a b : ∀ i, B i) (h : ∀ᶠ i in U, a i=b i) :
    moving U φ d z p a = moving U φ d z p b := by
  funext j
  simp only [moving,eval₂_chart]
  apply Finset.sum_congr rfl
  intro m _
  have eqg : (Germ.ofFun (fun i => coeff m (p i (a i) j)) : E U k) = Germ.ofFun (fun i => coeff m (p i (b i) j)) :=
    Germ.coe_eq.mpr <| h.mono fun i he => congrArg (fun b => coeff m (p i b j)) he
  rw [eqg]

def movingID (U : Ultrafilter I) (φ : E U k →+* L) (d : ℕ) (z : σ → M)
    (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) : (U : Filter I).Product B → (Fin 3 → M) :=
  Quotient.lift (moving U φ d z p) (moving_congr U φ d z p)

@[simp] theorem movingID_coe (U : Ultrafilter I) (φ : E U k →+* L) (d : ℕ) (z : σ → M)
    (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (a : ∀ i, B i) :
    movingID U φ d z p (a : (U : Filter I).Product B) = moving U φ d z p a := rfl

/-- Moving coordinates in canonical finite-array form after the field embedding
of f353. Importantly no equality of polynomial families across template indices
and no surjectivity of the seed map are required. -/
theorem moving_eq_map (U : Ultrafilter I) (s : I → ℕ → σ → k) (φ : E U k →+* L)
    (ψ : seedField U s →+* M) (hψ : ∀ c, ψ (algebraMap (E U k) (seedField U s) c) = algebraMap L M (φ c))
    (d : ℕ) (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (b : ∀ i, B i) (j : Fin 3) :
    moving U φ d (ψ ∘ seedElt U s) p b j = ψ (aeval (seedElt U s) (chart U d (fun i => p i (b i) j))) := by
  rw [map_aeval]
  have hh : ψ.comp (algebraMap (E U k) (seedField U s)) = (algebraMap L M).comp φ := RingHom.ext hψ
  rw [hh]; rfl

theorem eval_universal (U : Ultrafilter I) (φ : E U k →+* L) (d : ℕ) (z : σ → M)
    (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (b : ∀ i, B i) (j : Fin 3) (a : I → k × k) :
    eval (algebraMap L M ∘ φ ∘ (fun v : Params σ d => Germ.ofFun fun i => tuple d (p i (b i)) (a i) v)) (universal σ d z j) = moving U φ d z p b j := by
  rw [moving,eval₂_chart]
  simp only [universal,map_sum,map_mul,eval_X,eval_C,Function.comp_apply,tuple,Sum.elim_inl,RingHom.comp_apply]
  rw [← Finset.attach_eq_univ]
  exact Finset.sum_attach _ (fun x => (algebraMap L M) (φ (Germ.ofFun (fun i => coeff x (p i (b i) j)))) * mono z x)

/-- Actual point field coordinates, in a chart common to all static centers.
Injective spatial tuples give faithful points for f327. -/
def points (U : Ultrafilter I) (φ : E U k →+* L) (a : ∀ i, A i → k × k)
    (h : ∀ᶠ i in U, Function.Injective (a i)) : Pts U A (L × L) where
  p c := (φ (Germ.ofFun (fun i => (a i (c i)).1)),φ (Germ.ofFun (fun i => (a i (c i)).2)))
  sep c v he := by
    have h1 := Germ.coe_eq.mp (φ.injective (congrArg Prod.fst he))
    have h2 := Germ.coe_eq.mp (φ.injective (congrArg Prod.snd he))
    exact ((h.and h1).and h2).mono fun i hi => hi.1.1 (Prod.ext hi.1.2 hi.2)

/-- Exact internal-incidence test for an arbitrary pseudofinite array of actual
points and bounded seed charts. -/
theorem visit (U : Ultrafilter I) (φ : E U k →+* L) (d bound : ℕ) (z : σ → M)
    (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (a : ∀ i, A i → k × k)
    (ha : ∀ᶠ i in U, Function.Injective (a i)) :
    ∃ test : ∀ i, B i → A i → Prop, ∀ b c,
      Covers bound (moving U φ d z p b) ((points U φ a ha).p c).1 ((points U φ a ha).p c).2 ↔
      ∀ᶠ i in U, test i (b i) (c i) := by
  let q := universal σ d z
  let x : MvPolynomial (Params σ d) L := X (Sum.inr (0 : Fin 2))
  let y : MvPolynomial (Params σ d) L := X (Sum.inr (1 : Fin 2))
  obtain ⟨t,ht⟩ := internal_covers U φ bound q x y
  refine ⟨fun i b c => t i (tuple d (p i b) (a i c)), fun b c => ?_⟩
  let v := fun i => tuple d (p i (b i)) (a i (c i))
  have hq (j) : eval (algebraMap L M ∘ φ ∘ (fun w => Germ.ofFun (fun i => v i w))) (q j) = moving U φ d z p b j :=
    eval_universal U φ d z p b j (fun i => a i (c i))
  have ht' := ht v
  simp_rw [hq] at ht'
  simpa only [x,y,eval_X,Function.comp_apply,v,tuple,Sum.elim_inr,points,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using ht'

/-- Convert the inclusion-of-truncated-vanishing-ideals tests to an f327
`Mask` with the ACTUAL external implicit equation as curve name. `N` may name
canonical representatives up to scalar or a curve index; no choices of bivariate
polynomials whatsoever are made at the finite-template indices. -/
theorem exact_mask (U : Ultrafilter I) (φ : E U k →+* L) (d bound : ℕ) (z : σ → M)
    (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (a : ∀ i, A i → k × k)
    (ha : ∀ᶠ i in U, Function.Injective (a i)) [∀ i, Fintype (A i)]
    {N : Type*} (F : N → Bi L) (name : (∀ i, B i) → N)
    (hn : ∀ b, moving U φ d z p b 2 ≠ 0)
    (hdeg : ∀ b, (F (name b)).natDegree ≤ bound ∧ ∀ j ≤ bound, ((F (name b)).coeff j).natDegree ≤ bound)
    (hprincipal : ∀ b g, let q := moving U φ d z p b
      Polynomial.aevalAeval (q 0 / q 2) (q 1 / q 2) g = 0 ↔ F (name b) ∣ g) :
    ∃ V : Mask (points U φ a ha) (fun n => {w | Polynomial.evalEval w.1 w.2 (F n) = 0}) B, V.c = name := by
  classical
  obtain ⟨test,ht⟩ := visit U φ d bound z p a ha
  refine ⟨⟨name,fun i b => Finset.univ.filter (test i b),fun c b => ?_⟩,rfl⟩
  rw [Set.mem_ofPred_eq,←covers_iff _ (hn b) _ _ (F (name b)) (hdeg b).1 (hdeg b).2 (hprincipal b),ht]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
end Erdos101.VisitMask24
