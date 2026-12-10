import Submission.Proof.StratProjection

/-! .                                                                  

                                                                                              
                                                                                            
                                                                                              
-/

open Finset Set MvPolynomial
open scoped Classical
noncomputable section
namespace Erdos1083.Strat

variable {P N J H : Type*}

/-- .                                                                               -/
def flatPol (q : MvPolynomial N (MvPolynomial P ℤ)) : MvPolynomial (P ⊕ N) ℂ :=
  eval₂Hom ((rename (R := ℂ) (@Sum.inl P N)).toRingHom.comp
    (MvPolynomial.map (Int.castRingHom ℂ))) (X ∘ Sum.inr) q

def specPol {K : Type*} [CommRing K] (u : P → K) :=
  eval₂Hom (Int.castRingHom K) u

lemma eval_flatPol (q : MvPolynomial N (MvPolynomial P ℤ)) (u : P → ℂ) (x : N → ℂ) :
    aeval (Sum.elim u x) (flatPol q) = eval x (MvPolynomial.map (specPol u) q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    change aeval (Sum.elim u x) ((eval₂Hom _ _) (C a)) = _
    simp only [eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
      aeval_rename,Sum.elim_comp_inl,map_C,eval_C]
    rw [aeval_eq_eval,eval_map]
    rfl
  | add a b ha hb =>
    change aeval _ ((eval₂Hom _ _) (a+b)) = _
    simpa only [map_add,flatPol] using congrArg₂ (·+·) ha hb
  | mul_X a i ha =>
    change aeval _ ((eval₂Hom _ _) (a*X i)) = _
    simp only [map_mul,eval₂Hom_X',Function.comp_apply, aeval_X,Sum.elim_inr,map_X,eval_X]
    exact congrArg (· * x i) ha

/-- .                                                                             -/
def imageFamily (F : H → MvPolynomial (P ⊕ N) ℂ) (guard : MvPolynomial (P ⊕ N) ℂ)
    (g : J → MvPolynomial (P ⊕ N) ℂ) : Set (P ⊕ J → ℂ) :=
  {uy | ∃ x : N → ℂ, (∀ i, aeval (Sum.elim (uy ∘ Sum.inl) x) (F i) = 0) ∧
    aeval (Sum.elim (uy ∘ Sum.inl) x) guard ≠ 0 ∧
    ∀ i, uy (.inr i) = aeval (Sum.elim (uy ∘ Sum.inl) x) (g i)}

lemma defSet_imageFamily [Finite P] [Finite J] [Finite H] [Finite N]
    (F : H → MvPolynomial (P ⊕ N) ℂ) (guard : MvPolynomial (P ⊕ N) ℂ)
    (g : J → MvPolynomial (P ⊕ N) ℂ) : AC.DefSet (imageFamily F guard g) := by
  let emb : P ⊕ N → (P ⊕ J) ⊕ N := Sum.map Sum.inl id
  let fy (i:J) : MvPolynomial ((P ⊕ J) ⊕ N) ℂ := X (.inl (.inr i)) - rename emb (g i)
  let S : Set ((P ⊕ J) ⊕ N → ℂ) :=
    (⋂ i, {w | aeval w (rename emb (F i)) = 0}) ∩
    ({w | aeval w (rename emb guard) = 0}ᶜ ∩ ⋂ i, {w | aeval w (fy i) = 0})
  have hS : AC.DefSet S := (AC.defSet_iInter_fin _ (fun i => AC.defSet_poly_zero ..)).inter
    ((AC.defSet_poly_zero _).compl.inter (AC.defSet_iInter_fin _ (fun i => AC.defSet_poly_zero ..)))
  convert! hS.exists_ using 1
  ext z
  have he (x : N → ℂ) : Sum.elim z x ∘ emb = Sum.elim (z ∘ Sum.inl) x := by
    ext i; cases i <;> rfl
  simp [imageFamily, S,fy,aeval_rename,eval_rename,he,sub_eq_zero]

variable [Finite P] [Fintype J]

/-- .                                                                                   
                                                                           -/
theorem template_probe_relation {n : ℕ} (b : Block (Fin n) (MvPolynomial P ℤ))
    (g : J → MvPolynomial (Fin n) (MvPolynomial P ℤ)) (hn : n < Fintype.card J + b.k) :
    ∃ D, ∀ (K : Subfield ℂ) [Countable K] (u : P → K),
      ∃ q : MvPolynomial J ℂ, q ≠ 0 ∧ q.totalDegree ≤ D ∧
        ∀ x : Fin n → ℂ, (b.mapCoeff (specPol u)).ValidAt (aeval x).toRingHom →
          aeval (fun j => aeval x (MvPolynomial.map (specPol u) (g j))) q = 0 := by
  let S := imageFamily (flatPol ∘ b.eqn) (flatPol b.minor) (flatPol ∘ g)
  obtain ⟨D,hD⟩ := uniform_probe_relation S (defSet_imageFamily ..)
  refine ⟨D,fun K _ u => ?_⟩
  let w : P → ℂ := K.subtype ∘ u
  have hspec : (algebraMap K ℂ).comp (specPol u) = specPol w := by
    ext i <;> simp [w,specPol]
    rfl
  have ev (x : Fin n → ℂ) (f : MvPolynomial (Fin n) (MvPolynomial P ℤ)) :
      aeval (Sum.elim w x) (flatPol f) = aeval x (MvPolynomial.map (specPol u) f) := by
    rw [eval_flatPol,←hspec,←MvPolynomial.map_map,eval_map]
    rfl
  have hi (y : J → ℂ) : Sum.elim w y ∈ S ↔ ∃ x : Fin n → ℂ,
      (b.mapCoeff (specPol u)).ValidAt (aeval x).toRingHom ∧
      y = fun j => aeval x (MvPolynomial.map (specPol u) (g j)) := by
    simp only [S,imageFamily,Set.mem_ofPred_eq,Function.comp_apply,Sum.elim_comp_inl,Sum.elim_inr,
      ev, Block.ValidAt,Block.mapCoeff_minor,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,_root_.funext_iff, and_assoc]
    rfl
  obtain ⟨q,hq,hqD,hzero⟩ := hD w K (fun y hy => by
    obtain ⟨x,hv,he⟩ := (hi y).mp hy
    exact ⟨n,b.mapCoeff (specPol u),x,_,hn,hv,he⟩)
  exact ⟨q,hq,hqD,fun x hx => hzero _ ((hi _).mpr ⟨x,hx,rfl⟩)⟩

end Erdos1083.Strat
end
