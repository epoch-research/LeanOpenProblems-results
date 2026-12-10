import Submission.PlaceSplit

/-! # Simultaneous ordinary factorization of an exceptional polynomial

The polynomial-valued germ retains a whole polynomial identity, rather than
one identity at each individual value of its argument. Thus the punctured
neighborhood on which the factorization holds is independent of that argument.
-/
noncomputable section
open Filter Polynomial TauCeti
open scoped Topology
namespace Erdos104.PlaceSplit
open PlaceShift

private def post {α β γ : Type*} [CommRing β] [CommRing γ] (l : Filter α) (f : β →+* γ) :
    l.Germ β →+* l.Germ γ where
  toFun := Germ.map f
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_zero f)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_one f)
  map_add' a b := Germ.inductionOn₂ a b (fun a b => Germ.coe_eq.mpr (Eventually.of_forall fun t => f.map_add (a t) (b t)))
  map_mul' a b := Germ.inductionOn₂ a b (fun a b => Germ.coe_eq.mpr (Eventually.of_forall fun t => f.map_mul (a t) (b t)))

variable {F : Type*} [Field F] [Algebra ℂ F] {w : Place ℂ F} (m : Model w)
private abbrev G := Germ (𝓝[≠] (0:ℂ)) ℂ[X]

def Model.polyMap : F[X] →+* G := eval₂RingHom ((post _ (C:ℂ→+*ℂ[X])).comp m.hom) (Germ.const X)

def Model.polyRep (p : F[X]) (t : ℂ) : ℂ[X] :=
  ∑ i ∈ p.support, C (m.rep (p.coeff i) t) * X^i

lemma Model.polyMap_C (a : F) : m.polyMap (C a) = Germ.ofFun (fun t => C (m.rep a t)) := by
  simp only [Model.polyMap,coe_eval₂RingHom,eval₂_C,RingHom.comp_apply,m.rel]
  rfl
lemma Model.polyMap_X : m.polyMap X = Germ.const X := by simp [Model.polyMap]

lemma Model.polyMap_repr (p : F[X]) : m.polyMap p = Germ.ofFun (m.polyRep p) := by
  classical
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  simp only [map_sum,map_mul,map_pow,m.polyMap_X,m.polyMap_C]
  change ∑ i ∈ p.support, (Germ.coeRingHom (𝓝[≠] (0:ℂ))) (fun z => C (m.rep (p.coeff i) z)*X^i) = _
  rw [←map_sum]
  exact Germ.coe_eq.mpr <| Eventually.of_forall fun z => by
    simp [Model.polyRep]

private lemma prod_repr (r : Multiset F) :
    (r.map (fun a => (Germ.const X : G) - Germ.ofFun (fun t => C (m.rep a t)))).prod =
      Germ.ofFun (fun t => (r.map (fun a => X - C (m.rep a t))).prod) := by
  induction r using Multiset.induction with
  | empty => simp; rfl
  | cons a r ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,ih]; rfl

lemma Model.factorization (p : F[X]) (hp : p.Splits) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), m.polyRep p t = C (m.rep p.leadingCoeff t) *
      (p.roots.map (fun r => X - C (m.rep r t))).prod := by
  apply Germ.coe_eq.mp
  rw [←m.polyMap_repr]
  conv_lhs => rw [hp.eq_prod_roots]
  rw [map_mul,m.polyMap_C,map_multiset_prod,Multiset.map_map]
  simp only [Function.comp_def,map_sub,m.polyMap_X,m.polyMap_C]
  rw [prod_repr]; rfl

/-- No extraneous exceptional root appears in any fiber, simultaneously over arbitrarily
many subsequently varying arguments. -/
lemma Model.all_roots (p : F[X]) (hp : p.Splits) (hn : p ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ a : ℂ, (m.polyRep p t).eval a = 0 ↔
      ∃ r ∈ p.roots, a = m.rep r t := by
  have h : ∀ᶠ t in 𝓝[≠] (0:ℂ), m.rep p.leadingCoeff t ≠ 0 := by
    rcases (m.mero p.leadingCoeff).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have ht := meromorphicOrderAt_eq_top_iff.mpr h
      simp [m.ord (leadingCoeff_ne_zero.mpr hn)] at ht
    · exact h
  filter_upwards [m.factorization p hp, h] with t ht h0 a
  rw [ht,eval_mul,eval_C,mul_eq_zero,or_iff_right h0,eval_multiset_prod,Multiset.map_map]
  simp [sub_eq_zero]

lemma Model.polyRep_coeff (p : F[X]) (i : ℕ) :
    (fun t : ℂ => (m.polyRep p t).coeff i) =ᶠ[𝓝[≠] 0] m.rep (p.coeff i) := by
  classical
  have hz : m.rep 0 =ᶠ[𝓝[≠] 0] (0 : ℂ→ℂ) := Germ.coe_eq.mp ((m.rel 0).symm.trans m.hom.map_zero)
  filter_upwards [hz] with t ht
  simp only [Model.polyRep,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  by_cases hi : i ∈ p.support
  · simp [hi]
  · simp [hi,notMem_support_iff.mp hi,ht]

/-- The list can include repeated roots, but its size is bounded by the degree and
it already works at every ordinary time in a punctured neighborhood. -/
theorem splitting_model {K : Type*} [Field K] [Algebra ℂ K] (hK : IsFunctionField ℂ K)
    (v : Place ℂ K) (P : K[X]) (hn : P ≠ 0) :
    ∃ (w : Place ℂ P.SplittingField) (e : ℤ) (τ : P.SplittingField) (m : Model w)
      (roots : Multiset P.SplittingField),
      0 < e ∧ (∀ x : K, w.ord (algebraMap K P.SplittingField x) = e * v.ord x) ∧
      w.ord τ = 1 ∧ m.hom τ = Germ.ofFun id ∧ roots.card = P.natDegree ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ), m.polyRep (P.map (algebraMap K P.SplittingField)) t =
        C (m.rep (algebraMap K P.SplittingField P.leadingCoeff) t) *
          (roots.map (fun a => X - C (m.rep a t))).prod) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ a : ℂ, (m.polyRep (P.map (algebraMap K P.SplittingField)) t).eval a = 0 ↔
        ∃ r ∈ roots, a = m.rep r t) := by
  obtain ⟨w,e,τ,m,he,hord,ht,hm⟩ := splitting_place hK v P
  have hs := SplittingField.splits P
  refine ⟨w,e,τ,m,_,he,hord,ht,hm,?_,?_,m.all_roots _ hs (map_ne_zero hn)⟩
  · rw [hs.natDegree_eq_card_roots.symm, natDegree_map]
  · simpa only [leadingCoeff_map_of_injective (algebraMap K P.SplittingField).injective P] using m.factorization _ hs

end Erdos104.PlaceSplit
