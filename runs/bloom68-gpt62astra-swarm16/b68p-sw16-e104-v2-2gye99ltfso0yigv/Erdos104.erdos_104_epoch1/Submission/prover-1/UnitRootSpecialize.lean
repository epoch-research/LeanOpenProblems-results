import Submission.RootSpecialization
open Polynomial
namespace Erdos104.UnitRootSpecialize
noncomputable section
variable {k R L K ι : Type*} [Field k] [CommRing R] [Algebra k R]
variable [Field L] [Algebra k L] [Field K] [Algebra k K] [IsAlgClosed K]
section Normalize
variable {S : Type*} [CommRing S] 
def normalize (p : S[X]) (h : IsUnit p.leadingCoeff) : S[X] := C (↑h.unit⁻¹:S)*p
lemma monic_normalize (p : S[X]) (h : IsUnit p.leadingCoeff) : (normalize p h).Monic := by
  change (C (↑h.unit⁻¹:S)*p).leadingCoeff = 1
  rw [leadingCoeff_C_mul_of_isUnit h.unit⁻¹.isUnit]; exact h.unit.inv_mul
lemma eval_normalize {M : Type*} [CommRing M] (φ : S →+* M) (p : S[X]) (h : IsUnit p.leadingCoeff) (z : M) :
    (normalize p h).eval₂ φ z = 0 ↔ p.eval₂ φ z = 0 := by
  simp only [normalize,eval₂_mul,eval₂_C]
  exact (h.unit⁻¹.isUnit.map φ).mul_right_eq_zero
lemma isUnit_of_root (p : S[X]) (hc : IsUnit (p.coeff 0)) {z : S} (hz : p.eval z = 0) : IsUnit z := by
  have e := congrArg (Polynomial.eval z) p.X_mul_divX_add
  rw [eval_add,eval_mul,eval_X,eval_C,hz] at e
  apply isUnit_of_mul_isUnit_left (y := p.divX.eval z)
  rw [eq_neg_of_add_eq_zero_left e]; exact hc.neg
end Normalize
theorem exists_units (gen : R →ₐ[k] L) (inj : Function.Injective gen) (sp : R →ₐ[k] K)
    (p : ι → R[X]) (hs : ∀ i, ((p i).map gen.toRingHom).Splits)
    (lead : ∀ i, sp (p i).leadingCoeff ≠ 0) (cnst : ∀ i, sp ((p i).coeff 0) ≠ 0)
    (x : ι → K) (hx : ∀ i, (p i).eval₂ sp.toRingHom (x i) = 0) :
    ∃ A : Subalgebra k L, ∃ g : A →ₐ[k] K, ∃ j : R →ₐ[k] A,
      A.val.comp j = gen ∧ g.comp j = sp ∧ ∃ t : ι → Aˣ,
        (∀ i, (p i).eval₂ j.toRingHom (t i) = 0) ∧ ∀ i, g (t i) = x i := by
  classical
  let I := RingHom.ker sp.toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  let M := I.primeCompl
  let S := Localization M
  have hn {y : R} (h : y ∈ M) : sp y ≠ 0 := h
  have hgen (y : M) : IsUnit (gen y) := isUnit_iff_ne_zero.mpr fun h ↦ hn y.2 (by rw [inj (h.trans gen.map_zero.symm), map_zero])
  have hsp (y : M) : IsUnit (sp y) := isUnit_iff_ne_zero.mpr (hn y.2)
  let e : S →+* L := IsLocalization.lift (g := gen.toRingHom) hgen
  let σ : S →+* K := IsLocalization.lift (g := sp.toRingHom) hsp
  have eact (r : R) : e (algebraMap R S r) = gen r := IsLocalization.lift_eq ..
  have σact (r : R) : σ (algebraMap R S r) = sp r := IsLocalization.lift_eq ..
  have hinj : Function.Injective e := (IsLocalization.lift_injective_iff hgen).mpr <| by
    intro r s
    exact ⟨fun H ↦ (eact r).symm.trans ((congrArg e H).trans (eact s)), fun H ↦ congrArg _ (inj H)⟩
  let : Algebra S L := e.toAlgebra
  have : FaithfulSMul S L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let T := integralClosure S L
  obtain ⟨φ,hφ,hh⟩ := RootSpecialization.exists_specialization σ L
  have φact (s : S) : φ (algebraMap S T s) = σ s := DFunLike.congr_fun hφ s
  have gcomp : e.comp (algebraMap R S) = gen.toRingHom := RingHom.ext eact
  have scomp : σ.comp (algebraMap R S) = sp.toRingHom := RingHom.ext σact
  let p₀ := fun i ↦ (p i).map (algebraMap R S)
  have hinj₀ : Function.Injective (algebraMap R S) := fun x y H ↦ inj ((eact x).symm.trans ((congrArg e H).trans (eact y)))
  have hm i : IsUnit (p₀ i).leadingCoeff := by
    rw [show p₀ i = _ from rfl, leadingCoeff_map_of_injective hinj₀]
    exact IsLocalization.map_units S (⟨_,lead i⟩ : M)
  have hc i : IsUnit ((p₀ i).coeff 0) := by
    rw [show p₀ i = _ from rfl,coeff_map]; exact IsLocalization.map_units S (⟨_,cnst i⟩ : M)
  let P := fun i ↦ normalize (p₀ i) (hm i)
  have hpL i : ((P i).map e).Splits := by
    change (Polynomial.map e (C _ * (p i).map (algebraMap R S))).Splits
    rw [Polynomial.map_mul,Polynomial.map_C,map_map,gcomp]
    exact Polynomial.Splits.mul (by simp) (hs i)
  have hpK i : x i ∈ ((P i).map σ).roots := by
    refine (mem_roots ((monic_normalize _ _).map σ).ne_zero).mpr ?_
    rw [Polynomial.IsRoot.def,eval_map]
    apply (eval_normalize σ _ _ _).mpr
    change (Polynomial.map _ (p i)).eval₂ σ (x i) = 0
    rw [eval₂_map,scomp]; exact hx i
  have choose_root (i : ι) : ∃ t : T, (p₀ i).eval₂ (algebraMap S T) t = 0 ∧ φ t = x i := by
    obtain ⟨t,ht,ht'⟩ := Multiset.mem_map.mp ((hh (P i) (monic_normalize ..) (hpL i)) ▸ hpK i)
    refine ⟨t,?_,ht'⟩
    apply (eval_normalize _ _ _ _).mp
    simpa only [Polynomial.IsRoot.def, eval_map] using (mem_roots'.mp ht).2
  choose ts ht hts using choose_root
  have units (i : ι) : IsUnit (ts i) := by
    apply isUnit_of_root ((p₀ i).map (algebraMap S T))
    · rw [coeff_map]; exact (hc i).map _
    · simpa only [eval_map] using ht i
  let A : Subalgebra k L := { T.toSubring with
    algebraMap_mem' := fun c ↦ by
      have hmem := T.algebraMap_mem (algebraMap R S (algebraMap k R c))
      change e (algebraMap R S (algebraMap k R c)) ∈ T at hmem
      rw [eact,gen.commutes] at hmem; exact hmem }
  let g : A →ₐ[k] K := { φ with
    commutes' := fun c ↦ by
      have he := φact (algebraMap R S (algebraMap k R c))
      rw [σact,sp.commutes] at he
      have et : (algebraMap k A c : A) = (algebraMap S T (algebraMap R S (algebraMap k R c)) : T) := Subtype.ext ((eact _).trans (gen.commutes c)).symm
      exact (congrArg φ et).trans he }
  let j : R →ₐ[k] A := gen.codRestrict A (fun r ↦ by
    change gen r ∈ T; rw [← eact]; exact T.algebraMap_mem _)
  have hj : A.val.comp j = gen := rfl
  have hjr (r : R) : (j r : A) = (algebraMap S T (algebraMap R S r) : T) := Subtype.ext (eact r).symm
  have hjg : g.comp j = sp := AlgHom.ext (fun r ↦ (congrArg g (hjr r)).trans ((φact _).trans (σact r)))
  refine ⟨A,g,j,hj,hjg,fun i ↦ (units i).unit,fun i ↦ ?_,fun i ↦ ?_⟩
  · change (p i).eval₂ j.toRingHom ((units i).unit : T) = 0
    rw [(units i).unit_spec]
    have hc' : (algebraMap S T).comp (algebraMap R S) = j.toRingHom := RingHom.ext fun r ↦ (hjr r).symm
    simpa only [p₀,eval₂_map,hc'] using ht i
  · change φ ((units i).unit : T) = x i
    rw [(units i).unit_spec]; exact hts i
end
end Erdos104.UnitRootSpecialize
