import FormalConjecturesUtil

/-!
# Affine coordinate ideals and extension of the coefficient field

Coefficient extraction with respect to a field basis gives an elementary description
of extended polynomial ideals and all of their total-degree slices.
-/
noncomputable section
open MvPolynomial Module Finset
namespace Erdos1083.BaseChange
variable {k E σ : Type*} [Field k] [Field E] [Algebra k E]
abbrev newCoeffs (E : Type*) [Field E] [Algebra k E] := MvPolynomial.map (σ := σ) (algebraMap k E)

/-- Apply a scalar-linear functional to all coefficients. -/
def part (l : E →ₗ[k] k) : MvPolynomial σ E →ₗ[k] MvPolynomial σ k :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap.comp <|
    (Finsupp.mapRange.linearMap l).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] lemma coeff_part (l : E →ₗ[k] k) (p : MvPolynomial σ E) (m : σ →₀ ℕ) :
    (part l p).coeff m = l (p.coeff m) := rfl

lemma part_deg_le (l : E →ₗ[k] k) (p : MvPolynomial σ E) : (part l p).totalDegree ≤ p.totalDegree := by
  apply (mem_restrictTotalDegree _ _ _).mp
  intro m hm; apply le_totalDegree
  change m ∈ (part l p).support at hm
  rw [MvPolynomial.mem_support_iff] at hm ⊢; contrapose! hm; simp [hm]

lemma part_mul_map (l : E →ₗ[k] k) (p : MvPolynomial σ E) (q : MvPolynomial σ k) :
    part l (p * newCoeffs E q) = part l p * q := by
  classical
  ext m
  simp only [coeff_part, coeff_mul, map_sum, newCoeffs, coeff_map]
  apply Finset.sum_congr rfl
  intro ab _
  rw [mul_comm _ (algebraMap k E _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma part_smul_map (l : E →ₗ[k] k) (c : E) (q : MvPolynomial σ k) :
    part l (c • newCoeffs E q) = l c • q := by
  ext m
  simp only [coeff_part, coeff_smul, newCoeffs, coeff_map, smul_eq_mul]
  rw [mul_comm _ (algebraMap k E _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

def coeffIndices {ι : Type*} (b : Basis ι k E) (p : MvPolynomial σ E) : Finset ι := by
  classical
  exact p.support.biUnion fun m => (b.repr (p.coeff m)).support

lemma decompose {ι : Type*} (b : Basis ι k E) (p : MvPolynomial σ E) :
    (∑ i ∈ coeffIndices b p, b i • newCoeffs E (part (b.coord i) p)) = p := by
  classical
  ext m
  simp only [coeff_sum, coeff_smul, newCoeffs, coeff_map, coeff_part, smul_eq_mul]
  have hsum := b.linearCombination_repr (p.coeff m)
  change ∑ i ∈ (b.repr (p.coeff m)).support, b.repr (p.coeff m) i • b i = _ at hsum
  rw [← hsum]
  conv_lhs => rw [hsum]
  symm; apply Finset.sum_subset_zero_on_sdiff
  · intro i hi
    by_cases hm : m∈p.support
    · unfold coeffIndices; exact Finset.mem_biUnion.mpr ⟨m,hm,hi⟩
    · simp_all
  · intro i hi
    have h0 : b.repr (p.coeff m) i = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hi).2
    simp [Basis.coord_apply,h0]
  · intro i _; simp [Algebra.smul_def, Basis.coord_apply, mul_comm]

variable {I : Ideal (MvPolynomial σ k)}

theorem part_mem_of_mem_map (l : E →ₗ[k] k) {p : MvPolynomial σ E}
    (hp : p ∈ I.map (newCoeffs E)) : part l p ∈ I := by
  classical
  unfold Ideal.map Ideal.span at hp
  obtain ⟨u,s,hs,-,hu⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hp
  rw [← hu, map_sum]
  apply I.sum_mem
  intro v hv; obtain ⟨a,ha,rfl⟩ := hs hv
  change part l (u _ * newCoeffs E a) ∈ I
  rw [part_mul_map]; exact I.mul_mem_left _ ha

theorem mem_map_iff_parts {ι : Type*} (b : Basis ι k E) {p : MvPolynomial σ E} :
    p ∈ I.map (newCoeffs E) ↔ ∀ i, part (b.coord i) p ∈ I := by
  constructor
  · intro h i; exact part_mem_of_mem_map _ h
  · intro h
    rw [← decompose b p]; apply Ideal.sum_mem
    intro i _; rw [← C_mul']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h i))


private theorem part_monomial (l : E →ₗ[k] k) (m : σ →₀ ℕ) (z : E) :
    part l (monomial m z) = monomial m (l z) := by
  classical
  ext j; by_cases h : m = j <;> simp [coeff_monomial, h]

/-- Taking a coefficient component commutes with evaluation at a base-field point. -/
theorem eval_part (l : E →ₗ[k] k) (p : MvPolynomial σ E) (x : σ → k) :
    aeval x (part l p) = l (aeval (R := E) (algebraMap k E ∘ x) p) := by
  classical
  rw [p.as_sum, map_sum, map_sum, map_sum, map_sum]
  apply sum_congr rfl; intro m _
  simp only [part_monomial, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    Function.comp_apply, Finsupp.prod, ← map_pow, ← map_prod]
  rw [mul_comm _ (algebraMap _ _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- The extension of a vanishing ideal is still the vanishing ideal of the *same
base-field points*, now viewed in the larger affine space. Holds for arbitrary fields. -/
theorem extension_vanishingIdeal (Y : Set (σ → k)) :
    (vanishingIdeal k Y).map (newCoeffs E) =
    vanishingIdeal E ((fun x : σ → k => algebraMap k E ∘ x) '' Y) := by
  classical
  let b := Module.Free.chooseBasis k E
  ext p
  rw [mem_map_iff_parts b, mem_vanishingIdeal_iff]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    apply b.repr.injective; ext i
    have hxi := h i x hx
    rw [eval_part] at hxi
    simpa only [Basis.coord_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] using hxi
  · intro h i x hx
    rw [eval_part, h _ ⟨_,hx,rfl⟩, map_zero]

/-- A polynomial prime over an algebraically closed field remains prime after an
arbitrary extension of that field. -/
theorem extension_prime [Finite σ] [IsAlgClosed k] (I : Ideal (MvPolynomial σ k)) [I.IsPrime] :
    (I.map (newCoeffs E)).IsPrime := by
  classical
  let b := Module.Free.chooseBasis k E
  have he : I.map (newCoeffs E) = vanishingIdeal E
      ((fun x : σ → k => algebraMap k E ∘ x) '' zeroLocus k I) := by
    simpa only [IsPrime.vanishingIdeal_zeroLocus] using extension_vanishingIdeal (E := E) (zeroLocus k I)
  have exists_pt {p : MvPolynomial σ k} (hp : p ∉ I) : ∃ x ∈ zeroLocus k I, aeval x p ≠ 0 := by
    by_contra! h
    exact hp (by simpa using (show p ∈ vanishingIdeal k (zeroLocus k I) from h))
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨x,hx,_⟩ := exists_pt (p := 1) (Ideal.IsPrime.one_notMem (inferInstance : I.IsPrime))
    have h1 :_ := (h ▸ Submodule.mem_top : (1 : MvPolynomial σ E) ∈ I.map (newCoeffs E))
    rw [he] at h1
    simpa using h1 _ ⟨x,hx,rfl⟩
  · intro p q hpq
    by_contra! h
    obtain ⟨i, hi⟩ := not_forall.mp (h.1 ∘ (mem_map_iff_parts b).mpr)
    obtain ⟨j, hj⟩ := not_forall.mp (h.2 ∘ (mem_map_iff_parts b).mpr)
    have hn : part (b.coord i) p * part (b.coord j) q ∉ I := fun h =>
      ((Ideal.IsPrime.mul_mem_iff_mem_or_mem (inferInstance : I.IsPrime)).mp h).elim hi hj
    obtain ⟨x,hx,hxv⟩ := exists_pt hn
    rw [map_mul, eval_part, eval_part] at hxv
    rw [he] at hpq
    have hz := hpq _ ⟨x,hx,rfl⟩
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with hz|hz <;> simp_all


private abbrev cls {r : Type*} [Field r] (P : Ideal (MvPolynomial σ r)) := Ideal.Quotient.mkₐ r P

/-- Linear independence of polynomial classes modulo `I` is preserved after any
field extension. -/
theorem independent_on_extension {α : Type*} [Fintype α] (q : α → MvPolynomial σ k)
    (h : LinearIndependent k (fun j => cls I (q j))) :
    LinearIndependent E (fun j => cls (I.map (newCoeffs E)) (newCoeffs E (q j))) := by
  classical
  let b := Module.Free.chooseBasis k E
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let n := ∑ j, c j • newCoeffs E (q j)
  have h0 : n ∈ I.map (newCoeffs E) := (Ideal.Quotient.eq_zero_iff_mem).mp (by
    change cls _ n = 0; simpa only [n, map_sum, map_smul] using hc)
  have hi (i) : ∑ j, (b.coord i) (c j) • cls I (q j) = 0 := by
    have H := (Ideal.Quotient.eq_zero_iff_mem).mpr (part_mem_of_mem_map (b.coord i) h0)
    change cls I (part (b.coord i) n) = _ at H
    simpa only [n, map_sum, part_smul_map, map_smul] using H
  exact b.repr.injective <| Finsupp.ext fun i => (Fintype.linearIndependent_iff.mp h _ (hi i) j).trans (by simp)

abbrev filt {r : Type*} [Field r] (P : Ideal (MvPolynomial σ r)) (D : ℕ) :=
  (restrictTotalDegree σ r D).map (cls P).toLinearMap

theorem mapInFilt (D : ℕ) {p : MvPolynomial σ k} (hp : p ∈ restrictTotalDegree σ k D) :
    newCoeffs E p ∈ restrictTotalDegree σ E D := by
  intro m hm; apply hp
  contrapose! hm
  change m ∉ p.support at hm
  change m ∉ (newCoeffs E p).support
  rw [MvPolynomial.notMem_support_iff, newCoeffs, coeff_map, MvPolynomial.notMem_support_iff.mp hm, map_zero]

set_option maxHeartbeats 1000000 in
/-- Exact invariance of every affine Hilbert function under extending the ground field.
No assumption that `I` is radical, let alone prime, is used. -/
theorem finrank_filt_extension [Finite σ] (I : Ideal (MvPolynomial σ k)) (D : ℕ) :
    finrank E (filt (I.map (newCoeffs E)) D) = finrank k (filt I D) := by
  classical
  let b := Module.finBasis k (filt I D)
  let n := finrank k (filt I D)
  let T := I.map (newCoeffs E)
  have hq (i : Fin n) : ∃ q ∈ restrictTotalDegree σ k D, cls I q = (b i).val := (b i).prop
  choose q hq hqeq using hq
  have hqind : LinearIndependent k (fun i => cls I (q i)) := by
    simp_rw [hqeq]; exact b.linearIndependent.map' (filt I D).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let G (i : Fin n) : filt T D := ⟨cls T (newCoeffs E (q i)), _, mapInFilt D (hq i), rfl⟩
  have hGi : LinearIndependent E G := LinearIndependent.of_comp (filt T D).subtype (independent_on_extension (E := E) q hqind)
  have hGs : ⊤ ≤ Submodule.span E (Set.range G) := by
    let Q := Ideal.quotientMapₐ T (MvPolynomial.mapAlgHom (Algebra.ofId k E)) (fun _ h ↦ Ideal.mem_map_of_mem _ h)
    have hcls (p : MvPolynomial σ k) : Q (cls I p) = cls T (newCoeffs E p) := rfl
    have hqQ (i : Fin n) : Q (b i).val = (G i).val := by rw [← hqeq]; rfl
    have hpQ {p : MvPolynomial σ k} (hp : p ∈ restrictTotalDegree σ k D) :
        ∃ a : Fin n → E, ∑ i, a i • (G i).val = cls T (newCoeffs E p) := by
      let v : filt I D := ⟨cls I p, _, hp, rfl⟩
      use fun i => algebraMap k E ((b.repr v) i)
      have htmp := congrArg Q (congrArg Subtype.val (b.sum_repr v))
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, hqQ, v,
        hcls, algebraMap_smul] using htmp
    intro v hv
    obtain ⟨p,hp,heq⟩ := v.property
    change cls T p = v.val at heq
    let a := Module.Free.chooseBasis k E
    have hm (j) : part (a.coord j) p ∈ restrictTotalDegree σ k D :=
      (mem_restrictTotalDegree ..).mpr ((part_deg_le _ p).trans ((mem_restrictTotalDegree ..).mp hp))
    choose c hc using fun j => hpQ (hm j)
    apply (Submodule.mem_span_range_iff_exists_fun E).mpr
    use fun i => ∑ j ∈ coeffIndices a p, a j * c j i
    apply Subtype.ext
    rw [← heq]
    conv_rhs => rw [← decompose a p, map_sum]
    simp only [map_smul, ← hc, Finset.smul_sum, smul_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_smul]; exact Finset.sum_comm
  exact (Module.finrank_eq_card_basis (Basis.mk hGi hGs)).trans (Fintype.card_fin n)

end Erdos1083.BaseChange
