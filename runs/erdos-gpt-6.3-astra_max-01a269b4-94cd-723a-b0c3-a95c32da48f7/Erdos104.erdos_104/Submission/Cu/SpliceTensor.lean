import Submission.Cu.SpliceGeo

/-! A differential criterion for linear disjointness, applied to the fields of the labels. -/

noncomputable section
namespace Erdos104.Cu.Splice
open scoped TensorProduct

variable {L : Type} [Field L] [CharZero L]

section
variable {F : Type} [Field F] [Algebra F L]

/-- Differentiation with respect to the parameter preserves the field of coefficients.
Use the commutator to check this against every derivation fixing the parameter. -/
private theorem over_der {D : Derivation ℚ L L} (hD : Kills F D) {y z : L} (hy : D y = 1)
    (hz : Over F y z) : Over F y (D z) := by
  intro E hE ey
  have he : Kills F ⁅E, D⁆ := by
    intro a
    rw [Derivation.commutator_apply, hD, hE, map_zero, map_zero, sub_zero]
  have e := hz ⁅E, D⁆ he (by
    rw [Derivation.commutator_apply, hy, ey, E.map_one_eq_zero, map_zero, sub_zero])
  rwa [Derivation.commutator_apply, hz E hE ey, map_zero, sub_zero] at e

variable [IsAlgClosed F]

/-- The common constants of derivations over an algebraically closed field are that field. -/
theorem fixed_mem {z : L} (h : ∀ D : Derivation ℚ L L, Kills F D → D z = 0) :
    ∃ a : F, algebraMap F L a = z := by
  let i := algebraMap F L
  let B := i.fieldRange
  have : IsAlgClosed B := IsAlgClosed.of_ringEquiv F B i.rangeRestrictFieldEquiv
  have hz : IsAlgebraic B z := (alg_iff_der B z).mpr fun D hd ↦
    h D fun c ↦ hd _ (RingHom.mem_fieldRange.mpr ⟨c, rfl⟩)
  have hm := mem_algebraicClosure_iff.mpr hz
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure B L), IntermediateField.mem_bot] at hm
  obtain ⟨a, rfl⟩ := hm
  exact RingHom.mem_fieldRange.mp a.2

private theorem over_const {D : Derivation ℚ L L} (hD : Kills F D) {y z : L}
    (hy : D y = 1) (hz : Over F y z) (hd : D z = 0) : ∃ a : F, algebraMap F L a = z := by
  apply fixed_mem
  intro E he
  have h : Kills F (E - E y • D) := by
    intro c
    rw [Derivation.sub_apply, Derivation.smul_apply, hD, he, smul_zero, sub_zero]
  have e := hz _ h (by
    rw [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hy, mul_one, sub_self])
  rwa [Derivation.sub_apply, Derivation.smul_apply, hd, smul_zero, sub_zero] at e

/-- In a minimal relation, normalize a coefficient to one and differentiate to get a
shorter relation. All normalized coefficients therefore belong to the ground field. -/
private theorem no_relation {D : Derivation ℚ L L} (hD : Kills F D) {y : L} (hy : D y = 1)
    {ι : Type} {u : ι → L} (hu : LinearIndependent F u) (du : ∀ i, D (u i) = 0)
    (s : Finset ι) (c : ι → L) (hc : ∀ i, Over F y (c i))
    (e : ∑ i ∈ s, c i * u i = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    intro i hi
    by_contra hn
    let r (j : ι) := c j / c i
    have hr (j) : Over F y (r j) := by
      intro E he ey
      rw [show r j = c j / c i from rfl, E.leibniz_div, hc j E he ey, hc i E he ey,
        smul_zero, smul_zero, sub_zero, smul_zero]
    have hri : r i = 1 := div_self hn
    have er : ∑ j ∈ s, r j * u j = 0 := by
      simp only [r, div_mul_eq_mul_div, ← Finset.sum_div, e, zero_div]
    have ed : ∑ j ∈ s.erase i, D (r j) * u j = 0 := by
      have h := congrArg D er
      simp only [map_sum, D.leibniz, du, mul_zero, zero_add, smul_eq_mul, map_zero] at h
      rw [← Finset.add_sum_erase _ _ hi, hri, D.map_one_eq_zero, mul_zero, zero_add] at h
      exact (Finset.sum_congr rfl (fun j _ ↦ mul_comm (D (r j)) (u j))).trans h
    have hd (j) (hj : j ∈ s) : D (r j) = 0 := by
      by_cases h : j = i
      · rw [h, hri, D.map_one_eq_zero]
      exact ih (s.erase i) (Finset.erase_ssubset hi) (fun j ↦ D (r j))
        (fun j ↦ over_der hD hy (hr j)) ed j (Finset.mem_erase.mpr ⟨h, hj⟩)
    have ha (j) : ∃ a : F, j ∈ s → algebraMap F L a = r j := by
      by_cases hj : j ∈ s
      · obtain ⟨a, ha⟩ := over_const hD hy (hr j) (hd j hj)
        exact ⟨a, fun _ ↦ ha⟩
      · exact ⟨0, fun h ↦ (hj h).elim⟩
    choose a ha using ha
    have ea : ∑ j ∈ s, a j • u j = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) er
      intro j hj
      rw [Algebra.smul_def, ha j hj]
    have hi' := ha i hi
    rw [linearIndependent_iff'.mp hu s a ea i hi, map_zero, hri] at hi'
    exact zero_ne_one hi'

variable {A B : Type} [Field A] [Field B] [Algebra F A] [Algebra F B]

/-- Injectivity in an arbitrary common overfield; in particular this works in formal
Laurent series as well as the original ambient field. -/
theorem tensor_injective {x y : L} (h : Apart F x y) (f : A →ₐ[F] L) (g : B →ₐ[F] L)
    (hf : ∀ a, Over F x (f a)) (hg : ∀ b, Over F y (g b))
    (φ : B ⊗[F] A →ₐ[F] L) (hφ : ∀ b a, φ (b ⊗ₜ[F] a) = g b * f a) :
    Function.Injective φ := by
  classical
  obtain ⟨D, hD, hx, hy⟩ := h
  let b := Module.Free.chooseBasis F A
  have hu : LinearIndependent F (f ∘ b) := b.linearIndependent.map' f.toLinearMap
    (LinearMap.ker_eq_bot_of_injective f.injective)
  rw [injective_iff_map_eq_zero]
  intro z hz
  let c := (b.baseChange B).repr z
  have hrepr : ∑ i ∈ c.support, (c i ⊗ₜ[F] b i) = z := by
    have hr := (b.baseChange B).linearCombination_repr z
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hr
    simpa only [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one] using hr
  have he : ∑ i ∈ c.support, g (c i) * (f ∘ b) i = 0 := by
    rw [← hrepr, map_sum] at hz
    simpa only [hφ, Function.comp_apply] using hz
  have hzero := no_relation hD hy hu (fun i ↦ hf (b i) D hD hx) c.support (g ∘ c)
    (fun i ↦ hg (c i)) he
  rw [← hrepr]
  apply Finset.sum_eq_zero
  intro i hi
  have hc : c i = 0 := g.injective ((hzero i hi).trans (map_zero g).symm)
  rw [hc, TensorProduct.zero_tmul]

end

variable {K : Type} [Field K]

/-- Relative algebraic closure of the field of a coordinate, viewed over k. -/
def acl (k : Subfield K) (x : K) : IntermediateField k K :=
  (algebraicClosure (Adj k {x}) K).toSubfield.toIntermediateField (fun c ↦
    mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (A := K)
      (⟨c, Subfield.subset_closure (.inl c.2)⟩ : Adj k {x})))

theorem mem_acl {k : Subfield K} {x z : K} : z ∈ acl k x ↔ Alg (Adj k {x}) z :=
  mem_algebraicClosure_iff

theorem self_mem_acl (k : Subfield K) (x : K) : x ∈ acl k x :=
  mem_acl.mpr (isAlgebraic_algebraMap (A := K)
    (⟨x, Subfield.subset_closure (.inr rfl)⟩ : Adj k {x}))

open Cardinal in
theorem countable_acl (k : Subfield K) [Countable k] (x : K) : Countable (acl k x) := by
  have hk : (k : Set K).Countable := Set.countable_coe_iff.mp (by infer_instance)
  have : Countable (Adj k {x}) := mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (le_aleph0_iff_set_countable.mpr (hk.union (Set.countable_singleton x))) le_rfl))
  exact mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max (Adj k {x})
    (algebraicClosure (Adj k {x}) K)).trans (max_le mk_le_aleph0 le_rfl))

/-- We put the field of the moving coordinate on the left in the tensor product. -/
abbrev Joint (k : Subfield K) (x y : K) := (acl k y) ⊗[k] (acl k x)

theorem countable_joint (k : Subfield K) [Countable k] (x y : K) : Countable (Joint k x y) := by
  have := countable_acl k x
  have := countable_acl k y
  let t (p : acl k y × acl k x) := p.1 ⊗ₜ[k] p.2
  let s (l : List (acl k y × acl k x)) := (l.map t).sum
  suffices Function.Surjective s from this.countable
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨[], rfl⟩
  | tmul a b => exact ⟨[(a,b)], by simp [s, t]⟩
  | add _ _ h h' =>
    obtain ⟨l, rfl⟩ := h
    obtain ⟨m, rfl⟩ := h'
    exact ⟨l ++ m, by simp [s]⟩

section
variable {k : Subfield K} {S : Type} [CommRing S] [Algebra k S]

def pair (x y : K) (f g : K →ₐ[k] S) : Joint k x y →ₐ[k] S :=
  Algebra.TensorProduct.lift (g.comp (acl k y).val) (f.comp (acl k x).val)
    (fun _ _ ↦ Commute.all _ _)

theorem pair_tmul {x y : K} (f g : K →ₐ[k] S) (b : acl k y) (a : acl k x) :
    pair x y f g (b ⊗ₜ[k] a) = g b * f a :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

variable [IsAlgClosed k] [Algebra k L]

theorem pair_injective {x y : K} {f g : K →ₐ[k] L} (h : Apart k (f x) (g y)) :
    Function.Injective (pair x y f g) :=
  tensor_injective h (f.comp (acl k x).val) (g.comp (acl k y).val)
    (fun a ↦ map_over f (mem_acl.mp a.2)) (fun b ↦ map_over g (mem_acl.mp b.2))
    _ (pair_tmul f g)

end
end Erdos104.Cu.Splice
