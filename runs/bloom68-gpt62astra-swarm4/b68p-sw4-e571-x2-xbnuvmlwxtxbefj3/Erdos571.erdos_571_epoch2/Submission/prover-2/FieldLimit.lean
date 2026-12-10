import FormalConjecturesUtil

/-! A direct field compactness transfer for algebraic constructions of sparse graphs. -/

open Filter Function

noncomputable section

namespace Erdos571

/-- An always uncountable indexing type for branches of successively larger finite trees. -/
abbrev Branch := Set ℕ
abbrev Prefix (n : ℕ) := Set (Fin n)

def truncate (n : ℕ) (x : Branch) : Prefix n := Fin.val ⁻¹' x

instance : Uncountable Branch := uncountable_iff_forall_not_surjective.mpr cantor_surjective

lemma eventually_truncate_ne {x y : Branch} (h : x ≠ y) :
    ∀ᶠ n in atTop, truncate n x ≠ truncate n y := by
  have hx : ∃ m, ¬ (m ∈ x ↔ m ∈ y) := not_forall.mp (fun he ↦ h (Set.ext he))
  obtain ⟨m, hm⟩ := hx
  filter_upwards [eventually_gt_atTop m] with n hn he
  exact hm ((Set.ext_iff.mp he) (⟨m, hn⟩ : Fin n))

variable (k : Type) [Field k] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Algebra k (F n)]

/-- Field quotient of a product of fields in which pointwise polynomial equations and
inequations that hold eventually for a nonprincipal ultrafilter are preserved. -/
structure FieldLimit where
  K : Type
  instField : Field K
  instAlgebra : Algebra k K
  proj : (∀ n, F n) →ₐ[k] K
  onto : Surjective proj
  kills : ∀ f : ∀ n, F n, (∀ᶠ n in hyperfilter ℕ, f n = 0) → proj f = 0

attribute [instance] FieldLimit.instField FieldLimit.instAlgebra

namespace FieldLimit

/-- Existence using the maximal ideal theorem. -/
theorem nonempty : Nonempty (FieldLimit k F) := by
  classical
  let I : Ideal (∀ n, F n) :=
    { carrier := {f | ∀ᶠ n in hyperfilter ℕ, f n = 0}
      zero_mem' := Eventually.of_forall fun _ ↦ rfl
      add_mem' := by
        intro f g hf hg
        filter_upwards [hf, hg] with n hn hn'
        simp [hn, hn']
      smul_mem' := by
        intro f g hg
        filter_upwards [hg] with n hn
        simp [hn] }
  have hI : I ≠ ⊤ := by
    apply (Ideal.ne_top_iff_one I).mpr
    intro h
    have : ∀ᶠ n in hyperfilter ℕ, (1 : F n) = 0 := h
    obtain ⟨_, e⟩ := this.exists
    exact one_ne_zero e
  obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hI
  letI : M.IsMaximal := hM
  letI : Field ((∀ n, F n) ⧸ M) := Ideal.Quotient.field M
  refine ⟨⟨_, _, _, Ideal.Quotient.mkₐ k M, Ideal.Quotient.mk_surjective, ?_⟩⟩
  exact fun f hf ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hIM hf)

variable {k F}
variable (L : FieldLimit k F)

theorem proj_eq {f g : ∀ n, F n} (h : ∀ᶠ n in hyperfilter ℕ, f n = g n) : L.proj f = L.proj g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact L.kills _ (h.mono fun n hn ↦ sub_eq_zero.mpr hn)

theorem proj_ne {f g : ∀ n, F n} (h : ∀ᶠ n in hyperfilter ℕ, f n ≠ g n) : L.proj f ≠ L.proj g := by
  have hi := L.proj_eq (f := (f-g)⁻¹ * (f-g)) (g := 1) <|
    h.mono fun n hn ↦ inv_mul_cancel₀ (sub_ne_zero.mpr hn)
  intro he
  simpa [he] using hi

theorem proj_ne_tuple {D : Type*} [Finite D] {f g : ∀ n, D → F n}
    (h : ∀ᶠ n in hyperfilter ℕ, f n ≠ g n) :
    (fun i ↦ L.proj (fun n ↦ f n i)) ≠ fun i ↦ L.proj (fun n ↦ g n i) := by
  have h' := h.mono fun n hn ↦ not_forall.mp (mt funext hn)
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp h'
  exact fun he ↦ L.proj_ne hi (congrFun he i)

theorem uncountable (e : ∀ n, Prefix n ↪ F n) : Uncountable L.K := by
  let f : Branch → L.K := fun x ↦ L.proj (fun n ↦ e n (truncate n x))
  suffices Injective f from this.uncountable
  intro a b
  contrapose!
  intro hab
  exact L.proj_ne ((eventually_truncate_ne hab).filter_mono Nat.hyperfilter_le_atTop |>.mono
      fun n hn ↦ (e n).injective.ne hn)

/-- Polynomial identities hold in the field limit when they hold at each stage. -/
theorem proj_aeval {σ : Type*} (p : MvPolynomial σ k) (x : σ → ∀ n, F n) :
    L.proj (fun n ↦ MvPolynomial.aeval (fun j ↦ x j n) p) =
    MvPolynomial.aeval (fun j ↦ L.proj (x j)) p := by
  rw [← MvPolynomial.comp_aeval_apply]
  congr
  ext n
  exact (MvPolynomial.comp_aeval_apply _ (Pi.evalAlgHom k F n) p).symm

end FieldLimit

/-- An uncountable field over a countable base has room for generic coefficients with any
countable index set. -/
lemma exists_generic_family {k L C : Type} [Field k] [Field L] [Algebra k L]
    [Countable k] [Uncountable L] [Countable C] :
    ∃ c : C → L, AlgebraicIndependent k c := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  have hinf : Infinite s := by
    classical
    by_contra! hf
    letI : Finite s := hf
    have halg := hs.isAlgebraic
    have hcard := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin k (Set.range ((↑) : s → L))) L
    have : Countable (MvPolynomial s k) := Cardinal.mk_le_aleph0_iff.mp
      (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have hc : Countable (Algebra.adjoin k (Set.range ((↑) : s → L))) :=
      hs.1.aevalEquiv.surjective.countable
    have : Countable L := Cardinal.mk_le_aleph0_iff.mp (hcard.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
    exact not_countable (α := L) this
  obtain ⟨j, hj⟩ := countable_iff_exists_injective C |>.mp inferInstance
  exact ⟨_, hs.1.comp ((Infinite.natEmbedding s) ∘ j) ((Infinite.natEmbedding s).injective.comp hj)⟩

end Erdos571
