import Submission.E101.Weld.TileClient

/-! # One global primitive representative per wire

Choose integral representatives of the *finite ideal class group*, before
considering any wires. Off finitely many primes none is inside the prime
ideal. Carry the fractional coordinate ideal of an arbitrary column to its
class representative by **one field scalar**. This is not local weak
approximation at finitely many specified primes. -/
namespace E101.Weld.Arithmetic
open IsDedekindDomain Finset FractionalIdeal Function Local Filter
open scoped Classical NumberField nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

abbrev Prime := HeightOneSpectrum (𝓞 K)

/-- A nonzero residue, with all entries in the valuation ring as written. -/
def PrimitiveAt {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (x : ι → K) := (∀ i, v (x i) ≤ 1) ∧ ∃ i, v (x i) = 1

private def repIdeal (c : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ := (ClassGroup.mk0_surjective c).choose

private theorem rep_class (c : ClassGroup (𝓞 K)) : ClassGroup.mk0 (repIdeal K c) = c :=
  (ClassGroup.mk0_surjective c).choose_spec

private theorem rep_good : ∃ S : Finset (Prime K), ∀ p ∉ S, ∀ c, ¬ (repIdeal K c : Ideal (𝓞 K)) ≤ p.asIdeal := by
  have ev : ∀ᶠ p : Prime K in cofinite, ∀ c, ¬ (repIdeal K c : Ideal (𝓞 K)) ≤ p.asIdeal := by
    apply eventually_all.mpr; intro c
    obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (repIdeal K c))
    filter_upwards [cofinite_unit (𝓞 K) (a : K) (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hne)] with p hp
    exact fun sub => (p.valuation_eq_one_iff_notMem.mp hp) (sub ha)
  obtain ⟨S,hS⟩ := (eventually_cofinite.mp ev).exists_finset
  exact ⟨S,fun p hp => not_not.mp (fun h => hp ((hS p).mpr h))⟩

/-- Depends only on `K`, not even the number of coordinates. -/
def classExceptions : Finset (Prime K) := (rep_good K).choose

/-- Every nonzero column admits one simultaneous scalar; no class-number-one
assumption on `𝓞 K`. This works on arbitrary wire banks by choice *per wire*. -/
theorem primitive_section {ι : Type*} [Fintype ι] (x : ι → K) (hx : x ≠ 0) :
    ∃ d : Kˣ, ∀ p ∉ classExceptions K, PrimitiveAt (p.valuation K) ((d : K) • x) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  let I := spanFinset (𝓞 K) univ x
  let U := Units.mk0 I (spanFinset_ne_zero.mpr ⟨j,mem_univ _,hj⟩)
  let c := (ClassGroup.equiv K).symm (QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range U)
  let J := repIdeal K c
  have eqc : QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range U = QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range (FractionalIdeal.mk0 K J) := by
    rw [← ClassGroup.equiv_mk0]; dsimp only [J]; rw [rep_class, MulEquiv.apply_symm_apply]
  obtain ⟨_,⟨d,rfl⟩,h⟩ := (QuotientGroup.mk'_eq_mk' _).mp eqc
  have eqI : spanSingleton (𝓞 K)⁰ (d : K) * I = (J : Ideal (𝓞 K)) := by
    rw [mul_comm]; simpa only [U,Units.val_mul,coe_toPrincipalIdeal,Units.val_mk0,FractionalIdeal.coe_mk0] using
      congrArg Units.val h
  have memI (i : ι) : x i ∈ I := Submodule.subset_span (Set.mem_image_of_mem x (mem_univ i))
  have memJ (i : ι) : (d : K)*x i ∈ ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    spanSingleton_mul_le_iff.mp eqI.le _ (memI i)
  choose a ha he using fun i => (mem_coeIdeal (𝓞 K)⁰).mp (memJ i)
  refine ⟨d,?_⟩
  intro p hp
  constructor
  · intro i; change p.valuation K ((d:K)*x i) ≤ 1; rw [← he i]; exact p.valuation_le_one _
  · by_contra! bad
    have inP (i : ι) : (d:K)*x i ∈ (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
      apply (mem_coeIdeal _).mpr; refine ⟨a i,?_,he i⟩
      apply not_not.mp; intro hn; apply bad i
      change p.valuation K ((d:K)*x i) = 1; rw [← he i]; exact p.valuation_eq_one_iff_notMem.mpr hn
    apply (rep_good K).choose_spec p hp c
    apply (coeIdeal_le_coeIdeal K).mp; rw [← show J = repIdeal K c from rfl,← eqI]
    apply spanSingleton_mul_le_iff.mpr; intro z hz
    refine Submodule.span_induction (p := fun y _ => (d:K)*y ∈ (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i,_,rfl⟩; exact inP i
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro a b _ hb; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb

end
end E101.Weld.Arithmetic
