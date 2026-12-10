import FormalConjecturesUtil

/-! # One generic component from a filter of ordinary snapshots

For a *fixed finite pattern*, the ideal of cleared equations may cut out many components.
Each ordinary snapshot satisfying the equations lies on at least one minimal prime; there
are finitely many such primes, so one of them accounts for frequently many snapshots. Its
function field specializes on the polynomial seed ring to each of these snapshots. No arc,
curve selection, irreducible slice through prescribed points, or ultraproduct is needed.
-/

namespace Erdos104.ComponentModel
open MvPolynomial Filter

variable {s k J : Type*} [Field k]

/-- The generic seed field of a prime component of the equation locus. -/
abbrev genericField (P : Ideal (MvPolynomial s k)) [P.IsPrime] :=
  FractionRing (MvPolynomial s k ⧸ P)

noncomputable def genericHom (P : Ideal (MvPolynomial s k)) [P.IsPrime] :
    MvPolynomial s k →+* genericField P :=
  (algebraMap _ _).comp (Ideal.Quotient.mk P)

noncomputable def seed (P : Ideal (MvPolynomial s k)) [P.IsPrime] : s → genericField P :=
  fun j ↦ genericHom P (X j)

/-- The coordinate evaluations on the function field have the prime ideal as their exact kernel. -/
theorem aeval_seed (P : Ideal (MvPolynomial s k)) [P.IsPrime] :
    (aeval (R := k) (seed P)).toRingHom = genericHom P := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
      IsScalarTower.algebraMap_apply k (MvPolynomial s k ⧸ P) (genericField P)]
    rfl
  · simp [seed]

theorem generic_ker (P : Ideal (MvPolynomial s k)) [P.IsPrime] :
    RingHom.ker (aeval (R := k) (seed P)) = P := by
  change RingHom.ker (aeval (R := k) (seed P)).toRingHom = P
  rw [aeval_seed]
  ext p
  change (algebraMap _ (genericField P) (Ideal.Quotient.mk P p) = 0) ↔ p ∈ P
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- The finite seed coordinate list generates the whole component field, not merely a
subfield from which the points can be decoded. -/
theorem adjoin_seed (P : Ideal (MvPolynomial s k)) [P.IsPrime] :
    IntermediateField.adjoin k (Set.range (seed P)) = ⊤ := by
  let T := IntermediateField.adjoin k (Set.range (seed P))
  have hp (p : MvPolynomial s k) : (aeval (R := k) (seed P)) p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact T.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, aeval_X]
      exact T.mul_mem hp
        (IntermediateField.subset_adjoin k _ (Set.mem_range_self j))
  have hq (q : MvPolynomial s k ⧸ P) : algebraMap _ (genericField P) q ∈ T := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective q
    change genericHom P p ∈ T
    rw [← aeval_seed P]
    exact hp p
  apply top_unique
  intro z _
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial s k ⧸ P) z
  exact T.div_mem (hq _) (hq _)

variable [Finite s]

/-- A single minimal prime of the given equations lies under the evaluation kernels on a
frequent set of snapshots, retaining the same finite template if templates vary. -/
theorem component {T : Type*} [Finite T] (L : Filter J) (tag : J → T)
    (I : T → Ideal (MvPolynomial s k)) (x : J → s → k)
    (hI : ∃ᶠ j in L, I (tag j) ≤ RingHom.ker (eval (x j))) :
    ∃ t : T, ∃ P ∈ (I t).minimalPrimes,
      ∃ᶠ j in L, tag j = t ∧ P ≤ RingHom.ker (eval (x j)) := by
  classical
  obtain ⟨t, ht⟩ := Filter.frequently_exists.mp (hI.mono fun j h ↦
    ⟨tag j,rfl,h⟩ : ∃ᶠ j in L, ∃ t, tag j = t ∧ I t ≤ RingHom.ker (eval (x j)))
  refine ⟨t, (Filter.frequently_exists_finite (I t).finite_minimalPrimes_of_isNoetherianRing).mp
    (ht.mono fun j ⟨he,h⟩ ↦ ?_)⟩
  have : (RingHom.ker (eval (x j))).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,hP,hp⟩ := Ideal.exists_minimalPrimes_le h
  exact ⟨P,hP,he,hp⟩

/-- In particular the generic field has finite type as a *field* extension. -/
theorem essFiniteType (P : Ideal (MvPolynomial s k)) [P.IsPrime] :
    Algebra.EssFiniteType k (genericField P) := by
  classical
  rw [← IntermediateField.fg_top_iff]
  exact ⟨(Set.finite_range (seed P)).toFinset, by simpa using adjoin_seed P⟩

omit [Finite s] in
/-- A polynomial nonvanishing at a specializing snapshot is nonzero generically. -/
theorem generic_ne_zero {P : Ideal (MvPolynomial s k)} [P.IsPrime] {y : s → k}
    (h : P ≤ RingHom.ker (eval y)) {p : MvPolynomial s k} (hp : eval y p ≠ 0) :
    genericHom P p ≠ 0 := by
  contrapose! hp
  apply h
  rw [← generic_ker P, RingHom.mem_ker]
  change (aeval (R := k) (seed P)).toRingHom p = 0
  rwa [aeval_seed]

omit [Finite s] in
/-- A rational observable that is putatively constant at the generic point takes the
same value at every ordinary specializing seed tuple where its denominator is regular. -/
theorem specialize_const {P : Ideal (MvPolynomial s k)} [P.IsPrime] {y : s → k}
    (h : P ≤ RingHom.ker (eval y)) {N D : MvPolynomial s k} (hd : eval y D ≠ 0) {a : k}
    (ha : genericHom P N / genericHom P D = algebraMap k _ a) : eval y N / eval y D = a := by
  have hD := generic_ne_zero h hd
  have hz : N - C a * D ∈ P := by
    rw [← generic_ker P, RingHom.mem_ker]
    simp only [map_sub, map_mul, aeval_C, sub_eq_zero]
    change (aeval (R := k) (seed P)).toRingHom N = _ * (aeval (R := k) (seed P)).toRingHom D
    rw [aeval_seed]
    exact (div_eq_iff hD).mp ha
  exact (div_eq_iff hd).mpr (by simpa only [RingHom.mem_ker, map_sub, map_mul, eval_C,
    sub_eq_zero] using (h hz))

open Topology

omit [Finite s] in
/-- A nonzero rational observable that tends to zero on a frequent specializing set is
transcendental on the component. No topology on the generic field is required. -/
theorem ratio_transcendental [IsAlgClosed k] [TopologicalSpace k] [T2Space k]
    {L : Filter J} {P : Ideal (MvPolynomial s k)} [P.IsPrime] (x : J → s → k)
    (N D : MvPolynomial s k)
    (h : ∃ᶠ j in L, P ≤ RingHom.ker (eval (x j)) ∧ eval (x j) D ≠ 0 ∧ eval (x j) N ≠ 0)
    (ht : Tendsto (fun j ↦ eval (x j) N / eval (x j) D) L (𝓝 0)) :
    Transcendental k (genericHom P N / genericHom P D) := by
  intro ha
  have hm := mem_algebraicClosure_iff.mpr ha
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k (genericField P))] at hm
  obtain ⟨a,he⟩ := IntermediateField.mem_bot.mp hm
  have hs := h.mono fun j ⟨hp,hd,hn⟩ ↦ specialize_const hp hd he.symm
  have e : (0:k) = a := tendsto_nhds_unique_of_frequently_eq ht tendsto_const_nhds hs
  obtain ⟨j,hp,hd,hn⟩ := h.exists
  exact div_ne_zero hn hd ((specialize_const hp hd he.symm).trans e.symm)

end Erdos104.ComponentModel
