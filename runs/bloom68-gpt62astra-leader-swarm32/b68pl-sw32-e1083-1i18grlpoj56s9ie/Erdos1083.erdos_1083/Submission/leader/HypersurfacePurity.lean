import FormalConjecturesUtil

/-!
# Dimension purity for hypersurfaces in a finite integral normalization

If a domain is integral and faithful over a Noether normalization, a minimal prime of
one nonzero equation contracts to a principal prime of the normalization. In the quotient,
all but one normalization variable form a transcendence basis.
-/

namespace Erdos1083.Purity

open MvPolynomial Algebra Function

variable {k σ B : Type*} [Field k]

/-- Deleting any variable occurring in the equation of a prime polynomial hypersurface
leaves a transcendence basis of its full affine coordinate ring. -/
theorem coord_basis_of_principal (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    {g : MvPolynomial σ k} (hp : p = Ideal.span {g}) {i : σ} (hi : i ∈ g.vars) :
    IsTranscendenceBasis k (fun j : {j // j ≠ i} => Ideal.Quotient.mk p (X (R:=k) j.val)) := by
  classical
  let q := Ideal.Quotient.mkₐ k p
  let x (j : σ) := q (X j)
  let v (j : {j // j ≠ i}) := x j.val
  have heq : aeval x = q := by ext j; simp [x]
  have hvr : aeval v = q.comp (rename Subtype.val) := by ext j; simp [v,x]
  have hgz : g ≠ 0 := by intro hz; simp [hz] at hi
  have hx : ¬ AlgebraicIndependent k x := by
    intro H
    have hg : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hp ▸ Ideal.subset_span (by simp))
    exact hgz (H.eq_zero_of_aeval_eq_zero _ (heq.symm ▸ hg))
  have hv : AlgebraicIndependent k v := by
    rw [algebraicIndependent_iff_injective_aeval, hvr]
    apply (injective_iff_map_eq_zero _).mpr
    intro h hz
    by_contra hne
    let h' := rename (R:=k) (Subtype.val : {j // j ≠ i} → σ) h
    have hh' : h' ≠ 0 := by simpa only [h', map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)] using hne
    have hdiv : g ∣ h' := Ideal.mem_span_singleton.mp (hp ▸ Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨b,hb⟩ := hdiv
    have hb0 : b ≠ 0 := by intro ho; simp [hb, ho] at hh'
    have hd0 : degreeOf i h' = 0 := by
      by_contra h'
      have hxmem := vars_rename _ h (mem_vars_iff_degreeOf_ne_zero.mpr h')
      rcases Finset.mem_image.mp hxmem with ⟨j,_, hji⟩
      exact j.property hji
    rw [hb, degreeOf_mul_eq hgz hb0] at hd0
    exact (mem_vars_iff_degreeOf_ne_zero.mp hi) (by omega)
  have hxm : IsAlgebraic (adjoin k (Set.range v)) (x i) := by
    by_contra! hm
    have hopt := (hv.option_iff_transcendental _).mpr hm
    have hall : AlgebraicIndependent k (x ∘ Equiv.optionSubtypeNe i) := by
      convert hopt using 1
      funext j; cases j <;> rfl
    have hall' := hall.comp (Equiv.optionSubtypeNe i).symm (Equiv.optionSubtypeNe i).symm.injective
    exact hx (by simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hall')
  apply hv.isTranscendenceBasis_iff_isAlgebraic.mpr
  have ht : adjoin k (Set.range x) = ⊤ := by
    rw [adjoin_range_eq_range_aeval, heq]
    exact (AlgHom.range_eq_top q).2 (Ideal.Quotient.mkₐ_surjective _ _)
  refine ⟨fun a => IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range x) ?_ ?_⟩
  · rintro z ⟨⟨j,rfl⟩, hj⟩
    by_cases H : j = i
    · simpa only [H] using hxm
    · exact (hj ⟨⟨j,H⟩,rfl⟩).elim
  · have ha : a ∈ adjoin k (Set.range x) := by rw [ht]; trivial
    exact isAlgebraic_algebraMap (R := adjoin k (Set.range x)) (A := MvPolynomial σ k ⧸ p) ⟨a,ha⟩

section Normalized
local notation "R" => MvPolynomial σ k
variable [Finite σ] [CommRing B] [IsDomain B] [Algebra k B] [Algebra (MvPolynomial σ k) B]
  [IsScalarTower k (MvPolynomial σ k) B] [FaithfulSMul (MvPolynomial σ k) B] [Algebra.IsIntegral (MvPolynomial σ k) B] [IsNoetherianRing B]

/-- Every nonzero prime of height at most one in a normalized domain has a
normalization variable whose deletion yields a transcendence basis on its section. -/
theorem basis_of_height_le_one (Q : Ideal B) [Q.IsPrime] (hq : Q.height ≤ 1) (hq0 : Q ≠ ⊥) :
    ∃ i : σ, IsTranscendenceBasis k (fun j : {j // j ≠ i} =>
      Ideal.Quotient.mk Q (algebraMap R B (X j.val))) := by
  classical
  let p := Q.under R
  have hpb : p ≠ ⊥ := Q.under_ne_bot R hq0
  have hhp : p.height = 1 := by
    refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr fun h => hpb (Ideal.height_eq_zero_iff_eq_bot.mp h))
    exact (le_iff_exists_add.mpr ⟨_, (Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p Q)⟩).trans hq
  obtain ⟨g, hg⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hhp
  have hg0 : g ≠ 0 := fun h => hpb (by simpa [h] using hg)
  have hnonemp : g.vars.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have hc := vars_eq_empty_iff_eq_C.mp he
    have hsc : g.coeff 0 ≠ 0 := fun h => hg0 (hc.trans (by simp [h]))
    have hu : IsUnit g := hc ▸ (hsc.isUnit.map C)
    exact Ideal.IsPrime.ne_top' (hg.trans (Ideal.span_singleton_eq_top.mpr hu))
  obtain ⟨i,hi⟩ := hnonemp
  have hqi : Algebra.IsIntegral (R ⧸ p) (B ⧸ Q) := Ideal.Quotient.algebra_isIntegral_of_liesOver Q p
  have ha : Algebra.IsAlgebraic (R ⧸ p) (B ⧸ Q) := ⟨fun x => (hqi.1 x).isAlgebraic⟩
  exact ⟨i, (coord_basis_of_principal p hg hi).algebraMap_comp (A := B ⧸ Q)⟩

/-- Principal-hypersurface purity using any integral faithful polynomial normalization.
The output applies to the coordinate ring itself, hence also to its fraction field. -/
theorem basis_of_minimal_prime_section {f : B} (hf : f ≠ 0) (Q : Ideal B)
    (hm : Q ∈ (Ideal.span {f}).minimalPrimes) :
    ∃ i : σ, IsTranscendenceBasis k (fun j : {j // j ≠ i} =>
      Ideal.Quotient.mk Q (algebraMap R B (X j.val))) := by
  have := hm.isPrime
  apply basis_of_height_le_one Q (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hm)
  intro h
  apply hf
  apply Ideal.span_singleton_eq_bot.mp
  exact bot_unique (hm.le.trans_eq h)

end Normalized

section Ambient

variable {S : Type*} [CommRing S] [Algebra k S] [IsNoetherianRing S] [Finite σ]

/-- Ambient-ideal form: a component minimal over `I + (f)` has a transcendence basis
with exactly one fewer index than the polynomial normalization of `S/I`. -/
theorem exists_basis_on_component (I : Ideal S) [I.IsPrime]
    [Algebra (MvPolynomial σ k) (S ⧸ I)] [IsScalarTower k (MvPolynomial σ k) (S ⧸ I)]
    [FaithfulSMul (MvPolynomial σ k) (S ⧸ I)] [Algebra.IsIntegral (MvPolynomial σ k) (S ⧸ I)]
    (Q : Ideal S) {f : S} (hf : f ∉ I) (hm : Q ∈ (I ⊔ Ideal.span {f}).minimalPrimes) :
    ∃ i : σ, ∃ x : {j // j ≠ i} → S ⧸ Q, IsTranscendenceBasis k x := by
  let q := Q.map (Ideal.Quotient.mk I)
  have : Q.IsPrime := hm.isPrime
  have hIQ : I ≤ Q := le_sup_left.trans hm.le
  have hq : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (Ideal.mk_ker.trans_le hIQ)
  have hq0 : q ≠ ⊥ := by
    intro h
    have hmem : Ideal.Quotient.mk I f ∈ q := Ideal.mem_map_of_mem _
      ((le_sup_right.trans hm.le : Ideal.span {f} ≤ Q) (Ideal.subset_span (Set.mem_singleton f)))
    exact hf (Ideal.Quotient.eq_zero_iff_mem.mp (h ▸ hmem : Ideal.Quotient.mk I f ∈ (⊥ : Ideal (S ⧸ I))))
  obtain ⟨i, hi⟩ := basis_of_height_le_one (k := k) (σ := σ) q
    (Ideal.map_height_le_one_of_mem_minimalPrimes hm) hq0
  let e := DoubleQuot.quotQuotEquivQuotOfLEₐ k hIQ
  exact ⟨i, _, e.isTranscendenceBasis_iff.mpr hi⟩

end Ambient
end Erdos1083.Purity

#print axioms Erdos1083.Purity.exists_basis_on_component
