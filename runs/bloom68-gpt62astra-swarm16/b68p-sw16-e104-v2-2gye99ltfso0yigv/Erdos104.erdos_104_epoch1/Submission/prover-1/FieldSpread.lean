import Mathlib
import Submission.MoveAverage

/-!
# Separating a finite family of coordinates by field automorphisms

Point-separation for an arbitrary subfield of an algebraically closed field, including
transcendental elements.
-/

namespace Erdos104.FieldSpread

open IntermediateField
open scoped Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]

/-- Extend an automorphism of an intermediate field through a transcendence basis. -/
theorem exists_extend (E : IntermediateField F K) (e : E ≃ₐ[F] E) :
    ∃ g : K ≃ₐ[F] K, ∀ x : E, g (x : K) = (e x : K) := by
  classical
  obtain ⟨ι, t, ht⟩ := exists_isTranscendenceBasis' E K
  let A := Algebra.adjoin E (Set.range t)
  let a : MvPolynomial ι E ≃ₐ[E] A := ht.1.aevalEquiv
  let b : A ≃+* A := a.toRingEquiv.symm.trans ((MvPolynomial.mapEquiv ι e.toRingEquiv).trans a.toRingEquiv)
  have : IsAlgClosure A K := IsAlgClosed.isAlgClosure_of_transcendence_basis t ht
  let h := IsAlgClosure.equivOfEquiv K K b
  have hA (x : E) : b (algebraMap E A x) = algebraMap E A (e x) := by
    have ha : a (MvPolynomial.C x) = algebraMap E A x := a.commutes x
    rw [← ha]
    change a (MvPolynomial.map e.toRingHom (a.symm (a (MvPolynomial.C x)))) = _
    rw [a.symm_apply_apply, MvPolynomial.map_C]
    exact a.commutes _
  have hE (x : E) : h (x : K) = (e x : K) := by
    change h (algebraMap E K x) = algebraMap E K (e x)
    rw [IsScalarTower.algebraMap_apply E A K, IsScalarTower.algebraMap_apply E A K]
    change IsAlgClosure.equivOfEquiv K K b _ = _
    rw [IsAlgClosure.equivOfEquiv_algebraMap, hA]
  have hF (c : F) : h (algebraMap F K c) = algebraMap F K c := by
    rw [IsScalarTower.algebraMap_apply F E K]
    simp only [IntermediateField.algebraMap_apply]
    simpa only [e.commutes] using hE (algebraMap F E c)
  exact ⟨AlgEquiv.ofRingEquiv hF, hE⟩

/-- Some base automorphism moves every given element outside the base; the choice
may depend on the element. -/
theorem exists_move [CharZero F] {x : K} (hx : x ∉ Set.range (algebraMap F K)) :
    ∃ g : K ≃ₐ[F] K, g x ≠ x := by
  classical
  by_cases halg : IsAlgebraic F x
  · let E := algebraicClosure F K
    let y : E := ⟨x, mem_algebraicClosure_iff.mpr halg⟩
    have : IsAlgClosed E := IsAlgClosure.isAlgClosed F
    have hy : y ∉ Set.range (algebraMap F E) := by
      rintro ⟨c, hc⟩
      exact hx ⟨c, congrArg Subtype.val hc⟩
    have hm := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) y).not.mp hy
    push Not at hm
    obtain ⟨e, he⟩ := hm
    obtain ⟨g, hg⟩ := exists_extend E e
    use g
    change g (y : K) ≠ (y : K)
    rw [hg]
    exact fun h ↦ he (Subtype.ext h)
  · let E := F⟮x⟯
    let a : RatFunc F ≃ₐ[F] E := RatFunc.algEquivOfTranscendental x halg
    let b : RatFunc F ≃ₐ[F] RatFunc F :=
      IsFractionRing.algEquivOfAlgEquiv (Polynomial.algEquivAevalXAddC (1 : F))
    let e := a.symm.trans (b.trans a)
    obtain ⟨g, hg⟩ := exists_extend E e
    let y : E := AdjoinSimple.gen F x
    have hX : b (RatFunc.X : RatFunc F) = RatFunc.X + 1 := by
      dsimp only [b]
      rw [← RatFunc.algebraMap_X, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
      simp only [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X, map_add, map_one]
    have hy : e y = y + 1 := by
      change a (b (a.symm (AdjoinSimple.gen F x))) = _
      have heq : a.symm (AdjoinSimple.gen F x) = RatFunc.X :=
        RatFunc.algEquivOfTranscendental_symm_gen x halg
      rw [heq, hX, map_add, map_one]
      exact congrArg (· + 1) (by apply Subtype.ext; exact RatFunc.algEquivOfTranscendental_X x halg)
    use g
    change g (y : K) ≠ y
    rw [hg, hy]
    simp

/-- A point of the Cartesian plane is defined over `F` iff every ambient automorphism
fixes the point. We make no algebraicity assumption on its coordinates. -/
theorem point_over_iff [CharZero F] (p : K × K) :
    (p.1 ∈ Set.range (algebraMap F K) ∧ p.2 ∈ Set.range (algebraMap F K)) ↔
      ∀ g : K ≃ₐ[F] K, g • p = p := by
  constructor
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ g
    exact Prod.ext (by simpa only [Prod.smul_fst, AlgEquiv.smul_def, ← hc] using g.commutes c)
      (by simpa only [Prod.smul_snd, AlgEquiv.smul_def, ← hd] using g.commutes d)
  · intro h
    constructor
    · by_contra hn
      obtain ⟨g, hg⟩ := exists_move hn
      exact hg (congrArg Prod.fst (h g))
    · by_contra hn
      obtain ⟨g, hg⟩ := exists_move hn
      exact hg (congrArg Prod.snd (h g))

/-- Some labels of a star satisfy `P` and some do not. -/
def Mixed {X J : Type*} (P : X → Prop) (a : J → X) : Prop :=
  (∃ j, P (a j)) ∧ ∃ j, ¬ P (a j)

open scoped Classical in
/-- An estimate uniform over all pinned redraws descends to actual field membership.
There is no degree or transcendence bound on the second (non-base) coordinates. -/
theorem card_mixed_over_le [CharZero F] {I J : Type*} (s : Finset I) (a : I → J → K × K)
    (B : ℕ) (h : ∀ g : K ≃ₐ[F] K, (s.filter fun i ↦ Mixed (fun p ↦ g • p = p) (a i)).card ≤ B) :
    (s.filter fun i ↦ Mixed (fun p ↦
      p.1 ∈ Set.range (algebraMap F K) ∧ p.2 ∈ Set.range (algebraMap F K)) (a i)).card ≤ 2 * B := by
  let P (p : K × K) := p.1 ∈ Set.range (algebraMap F K) ∧ p.2 ∈ Set.range (algebraMap F K)
  let m := s.filter fun i ↦ Mixed P (a i)
  have hmov (i : I) (hi : i ∈ m) : ∃ j, ¬ P (a i j) := (Finset.mem_filter.mp hi).2.2
  let x (i : I) : K × K := if hi : i ∈ m then a i (hmov i hi).choose else (0, 0)
  have hx (i : I) (hi : i ∈ m) : ∃ g : K ≃ₐ[F] K, g • x i ≠ x i := by
    rw [← not_forall, ← point_over_iff]
    simpa only [x, dif_pos hi, P] using (hmov i hi).choose_spec
  obtain ⟨g, hg⟩ := MoveAverage.exists_moves_half m x hx
  apply hg.trans
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card ?_).trans (h g)
  intro i hi
  simp only [Finset.mem_filter] at hi
  obtain ⟨him, himov⟩ := hi
  obtain ⟨his, ⟨j, hj⟩, _⟩ := Finset.mem_filter.mp him
  refine Finset.mem_filter.mpr ⟨his, ⟨j, (point_over_iff (a i j)).mp hj g⟩, (hmov i him).choose, ?_⟩
  simpa only [x, dif_pos him] using himov

end Erdos104.FieldSpread
