import Mathlib

/-!
# Square-class tools for line words

The character argument is adapted from the shared `Kummer104` proof, and the
simple-root parity argument from `Compose104`. They are included in a local
namespace so this module is standalone over Mathlib and does not collide with
the canonical versions when imported together.
-/

open scoped BigOperators
namespace Erdos104.LineWord20.Kummer
section Characters
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
private lemma map_eq_or_neg_of_sq_mem (x : E) (hx : x ^ 2 ∈ Set.range (algebraMap K E))
    (g : E ≃ₐ[K] E) : g x = x ∨ g x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  obtain ⟨a, ha⟩ := hx
  rw [← map_pow, ← ha, g.commutes]
private noncomputable def radicalCharacter (x : E) (hx : x ≠ 0)
    (hs : x ^ 2 ∈ Set.range (algebraMap K E)) : (E ≃ₐ[K] E) →* E where
  toFun g := g x / x
  map_one' := by simp [hx]
  map_mul' f g := by
    rcases map_eq_or_neg_of_sq_mem x hs g with h | h <;> simp [AlgEquiv.mul_apply, h, hx, neg_div]
private lemma linearIndependent_radicals_galois [IsGalois K E] {ι : Type*} (x : ι → E)
    (hn : ∀ i, x i ≠ 0) (hs : ∀ i, (x i) ^ 2 ∈ Set.range (algebraMap K E))
    (hp : ∀ i j, i ≠ j → x i / x j ∉ Set.range (algebraMap K E)) : LinearIndependent K x := by
  classical
  let χ (i : ι) := radicalCharacter (x i) (hn i) (hs i)
  have hi : Function.Injective χ := by
    intro i j he
    by_contra hnij
    apply hp i j hnij
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (x i / x j)).mpr
    intro g
    have h : g (x i) / x i = g (x j) / x j := DFunLike.congr_fun he g
    rw [map_div₀]
    apply (div_eq_div_iff ((map_ne_zero g).mpr (hn j)) (hn j)).2
    simpa [mul_comm] using (div_eq_div_iff (hn i) (hn j)).1 h
  have hli := (linearIndependent_monoidHom (E ≃ₐ[K] E) E).comp χ hi
  apply linearIndependent_iff'.2
  intro s a h i his
  have hsum : ∑ j ∈ s, ((algebraMap K E (a j)) * x j) • ((χ j : (E ≃ₐ[K] E) → E)) = 0 := by
    ext g
    have hh := congrArg g h
    simpa [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, χ, radicalCharacter,
      Algebra.smul_def, hn, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh
  have he := linearIndependent_iff'.1 hli s (fun j => algebraMap K E (a j) * x j) hsum i his
  simpa [hn i] using he
end Characters

private theorem linearIndependent_radicals {K L : Type*} [Field K] [PerfectField K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] {ι : Type*} (x : ι → L)
    (hn : ∀ i, x i ≠ 0) (hs : ∀ i, (x i)^2 ∈ Set.range (algebraMap K L))
    (hp : ∀ i j, i ≠ j → x i / x j ∉ Set.range (algebraMap K L)) : LinearIndependent K x := by
  let E := AlgebraicClosure K
  let : IsGalois K E := ⟨⟩
  let f : L →ₐ[K] E := IsAlgClosed.lift
  apply LinearIndependent.of_comp f.toLinearMap
  apply linearIndependent_radicals_galois (K := K) (E := E)
  · exact fun i => (map_ne_zero f).mpr (hn i)
  · intro i
    obtain ⟨a, ha⟩ := hs i
    exact ⟨a, by simpa [f.commutes] using congrArg f ha⟩
  · rintro i j hij ⟨a, ha⟩
    apply hp i j hij
    refine ⟨a, f.injective ?_⟩
    change f ((algebraMap K L) a) = f (x i / x j)
    rw [f.commutes, map_div₀]
    exact ha

theorem card_nonsquare_ratios_le_finrank {K L : Type*} [Field K] [PerfectField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {ι : Type*} [Fintype ι] (a : ι → K)
    (hn : ∀ i, a i ≠ 0) (hs : ∀ i, IsSquare (algebraMap K L (a i)))
    (hp : ∀ i j, i ≠ j → ¬ IsSquare (a i / a j)) :
    Fintype.card ι ≤ Module.finrank K L := by
  choose x hx using fun i => (hs i).exists_sq
  apply LinearIndependent.fintype_card_le_finrank (b := x)
  apply linearIndependent_radicals x
  · intro i hi
    simpa [hi, hn i] using hx i
  · exact fun i => ⟨a i, hx i⟩
  · rintro i j hij ⟨v, hv⟩
    apply hp i j hij
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨v, (algebraMap K L).injective ?_⟩
    rw [map_div₀, hx i, hx j, map_pow, hv, div_pow]

open Polynomial
/-- Denominator-cleared order parity, including possible ramification at any
other complex place. No condition on the zeros or poles of `t` at `a`. -/
theorem root_of_simple_same_square_class {F : Type*} [Field F] {a : F} {p q : F[X]}
    (h1 : rootMultiplicity a p = 1) (hq : q ≠ 0) {t : RatFunc F}
    (he : algebraMap F[X] (RatFunc F) p = algebraMap F[X] (RatFunc F) q * t ^ 2) :
    q.IsRoot a := by
  classical
  by_contra hroot
  have h2 := rootMultiplicity_eq_zero hroot
  have hp : p ≠ 0 := by intro e; simp [e] at h1
  let ι := algebraMap F[X] (RatFunc F)
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have ht : t ≠ 0 := by
    intro hz
    have h : ι p = ι 0 := by simpa [ι,hz] using he
    exact hp (hinj h)
  have hn := RatFunc.num_ne_zero ht
  have hd := t.denom_ne_zero
  have hd' : ι t.denom ≠ 0 := by exact fun h => hd (hinj (h.trans (map_zero ι).symm))
  have ec : p * (t.denom*t.denom) = q * (t.num*t.num) := by
    apply hinj
    simp only [map_mul]
    change ι p = ι q * t ^ 2 at he
    rw [← t.num_div_denom] at he
    change ι p = ι q * (ι t.num / ι t.denom) ^ 2 at he
    field_simp [hd'] at he
    linear_combination he
  have er := congrArg (rootMultiplicity a) ec
  rw [rootMultiplicity_mul (mul_ne_zero hp (mul_ne_zero hd hd)),
    rootMultiplicity_mul (mul_ne_zero hd hd),rootMultiplicity_mul (mul_ne_zero hq (mul_ne_zero hn hn)),
    rootMultiplicity_mul (mul_ne_zero hn hn),h1,h2] at er
  omega

end Erdos104.LineWord20.Kummer
