import Submission.TC.FieldTheory.FunctionField.Place.Zeros

/-! # An ordinary coordinate on a rational function field

For a generator `x` of `F/k`, we can move the pole of the coordinate away from
any finite family of places by choosing `t = (x - a)⁻¹`. At a regular place,
subtracting the residue of `t` then gives a uniformizer. At a pole, `t⁻¹`
is a uniformizer. The degree bound for zeros is only needed at one place at a
time; no choice of charts is involved.
-/

open TauCeti (IsFunctionField Place)
open scoped IntermediateField

namespace Erdos104.OrdinaryParameter

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem adjoin_sub_const (x : F) (a : k) :
    k⟮x - algebraMap k F a⟯ = k⟮x⟯ := by
  apply le_antisymm <;> apply IntermediateField.adjoin_simple_le_iff.mpr
  · exact sub_mem (IntermediateField.mem_adjoin_simple_self k x) (k⟮x⟯.algebraMap_mem a)
  · simpa only [sub_add_cancel] using
      add_mem (IntermediateField.mem_adjoin_simple_self k (x - algebraMap k F a))
        (k⟮x - algebraMap k F a⟯.algebraMap_mem a)

private theorem transcendental_sub_const {x : F} (hx : Transcendental k x) (a : k) :
    Transcendental k (x - algebraMap k F a) := by
  intro h
  apply hx
  apply mem_algebraicClosure_iff.mp
  simpa only [sub_add_cancel] using
    (algebraicClosure k F).add_mem (mem_algebraicClosure_iff.mpr h)
      ((algebraicClosure k F).algebraMap_mem a)

/-- Two distinct constants cannot both agree with `x` to positive order at `p`:
subtracting the differences would give a nonzero constant of positive order. -/
private theorem bad_subsingleton (x : F) (p : Place k F) :
    {a : k | 0 < p.ord (x - algebraMap k F a)}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  have he : (x - algebraMap k F a) + -(x - algebraMap k F b) = algebraMap k F (b - a) := by
    rw [map_sub]; abel
  have hn : algebraMap k F (b - a) ≠ 0 :=
    (map_ne_zero (algebraMap k F)).mpr (sub_ne_zero.mpr (Ne.symm hab))
  have h := p.min_ord_le_ord_add (f := x - algebraMap k F a) (g := -(x - algebraMap k F b))
    (by rwa [he])
  rw [p.ord_neg, he, p.ord_algebraMap] at h
  exact (not_lt_of_ge h) (lt_min ha hb)

private theorem exists_avoiding_shift [Infinite k] (x : F) (S : Finset (Place k F)) :
    ∃ a : k, ∀ p ∈ S, p.ord (x - algebraMap k F a) ≤ 0 := by
  obtain ⟨a, ha⟩ := (S.finite_toSet.biUnion fun p _ ↦ (bad_subsingleton x p).finite).exists_notMem
  exact ⟨a, fun p hp ↦ not_lt.mp fun h ↦ ha (Set.mem_iUnion₂.mpr ⟨p, hp, h⟩)⟩

variable [IsAlgClosed k]

/-- The zero multiplicity of a field generator is at most its degree, which is one. -/
private theorem simple_zero_of_generator (hF : IsFunctionField k F) {y : F} (hg : k⟮y⟯ = ⊤)
    (p : Place k F) (hp : 0 < p.ord y) : p.ord y = 1 := by
  classical
  let : FiniteDimensional k⟮y⟯ F :=
    hF.finiteDimensional_adjoin (p.transcendental_of_ord_ne_zero hp.ne')
  have h := TauCeti.Place.sum_ord_mul_degree_le_finrank (x := y) (S := {p}) (by simpa using hp)
  have hrank : Module.finrank k⟮y⟯ F = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr hg
  have hle : p.ord y ≤ 1 := by
    simpa [p.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, hrank] using h
  omega

/-- At a regular place a coordinate minus its scalar residue has order one. -/
theorem exists_uniformizing_shift (hF : IsFunctionField k F) {t : F} (ht : Transcendental k t)
    (hg : k⟮t⟯ = ⊤) (p : Place k F) (hp : 0 ≤ p.ord t) :
    ∃ c : k, p.ord (t - algebraMap k F c) = 1 := by
  let u : p.integers := ⟨t, p.mem_integers_iff_ord_nonneg.mpr hp⟩
  obtain ⟨c, hc⟩ := (p.degree_eq_one_iff_algebraMap_surjective.mp
    (p.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)) (IsLocalRing.residue p.integers u)
  let d := u - algebraMap k p.integers c
  have hd : (d : F) = t - algebraMap k F c := by
    change t - ((algebraMap k p.integers c : p.integers) : F) = _
    rw [p.coe_algebraMap_constants]
  have hn : (d : F) ≠ 0 := by
    rw [hd, sub_ne_zero]
    exact fun h ↦ ht (h ▸ isAlgebraic_algebraMap c)
  have hr : IsLocalRing.residue p.integers d = 0 := by
    dsimp only [d]
    rw [map_sub, sub_eq_zero, ← hc,
      IsScalarTower.algebraMap_apply k p.integers p.ResidueField c,
      IsLocalRing.ResidueField.algebraMap_eq]
  have hpos := (p.residue_eq_zero_iff_ord_pos hn).mp hr
  rw [hd] at hpos
  exact ⟨c, simple_zero_of_generator hF ((adjoin_sub_const t c).trans hg) p hpos⟩

/-- The uniformizing-shift case is exactly the regular case. In particular it
cannot occur at a pole. -/
theorem exists_uniformizing_shift_iff (hF : IsFunctionField k F) {t : F} (ht : Transcendental k t)
    (hg : k⟮t⟯ = ⊤) (p : Place k F) :
    (∃ c : k, p.ord (t - algebraMap k F c) = 1) ↔ 0 ≤ p.ord t := by
  refine ⟨?_, exists_uniformizing_shift hF ht hg p⟩
  rintro ⟨c, hc⟩
  have hmem := p.mem_integers_iff_ord_nonneg.mpr (show 0 ≤ p.ord (t - algebraMap k F c) by simp [hc])
  apply p.mem_integers_iff_ord_nonneg.mp
  simpa only [sub_add_cancel] using add_mem hmem (p.algebraMap_mem_integers c)

/-- A coordinate has either a simple pole or a uniformizing constant shift. -/
theorem generator_place_cases (hF : IsFunctionField k F) {t : F} (ht : Transcendental k t)
    (hg : k⟮t⟯ = ⊤) (p : Place k F) :
    p.ord t = -1 ∨ ∃ c : k, p.ord (t - algebraMap k F c) = 1 := by
  rcases lt_or_ge (p.ord t) 0 with hp | hp
  · left
    have h := simple_zero_of_generator hF ((TauCeti.IntermediateField.adjoin_simple_inv t).trans hg)
      p (by simpa using hp)
    rw [p.ord_inv] at h
    omega
  · exact Or.inr (exists_uniformizing_shift hF ht hg p hp)

/-- Choose a Möbius coordinate that is regular on every tested place, without
losing the generator property or the simple order alternative at any place. -/
theorem exists_ordinary_parameter (hF : IsFunctionField k F) {x : F} (hx : Transcendental k x)
    (hg : k⟮x⟯ = ⊤) (S : Finset (Place k F)) :
    ∃ t : F, (∃ a : k, t = (x - algebraMap k F a)⁻¹) ∧ Transcendental k t ∧ k⟮t⟯ = ⊤ ∧
      (∀ p ∈ S, 0 ≤ p.ord t) ∧
      ∀ p : Place k F, p.ord t = -1 ∨ ∃ c : k, p.ord (t - algebraMap k F c) = 1 := by
  obtain ⟨a, ha⟩ := exists_avoiding_shift x S
  let t := (x - algebraMap k F a)⁻¹
  have ht : Transcendental k t := fun h ↦ transcendental_sub_const hx a (IsAlgebraic.inv_iff.mp h)
  have hgen : k⟮t⟯ = ⊤ :=
    (TauCeti.IntermediateField.adjoin_simple_inv _).trans ((adjoin_sub_const x a).trans hg)
  exact ⟨t, ⟨a, rfl⟩, ht, hgen, fun p hp ↦ by simpa [t] using ha p hp,
    generator_place_cases hF ht hgen⟩

end Erdos104.OrdinaryParameter
