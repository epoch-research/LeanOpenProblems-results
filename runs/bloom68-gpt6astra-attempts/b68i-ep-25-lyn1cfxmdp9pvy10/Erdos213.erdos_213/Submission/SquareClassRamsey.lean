import FormalConjecturesUtil
import Submission.RationalReduction

/-!
# Global finite-palette Ramsey reduction

This is a conditional helper, not an existence proof. The hypothesis concerns **actual
Euclidean distances** in a union of finitely many sets `a i * ℚ`, with positive real
factors. The number of factors is fixed globally, but the factors and finite point set
may change with the requested size. No compatibility or infinite configuration is assumed.

We color unordered edges, extract a finite monochromatic subset, and dilate by the
inverse of its positive factor. Both general-position conditions are retained.
For orientation only (not formalized here): when the squared distances are rational,
two positive distances have rational ratio exactly when their squares represent the
same class in `ℚˣ / (ℚˣ)²`. If all the actual distances additionally lie in a real number
field of degree at most `D`, the multiquadratic subfield they generate has degree equal
to the size of their generated square-class group, hence at most `D`. Choosing positive
representatives and padding the palette gives a uniform bound. This is separate
field-theoretic input, not a consequence proved in this file. Rational squared distances
alone do not supply a uniform bound, nor do we replace the field containing actual
distances by a field containing only their squares or only the point coordinates.
-/

open EuclideanGeometry

namespace Erdos213.SquareClassRamsey

/-- Finite multicolor Ramsey, on unordered two-element subsets. Only colors of edges
inside `V` must belong to `C`; values on other finite subsets are irrelevant. -/
theorem finite_color_ramsey {κ : Type*} [DecidableEq κ] (C : Finset κ) (n : ℕ) :
    ∃ N : ℕ, ∀ {m : ℕ} (color : Finset (Fin m) → κ) (V : Finset (Fin m)),
      N ≤ V.card →
      (∀ e ⊆ V, e.card = 2 → color e ∈ C) →
      ∃ T ⊆ V, T.card = n ∧ ∃ i ∈ C, ∀ e ⊆ T, e.card = 2 → color e = i := by
  classical
  induction C using Finset.induction_on with
  | empty =>
      refine ⟨2, ?_⟩
      intro m color V hV hcolor
      obtain ⟨e, he, hecard⟩ := Finset.exists_subset_card_eq hV
      exact False.elim (Finset.notMem_empty _ (hcolor e he hecard))
  | @insert a C ha ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨(N + n).choose N, ?_⟩
      intro m color V hV hcolor
      rcases Combinatorics.Diagonal.hasRamseyProperty_choose N n
          (fun e => decide (color e = a)) V hV with h | h
      · obtain ⟨U, hUV, hUcard, hUmono⟩ := h
        have hUC : ∀ e ⊆ U, e.card = 2 → color e ∈ C := by
          intro e he hecard
          have hne : color e ≠ a := by simpa using hUmono e he hecard
          exact (Finset.mem_insert.mp (hcolor e (he.trans hUV) hecard)).resolve_left hne
        obtain ⟨T, hTU, hTcard, i, hi, hmono⟩ :=
          hN color U (by omega) hUC
        exact ⟨T, hTU.trans hUV, hTcard, i, Finset.mem_insert_of_mem hi, hmono⟩
      · obtain ⟨T, hTV, hTcard, hmono⟩ := h
        refine ⟨T, hTV, hTcard, a, Finset.mem_insert_self _ _, ?_⟩
        intro e he hecard
        simpa using hmono e he hecard

/-- One positive factor can be removed by dilation, preserving cardinality, absence
of collinear triples, and absence of cospherical four-element subsets. -/
theorem rationalConfiguration_of_single_factor {n : ℕ} {S : Set ℝ²} {a : ℝ}
    (ha : 0 < a) (hS : S.Finite) (hcard : S.ncard = n)
    (hline : NonTrilinear S)
    (hcircle : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q)
    (hdist : S.Pairwise fun p q => ∃ r : ℚ, dist p q = a * (r : ℝ)) :
    RationalConfiguration n := by
  refine ⟨(fun p : ℝ² => a⁻¹ • p) '' S, hS.image _,
    (RationalReduction.ncard_smul_image (inv_ne_zero ha.ne') S).trans hcard,
    RationalReduction.nonTrilinear_smul_image (inv_ne_zero ha.ne') hline,
    RationalReduction.no_four_cospherical_smul_image (inv_pos.mpr ha) hcircle, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
  obtain ⟨r, hr⟩ := hdist hp hq
    (fun he => hpq (congrArg (fun x : ℝ² => a⁻¹ • x) he))
  refine ⟨r, ?_⟩
  rw [RationalReduction.dist_smul_of_pos (inv_pos.mpr ha), hr,
    inv_mul_cancel_left₀ ha.ne']

/-- A size threshold depending only on `c` and `n`, not on the factors or points.
The palette covers every pair of distinct points of the finite configuration. -/
theorem exists_threshold (c n : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ (S : Set ℝ²) (a : Fin c → ℝ),
      S.Finite → N ≤ S.ncard → NonTrilinear S →
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) →
      (∀ i, 0 < a i) →
      (S.Pairwise fun p q => ∃ i : Fin c, ∃ r : ℚ, dist p q = a i * (r : ℝ)) →
      RationalConfiguration n := by
  classical
  obtain ⟨N, hN⟩ := finite_color_ramsey (Finset.univ : Finset (Fin c)) n
  refine ⟨N, ?_⟩
  intro S a hS hcard hline hcircle ha hdist
  let s := hS.toFinset
  let x : Fin s.card → ℝ² := fun i => (s.equivFin.symm i).val
  have hxinj : Function.Injective x :=
    Subtype.val_injective.comp s.equivFin.symm.injective
  have hxS (i : Fin s.card) : x i ∈ S :=
    hS.mem_toFinset.mp (s.equivFin.symm i).property
  have hs : s.card = S.ncard := by
    rw [← Set.ncard_coe_finset, hS.coe_toFinset]
  have hV : N ≤ (Finset.univ : Finset (Fin s.card)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin, hs] using hcard
  -- The diameter of an unordered pair is its actual distance; this guarantees that
  -- the chosen palette witness does not depend on an ordering of its endpoints.
  let D (e : Finset (Fin s.card)) : ℝ := Metric.diam (x '' (e : Set (Fin s.card)))
  let color (e : Finset (Fin s.card)) : Fin c :=
    if h : ∃ i : Fin c, ∃ r : ℚ, D e = a i * (r : ℝ) then h.choose else ⟨0, hc⟩
  have color_spec (e : Finset (Fin s.card))
      (he : ∃ i : Fin c, ∃ r : ℚ, D e = a i * (r : ℝ)) :
      ∃ r : ℚ, D e = a (color e) * (r : ℝ) := by
    simpa only [color, dif_pos he] using he.choose_spec
  obtain ⟨T, _, hTcard, i, _, hmono⟩ :=
    hN color Finset.univ hV (fun e _ _ => Finset.mem_univ _)
  let U : Set ℝ² := x '' (T : Set (Fin s.card))
  have hUS : U ⊆ S := by
    rintro _ ⟨j, _, rfl⟩
    exact hxS j
  have hUcard : U.ncard = n :=
    (Set.ncard_image_of_injective _ hxinj).trans ((Set.ncard_coe_finset T).trans hTcard)
  apply rationalConfiguration_of_single_factor (ha i) (T.finite_toSet.image x) hUcard
    (Set.Triplewise.mono hUS hline)
    (fun Q hQ => hcircle Q ⟨hQ.1.trans hUS, hQ.2⟩)
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
  have hpq' : p ≠ q := fun h => hpq (congrArg x h)
  have he : ∃ j : Fin c, ∃ r : ℚ, D {p, q} = a j * (r : ℝ) := by
    simpa only [D, Finset.coe_pair, Set.image_pair, Metric.diam_pair] using
      hdist (hxS p) (hxS q) hpq
  have hm := hmono {p, q} (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> assumption) (Finset.card_pair hpq')
  obtain ⟨r, hr⟩ := color_spec {p, q} he
  refine ⟨r, ?_⟩
  simpa only [D, Finset.coe_pair, Set.image_pair, Metric.diam_pair, hm] using hr

/-- Arbitrarily large, unrelated finite general-position sets, with all actual
pairwise distances in a positive `c`-factor rational palette. The factors may vary
with `N` and `S`; only the number `c` is uniform. -/
def UnboundedFinitePalette (c : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (S : Set ℝ²) (a : Fin c → ℝ),
    S.Finite ∧ N ≤ S.ncard ∧ NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (∀ i, 0 < a i) ∧
    (S.Pairwise fun p q => ∃ i : Fin c, ∃ r : ℚ, dist p q = a i * (r : ℝ))

/-- The global finite-palette reduction. This conclusion is conditional on the
explicit palette hypothesis, not an assertion that such palettes exist. -/
theorem rationalConfiguration_of_unbounded_finite_palette {c : ℕ} (hc : 0 < c)
    (h : UnboundedFinitePalette c) (n : ℕ) : RationalConfiguration n := by
  obtain ⟨N, hN⟩ := exists_threshold c n hc
  obtain ⟨S, a, hS, hcard, hline, hcircle, ha, hdist⟩ := h N
  exact hN S a hS hcard hline hcircle ha hdist

/-- Conversely, rational configurations themselves give the one-factor palette.
Thus the uniform finite-palette condition is an equivalent reformulation, not a
weaker condition known here to hold. -/
theorem unbounded_finite_palette_iff :
    (∃ c : ℕ, 0 < c ∧ UnboundedFinitePalette c) ↔
      ∀ n : ℕ, RationalConfiguration n := by
  constructor
  · rintro ⟨c, hc, h⟩ n
    exact rationalConfiguration_of_unbounded_finite_palette hc h n
  · intro h
    refine ⟨1, by omega, ?_⟩
    intro N
    obtain ⟨S, hS, hcard, hline, hcircle, hdist⟩ := h N
    refine ⟨S, fun _ => 1, hS, hcard.ge, hline, hcircle, (by simp), ?_⟩
    intro p hp q hq hpq
    obtain ⟨r, hr⟩ := hdist hp hq hpq
    exact ⟨0, r, by simpa using hr.symm⟩

end Erdos213.SquareClassRamsey
