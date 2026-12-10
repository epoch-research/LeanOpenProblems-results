import Submission.AlgebraicLowerGoodFibres
import Submission.AlgebraicLowerAveraging
import Submission.ExtremalAsymptotics

/-!
# The Bukh–Conlon lower bound for balanced rooted graph powers

This file assembles the completed incidence, good-fibre, and averaging theorems.
For a balanced graph on `R ⊕ U` with independent roots, `a = |U| > 0`, and
`b = |E| > a`, it constructs a bipartite polynomial graph on `2*q^b` vertices
with at least `q^(2*b-a)/2` edges. One constant `M`, chosen before the finite
extension field of `F₂`, bounds every rooted copy fibre. Consequently the same
host avoids **every** power with more than `M` petals.

For a source without isolated vertices, fields `GaloisField 2 k` and geometric
interpolation give the all-host-size lower bound `Ω(n^(2-a/b))`. The lower-bound
constant is uniform over all sufficiently large petal counts. No upper bound
or assertion of a matching extremal exponent is made.
-/

noncomputable section

set_option autoImplicit false

namespace Erdos571.AlgebraicLower

open SimpleGraph Filter
open RootedGraph Incidence Averaging

/- ## Copies of powers and their isolated vertices -/

section Powers

variable {R U V P Q : Type*} (F : SimpleGraph (R ⊕ U))

/-- An injection of petal indices gives an ordinary graph copy between powers.
No hypothesis on the roots is needed for this monotonicity statement. -/
def powerIndexCopy (e : P ↪ Q) : Copy (power F P) (power F Q) where
  toHom :=
    { toFun := Sum.map id (Prod.map e id)
      map_rel' := by
        rintro (r | ⟨p, u⟩) (s | ⟨q, v⟩) h
        · exact h
        · exact h
        · exact h
        · exact ⟨congrArg e h.1, h.2⟩ }
  injective' := by
    rintro (r | ⟨p, u⟩) (s | ⟨q, v⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · have he : (e p, u) = (e q, v) := Sum.inr.inj h
      have hp : p = q := e.injective (congrArg Prod.fst he)
      have hu : u = v := congrArg Prod.snd he
      subst q
      subst v
      rfl

/-- Increasing the number of petals increases the corresponding extremal number. -/
theorem extremalNumber_power_mono (n : ℕ) :
    Monotone (fun t : ℕ => extremalNumber n (power F (Fin t))) := by
  intro s t hst
  exact (show (power F (Fin s)).IsContained (power F (Fin t)) from
    ⟨powerIndexCopy F (Fin.castLEEmb hst)⟩).extremalNumber_le

/-- Nonempty powers of an independent-root graph without isolates have no isolates. -/
theorem power_no_isolated (hroots : RootsIndependent F)
    (hF : ∀ v, ∃ w, F.Adj v w) [Nonempty P] :
    ∀ v, ∃ w, (power F P).Adj v w := by
  rintro (r | ⟨p, u⟩)
  · obtain ⟨w, hw⟩ := hF (.inl r)
    exact ⟨_, (petalCopy F hroots (Classical.choice ‹Nonempty P›)).toHom.map_rel hw⟩
  · obtain ⟨w, hw⟩ := hF (.inr u)
    exact ⟨_, (petalCopy F hroots p).toHom.map_rel hw⟩

/-- A copy of a power produces distinct copies of `F` with one common root map.
The nonempty nonroot type is essential: without it different petals coincide. -/
theorem power_free_of_rooted_copy_bound [Fintype R] [Fintype U] [Nonempty U]
    [Fintype V] (hroots : RootsIndependent F) (G : SimpleGraph V) {M t : ℕ}
    (hM : ∀ w : R → V,
      Nat.card {f : Copy F G // ∀ r, f (Sum.inl r) = w r} ≤ M)
    (ht : M < t) : (power F (Fin t)).Free G := by
  classical
  rintro ⟨f⟩
  let w : R → V := fun r => f (.inl r)
  let copies : Fin t → {g : Copy F G // ∀ r, g (Sum.inl r) = w r} :=
    fun p => ⟨f.comp (petalCopy F hroots p), fun _ => rfl⟩
  have hinj : Function.Injective copies := by
    intro p q hpq
    let u : U := Classical.choice ‹Nonempty U›
    have he : f (Sum.inr (p, u)) = f (Sum.inr (q, u)) :=
      DFunLike.congr_fun (congrArg Subtype.val hpq) (Sum.inr u)
    exact congrArg Prod.fst (Sum.inr.inj (f.injective he))
  have hcard : t ≤ Nat.card {g : Copy F G // ∀ r, g (Sum.inl r) = w r} := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective copies hinj
  exact (not_le_of_gt ht) (hcard.trans (hM w))

end Powers

/- ## The parameter choice and the finite-field construction -/

section Construction

variable {R U : Type} [Fintype R] [Fintype U]
  (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]

/-- The tensor moment is `b*r+a+1`, with `b=|E(F)|` and `a=|U|`. -/
def constructionMoment : ℕ :=
  F.edgeFinset.card * Fintype.card R + Fintype.card U + 1

/-- Complete polynomial coefficient blocks of degree `d=s*b`. -/
def constructionDegree : ℕ := constructionMoment F * F.edgeFinset.card

/-- The incidence bad-pair exponent is exactly the exponent required for discarding
whole coefficient tuples. This is an equality of natural subtractions. -/
theorem construction_bad_exponent :
    Fintype.card R * F.edgeFinset.card +
        coefficientDimension U F.edgeFinset.card (constructionDegree F) - constructionMoment F =
      coefficientDimension U F.edgeFinset.card (constructionDegree F) - Fintype.card U - 1 := by
  unfold constructionMoment
  rw [Nat.mul_comm (Fintype.card R) F.edgeFinset.card]
  omega

open scoped Classical in
/-- Choose coefficients that are good at every root tuple and retain half the
expected edge count. Both constants precede the finite field. The incidence
point bound is the proved graph-dependent bound, with no dimension hypothesis. -/
theorem exists_good_coefficients (hbal : Union.Balanced F)
    (ha : 0 < Fintype.card U) (hab : Fintype.card U < F.edgeFinset.card) :
    ∃ C M : ℕ, ∀ (K : Type*) [Field K] [Algebra GroundField K] [Fintype K],
      2 * C ≤ Fintype.card K →
      ∃ c : Coefficients U F.edgeFinset.card (constructionDegree F) K,
        (∀ w, (c, w) ∉ badParameterTuples F K) ∧
        (∀ w : R → Vertex F.edgeFinset.card K,
          Nat.card {f : Copy F (polynomialGraph c) //
            ∀ r, f (Sum.inl r) = w r} ≤ M) ∧
        (1 / 2 : ℝ) * (Fintype.card K : ℝ) ^ (2 * F.edgeFinset.card - Fintype.card U) ≤
          ((polynomialGraph c).edgeFinset.card : ℝ) := by
  classical
  let : Nonempty U := Fintype.card_pos_iff.mp ha
  have hb : 0 < F.edgeFinset.card := lt_trans ha hab
  have hd : 0 < constructionDegree F := by
    unfold constructionDegree
    exact Nat.mul_pos (by unfold constructionMoment; omega) hb
  have hP : Fintype.card U + 1 ≤
      coefficientDimension U F.edgeFinset.card (constructionDegree F) :=
    card_blocks_add_one_le_coefficientDimension hb hd
  have hdegree : constructionMoment F * F.edgeFinset.card - 1 ≤ constructionDegree F :=
    Nat.sub_le _ _
  obtain ⟨C, hC⟩ := exists_badParameterTuple_bound (b := F.edgeFinset.card)
    (d := constructionDegree F) F (constructionMoment F) hbal rfl hdegree
  obtain ⟨M, hM⟩ := GoodFibres.exists_uniform_good_copy_bound F
    F.edgeFinset.card (constructionDegree F)
  refine ⟨C, M, ?_⟩
  intro K _ _ _ hq
  obtain ⟨hfinite, hbad⟩ := hC K
  let := hfinite
  have hbad' : Nat.card (badParameterTuples (b := F.edgeFinset.card)
      (d := constructionDegree F) F K) ≤
      C * Fintype.card K ^
        (coefficientDimension U F.edgeFinset.card (constructionDegree F) - Fintype.card U - 1) := by
    simpa only [construction_bad_exponent] using hbad
  obtain ⟨c, hgood, hedges⟩ := exists_good_polynomialGraph_of_bad_set
    (badParameterTuples (b := F.edgeFinset.card) (d := constructionDegree F) F K)
    C hbad' hq hP (by omega)
  exact ⟨c, hgood, fun w => hM K c w (hgood _), hedges⟩

open scoped Classical in
/-- **Finite-field Bukh–Conlon construction.** For all sufficiently large finite
extensions of `F₂`, the same coefficient choice avoids every `t`-petal power with
`t > M`. The host has `2*q^b` vertices by `Incidence.card_vertex`, is bipartite,
and has at least `q^(2*b-a)/2` edges. No no-isolates or bipartiteness hypothesis
on the source is required at this construction stage. -/
theorem exists_finite_field_construction (hroots : RootsIndependent F)
    (hbal : Union.Balanced F) (ha : 0 < Fintype.card U)
    (hab : Fintype.card U < F.edgeFinset.card) :
    ∃ C M : ℕ, ∀ (K : Type*) [Field K] [Algebra GroundField K] [Fintype K],
      2 * C ≤ Fintype.card K →
      ∃ c : Coefficients U F.edgeFinset.card (constructionDegree F) K,
        (polynomialGraph c).IsBipartite ∧
        (1 / 2 : ℝ) * (Fintype.card K : ℝ) ^ (2 * F.edgeFinset.card - Fintype.card U) ≤
          ((polynomialGraph c).edgeFinset.card : ℝ) ∧
        ∀ t : ℕ, M < t → (power F (Fin t)).Free (polynomialGraph c) := by
  classical
  let : Nonempty U := Fintype.card_pos_iff.mp ha
  obtain ⟨C, M, hCM⟩ := exists_good_coefficients F hbal ha hab
  refine ⟨C, M, ?_⟩
  intro K _ _ _ hq
  obtain ⟨c, _, hcopies, hedges⟩ := hCM K hq
  exact ⟨c, polynomialGraph_isBipartite c, hedges,
    fun t ht => power_free_of_rooted_copy_bound F hroots _ hcopies ht⟩

end Construction

/- ## Dyadic fields and the all-size lower bound -/

section Asymptotics

variable {R U : Type} [Fintype R] [Fintype U]
  (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]

/-- Apply the finite-field construction to actual fields of order `2^k`, with
`k > 0`. The field-size threshold and the petal threshold are independent of
one another, and each dyadic host avoids all the indicated powers at once. -/
theorem exists_dyadic_extremal_lower (hroots : RootsIndependent F)
    (hbal : Union.Balanced F) (ha : 0 < Fintype.card U)
    (hab : Fintype.card U < F.edgeFinset.card) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, T ≤ t →
      (1 / 2 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (2 * F.edgeFinset.card - Fintype.card U) ≤
        (extremalNumber (2 * (2 ^ k) ^ F.edgeFinset.card) (power F (Fin t)) : ℝ) := by
  classical
  obtain ⟨C, M, hCM⟩ := exists_finite_field_construction F hroots hbal ha hab
  refine ⟨M + 1, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * C + 1)] with k hk
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hk0 : k ≠ 0 := by omega
  have hcard : Fintype.card K = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k hk0
  have hq : 2 * C ≤ Fintype.card K := by
    rw [hcard]
    exact (by omega : 2 * C ≤ k).trans Nat.lt_two_pow_self.le
  obtain ⟨c, _, hedges, hfree⟩ := hCM K hq
  intro t ht
  apply ExtremalAsymptotics.le_extremalNumber_of_free
    (G := polynomialGraph c) (hfree := hfree t (by omega))
  · rw [Incidence.card_vertex, hcard]
  · simpa only [hcard] using hedges

/-- **Bukh–Conlon lower bound, uniform in the number of petals.** A finite balanced
independent-root graph, with `0 < a < b` and no isolated vertices, has
`ex(n,F^t) ≥ c*n^(2-a/b)` for all sufficiently large `n` and every `t ≥ T`.
Both `c` and the threshold in `n` are independent of `t`. The source need not
be bipartite for this lower-bound assertion. -/
theorem bukhConlon_lower_uniform (hroots : RootsIndependent F)
    (hbal : Union.Balanced F) (ha : 0 < Fintype.card U)
    (hab : Fintype.card U < F.edgeFinset.card)
    (hno : ∀ v, ∃ w, F.Adj v w) :
    ∃ T : ℕ, 1 ≤ T ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, T ≤ t →
        c * (n : ℝ) ^ (2 - (Fintype.card U : ℝ) / (F.edgeFinset.card : ℝ)) ≤
          (extremalNumber n (power F (Fin t)) : ℝ) := by
  obtain ⟨T, hT, hdyadic⟩ := exists_dyadic_extremal_lower F hroots hbal ha hab
  let : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hnoT := power_no_isolated (P := Fin T) F hroots hno
  obtain ⟨c, hc, hlarge⟩ :=
    ExtremalAsymptotics.exists_pos_eventually_rpow_lower_of_dyadic_nat
      (ExtremalAsymptotics.extremalNumber_real_monotone (power F (Fin T)) hnoT)
      (by omega : 1 ≤ F.edgeFinset.card) (by omega : Fintype.card U ≤ 2 * F.edgeFinset.card)
      (by norm_num : (0 : ℝ) < 1 / 2) (hdyadic.mono (fun _ hk => hk T le_rfl))
  refine ⟨T, hT, c, hc, ?_⟩
  filter_upwards [hlarge] with n hn
  intro t ht
  exact hn.trans (Nat.cast_le.mpr (extremalNumber_power_mono F n ht))

/-- The usual quantifier order for the lower bound. In fact `c` can be chosen
before `t`, and the stronger uniform host-size assertion is proved above. -/
theorem bukhConlon_lower (hroots : RootsIndependent F)
    (hbal : Union.Balanced F) (ha : 0 < Fintype.card U)
    (hab : Fintype.card U < F.edgeFinset.card)
    (hno : ∀ v, ∃ w, F.Adj v w) :
    ∃ T : ℕ, 1 ≤ T ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, T ≤ t →
      ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ (2 - (Fintype.card U : ℝ) / (F.edgeFinset.card : ℝ)) ≤
          (extremalNumber n (power F (Fin t)) : ℝ) := by
  obtain ⟨T, hT, c, hc, hlarge⟩ := bukhConlon_lower_uniform F hroots hbal ha hab hno
  exact ⟨T, hT, c, hc, fun t ht => hlarge.mono (fun _ hn => hn t ht)⟩

/-- Relabelled bipartite version, on exactly `r+t*a` vertices. The proof supplies
both bipartiteness of the forbidden powers and the genuine all-size lower bound. -/
theorem bukhConlon_lower_overFin (hroots : RootsIndependent F)
    (hbal : Union.Balanced F) (ha : 0 < Fintype.card U)
    (hab : Fintype.card U < F.edgeFinset.card)
    (hno : ∀ v, ∃ w, F.Adj v w) (hbip : F.IsBipartite) :
    ∃ T : ℕ, 1 ≤ T ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, T ≤ t →
      (powerOverFin F (Fin t)).IsBipartite ∧
      ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ (2 - (Fintype.card U : ℝ) / (F.edgeFinset.card : ℝ)) ≤
          (extremalNumber n (powerOverFin F (Fin t)) : ℝ) := by
  obtain ⟨T, hT, c, hc, hlarge⟩ := bukhConlon_lower F hroots hbal ha hab hno
  refine ⟨T, hT, c, hc, fun t ht => ⟨isBipartite_powerOverFin F (Fin t) hbip, ?_⟩⟩
  simpa only [← extremalNumber_congr_right (powerOverFinIso F (Fin t))] using hlarge t ht

end Asymptotics

end Erdos571.AlgebraicLower
