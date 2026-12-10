import Submission.CoordinateCertificates
import Submission.FiniteConfigurations
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# A conditional inversion reduction for Erdős 213

A *weak* configuration has rational pairwise distances, no four collinear points,
and no four cospherical points. Inverting about any of its vertices and deleting
that vertex gives a rational-distance configuration in strong general position,
with one fewer point. A positive integral dilation then makes all distances integral.

Consequently, unbounded existence of weak finite configurations is equivalent to
existence of `Config.Exists n` for every `n` (or every `n ≥ 4`). These are conditional
reductions only: no unbounded family, and no solution of Erdős 213, is asserted.

The private geometric argument uses the equation
`a * dist p o ^ 2 + b * (p 0 - o 0) + c * (p 1 - o 1) + d = 0`.
For nontrivial coefficients its locus is a line or a circle (possibly empty or
degenerate). Away from `o`, unit inversion exchanges `a` and `d`.
-/

open EuclideanGeometry

namespace Erdos213.InversionReduction

/-- The weaker general-position condition: no four collinear, no four cospherical,
and rational pairwise distances. Finiteness is not part of this predicate. -/
def WeakAdmissible (S : Set ℝ²) : Prop :=
  (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Collinear ℝ Q) ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))

/-- Strong general position, with rational rather than integer distances. -/
def RationalAdmissible (S : Set ℝ²) : Prop :=
  NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))

/-- A weak finite configuration of exactly `n` points. -/
def WeakExists (n : ℕ) : Prop :=
  ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ WeakAdmissible S

private noncomputable def equation (o : ℝ²) (a b c d : ℝ) (p : ℝ²) : ℝ :=
  a * dist p o ^ 2 + b * (p 0 - o 0) + c * (p 1 - o 1) + d

private lemma collinear_equation {S : Set ℝ²} (o : ℝ²) (h : Collinear ℝ S) :
    ∃ b c d : ℝ, (b ≠ 0 ∨ c ≠ 0) ∧ ∀ p ∈ S, equation o 0 b c d p = 0 := by
  obtain ⟨q, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd S).mp h
  by_cases hv0 : v 0 = 0
  · refine ⟨1, 0, -(q 0 - o 0), Or.inl one_ne_zero, ?_⟩
    intro p hp
    obtain ⟨t, rfl⟩ := hv p hp
    simp [equation, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, hv0]
  · refine ⟨v 1, -v 0, -(v 1 * (q 0 - o 0)) + v 0 * (q 1 - o 1),
      Or.inr (neg_ne_zero.mpr hv0), ?_⟩
    intro p hp
    obtain ⟨t, rfl⟩ := hv p hp
    simp only [equation, zero_mul, zero_add, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring

private lemma collinear_of_linear_equation {S : Set ℝ²} (o : ℝ²) (b c d : ℝ)
    (hbc : b ≠ 0 ∨ c ≠ 0) (h : ∀ p ∈ S, equation o 0 b c d p = 0) :
    Collinear ℝ S := by
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨q, hq⟩
  · exact collinear_empty ℝ ℝ²
  have hdiff (p : ℝ²) (hp : p ∈ S) : b * (p 0 - q 0) + c * (p 1 - q 1) = 0 := by
    have hp' := h p hp
    have hq' := h q hq
    dsimp [equation] at hp' hq'
    nlinarith
  apply (collinear_iff_of_mem hq).mpr
  by_cases hb : b = 0
  · have hc : c ≠ 0 := hbc.resolve_left (not_not.mpr hb)
    refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩
    intro p hp
    have hp1 : p 1 = q 1 := by
      have hd := hdiff p hp
      rw [hb, zero_mul, zero_add, mul_eq_zero] at hd
      exact sub_eq_zero.mp (hd.resolve_left hc)
    refine ⟨p 0 - q 0, ?_⟩
    ext i
    fin_cases i <;> simp [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, hp1]
  · refine ⟨WithLp.toLp 2 ![-c, b], ?_⟩
    intro p hp
    refine ⟨(p 1 - q 1) / b, ?_⟩
    have hd := hdiff p hp
    ext i
    fin_cases i
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change p 0 = (p 1 - q 1) / b * -c + q 0
      field_simp
      nlinarith
    · simp [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, hb]

private lemma collinear_or_cospherical_of_equation {S : Set ℝ²} (o : ℝ²)
    (a b c d : ℝ) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (h : ∀ p ∈ S, equation o a b c d p = 0) :
    Collinear ℝ S ∨ Cospherical S := by
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨q, hq⟩
  · exact Or.inl (collinear_empty ℝ ℝ²)
  by_cases ha : a = 0
  · subst a
    have hbc : b ≠ 0 ∨ c ≠ 0 := by
      by_contra hbc
      push Not at hbc
      rcases hbc with ⟨rfl, rfl⟩
      have hd : d = 0 := by simpa [equation] using h q hq
      simp [hd] at hn
    exact Or.inl (collinear_of_linear_equation o b c d hbc h)
  · let center : ℝ² := WithLp.toLp 2 ![o 0 - b / (2 * a), o 1 - c / (2 * a)]
    have hid (p : ℝ²) : equation o a b c d p =
        a * dist p center ^ 2 + d - (b ^ 2 + c ^ 2) / (4 * a) := by
      simp only [equation, Certificate.dist_sq]
      dsimp [center]
      field_simp
      ring
    refine Or.inr ⟨center, dist q center, ?_⟩
    intro p hp
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    apply mul_left_cancel₀ ha
    have hp' := h p hp
    have hq' := h q hq
    rw [hid] at hp' hq'
    linarith

private lemma circle_equation (o center p : ℝ²) (r : ℝ) (h : dist p center = r) :
    equation o 1 (2 * (o 0 - center 0)) (2 * (o 1 - center 1))
      (dist o center ^ 2 - r ^ 2) p = 0 := by
  have hd := congrArg (fun x : ℝ => x ^ 2) h
  rw [Certificate.dist_sq] at hd
  simp only [equation, Certificate.dist_sq, one_mul]
  nlinarith

private lemma equation_inversion (o p : ℝ²) (a b c d : ℝ) (hp : p ≠ o) :
    equation o a b c d (inversion o 1 p) * dist p o ^ 2 = equation o d b c a p := by
  have hc (i : Fin 2) : inversion o 1 p i - o i = (p i - o i) / dist p o ^ 2 := by
    simp only [inversion, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, div_pow, one_pow]
    ring
  dsimp [equation]
  rw [dist_inversion_center, hc 0, hc 1]
  have hd : dist p o ≠ 0 := dist_ne_zero.mpr hp
  field_simp
  ring

private lemma equation_of_inversion {o p : ℝ²} {a b c d : ℝ} (hp : p ≠ o)
    (h : equation o a b c d (inversion o 1 p) = 0) : equation o d b c a p = 0 := by
  rw [← equation_inversion o p a b c d hp, h, zero_mul]

private lemma insert_collinear_or_cospherical_of_inversion_collinear
    {S : Set ℝ²} {o : ℝ²} (ho : o ∉ S) (h : Collinear ℝ (inversion o 1 '' S)) :
    Collinear ℝ (insert o S) ∨ Cospherical (insert o S) := by
  obtain ⟨b, c, d, hbc, he⟩ := collinear_equation o h
  apply collinear_or_cospherical_of_equation o d b c 0
  · rcases hbc with hb | hc
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hc))
  · intro p hp
    rcases hp with rfl | hp
    · simp [equation]
    · apply equation_of_inversion (o := o) (p := p) (fun hpo => ho (hpo ▸ hp))
      exact he _ (Set.mem_image_of_mem _ hp)

private lemma collinear_or_cospherical_of_inversion_cospherical
    {S : Set ℝ²} {o : ℝ²} (ho : o ∉ S) (h : Cospherical (inversion o 1 '' S)) :
    Collinear ℝ S ∨ Cospherical S := by
  obtain ⟨center, r, hr⟩ := h
  apply collinear_or_cospherical_of_equation o (dist o center ^ 2 - r ^ 2)
    (2 * (o 0 - center 0)) (2 * (o 1 - center 1)) 1
  · exact Or.inr (Or.inr (Or.inr one_ne_zero))
  · intro p hp
    apply equation_of_inversion (o := o) (p := p) (fun hpo => ho (hpo ▸ hp))
    exact circle_equation o center _ r (hr _ (Set.mem_image_of_mem _ hp))

/-- Invert about a vertex and delete it. The weak condition becomes strong general
position, and rational pairwise distances remain rational. No finiteness is needed. -/
theorem rationalAdmissible_inversion_delete {S : Set ℝ²} {o : ℝ²}
    (hS : WeakAdmissible S) (ho : o ∈ S) :
    RationalAdmissible (inversion o 1 '' (S \ {o})) := by
  have hinj : Function.Injective (inversion o 1 : ℝ² → ℝ²) :=
    inversion_injective o one_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz hcol
    have hxo : x ≠ o := fun h => hx.2 (by simp [h])
    have hyo : y ≠ o := fun h => hy.2 (by simp [h])
    have hzo : z ≠ o := fun h => hz.2 (by simp [h])
    have hxy' := ne_of_apply_ne (inversion o 1) hxy
    have hyz' := ne_of_apply_ne (inversion o 1) hyz
    have hxz' := ne_of_apply_ne (inversion o 1) hxz
    have hQ : ({o, x, y, z} : Set ℝ²) ⊆ S ∧ ({o, x, y, z} : Set ℝ²).ncard = 4 := by
      constructor
      · intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ho
        · exact hx.1
        · exact hy.1
        · exact hz.1
      · exact Set.ncard_eq_four.mpr
          ⟨o, x, y, z, hxo.symm, hyo.symm, hzo.symm, hxy', hxz', hyz', rfl⟩
    have hc' : Collinear ℝ (inversion o 1 '' ({x, y, z} : Set ℝ²)) := by
      simpa only [Set.image_insert_eq, Set.image_singleton] using hcol
    rcases insert_collinear_or_cospherical_of_inversion_collinear
      (by simp [hxo.symm, hyo.symm, hzo.symm] : o ∉ ({x, y, z} : Set ℝ²)) hc' with h | h
    · exact hS.1 _ hQ h
    · exact hS.2.1 _ hQ h
  · rintro Q ⟨hQ, hcard⟩ hc
    let P := inversion o 1 '' Q
    have hP : P ⊆ S \ {o} := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hQ hq
      simpa only [inversion_inversion o one_ne_zero] using hp
    have hPcard : P.ncard = 4 := (Set.ncard_image_of_injective Q hinj).trans hcard
    have hPo : o ∉ P := fun h => (hP h).2 (Set.mem_singleton o)
    have hPc : Cospherical (inversion o 1 '' P) := by
      simpa only [P, Set.image_image, Function.comp_def,
        inversion_inversion o one_ne_zero, Set.image_id'] using hc
    rcases collinear_or_cospherical_of_inversion_cospherical hPo hPc with h | h
    · exact hS.1 P ⟨hP.trans Set.sdiff_subset, hPcard⟩ h
    · exact hS.2.1 P ⟨hP.trans Set.sdiff_subset, hPcard⟩ h
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    have hpo : p ≠ o := fun h => hp.2 (by simp [h])
    have hqo : q ≠ o := fun h => hq.2 (by simp [h])
    obtain ⟨r, hr⟩ := hS.2.2 hp.1 hq.1 (ne_of_apply_ne (inversion o 1) hpq)
    obtain ⟨s, hs⟩ := hS.2.2 hp.1 ho hpo
    obtain ⟨t, ht⟩ := hS.2.2 hq.1 ho hqo
    refine ⟨r / (s * t), ?_⟩
    rw [dist_inversion_inversion hpo hqo, Rat.cast_div, Rat.cast_mul, hr, hs, ht]
    ring

/-- The finite inversion-and-deletion reduction, including its exact cardinality. -/
theorem inversion_delete {S : Set ℝ²} {o : ℝ²} (hfin : S.Finite)
    (hS : WeakAdmissible S) (ho : o ∈ S) :
    let T := inversion o 1 '' (S \ {o})
    T.Finite ∧ T.ncard = S.ncard - 1 ∧ RationalAdmissible T := by
  refine ⟨hfin.sdiff.image _, ?_, rationalAdmissible_inversion_delete hS ho⟩
  rw [Set.ncard_image_of_injective _ (inversion_injective o one_ne_zero),
    Set.ncard_sdiff_singleton_of_mem ho]


private lemma collinear_smul {S : Set ℝ²} (k : ℝ) (h : Collinear ℝ S) :
    Collinear ℝ ((fun p : ℝ² => k • p) '' S) := by
  obtain ⟨q, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd S).mp h
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨k • q, k • v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨t, rfl⟩ := hv p hp
  refine ⟨t, ?_⟩
  simp [vadd_eq_add, smul_add, smul_smul, mul_comm]

private lemma cospherical_smul {S : Set ℝ²} (k : ℝ) (h : Cospherical S) :
    Cospherical ((fun p : ℝ² => k • p) '' S) := by
  obtain ⟨q, r, hr⟩ := h
  refine ⟨k • q, ‖k‖ * r, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [dist_smul₀, hr p hp]

private lemma nonTrilinear_smul {S : Set ℝ²} {k : ℝ} (hk : k ≠ 0)
    (hS : NonTrilinear S) : NonTrilinear ((fun p : ℝ² => k • p) '' S) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hqr hpr hcol
  apply hS hp hq hr (ne_of_apply_ne (fun x : ℝ² => k • x) hpq)
    (ne_of_apply_ne (fun x : ℝ² => k • x) hqr) (ne_of_apply_ne (fun x : ℝ² => k • x) hpr)
  have hc := collinear_smul k⁻¹ hcol
  simpa only [Set.image_insert_eq, Set.image_singleton, smul_smul, inv_mul_cancel₀ hk,
    one_smul] using hc

private lemma no_four_cospherical_smul {S : Set ℝ²} {k : ℝ} (hk : k ≠ 0)
    (hS : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    ∀ Q : Set ℝ², Q ⊆ (fun p : ℝ² => k • p) '' S ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQ, hcard⟩ hc
  let P := (fun p : ℝ² => k⁻¹ • p) '' Q
  have hP : P ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hQ hq
    simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using hp
  have hPcard : P.ncard = 4 :=
    (Set.ncard_image_of_injective Q (smul_right_injective ℝ² (inv_ne_zero hk))).trans hcard
  exact hS P ⟨hP, hPcard⟩ (cospherical_smul k⁻¹ hc)

/-- Clear rational distance denominators without losing general position. The
scale is a positive natural number, and both finiteness and cardinality are preserved. -/
theorem exists_pos_nat_scale_admissible {S : Set ℝ²} (hfin : S.Finite)
    (hS : RationalAdmissible S) :
    ∃ N : ℕ, 0 < N ∧
      let T := (fun p : ℝ² => (N : ℝ) • p) '' S
      T.Finite ∧ T.ncard = S.ncard ∧ Config.Admissible T := by
  obtain ⟨N, hN, hTfin, hTcard, hTd⟩ :=
    Config.exists_pos_nat_scale_integer_distances hfin hS.2.2
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  exact ⟨N, hN, hTfin, hTcard, nonTrilinear_smul hN0 hS.1,
    no_four_cospherical_smul hN0 hS.2.1, hTd⟩

/-- A weak finite configuration becomes an integral-distance configuration in
strong general position by deleting a vertex, inverting about it, and scaling by
a positive integer. The image has exactly one fewer point. -/
theorem scale_inversion_delete {S : Set ℝ²} {o : ℝ²} (hfin : S.Finite)
    (hS : WeakAdmissible S) (ho : o ∈ S) :
    ∃ N : ℕ, 0 < N ∧
      let T := (fun p : ℝ² => (N : ℝ) • p) '' (inversion o 1 '' (S \ {o}))
      T.Finite ∧ T.ncard = S.ncard - 1 ∧ Config.Admissible T := by
  obtain ⟨hTfin, hTcard, hT⟩ := inversion_delete hfin hS ho
  obtain ⟨N, hN, hUfin, hUcard, hU⟩ := exists_pos_nat_scale_admissible hTfin hT
  exact ⟨N, hN, hUfin, hUcard.trans hTcard, hU⟩

/-- Existence of a weak `n`-point configuration implies `Config.Exists (n - 1)`.
The case `n = 0` is included using the empty configuration. -/
theorem exists_pred_of_weak {n : ℕ} (h : WeakExists n) : Config.Exists (n - 1) := by
  obtain ⟨S, hfin, rfl, hS⟩ := h
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨o, ho⟩
  · refine ⟨∅, Set.finite_empty, by simp, ?_, ?_, ?_⟩
    · intro p hp
      simp at hp
    · rintro Q ⟨hQ, hcard⟩
      have hQempty : Q = ∅ := Set.subset_empty_iff.mp hQ
      simp [hQempty] at hcard
    · intro p hp
      simp at hp
  · obtain ⟨N, _, hTfin, hTcard, hT⟩ := scale_inversion_delete hfin hS ho
    exact ⟨_, hTfin, hTcard, hT⟩

/-- Strong integral-distance admissibility implies weak rational-distance admissibility. -/
theorem weakAdmissible_of_admissible {S : Set ℝ²} (hS : Config.Admissible S) :
    WeakAdmissible S := by
  refine ⟨?_, hS.2.1, ?_⟩
  · rintro Q ⟨hQ, hcard⟩ hc
    obtain ⟨a, b, c, d, hab, hac, _, hbc, _, _, rfl⟩ := Set.ncard_eq_four.mp hcard
    apply hS.1 (hQ (by simp)) (hQ (by simp)) (hQ (by simp)) hab hbc hac
    refine Collinear.subset ?_ hc
    intro p hp
    rcases hp with rfl | rfl | rfl <;> simp
  · intro p hp q hq hpq
    obtain ⟨z, hz⟩ := hS.2.2 hp hq hpq
    exact ⟨(z : ℚ), by simpa only [Rat.cast_intCast] using hz⟩

/-- The easy direction does not lose a point. -/
theorem weakExists_of_exists {n : ℕ} (h : Config.Exists n) : WeakExists n := by
  obtain ⟨S, hfin, hcard, hS⟩ := h
  exact ⟨S, hfin, hcard, weakAdmissible_of_admissible hS⟩

/-- The global reduction: unbounded weak finite configurations exist if and only
if strong integral-distance configurations exist at every cardinality. -/
theorem weak_unbounded_iff_all :
    (∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ WeakExists n) ↔ (∀ n : ℕ, Config.Exists n) := by
  constructor
  · intro h n
    obtain ⟨k, hk, hw⟩ := h (n + 1)
    exact Config.exists_of_le (exists_pred_of_weak hw) (by omega)
  · intro h B
    exact ⟨B, le_rfl, weakExists_of_exists (h B)⟩

/-- The same equivalence with the original restriction `4 ≤ n` on the strong side. -/
theorem weak_unbounded_iff_all_ge_four :
    (∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ WeakExists n) ↔
      (∀ n : ℕ, 4 ≤ n → Config.Exists n) := by
  constructor
  · intro h n _
    exact weak_unbounded_iff_all.mp h n
  · intro h B
    obtain ⟨n, hBn, hn⟩ := Config.all_ge_four_iff_unbounded.mp h B
    exact ⟨n, hBn, weakExists_of_exists hn⟩

/-- A directly set-theoretic version of the global reduction. -/
theorem weak_sets_unbounded_iff_all_ge_four :
    (∀ B : ℕ, ∃ S : Set ℝ², S.Finite ∧ B ≤ S.ncard ∧ WeakAdmissible S) ↔
      (∀ n : ℕ, 4 ≤ n → Config.Exists n) := by
  rw [← weak_unbounded_iff_all_ge_four]
  constructor
  · intro h B
    obtain ⟨S, hfin, hB, hS⟩ := h B
    exact ⟨S.ncard, hB, S, hfin, rfl, hS⟩
  · intro h B
    obtain ⟨n, hB, S, hfin, hcard, hS⟩ := h B
    exact ⟨S, hfin, hcard.symm ▸ hB, hS⟩

end Erdos213.InversionReduction
