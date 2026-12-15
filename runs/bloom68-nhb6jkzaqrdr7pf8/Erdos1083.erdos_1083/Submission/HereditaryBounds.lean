import Submission.RichPoints

/-!
# Hereditary Distance Bounds and the Hyperplane-Point Incidence Bound

This file proves the key geometric non-clustering lemmas that connect `distinctDistances P` to the
incidence structure of the Cayley `(d - 1)`-flats `Flat a p` in `ℝ^m × ℝ^(m + 1)`:

1. **Collinear Point Bound (`card_collinear_le_two_mul_distinctDistances_add_one`)**:
   Any affine line `{v₀ + t • v₁ | t : ℝ}` in `ℝ^d` contains at most `2 * distinctDistances P + 1`
   points of `P`.
2. **Vector Identity on Tangent Hyperplanes (`two_smul_base_eq_of_mem_flat_of_flat_subset_hyperplane`)**:
   If `z ∈ Flat a p` and `Flat a p ⊆ Hyperplane α β c`, then the base point `a` satisfies the
   explicit linear relation
   `(2 * β_m) • a = v₀(z, α, β) - (p - a)_m • v₁(z, β)`,
   constraining `a` to a single 1-dimensional line determined purely by `z` and `(α, β)`.
3. **Hyperplane-Point Incidence Bound (`card_flats_through_point_subset_hyperplane_le`)**:
   For any generic `P ⊆ ℝ^(m + 1)`, any point `z ∈ ℝ^m × ℝ^(m + 1)`, and any proper affine
   hyperplane `Hyperplane α β c` (`(α, β) ≠ (0, 0)`), at most `2 * distinctDistances P + 1` flats
   of `P ×ˢ P` can simultaneously pass through `z` and be contained in `Hyperplane α β c`.
4. **Bijective Foliation Slice (`exists_foliation_slice_ne_zero`)**:
   For any non-zero function `Q` on `ℝ^m × ℝ^(m + 1)` and any `a ∈ ℝ^(m + 1)`, there exists
   `x₀ ∈ ℝ^m` such that the slice `p ↦ Q(x₀, (p + a) - A(x₀)(p - a))` is not identically zero
   and vanishes on `{p ∈ P | Flat a p ⊆ {z | Q z = 0}}`.
-/

suppress_compilation

namespace Erdos1083

open scoped EuclideanGeometry Finset InnerProductSpace
open Finset

/-
## Section 1: Collinear Point Bound in `ℝ^d`
-/

open Classical in
/-- Any affine line `{v₀ + t • v₁ | t : ℝ}` in a real normed space `X` contains at most
`2 * distinctDistances P + 1` points of a finite set `P ⊆ X`. -/
theorem card_collinear_le_two_mul_distinctDistances_add_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (P : Finset X)
    (v₀ v₁ : X) :
    #{a ∈ P | ∃ t : ℝ, a = v₀ + t • v₁} ≤ 2 * distinctDistances P + 1 := by
  let L := {a ∈ P | ∃ t : ℝ, a = v₀ + t • v₁}
  change #L ≤ 2 * distinctDistances P + 1
  by_cases hL : L.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hL
    have ha₀_mem : a₀ ∈ P ∧ ∃ t : ℝ, a₀ = v₀ + t • v₁ := Finset.mem_filter.mp ha₀
    rcases ha₀_mem with ⟨ha₀P, t₀, ht₀⟩
    rw [← Finset.card_erase_add_one ha₀]
    refine Nat.add_le_add_right ?_ 1
    by_cases hv₁ : v₁ = 0
    · have hempty : L.erase a₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rcases Finset.mem_erase.mp ha with ⟨hne, haL⟩
        rcases (Finset.mem_filter.mp haL).2 with ⟨t, ht⟩
        apply hne
        simp [ht, ht₀, hv₁]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hnorm_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁
      have hnorm_ne : ‖v₁‖ ≠ 0 := hnorm_pos.ne'
      have hsub_biUnion :
          L.erase a₀ ⊆ (distanceSet P).biUnion (fun r ↦ {a ∈ L.erase a₀ | dist a a₀ = r}) := by
        intro a ha
        rcases Finset.mem_erase.mp ha with ⟨hne, haL⟩
        have haP : a ∈ P := (Finset.mem_filter.mp haL).1
        have hmem_D : dist a a₀ ∈ distanceSet P := by
          rw [distanceSet, Finset.mem_image]
          exact ⟨(a, a₀), Finset.mem_offDiag.mpr ⟨haP, ha₀P, hne⟩, rfl⟩
        rw [Finset.mem_biUnion]
        exact ⟨dist a a₀, hmem_D, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      calc #(L.erase a₀)
          ≤ #((distanceSet P).biUnion (fun r ↦ {a ∈ L.erase a₀ | dist a a₀ = r})) :=
            Finset.card_le_card hsub_biUnion
        _ ≤ ∑ r ∈ distanceSet P, #{a ∈ L.erase a₀ | dist a a₀ = r} :=
            Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ distanceSet P, 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            let p₁ := a₀ + (r / ‖v₁‖) • v₁
            let p₂ := a₀ + (-(r / ‖v₁‖)) • v₁
            have hsub : {a ∈ L.erase a₀ | dist a a₀ = r} ⊆ ({p₁, p₂} : Finset X) := by
              intro a ha
              simp only [Finset.mem_filter, Finset.mem_erase] at ha
              rcases ha with ⟨⟨_, haL⟩, hdist⟩
              rcases (Finset.mem_filter.mp haL).2 with ⟨t, ht⟩
              have ha_diff : a - a₀ = (t - t₀) • v₁ := by
                rw [ht, ht₀, add_sub_add_left_eq_sub, sub_smul]
              have ha_eq : a = a₀ + (t - t₀) • v₁ := by
                rw [← ha_diff, add_sub_cancel]
              have habs : |t - t₀| = r / ‖v₁‖ := by
                rw [eq_div_iff hnorm_ne, ← hdist, dist_eq_norm, ha_diff, norm_smul,
                  Real.norm_eq_abs]
              simp only [Finset.mem_insert, Finset.mem_singleton, p₁, p₂]
              rcases abs_cases (t - t₀) with ⟨h1, _⟩ | ⟨h2, _⟩
              · left
                rw [ha_eq, ← habs, h1]
              · right
                rw [ha_eq, ← habs, h2, neg_neg]
            exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        _ = 2 * distinctDistances P := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, distinctDistances]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hL, Finset.card_empty]
    exact Nat.zero_le _

/-
## Section 2: Vector Identity on Tangent Hyperplanes and Point-Hyperplane Flat Bound
-/

/-- Extension of `α ∈ ℝ^m` by `0` in the last coordinate to `ℝ^(m + 1)`. -/
noncomputable def extZero {m : ℕ} (α : ℝ^m) : ℝ^(m + 1) :=
  WithLp.toLp 2 (Fin.lastCases (0 : ℝ) (fun i : Fin m ↦ α.ofLp i))

@[simp]
lemma extZero_ofLp_last {m : ℕ} (α : ℝ^m) :
    (extZero α).ofLp (Fin.last m) = 0 := by
  simp [extZero]

@[simp]
lemma extZero_ofLp_castSucc {m : ℕ} (α : ℝ^m) (i : Fin m) :
    (extZero α).ofLp i.castSucc = α.ofLp i := by
  simp [extZero]

lemma extZero_eq_zero_iff {m : ℕ} (α : ℝ^m) :
    extZero α = 0 ↔ α = 0 := by
  constructor
  · intro h
    ext i
    have hi := congr_fun (congr_arg WithLp.ofLp h) i.castSucc
    simpa using hi
  · rintro rfl
    ext k
    refine Fin.lastCases ?_ ?_ k <;> simp

/-- If `Flat a p ⊆ Hyperplane α beta c`, then
`beta_m • (p - a) = extZero α + (p - a)_m • beta`. -/
theorem smul_sub_eq_of_flat_subset_hyperplane {m : ℕ} {a p : ℝ^(m + 1)}
    {α : ℝ^m} {beta : ℝ^(m + 1)} {c : ℝ}
    (hsub : Flat a p ⊆ Hyperplane α beta c) :
    beta.ofLp (Fin.last m) • (p - a) =
      extZero α + (p - a).ofLp (Fin.last m) • beta := by
  have hmem : ∀ x : ℝ^m, ⟪α, x⟫_ℝ + ⟪beta, (p + a) - skewAct x (p - a)⟫_ℝ = c := by
    intro x
    exact hsub (rfl : ((x, (p + a) - skewAct x (p - a)) : ℝ^m × ℝ^(m + 1)).2 =
      (p + a) - skewAct x (p - a))
  have h0 := hmem 0
  have hskew0 : skewAct (0 : ℝ^m) (p - a) = 0 := by
    ext k; refine Fin.lastCases ?_ ?_ k <;> simp [skewAct]
  rw [inner_zero_right, zero_add, hskew0, sub_zero] at h0
  have hlin : ∀ x : ℝ^m, ⟪α, x⟫_ℝ = ⟪beta, skewAct x (p - a)⟫_ℝ := by
    intro x
    have hx := hmem x
    rw [inner_sub_right, h0] at hx
    linarith
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [mul_comm]
  · have hi := hlin (PiLp.single 2 i 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_castSucc, skewAct_ofLp_last] at hi
    simp only [skewAct_ofLp_castSucc, PiLp.single_apply] at hi
    have hsum0 : ∑ j : Fin m, (if j = i then (1 : ℝ) else 0) * α.ofLp j = α.ofLp i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have hsum1 : ∑ j : Fin m, -(p - a).ofLp (Fin.last m) * (if j = i then 1 else 0) *
        beta.ofLp j.castSucc = -(p - a).ofLp (Fin.last m) * beta.ofLp i.castSucc := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have hsum2 : ∑ j : Fin m, (p - a).ofLp j.castSucc * (if j = i then 1 else 0) =
        (p - a).ofLp i.castSucc := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hsum0, hsum1, hsum2] at hi
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, extZero_ofLp_castSucc]
    linarith

/-- If `z ∈ Flat a p` and `Flat a p ⊆ Hyperplane α beta c`, then `a` satisfies the linear
collinearity relation
`(2 * beta_m) • a = (beta_m • z.2 - (extZero α - skewAct z.1 (extZero α))) -
  (p - a)_m • (beta - skewAct z.1 beta)`. -/
theorem two_smul_base_eq_of_mem_flat_of_flat_subset_hyperplane {m : ℕ}
    {a p : ℝ^(m + 1)} {z : ℝ^m × ℝ^(m + 1)} {α : ℝ^m} {beta : ℝ^(m + 1)} {c : ℝ}
    (hz : z ∈ Flat a p) (hsub : Flat a p ⊆ Hyperplane α beta c) :
    (2 * beta.ofLp (Fin.last m)) • a =
      (beta.ofLp (Fin.last m) • z.2 - (extZero α - skewAct z.1 (extZero α))) -
        (p - a).ofLp (Fin.last m) • (beta - skewAct z.1 beta) := by
  have hx2 : z.2 = (p + a) - skewAct z.1 (p - a) := hz
  have h2a : (2 : ℝ) • a = z.2 - ((p - a) - skewAct z.1 (p - a)) := by
    rw [hx2]
    ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hbm_u := smul_sub_eq_of_flat_subset_hyperplane hsub
  have hskew_smul : ∀ (r : ℝ) (v : ℝ^(m + 1)), skewAct z.1 (r • v) = r • skewAct z.1 v := by
    intro r v
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [skewAct_ofLp_last, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [skewAct_ofLp_castSucc, PiLp.smul_apply, smul_eq_mul]
      ring
  have hskew_add : ∀ (v₁ v₂ : ℝ^(m + 1)),
      skewAct z.1 (v₁ + v₂) = skewAct z.1 v₁ + skewAct z.1 v₂ := by
    intro v₁ v₂
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [skewAct_ofLp_last, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    · simp only [skewAct_ofLp_castSucc, PiLp.add_apply]
      ring
  calc (2 * beta.ofLp (Fin.last m)) • a
      = beta.ofLp (Fin.last m) • ((2 : ℝ) • a) := by rw [mul_comm, mul_smul]
    _ = beta.ofLp (Fin.last m) • z.2 -
          (beta.ofLp (Fin.last m) • (p - a) -
            skewAct z.1 (beta.ofLp (Fin.last m) • (p - a))) := by
        rw [h2a, smul_sub, smul_sub, hskew_smul]
    _ = (beta.ofLp (Fin.last m) • z.2 - (extZero α - skewAct z.1 (extZero α))) -
          (p - a).ofLp (Fin.last m) • (beta - skewAct z.1 beta) := by
        rw [hbm_u, hskew_add, hskew_smul, smul_sub]
        abel

open Classical in
/-- **Hyperplane-Point Incidence Bound**: For any generic point set `P ⊆ ℝ^(m + 1)`, any point
`z ∈ ℝ^m × ℝ^(m + 1)`, and any proper affine hyperplane `Hyperplane α beta c` (`(α, beta) ≠ (0, 0)`),
at most `2 * distinctDistances P + 1` flats of `P ×ˢ P` can simultaneously pass through `z` and
be contained in `Hyperplane α beta c`. -/
theorem card_flats_through_point_subset_hyperplane_le {m : ℕ} (P : Finset (ℝ^(m + 1)))
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    (z : ℝ^m × ℝ^(m + 1)) {α : ℝ^m} {beta : ℝ^(m + 1)} {c : ℝ} (hαβ : (α, beta) ≠ (0, 0)) :
    #{f ∈ P ×ˢ P | z ∈ Flat f.1 f.2 ∧ Flat f.1 f.2 ⊆ Hyperplane α beta c} ≤
      2 * distinctDistances P + 1 := by
  let S := {f ∈ P ×ˢ P | z ∈ Flat f.1 f.2 ∧ Flat f.1 f.2 ⊆ Hyperplane α beta c}
  change #S ≤ 2 * distinctDistances P + 1
  by_cases hbm : beta.ofLp (Fin.last m) = 0
  · have hle1 : #S ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro f₁ f₂ hf₁ hf₂
      simp only [S, Finset.mem_filter, Finset.mem_product] at hf₁ hf₂
      rcases hf₁ with ⟨⟨ha₁, hp₁⟩, hz₁, hsub₁⟩
      rcases hf₂ with ⟨⟨ha₂, hp₂⟩, hz₂, hsub₂⟩
      have hu₁ := smul_sub_eq_of_flat_subset_hyperplane hsub₁
      have hu₂ := smul_sub_eq_of_flat_subset_hyperplane hsub₂
      rw [hbm, zero_smul] at hu₁ hu₂
      by_cases hum : (f₁.2 - f₁.1).ofLp (Fin.last m) = (f₂.2 - f₂.1).ofLp (Fin.last m)
      · by_contra hne
        have hdiff_eq : f₁.2 - f₁.1 = f₂.2 - f₂.1 := by
          by_contra hdiff_ne
          exact hgen f₁.1 ha₁ f₁.2 hp₁ f₂.1 ha₂ f₂.2 hp₂ hdiff_ne hum
        have hempty := flat_inter_eq_empty_of_sub_eq hdiff_eq hne
        have hz_inter : z ∈ Flat f₁.1 f₁.2 ∩ Flat f₂.1 f₂.2 := ⟨hz₁, hz₂⟩
        rw [hempty] at hz_inter
        exact Set.notMem_empty z hz_inter
      · exfalso
        have hdiff : ((f₁.2 - f₁.1).ofLp (Fin.last m) - (f₂.2 - f₂.1).ofLp (Fin.last m)) • beta = 0 := by
          rw [sub_smul]
          calc (f₁.2 - f₁.1).ofLp (Fin.last m) • beta - (f₂.2 - f₂.1).ofLp (Fin.last m) • beta
              = (extZero α + (f₁.2 - f₁.1).ofLp (Fin.last m) • beta) -
                  (extZero α + (f₂.2 - f₂.1).ofLp (Fin.last m) • beta) := by abel
            _ = 0 - 0 := by rw [← hu₁, ← hu₂]
            _ = 0 := sub_zero 0
        have hbeta0 : beta = 0 := (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hum)
        rw [hbeta0, smul_zero, add_zero] at hu₁
        have hα0 : α = 0 := (extZero_eq_zero_iff α).mp hu₁.symm
        exact hαβ (Prod.ext hα0 hbeta0)
    omega
  · have h2bm_ne : 2 * beta.ofLp (Fin.last m) ≠ 0 := mul_ne_zero two_ne_zero hbm
    let v₀ : ℝ^(m + 1) :=
      (2 * beta.ofLp (Fin.last m))⁻¹ •
        (beta.ofLp (Fin.last m) • z.2 - (extZero α - skewAct z.1 (extZero α)))
    let v₁ : ℝ^(m + 1) :=
      (-(2 * beta.ofLp (Fin.last m))⁻¹) • (beta - skewAct z.1 beta)
    have hinj : Set.InjOn Prod.fst (S : Set (ℝ^(m + 1) × ℝ^(m + 1))) := by
      intro f₁ hf₁ f₂ hf₂ hfst
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hf₁ hf₂
      refine Prod.ext hfst ?_
      by_contra hne
      have hz₂' : z ∈ Flat f₁.1 f₂.2 := hfst ▸ hf₂.2.1
      have hempty := flat_inter_same_base_eq_empty (a := f₁.1) hne
      have hz_inter : z ∈ Flat f₁.1 f₁.2 ∩ Flat f₁.1 f₂.2 := ⟨hf₁.2.1, hz₂'⟩
      rw [hempty] at hz_inter
      exact Set.notMem_empty z hz_inter
    have hsub_line : S.image Prod.fst ⊆ {a ∈ P | ∃ t : ℝ, a = v₀ + t • v₁} := by
      intro a ha
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at ha ⊢
      rcases ha with ⟨⟨a', p⟩, ⟨⟨ha', _⟩, hz', hsub'⟩, rfl⟩
      refine ⟨ha', (p - a').ofLp (Fin.last m), ?_⟩
      have hrel := two_smul_base_eq_of_mem_flat_of_flat_subset_hyperplane hz' hsub'
      have ha_eq := congr_arg ((2 * beta.ofLp (Fin.last m))⁻¹ • ·) hrel
      dsimp at ha_eq
      rw [smul_smul, inv_mul_cancel₀ h2bm_ne, one_smul, smul_sub, smul_smul] at ha_eq
      dsimp [v₀, v₁]
      refine ha_eq.trans ?_
      rw [smul_smul]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    calc #S = #(S.image Prod.fst) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #{a ∈ P | ∃ t : ℝ, a = v₀ + t • v₁} := Finset.card_le_card hsub_line
      _ ≤ 2 * distinctDistances P + 1 :=
        card_collinear_le_two_mul_distinctDistances_add_one P v₀ v₁

/-
## Section 3: Bijective Foliation Slice Lemma
-/

/-- For any function `Q : ℝ^m × ℝ^(m + 1) → ℝ` that is not identically zero (i.e. `Q z₀ ≠ 0`)
and any base point `a ∈ ℝ^(m + 1)`, the slice `p ↦ Q (z₀.1, (p + a) - skewAct z₀.1 (p - a))`
is non-zero at `p₀ = flatProj a z₀` and vanishes on `{p ∈ P | Flat a p ⊆ {z | Q z = 0}}`. -/
theorem foliation_slice_ne_zero_and_vanishes {m : ℕ} {Q : ℝ^m × ℝ^(m + 1) → ℝ}
    {z₀ : ℝ^m × ℝ^(m + 1)} (hQ : Q z₀ ≠ 0) (a : ℝ^(m + 1)) :
    Q (z₀.1, (flatProj a z₀ + a) - skewAct z₀.1 (flatProj a z₀ - a)) ≠ 0 ∧
      ∀ p : ℝ^(m + 1), Flat a p ⊆ {z | Q z = 0} →
        Q (z₀.1, (p + a) - skewAct z₀.1 (p - a)) = 0 := by
  refine ⟨?_, fun p hp ↦ hp (rfl : ((z₀.1, (p + a) - skewAct z₀.1 (p - a)) : ℝ^m × ℝ^(m + 1)).2 =
    (p + a) - skewAct z₀.1 (p - a))⟩
  have hmem : z₀ ∈ Flat a (flatProj a z₀) :=
    (mem_flat_iff_flatProj_eq a (flatProj a z₀) z₀).mpr rfl
  have hz₀_eq : (z₀.1, (flatProj a z₀ + a) - skewAct z₀.1 (flatProj a z₀ - a)) = z₀ :=
    Prod.ext rfl hmem.symm
  rw [hz₀_eq]
  exact hQ

end Erdos1083
