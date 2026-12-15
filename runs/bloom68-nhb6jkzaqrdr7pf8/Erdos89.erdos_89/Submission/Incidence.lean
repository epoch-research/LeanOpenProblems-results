import Submission.RigidMotions

/-!
# Incidence & Displacement Fiber Lemmas for Planar Rigid Motions
-/

open scoped EuclideanGeometry
open Finset

namespace Erdos89

/-- Collision pairs `(p₁, p₂) ∈ collPairs P g` at a given internal distance `dist p₁ p₂ = r`. -/
noncomputable def collPairsAtInternalDist (P : Finset ℝ²) (g : RigidMotion) (r : ℝ) :
    Finset (ℝ² × ℝ²) :=
  (collPairs P g).filter fun pq => dist pq.1 pq.2 = r

/-- Map a collision pair `(p₁, p₂) ∈ collPairsAtInternalDist P g r` to `Q_opp_dist P r`
by swapping the roles of internal and displacement distances: `((p₁, p₂), (g(p₁), g(p₂)))`. -/
noncomputable def toQOppSwap (g : RigidMotion) (pq : ℝ² × ℝ²) : (ℝ² × ℝ²) × (ℝ² × ℝ²) :=
  ((pq.1, pq.2), (g.apply pq.1, g.apply pq.2))

theorem toQOppSwap_mem_Q_opp_dist {P : Finset ℝ²} {g : RigidMotion} {r : ℝ}
    {pq : ℝ² × ℝ²} (hpq : pq ∈ collPairsAtInternalDist P g r) :
    toQOppSwap g pq ∈ Q_opp_dist P r := by
  rcases pq with ⟨p₁, p₂⟩
  simp only [collPairsAtInternalDist, collPairs, overlapSet, Finset.mem_offDiag,
    Finset.mem_filter] at hpq
  rcases hpq with ⟨⟨⟨⟨hp₁P, hgp₁P, hgp₁ne⟩, ⟨hp₂P, hgp₂P, _⟩, hp12⟩, hd12⟩, hr⟩
  unfold Q_opp_dist toQOppSwap orderedPairsAtDist
  rw [Finset.mem_biUnion]
  refine ⟨(p₁, p₂), ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp₁P, hp₂P, hp12⟩, hr⟩
  · rw [Finset.mem_map]
    refine ⟨(g.apply p₁, g.apply p₂), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hgp₁ne, hgp₁P⟩, hgp₂P⟩, ?_, ?_⟩
    · exact hd12.symm
    · exact g.dist_apply p₁ p₂

/-- For any finite set `G` of rigid motions all sharing the same orientation flag `b`,
the sum of `#(collPairsAtInternalDist P g r)` over `g ∈ G` is at most
`3 * #P * orderedDistMult P r`. -/
theorem sum_collPairsAtInternalDist_le (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (r : ℝ) :
    ∑ g ∈ G, #(collPairsAtInternalDist P g r) ≤ 3 * #P * orderedDistMult P r := by
  classical
  let S := G.biUnion fun g => (collPairsAtInternalDist P g r).image (toQOppSwap g)
  have hsub : S ⊆ Q_opp_dist P r := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨g, -, hx⟩
    rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
    exact toQOppSwap_mem_Q_opp_dist hpq
  have hdisj : (G : Set RigidMotion).PairwiseDisjoint
      (fun g => (collPairsAtInternalDist P g r).image (toQOppSwap g)) := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨⟨p₁, p₂⟩, hpq₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨⟨q₁, q₂⟩, _, heq⟩
    simp only [toQOppSwap, Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, ⟨hgp₁, hgp₂⟩⟩
    simp only [collPairsAtInternalDist, collPairs, Finset.mem_offDiag,
      Finset.mem_filter] at hpq₁
    exact hne (RigidMotion.eq_of_apply_eq ((hG g₁ hg₁).trans (hG g₂ hg₂).symm)
      hpq₁.1.1.2.2 hgp₁.symm hgp₂.symm)
  have hinj : ∀ g ∈ G, #(collPairsAtInternalDist P g r) =
      #((collPairsAtInternalDist P g r).image (toQOppSwap g)) := by
    intro g _
    symm
    apply Finset.card_image_of_injective
    intro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ heq
    simp only [toQOppSwap, Prod.mk.injEq] at heq
    exact Prod.ext heq.1.1 heq.1.2
  calc
    ∑ g ∈ G, #(collPairsAtInternalDist P g r)
      = ∑ g ∈ G, #((collPairsAtInternalDist P g r).image (toQOppSwap g)) :=
        Finset.sum_congr rfl hinj
    _ = #S := (Finset.card_biUnion hdisj).symm
    _ ≤ #(Q_opp_dist P r) := Finset.card_le_card hsub
    _ ≤ 3 * #P * orderedDistMult P r := card_Q_opp_dist_le P r

/-- Weighted per-distance collision bound: dividing by `orderedDistMult P d` at each `d ∈ distanceSet P`
and summing over `d ∈ distanceSet P` gives `≤ 3 * #P * distinctDistances P`. -/
theorem sum_div_orderedDistMult_collPairsAtDist_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) :
    ∑ d ∈ distanceSet P,
      (∑ g ∈ G, ((#(dispFiber P g d) * (#(dispFiber P g d) - 1) : ℕ) : ℝ)) /
        (orderedDistMult P d : ℝ) ≤
      3 * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hterm : ∀ d ∈ distanceSet P,
      (∑ g ∈ G, ((#(dispFiber P g d) * (#(dispFiber P g d) - 1) : ℕ) : ℝ)) /
        (orderedDistMult P d : ℝ) ≤ 3 * (#P : ℝ) := by
    intro d hd
    have hpos : (0 : ℝ) < orderedDistMult P d := by
      unfold distanceSet at hd
      rcases Finset.mem_image.mp hd with ⟨pq, hpq, rfl⟩
      have hmem : pq ∈ orderedPairsAtDist P (dist pq.1 pq.2) :=
        Finset.mem_filter.mpr ⟨hpq, rfl⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨pq, hmem⟩)
    rw [div_le_iff₀ hpos]
    have hle := sum_collPairsAtDist_le P G b hG d
    exact_mod_cast hle
  calc
    ∑ d ∈ distanceSet P,
        (∑ g ∈ G, ((#(dispFiber P g d) * (#(dispFiber P g d) - 1) : ℕ) : ℝ)) /
          (orderedDistMult P d : ℝ)
      ≤ ∑ _d ∈ distanceSet P, (3 * (#P : ℝ)) := Finset.sum_le_sum hterm
    _ = 3 * (#P : ℝ) * (distinctDistances P : ℝ) := by
      unfold distinctDistances
      simp [mul_comm]

/-- Weighted internal-distance collision bound: dividing by `orderedDistMult P r` at each
`r ∈ distanceSet P` and summing over `r ∈ distanceSet P` gives `≤ 3 * #P * distinctDistances P`. -/
theorem sum_div_orderedDistMult_collPairsAtInternalDist_le (P : Finset ℝ²)
    (G : Finset RigidMotion) (b : Bool) (hG : ∀ g ∈ G, g.proper = b) :
    ∑ r ∈ distanceSet P,
      (∑ g ∈ G, (#(collPairsAtInternalDist P g r) : ℝ)) /
        (orderedDistMult P r : ℝ) ≤
      3 * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hterm : ∀ r ∈ distanceSet P,
      (∑ g ∈ G, (#(collPairsAtInternalDist P g r) : ℝ)) /
        (orderedDistMult P r : ℝ) ≤ 3 * (#P : ℝ) := by
    intro r hr
    have hpos : (0 : ℝ) < orderedDistMult P r := by
      unfold distanceSet at hr
      rcases Finset.mem_image.mp hr with ⟨pq, hpq, rfl⟩
      have hmem : pq ∈ orderedPairsAtDist P (dist pq.1 pq.2) :=
        Finset.mem_filter.mpr ⟨hpq, rfl⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨pq, hmem⟩)
    rw [div_le_iff₀ hpos]
    have hle := sum_collPairsAtInternalDist_le P G b hG r
    exact_mod_cast hle
  calc
    ∑ r ∈ distanceSet P,
        (∑ g ∈ G, (#(collPairsAtInternalDist P g r) : ℝ)) /
          (orderedDistMult P r : ℝ)
      ≤ ∑ _r ∈ distanceSet P, (3 * (#P : ℝ)) := Finset.sum_le_sum hterm
    _ = 3 * (#P : ℝ) * (distinctDistances P : ℝ) := by
      unfold distinctDistances
      simp [mul_comm]

/-- The displacement vector `g.apply p - p` of a point `p` under a rigid motion `g`. -/
noncomputable def dispVec (g : RigidMotion) (p : ℝ²) : ℝ² :=
  g.apply p - p

@[simp]
theorem dispVec_apply (g : RigidMotion) (p : ℝ²) (i : Fin 2) :
    dispVec g p i = g.apply p i - p i := rfl

/-- For a proper rigid motion `g` (`g.proper = true`), the squared distance between displacement
vectors is `2 * (1 - g.c) * dist p₁ p₂ ^ 2`. -/
theorem dist_sq_dispVec_of_proper {g : RigidMotion} (hprop : g.proper = true) (p₁ p₂ : ℝ²) :
    dist (dispVec g p₁) (dispVec g p₂) ^ 2 = 2 * (1 - g.c) * dist p₁ p₂ ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq]
  simp only [dispVec_apply, RigidMotion.apply, hprop, ↓reduceIte, mkPt_zero, mkPt_one]
  linear_combination ((p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2) * g.unit_norm

/-- For a proper non-translation rotation (`g.proper = true` and `g.c ≠ 1`), `dispVec g` is
injective on `ℝ²`. -/
theorem dispVec_injective_of_proper {g : RigidMotion} (hprop : g.proper = true) (hc : g.c ≠ 1) :
    Function.Injective (dispVec g) := by
  intro p₁ p₂ heq
  have hd : dist (dispVec g p₁) (dispVec g p₂) ^ 2 = 0 := by
    rw [heq, dist_self, sq_eq_zero_iff]
  rw [dist_sq_dispVec_of_proper hprop] at hd
  rcases mul_eq_zero.mp hd with h1 | h2
  · exfalso
    apply hc
    linarith
  · exact dist_eq_zero.mp (sq_eq_zero_iff.mp h2)

/-- For an improper rigid motion `g` (`g.proper = false`), any three displacement vectors
`dispVec g p₁`, `dispVec g p₂`, `dispVec g p₃` are collinear in `ℝ²`. -/
theorem dispVec_collinear_of_improper {g : RigidMotion} (himp : g.proper = false)
    (p₁ p₂ p₃ : ℝ²) :
    (dispVec g p₂ 0 - dispVec g p₁ 0) * (dispVec g p₃ 1 - dispVec g p₁ 1) -
      (dispVec g p₂ 1 - dispVec g p₁ 1) * (dispVec g p₃ 0 - dispVec g p₁ 0) = 0 := by
  simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte,
    mkPt_zero, mkPt_one]
  linear_combination
    -((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0)) * g.unit_norm

theorem eq_of_sub_sq_add_sub_sq_eq_zero {u v : ℝ²}
    (h : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = 0) : u = v := by
  have h0 : v 0 - u 0 = 0 := by
    have : (v 0 - u 0) ^ 2 ≤ 0 := by linarith [sq_nonneg (v 1 - u 1)]
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  have h1 : v 1 - u 1 = 0 := by
    have : (v 1 - u 1) ^ 2 ≤ 0 := by linarith [sq_nonneg (v 0 - u 0)]
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  exact ext_pt (by linarith) (by linarith)

/-- Three collinear points on a circle centered at the origin in `ℝ²` cannot be pairwise distinct. -/
theorem eq_of_norm_sq_eq_of_collinear {u₁ u₂ u₃ : ℝ²}
    (h12 : u₂ 0 ^ 2 + u₂ 1 ^ 2 = u₁ 0 ^ 2 + u₁ 1 ^ 2)
    (h23 : u₃ 0 ^ 2 + u₃ 1 ^ 2 = u₂ 0 ^ 2 + u₂ 1 ^ 2)
    (hcol : (u₂ 0 - u₁ 0) * (u₃ 1 - u₁ 1) - (u₂ 1 - u₁ 1) * (u₃ 0 - u₁ 0) = 0) :
    u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := by
  by_contra! hne
  rcases hne with ⟨hne12, hne13, hne23⟩
  let dot := (u₂ 0 - u₁ 0) * (u₃ 0 - u₁ 0) + (u₂ 1 - u₁ 1) * (u₃ 1 - u₁ 1)
  have hz1 : (u₃ 0 - u₂ 0) * dot = 0 := by
    dsimp [dot]
    linear_combination (u₂ 0 - u₁ 0) * h23 - (u₃ 0 - u₂ 0) * h12 - (u₃ 1 + u₂ 1) * hcol
  have hz2 : (u₃ 1 - u₂ 1) * dot = 0 := by
    dsimp [dot]
    linear_combination (u₂ 1 - u₁ 1) * h23 - (u₃ 1 - u₂ 1) * h12 + (u₃ 0 + u₂ 0) * hcol
  rcases mul_eq_zero.mp hz1 with h32x | hdot
  · rcases mul_eq_zero.mp hz2 with h32y | hdot
    · apply hne23 (ext_pt ?_ ?_) <;> linarith
    · have hprod : ((u₂ 0 - u₁ 0) ^ 2 + (u₂ 1 - u₁ 1) ^ 2) *
          ((u₃ 0 - u₁ 0) ^ 2 + (u₃ 1 - u₁ 1) ^ 2) = 0 := by
        dsimp [dot] at hdot
        linear_combination dot * hdot +
          ((u₂ 0 - u₁ 0) * (u₃ 1 - u₁ 1) - (u₂ 1 - u₁ 1) * (u₃ 0 - u₁ 0)) * hcol
      rcases mul_eq_zero.mp hprod with h12' | h13'
      · exact hne12 (eq_of_sub_sq_add_sub_sq_eq_zero h12')
      · exact hne13 (eq_of_sub_sq_add_sub_sq_eq_zero h13')
  · have hprod : ((u₂ 0 - u₁ 0) ^ 2 + (u₂ 1 - u₁ 1) ^ 2) *
        ((u₃ 0 - u₁ 0) ^ 2 + (u₃ 1 - u₁ 1) ^ 2) = 0 := by
      dsimp [dot] at hdot
      linear_combination dot * hdot +
        ((u₂ 0 - u₁ 0) * (u₃ 1 - u₁ 1) - (u₂ 1 - u₁ 1) * (u₃ 0 - u₁ 0)) * hcol
    rcases mul_eq_zero.mp hprod with h12' | h13'
    · exact hne12 (eq_of_sub_sq_add_sub_sq_eq_zero h12')
    · exact hne13 (eq_of_sub_sq_add_sub_sq_eq_zero h13')

/-- Among any three points in `dispFiber P g d` of an improper rigid motion `g`, at least two
have the exact same displacement vector `dispVec g pᵢ = dispVec g pⱼ`. -/
theorem dispVec_eq_of_mem_dispFiber_improper {P : Finset ℝ²} {g : RigidMotion}
    (himp : g.proper = false) {d : ℝ} {p₁ p₂ p₃ : ℝ²}
    (hp₁ : p₁ ∈ dispFiber P g d) (hp₂ : p₂ ∈ dispFiber P g d) (hp₃ : p₃ ∈ dispFiber P g d) :
    dispVec g p₁ = dispVec g p₂ ∨ dispVec g p₁ = dispVec g p₃ ∨ dispVec g p₂ = dispVec g p₃ := by
  have hd1 : dispVec g p₁ 0 ^ 2 + dispVec g p₁ 1 ^ 2 = d ^ 2 := by
    have h := (Finset.mem_filter.mp hp₁).2
    have hsq : dist p₁ (g.apply p₁) ^ 2 = d ^ 2 := by rw [h]
    rw [dist_sq_eq] at hsq
    simp only [dispVec_apply]
    linarith
  have hd2 : dispVec g p₂ 0 ^ 2 + dispVec g p₂ 1 ^ 2 = d ^ 2 := by
    have h := (Finset.mem_filter.mp hp₂).2
    have hsq : dist p₂ (g.apply p₂) ^ 2 = d ^ 2 := by rw [h]
    rw [dist_sq_eq] at hsq
    simp only [dispVec_apply]
    linarith
  have hd3 : dispVec g p₃ 0 ^ 2 + dispVec g p₃ 1 ^ 2 = d ^ 2 := by
    have h := (Finset.mem_filter.mp hp₃).2
    have hsq : dist p₃ (g.apply p₃) ^ 2 = d ^ 2 := by rw [h]
    rw [dist_sq_eq] at hsq
    simp only [dispVec_apply]
    linarith
  exact eq_of_norm_sq_eq_of_collinear (hd2.trans hd1.symm) (hd3.trans hd2.symm)
    (dispVec_collinear_of_improper himp p₁ p₂ p₃)

/-- For any non-translation proper rotation `gp` (`gp.proper = true`, `gp.c ≠ 1`), any improper
motion `gm` (`gm.proper = false`), and any distance `d`, at most 2 points in `dispFiber P gp d`
can satisfy `gp.apply p = gm.apply p`. -/
theorem card_dispFiber_inter_agreement_le_two (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) (d : ℝ) :
    #((dispFiber P gp d).filter fun p => gp.apply p = gm.apply p) ≤ 2 := by
  classical
  set S := (dispFiber P gp d).filter fun p => gp.apply p = gm.apply p
  by_contra! hgt
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hp12, hp13, hp23⟩ :
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hgt
    rw [Finset.card_eq_three] at hAcard
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hAcard
    refine ⟨x, hAS (by simp), y, hAS (by simp), z, hAS (by simp), hxy, hxz, hyz⟩
  simp only [S, Finset.mem_filter] at hp₁ hp₂ hp₃
  have hm1 : p₁ ∈ dispFiber P gm d := by
    simp only [dispFiber, overlapSet, Finset.mem_filter] at hp₁ ⊢
    rw [← hp₁.2]
    exact hp₁.1
  have hm2 : p₂ ∈ dispFiber P gm d := by
    simp only [dispFiber, overlapSet, Finset.mem_filter] at hp₂ ⊢
    rw [← hp₂.2]
    exact hp₂.1
  have hm3 : p₃ ∈ dispFiber P gm d := by
    simp only [dispFiber, overlapSet, Finset.mem_filter] at hp₃ ⊢
    rw [← hp₃.2]
    exact hp₃.1
  have hdv1 : dispVec gm p₁ = dispVec gp p₁ := by
    ext i; simp [dispVec, hp₁.2]
  have hdv2 : dispVec gm p₂ = dispVec gp p₂ := by
    ext i; simp [dispVec, hp₂.2]
  have hdv3 : dispVec gm p₃ = dispVec gp p₃ := by
    ext i; simp [dispVec, hp₃.2]
  rcases dispVec_eq_of_mem_dispFiber_improper himp hm1 hm2 hm3 with h12 | h13 | h23
  · rw [hdv1, hdv2] at h12
    exact hp12 (dispVec_injective_of_proper hprop hc h12)
  · rw [hdv1, hdv3] at h13
    exact hp13 (dispVec_injective_of_proper hprop hc h13)
  · rw [hdv2, hdv3] at h23
    exact hp23 (dispVec_injective_of_proper hprop hc h23)

/-- Global agreement bound: for any non-translation proper rotation `gp` and any improper motion
`gm`, the number of points in `overlapSet P gp` where `gp.apply p = gm.apply p` is at most
`2 * #(dispDistSet P gp ∩ dispDistSet P gm)`. -/
theorem card_agreement_le_two_mul_card_inter (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    #((overlapSet P gp).filter fun p => gp.apply p = gm.apply p) ≤
      2 * #(dispDistSet P gp ∩ dispDistSet P gm) := by
  classical
  let I := dispDistSet P gp ∩ dispDistSet P gm
  let A := (overlapSet P gp).filter fun p => gp.apply p = gm.apply p
  have hsub : A ⊆ I.biUnion (fun d => (dispFiber P gp d).filter fun p => gp.apply p = gm.apply p) := by
    intro p hp
    simp only [A, Finset.mem_filter] at hp
    rw [Finset.mem_biUnion]
    refine ⟨dist p (gp.apply p), ?_, ?_⟩
    · simp only [I, dispDistSet, overlapSet, Finset.mem_inter, Finset.mem_image, Finset.mem_filter] at hp ⊢
      refine ⟨⟨p, hp.1, rfl⟩, ⟨p, ?_, ?_⟩⟩
      · rw [← hp.2]; exact hp.1
      · rw [← hp.2]
    · rw [Finset.mem_filter, dispFiber, Finset.mem_filter]
      exact ⟨⟨hp.1, rfl⟩, hp.2⟩
  calc
    #A ≤ #(I.biUnion (fun d => (dispFiber P gp d).filter fun p => gp.apply p = gm.apply p)) :=
      Finset.card_le_card hsub
    _ ≤ ∑ d ∈ I, #((dispFiber P gp d).filter fun p => gp.apply p = gm.apply p) :=
      Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ I, 2 :=
      Finset.sum_le_sum (fun d _ => card_dispFiber_inter_agreement_le_two P hprop hc himp d)
    _ = 2 * #I := by simp [mul_comm]

/-- Universal 2-to-1 Distance-Coordinate Theorem: for any non-translation proper rotation `gp`,
any point `p₀ ∈ overlapSet P gp`, any internal distance `r`, and any displacement distance `d`,
there are at most 2 points `p ∈ dispFiber P gp d` at distance `r` from `p₀`. -/
theorem card_dispFiber_inter_internalDist_le_two (P : Finset ℝ²) {gp : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) {p₀ : ℝ²} (hp₀ : p₀ ∈ overlapSet P gp)
    (r d : ℝ) :
    #((dispFiber P gp d).filter fun p => dist p₀ p = r) ≤ 2 := by
  classical
  let S := (dispFiber P gp d).filter fun p => dist p₀ p = r
  let U := (dispFiber P gp d).image (dispVec gp)
  have hinj : #S = #(S.image (dispVec gp)) :=
    (Finset.card_image_of_injective S (dispVec_injective_of_proper hprop hc)).symm
  have hu₀ : (0 : ℝ²) ≠ dispVec gp p₀ := by
    intro h0
    simp only [overlapSet, Finset.mem_filter] at hp₀
    apply hp₀.2.2
    have h0' : dispVec gp p₀ 0 = 0 ∧ dispVec gp p₀ 1 = 0 := by
      rw [← h0]; simp
    exact ext_pt (by simp only [dispVec_apply] at h0'; linarith)
      (by simp only [dispVec_apply] at h0'; linarith)
  let R := Real.sqrt (2 * (1 - gp.c) * r ^ 2)
  have hsub : S.image (dispVec gp) ⊆
      U.filter (fun u => dist u (0 : ℝ²) = d ∧ dist u (dispVec gp p₀) = R) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    simp only [S, dispFiber, Finset.mem_filter] at hp
    rcases hp with ⟨⟨hp_ov, hpd⟩, hpr⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp_ov, hpd⟩), ?_, ?_⟩
    · have hsq : dist (dispVec gp p) (0 : ℝ²) ^ 2 = dist p (gp.apply p) ^ 2 := by
        rw [dist_sq_eq, dist_sq_eq]
        simp only [dispVec_apply, PiLp.zero_apply]
        ring
      have h1 : dist (dispVec gp p) (0 : ℝ²) = dist p (gp.apply p) := by
        nlinarith [dist_nonneg (x := dispVec gp p) (y := (0 : ℝ²)),
          dist_nonneg (x := p) (y := gp.apply p)]
      exact h1.trans hpd
    · rw [dist_comm]
      have hsq := dist_sq_dispVec_of_proper hprop p₀ p
      rw [hpr] at hsq
      have hnonneg : 0 ≤ 2 * (1 - gp.c) * r ^ 2 := by
        rw [← hsq]; exact sq_nonneg _
      have hsqR : R ^ 2 = 2 * (1 - gp.c) * r ^ 2 := Real.sq_sqrt hnonneg
      have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
      nlinarith [dist_nonneg (x := dispVec gp p₀) (y := dispVec gp p)]
  rw [hinj]
  exact (Finset.card_le_card hsub).trans
    (card_filter_dist_eq_dist_eq_le_two U hu₀ d R)

/-- Two-Point Displacement Fiber Lemma: for any finite set `G` of rigid motions all sharing the
same orientation flag `b`, any three points `p₁, p₂, p₃` with `p₁ ≠ p₂` and `p₃ ≠ p₂`, and any
distance `d`, at most 2 motions `g ∈ G` satisfy `g.apply p₁ = p₃` and `p₂ ∈ dispFiber P g d`. -/
theorem card_motions_given_two_pts_and_disp_le_two (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) {p₁ p₂ p₃ : ℝ²}
    (hne12 : p₁ ≠ p₂) (hne32 : p₃ ≠ p₂) (d : ℝ) :
    #(G.filter fun g => g.apply p₁ = p₃ ∧ p₂ ∈ dispFiber P g d) ≤ 2 := by
  classical
  let M := G.filter fun g => g.apply p₁ = p₃ ∧ p₂ ∈ dispFiber P g d
  have hinj : #M = #(M.image fun g => g.apply p₂) := by
    symm
    apply Finset.card_image_of_injOn
    intro g₁ hg₁ g₂ hg₂ heq
    simp only [M, Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
    exact RigidMotion.eq_of_apply_eq ((hG g₁ hg₁.1).trans (hG g₂ hg₂.1).symm)
      hne12 (hg₁.2.1.trans hg₂.2.1.symm) heq
  have hsub : M.image (fun g => g.apply p₂) ⊆
      P.filter (fun p₄ => dist p₄ p₃ = dist p₁ p₂ ∧ dist p₄ p₂ = d) := by
    intro p₄ hp₄
    rcases Finset.mem_image.mp hp₄ with ⟨g, hg, rfl⟩
    simp only [M, dispFiber, overlapSet, Finset.mem_filter] at hg
    rcases hg with ⟨_, hp13, ⟨⟨_, hgp₂P, _⟩, hd2⟩⟩
    rw [Finset.mem_filter]
    refine ⟨hgp₂P, ?_, ?_⟩
    · rw [dist_comm, ← hp13]
      exact g.dist_apply p₁ p₂
    · rw [dist_comm]
      exact hd2
  rw [hinj]
  exact (Finset.card_le_card hsub).trans
    (card_filter_dist_eq_dist_eq_le_two P hne32 (dist p₁ p₂) d)

/-- Linear Displacement Bound: for every rigid motion `g`,
`2 * (#(overlapSet P g) - #(dispDistSet P g)) ≤ #(collPairs P g)`. -/
theorem two_mul_sub_le_collPairs (P : Finset ℝ²) (g : RigidMotion) :
    2 * (#(overlapSet P g) - #(dispDistSet P g)) ≤ #(collPairs P g) := by
  have hterm : ∀ d ∈ dispDistSet P g,
      2 * #(dispFiber P g d) - 2 ≤ #(dispFiber P g d) * (#(dispFiber P g d) - 1) := by
    intro d _
    set c := #(dispFiber P g d)
    rcases c with _ | _ | c
    · omega
    · omega
    · calc
        2 * (c + 2) - 2 = 2 * c + 2 := by omega
        _ ≤ (c + 2) * (c + 1) := by nlinarith
  have hpos : ∀ d ∈ dispDistSet P g, 2 ≤ 2 * #(dispFiber P g d) := by
    intro d hd
    simp only [dispDistSet, Finset.mem_image] at hd
    rcases hd with ⟨p, hp, rfl⟩
    have hmem : p ∈ dispFiber P g (dist p (g.apply p)) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hcard : 1 ≤ #(dispFiber P g (dist p (g.apply p))) := Finset.card_pos.mpr ⟨p, hmem⟩
    omega
  have hsum := Finset.sum_le_sum hterm
  rw [ ← card_collPairs_eq_sum P g] at hsum
  have htsub : ∑ d ∈ dispDistSet P g, (2 * #(dispFiber P g d) - 2) =
      (∑ d ∈ dispDistSet P g, 2 * #(dispFiber P g d)) - ∑ _d ∈ dispDistSet P g, 2 :=
    Finset.sum_tsub_distrib _ hpos
  rw [htsub, ← Finset.mul_sum, sum_card_dispFiber P g] at hsum
  have h2 : (∑ _d ∈ dispDistSet P g, 2) = 2 * #(dispDistSet P g) := by simp [mul_comm]
  rw [h2, ← Nat.mul_sub_left_distrib] at hsum
  exact hsum

/-- Refined Universal Displacement Theorem: applying Cauchy-Schwarz to `#(dispFiber P g d) - 1`
eliminates `#(overlapSet P g)` from the right-hand side completely, giving
`(#(overlapSet P g) - #(dispDistSet P g)) ^ 2 ≤ #(dispDistSet P g) * #(collPairs P g)`. -/
theorem sq_sub_card_le_card_dispDistSet_mul_collPairs (P : Finset ℝ²) (g : RigidMotion) :
    (#(overlapSet P g) - #(dispDistSet P g)) ^ 2 ≤ #(dispDistSet P g) * #(collPairs P g) := by
  have hpos : ∀ d ∈ dispDistSet P g, 1 ≤ #(dispFiber P g d) := by
    intro d hd
    simp only [dispDistSet, Finset.mem_image] at hd
    rcases hd with ⟨p, hp, rfl⟩
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hsum1 : ∑ d ∈ dispDistSet P g, (#(dispFiber P g d) - 1) =
      #(overlapSet P g) - #(dispDistSet P g) := by
    rw [Finset.sum_tsub_distrib _ hpos, sum_card_dispFiber P g]
    simp
  have hsum2 : ∑ d ∈ dispDistSet P g, (#(dispFiber P g d) - 1) ^ 2 ≤ #(collPairs P g) := by
    rw [card_collPairs_eq_sum P g]
    apply Finset.sum_le_sum
    intro d _
    set c := #(dispFiber P g d)
    calc
      (c - 1) ^ 2 = (c - 1) * (c - 1) := sq (c - 1)
      _ ≤ c * (c - 1) := Nat.mul_le_mul_right (c - 1) (Nat.sub_le c 1)
  have hcs : (∑ d ∈ dispDistSet P g, (1 : ℝ) * ((#(dispFiber P g d) - 1 : ℕ) : ℝ)) ^ 2 ≤
      (∑ _d ∈ dispDistSet P g, (1 : ℝ) ^ 2) *
        (∑ d ∈ dispDistSet P g, ((#(dispFiber P g d) - 1 : ℕ) : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (dispDistSet P g) (fun _ => (1 : ℝ))
      (fun d => ((#(dispFiber P g d) - 1 : ℕ) : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum1R : ∑ d ∈ dispDistSet P g, ((#(dispFiber P g d) - 1 : ℕ) : ℝ) =
      ((#(overlapSet P g) - #(dispDistSet P g) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, hsum1]
  have hsum2R : ∑ d ∈ dispDistSet P g, ((#(dispFiber P g d) - 1 : ℕ) : ℝ) ^ 2 ≤
      (#(collPairs P g) : ℝ) := by
    exact_mod_cast hsum2
  rw [hsum1R] at hcs
  have hle : (((#(overlapSet P g) - #(dispDistSet P g) : ℕ) : ℝ)) ^ 2 ≤
      (#(dispDistSet P g) : ℝ) * (#(collPairs P g) : ℝ) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum2R (Nat.cast_nonneg _))
  exact_mod_cast hle

/-- For any non-translation proper rotation `gp`, any point `p₀ ∈ overlapSet P gp`, and any
distance `r`, the number of points `p ∈ overlapSet P gp` at distance `r` from `p₀` is at most
`2 * #(dispDistSet P gp)`. -/
theorem card_filter_internalDist_le_two_mul_dispDistSet (P : Finset ℝ²) {gp : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) {p₀ : ℝ²} (hp₀ : p₀ ∈ overlapSet P gp) (r : ℝ) :
    #((overlapSet P gp).filter fun p => dist p₀ p = r) ≤ 2 * #(dispDistSet P gp) := by
  classical
  let C := (overlapSet P gp).filter fun p => dist p₀ p = r
  have hsub : C ⊆ (dispDistSet P gp).biUnion
      (fun d => (dispFiber P gp d).filter fun p => dist p₀ p = r) := by
    intro p hp
    simp only [C, Finset.mem_filter] at hp
    rw [Finset.mem_biUnion]
    refine ⟨dist p (gp.apply p), Finset.mem_image_of_mem _ hp.1, ?_⟩
    rw [Finset.mem_filter, dispFiber, Finset.mem_filter]
    exact ⟨⟨hp.1, rfl⟩, hp.2⟩
  calc
    #C ≤ #((dispDistSet P gp).biUnion
        (fun d => (dispFiber P gp d).filter fun p => dist p₀ p = r)) :=
      Finset.card_le_card hsub
    _ ≤ ∑ d ∈ dispDistSet P gp, #((dispFiber P gp d).filter fun p => dist p₀ p = r) :=
      Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ dispDistSet P gp, 2 :=
      Finset.sum_le_sum (fun d _ => card_dispFiber_inter_internalDist_le_two P hprop hc hp₀ r d)
    _ = 2 * #(dispDistSet P gp) := by simp [mul_comm]

/-- For any non-translation proper rotation `gp` and any internal distance `r`,
`orderedDistMult (overlapSet P gp) r ≤ 2 * #(overlapSet P gp) * #(dispDistSet P gp)`. -/
theorem orderedDistMult_overlapSet_le (P : Finset ℝ²) {gp : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (r : ℝ) :
    orderedDistMult (overlapSet P gp) r ≤ 2 * #(overlapSet P gp) * #(dispDistSet P gp) := by
  classical
  let S := overlapSet P gp
  have hsub : orderedPairsAtDist S r ⊆
      S.biUnion (fun p₀ => (S.filter fun p => dist p₀ p = r).map
        ⟨fun p => (p₀, p), fun _ _ h => (Prod.mk.injEq _ _ _ _).mp h |>.2⟩) := by
    intro ⟨p₀, p⟩ hp
    simp only [orderedPairsAtDist, Finset.mem_filter, Finset.mem_offDiag] at hp
    rw [Finset.mem_biUnion]
    refine ⟨p₀, hp.1.1, ?_⟩
    rw [Finset.mem_map]
    exact ⟨p, Finset.mem_filter.mpr ⟨hp.1.2.1, hp.2⟩, rfl⟩
  calc
    orderedDistMult S r = #(orderedPairsAtDist S r) := rfl
    _ ≤ #(S.biUnion (fun p₀ => (S.filter fun p => dist p₀ p = r).map
        ⟨fun p => (p₀, p), fun _ _ h => (Prod.mk.injEq _ _ _ _).mp h |>.2⟩)) :=
      Finset.card_le_card hsub
    _ ≤ ∑ p₀ ∈ S, #((S.filter fun p => dist p₀ p = r).map
        ⟨fun p => (p₀, p), fun _ _ h => (Prod.mk.injEq _ _ _ _).mp h |>.2⟩) :=
      Finset.card_biUnion_le
    _ = ∑ p₀ ∈ S, #(S.filter fun p => dist p₀ p = r) := by simp
    _ ≤ ∑ _p₀ ∈ S, (2 * #(dispDistSet P gp)) :=
      Finset.sum_le_sum (fun p₀ hp₀ => card_filter_internalDist_le_two_mul_dispDistSet P hprop hc hp₀ r)
    _ = 2 * #S * #(dispDistSet P gp) := by
      simp only [Finset.sum_const, smul_eq_mul]
      ring

/-- Whenever `2 * #(dispDistSet P g) ≤ #(overlapSet P g)`, we have
`(#(overlapSet P g)) ^ 2 ≤ 4 * #(dispDistSet P g) * #(collPairs P g)` with no `#(overlapSet P g)`
term on the right-hand side. -/
theorem sq_card_overlapSet_le_four_mul_dispDistSet_mul_collPairs (P : Finset ℝ²) (g : RigidMotion)
    (h : 2 * #(dispDistSet P g) ≤ #(overlapSet P g)) :
    (#(overlapSet P g)) ^ 2 ≤ 4 * #(dispDistSet P g) * #(collPairs P g) := by
  have hsub : #(overlapSet P g) ≤ 2 * (#(overlapSet P g) - #(dispDistSet P g)) := by omega
  calc
    (#(overlapSet P g)) ^ 2
      ≤ (2 * (#(overlapSet P g) - #(dispDistSet P g))) ^ 2 := Nat.pow_le_pow_left hsub 2
    _ = 4 * (#(overlapSet P g) - #(dispDistSet P g)) ^ 2 := by ring
    _ ≤ 4 * (#(dispDistSet P g) * #(collPairs P g)) :=
      Nat.mul_le_mul_left 4 (sq_sub_card_le_card_dispDistSet_mul_collPairs P g)
    _ = 4 * #(dispDistSet P g) * #(collPairs P g) := by ring

/-- On the linear-displacement subset `G_lin = {g ∈ G | #(overlapSet P g) ≤ 2 * #(dispDistSet P g)}`,
`∑ g ∈ G_lin, β g * #(overlapSet P g) ≤ 2 * ∑ g ∈ G_lin, β g * #(dispDistSet P g)`. -/
theorem sum_mul_overlapSet_le_two_mul_dispDistSet_on_lin (P : Finset ℝ²) (G : Finset RigidMotion)
    (β : RigidMotion → ℝ) (hβ : ∀ g ∈ G, 0 ≤ β g) :
    ∑ g ∈ G.filter (fun g => #(overlapSet P g) ≤ 2 * #(dispDistSet P g)),
      β g * (#(overlapSet P g) : ℝ) ≤
    2 * ∑ g ∈ G.filter (fun g => #(overlapSet P g) ≤ 2 * #(dispDistSet P g)),
      β g * (#(dispDistSet P g) : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g hg
  simp only [Finset.mem_filter] at hg
  have hle : (#(overlapSet P g) : ℝ) ≤ 2 * (#(dispDistSet P g) : ℝ) := by exact_mod_cast hg.2
  have hβg := hβ g hg.1
  nlinarith

/-- On the collision-heavy subset `G_coll = {g ∈ G | 2 * #(dispDistSet P g) ≤ #(overlapSet P g)}`,
`(∑ g ∈ G_coll, √(β g) * #(overlapSet P g)) ^ 2 ≤ 12 * #P ^ 2 * (#P - 1) * ∑ g ∈ G_coll, β g * #(dispDistSet P g)`
without needing any bound on `∑ g ∈ G, #(overlapSet P g)`. -/
theorem sq_sum_sqrt_mul_overlapSet_le_on_coll (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) (β : RigidMotion → ℝ) (hβ : ∀ g ∈ G, 0 ≤ β g) :
    (∑ g ∈ G.filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)),
      Real.sqrt (β g) * (#(overlapSet P g) : ℝ)) ^ 2 ≤
    (12 * (#P : ℝ) ^ 2 * ((#P - 1 : ℕ) : ℝ)) *
      ∑ g ∈ G.filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)),
        β g * (#(dispDistSet P g) : ℝ) := by
  classical
  let Gc := G.filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g))
  have hterm : ∀ g ∈ Gc,
      Real.sqrt (β g) * (#(overlapSet P g) : ℝ) ≤
        Real.sqrt (β g * (#(dispDistSet P g) : ℝ)) *
          Real.sqrt (4 * (#(collPairs P g) : ℝ)) := by
    intro g hg
    simp only [Gc, Finset.mem_filter] at hg
    have hβg := hβ g hg.1
    have hsq := sq_card_overlapSet_le_four_mul_dispDistSet_mul_collPairs P g hg.2
    have hsqR : ((#(overlapSet P g) : ℝ)) ^ 2 ≤
        4 * (#(dispDistSet P g) : ℝ) * (#(collPairs P g) : ℝ) := by exact_mod_cast hsq
    have hmul : (Real.sqrt (β g) * (#(overlapSet P g) : ℝ)) ^ 2 ≤
        (β g * (#(dispDistSet P g) : ℝ)) * (4 * (#(collPairs P g) : ℝ)) := by
      calc
        (Real.sqrt (β g) * (#(overlapSet P g) : ℝ)) ^ 2
          = β g * ((#(overlapSet P g) : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hβg]
        _ ≤ β g * (4 * (#(dispDistSet P g) : ℝ) * (#(collPairs P g) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqR hβg
        _ = (β g * (#(dispDistSet P g) : ℝ)) * (4 * (#(collPairs P g) : ℝ)) := by ring
    rw [← Real.sqrt_mul (mul_nonneg hβg (Nat.cast_nonneg _))]
    exact Real.le_sqrt_of_sq_le hmul
  have hsum_le : ∑ g ∈ Gc, Real.sqrt (β g) * (#(overlapSet P g) : ℝ) ≤
      ∑ g ∈ Gc, Real.sqrt (β g * (#(dispDistSet P g) : ℝ)) *
        Real.sqrt (4 * (#(collPairs P g) : ℝ)) :=
    Finset.sum_le_sum hterm
  have hnonneg : 0 ≤ ∑ g ∈ Gc, Real.sqrt (β g) * (#(overlapSet P g) : ℝ) :=
    Finset.sum_nonneg (fun g _ => mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Gc
    (fun g => Real.sqrt (β g * (#(dispDistSet P g) : ℝ)))
    (fun g => Real.sqrt (4 * (#(collPairs P g) : ℝ)))
  have hsq1 : ∀ g ∈ Gc,
      (Real.sqrt (β g * (#(dispDistSet P g) : ℝ))) ^ 2 = β g * (#(dispDistSet P g) : ℝ) := by
    intro g hg
    simp only [Gc, Finset.mem_filter] at hg
    exact Real.sq_sqrt (mul_nonneg (hβ g hg.1) (Nat.cast_nonneg _))
  have hsq2 : ∀ g ∈ Gc,
      (Real.sqrt (4 * (#(collPairs P g) : ℝ))) ^ 2 = 4 * (#(collPairs P g) : ℝ) := by
    intro g _
    exact Real.sq_sqrt (by positivity)
  rw [Finset.sum_congr rfl hsq1, Finset.sum_congr rfl hsq2, ← Finset.mul_sum] at hcs
  have hcoll : ∑ g ∈ Gc, (#(collPairs P g) : ℝ) ≤ 3 * (#P : ℝ) ^ 2 * ((#P - 1 : ℕ) : ℝ) := by
    have hGc : ∀ g ∈ Gc, g.proper = b := fun g hg => hG g (Finset.mem_filter.mp hg).1
    have hnat : ∑ g ∈ Gc, #(collPairs P g) ≤ 3 * #P ^ 2 * (#P - 1) := by
      calc ∑ g ∈ Gc, #(collPairs P g)
        ≤ 3 * #P * (#P * (#P - 1)) := sum_card_collPairs_le P Gc b hGc
        _ = 3 * #P ^ 2 * (#P - 1) := by ring
    exact_mod_cast hnat
  calc
    (∑ g ∈ Gc, Real.sqrt (β g) * (#(overlapSet P g) : ℝ)) ^ 2
      ≤ (∑ g ∈ Gc, Real.sqrt (β g * (#(dispDistSet P g) : ℝ)) *
          Real.sqrt (4 * (#(collPairs P g) : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hnonneg hsum_le 2
    _ ≤ (∑ g ∈ Gc, β g * (#(dispDistSet P g) : ℝ)) *
          (4 * ∑ g ∈ Gc, (#(collPairs P g) : ℝ)) := hcs
    _ ≤ (∑ g ∈ Gc, β g * (#(dispDistSet P g) : ℝ)) *
          (4 * (3 * (#P : ℝ) ^ 2 * ((#P - 1 : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left
        · linarith
        · exact Finset.sum_nonneg (fun g hg =>
            mul_nonneg (hβ g (Finset.mem_filter.mp hg).1) (Nat.cast_nonneg _))
    _ = (12 * (#P : ℝ) ^ 2 * ((#P - 1 : ℕ) : ℝ)) *
          ∑ g ∈ Gc, β g * (#(dispDistSet P g) : ℝ) := by ring

/-- Whenever `2 * #(dispDistSet P g) ≤ #(overlapSet P g)`, we have
`#(overlapSet P g) ≤ #(collPairs P g)`. -/
theorem card_overlapSet_le_collPairs_of_two_mul_dispDistSet_le (P : Finset ℝ²) (g : RigidMotion)
    (h : 2 * #(dispDistSet P g) ≤ #(overlapSet P g)) :
    #(overlapSet P g) ≤ #(collPairs P g) := by
  have h2 := two_mul_sub_le_collPairs P g
  omega

/-- On the collision-heavy subset `G_coll = {g ∈ G | 2 * #(dispDistSet P g) ≤ #(overlapSet P g)}`,
`∑ g ∈ G_coll, #(overlapSet P g) ≤ 3 * #P * (#P * (#P - 1))` unconditionally. -/
theorem sum_card_overlapSet_le_on_coll (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) :
    ∑ g ∈ G.filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)),
      #(overlapSet P g) ≤ 3 * #P * (#P * (#P - 1)) := by
  classical
  let Gc := G.filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g))
  have hGc : ∀ g ∈ Gc, g.proper = b := fun g hg => hG g (Finset.mem_filter.mp hg).1
  calc
    ∑ g ∈ Gc, #(overlapSet P g)
      ≤ ∑ g ∈ Gc, #(collPairs P g) :=
        Finset.sum_le_sum (fun g hg =>
          card_overlapSet_le_collPairs_of_two_mul_dispDistSet_le P g (Finset.mem_filter.mp hg).2)
    _ ≤ 3 * #P * (#P * (#P - 1)) := sum_card_collPairs_le P Gc b hGc

/-- For an improper rigid motion `g` (`g.proper = false`), any three points `p₁, p₂, p₃` sharing
the same displacement vector `dispVec g pᵢ = v` are collinear (and so are `pᵢ - p₀`). -/
theorem collinear_sub_of_dispVec_eq_improper {g : RigidMotion} (himp : g.proper = false)
    {v : ℝ²} (p₀ p₁ p₂ p₃ : ℝ²)
    (h1 : dispVec g p₁ = v) (h2 : dispVec g p₂ = v) (h3 : dispVec g p₃ = v) :
    ((p₂ 0 - p₀ 0) - (p₁ 0 - p₀ 0)) * ((p₃ 1 - p₀ 1) - (p₁ 1 - p₀ 1)) -
      ((p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1)) * ((p₃ 0 - p₀ 0) - (p₁ 0 - p₀ 0)) = 0 := by
  have h12_0 : dispVec g p₂ 0 - dispVec g p₁ 0 = 0 := by rw [h1, h2, sub_self]
  have h12_1 : dispVec g p₂ 1 - dispVec g p₁ 1 = 0 := by rw [h1, h2, sub_self]
  have h13_0 : dispVec g p₃ 0 - dispVec g p₁ 0 = 0 := by rw [h1, h3, sub_self]
  have h13_1 : dispVec g p₃ 1 - dispVec g p₁ 1 = 0 := by rw [h1, h3, sub_self]
  simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte,
    mkPt_zero, mkPt_one] at h12_0 h12_1 h13_0 h13_1
  linear_combination
    -(1 / 2) * ((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0)) * g.unit_norm -
    (1 / 4) * (g.s * (p₃ 0 - p₁ 0) - g.c * (p₃ 1 - p₁ 1) + (p₃ 1 - p₁ 1)) * h12_0 +
    (1 / 4) * (g.c * (p₃ 0 - p₁ 0) + g.s * (p₃ 1 - p₁ 1) + (p₃ 0 - p₁ 0)) * h12_1 +
    (1 / 4) * (g.s * (p₂ 0 - p₁ 0) - g.c * (p₂ 1 - p₁ 1) + (p₂ 1 - p₁ 1)) * h13_0 -
    (1 / 4) * (g.c * (p₂ 0 - p₁ 0) + g.s * (p₂ 1 - p₁ 1) + (p₂ 0 - p₁ 0)) * h13_1

/-- For an improper rigid motion `g` (`g.proper = false`), any displacement vector `v`, any center
`p₀`, and any distance `r`, at most 2 points `p ∈ overlapSet P g` can satisfy both
`dispVec g p = v` and `dist p₀ p = r`. -/
theorem card_filter_dispVec_eq_dist_eq_le_two (P : Finset ℝ²) {g : RigidMotion}
    (himp : g.proper = false) (v p₀ : ℝ²) (r : ℝ) :
    #((overlapSet P g).filter fun p => dispVec g p = v ∧ dist p₀ p = r) ≤ 2 := by
  classical
  set S := (overlapSet P g).filter fun p => dispVec g p = v ∧ dist p₀ p = r
  by_contra! hgt
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hp12, hp13, hp23⟩ :
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hgt
    rw [Finset.card_eq_three] at hAcard
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hAcard
    refine ⟨x, hAS (by simp), y, hAS (by simp), z, hAS (by simp), hxy, hxz, hyz⟩
  simp only [S, Finset.mem_filter] at hp₁ hp₂ hp₃
  let u₁ : ℝ² := p₁ - p₀
  let u₂ : ℝ² := p₂ - p₀
  let u₃ : ℝ² := p₃ - p₀
  have hu1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = r ^ 2 := by
    have hd : dist p₁ p₀ ^ 2 = r ^ 2 := by rw [dist_comm, hp₁.2.2]
    rw [dist_sq_eq] at hd
    simpa [u₁] using hd
  have hu2 : u₂ 0 ^ 2 + u₂ 1 ^ 2 = r ^ 2 := by
    have hd : dist p₂ p₀ ^ 2 = r ^ 2 := by rw [dist_comm, hp₂.2.2]
    rw [dist_sq_eq] at hd
    simpa [u₂] using hd
  have hu3 : u₃ 0 ^ 2 + u₃ 1 ^ 2 = r ^ 2 := by
    have hd : dist p₃ p₀ ^ 2 = r ^ 2 := by rw [dist_comm, hp₃.2.2]
    rw [dist_sq_eq] at hd
    simpa [u₃] using hd
  have hcol : (u₂ 0 - u₁ 0) * (u₃ 1 - u₁ 1) - (u₂ 1 - u₁ 1) * (u₃ 0 - u₁ 0) = 0 :=
    collinear_sub_of_dispVec_eq_improper himp p₀ p₁ p₂ p₃ hp₁.2.1 hp₂.2.1 hp₃.2.1
  rcases eq_of_norm_sq_eq_of_collinear (hu2.trans hu1.symm) (hu3.trans hu2.symm) hcol with
    heq12 | heq13 | heq23
  · exact hp12 (sub_left_inj.mp heq12)
  · exact hp13 (sub_left_inj.mp heq13)
  · exact hp23 (sub_left_inj.mp heq23)

/-- For any improper rigid motion `g` (`g.proper = false`), any point `p₀`, any internal distance
`r`, and any displacement distance `d`, at most 4 points in `dispFiber P g d` are at distance `r`
from `p₀`. -/
theorem card_dispFiber_inter_internalDist_le_four_of_improper (P : Finset ℝ²) {g : RigidMotion}
    (himp : g.proper = false) (p₀ : ℝ²) (r d : ℝ) :
    #((dispFiber P g d).filter fun p => dist p₀ p = r) ≤ 4 := by
  classical
  set S := (dispFiber P g d).filter fun p => dist p₀ p = r
  rcases S.eq_empty_or_nonempty with hS | ⟨p₁, hp₁⟩
  · simp [hS]
  · by_cases hsame : ∀ p ∈ S, dispVec g p = dispVec g p₁
    · have hsub : S ⊆ (overlapSet P g).filter
          (fun p => dispVec g p = dispVec g p₁ ∧ dist p₀ p = r) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp'.1).1, hsame p hp, hp'.2⟩
      have hle := (Finset.card_le_card hsub).trans
        (card_filter_dispVec_eq_dist_eq_le_two P himp (dispVec g p₁) p₀ r)
      omega
    · push Not at hsame
      rcases hsame with ⟨p₂, hp₂, hne12⟩
      have hsub : S ⊆
          ((overlapSet P g).filter (fun p => dispVec g p = dispVec g p₁ ∧ dist p₀ p = r)) ∪
          ((overlapSet P g).filter (fun p => dispVec g p = dispVec g p₂ ∧ dist p₀ p = r)) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp₁' := (Finset.mem_filter.mp hp₁).1
        have hp₂' := (Finset.mem_filter.mp hp₂).1
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases dispVec_eq_of_mem_dispFiber_improper himp hp₁' hp₂' hp'.1 with h12 | h1p | h2p
        · exact (hne12 h12.symm).elim
        · left
          exact ⟨(Finset.mem_filter.mp hp'.1).1, h1p.symm, hp'.2⟩
        · right
          exact ⟨(Finset.mem_filter.mp hp'.1).1, h2p.symm, hp'.2⟩
      have h1 := card_filter_dispVec_eq_dist_eq_le_two P himp (dispVec g p₁) p₀ r
      have h2 := card_filter_dispVec_eq_dist_eq_le_two P himp (dispVec g p₂) p₀ r
      have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega

/-- For any improper rigid motion `g` (`g.proper = false`), any point `p₀`, and any internal
distance `r`, the number of points in `overlapSet P g` at distance `r` from `p₀` is at most
`4 * #(dispDistSet P g)`. -/
theorem card_filter_internalDist_le_four_mul_dispDistSet_of_improper (P : Finset ℝ²)
    {g : RigidMotion} (himp : g.proper = false) (p₀ : ℝ²) (r : ℝ) :
    #((overlapSet P g).filter fun p => dist p₀ p = r) ≤ 4 * #(dispDistSet P g) := by
  classical
  have hsub : ((overlapSet P g).filter fun p => dist p₀ p = r) ⊆
      (dispDistSet P g).biUnion
        (fun d => (dispFiber P g d).filter fun p => dist p₀ p = r) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_biUnion, dispDistSet, Finset.mem_image,
      dispFiber] at hp ⊢
    exact ⟨dist p (g.apply p), ⟨p, hp.1, rfl⟩, ⟨hp.1, rfl⟩, hp.2⟩
  calc
    #((overlapSet P g).filter fun p => dist p₀ p = r)
      ≤ #((dispDistSet P g).biUnion
          (fun d => (dispFiber P g d).filter fun p => dist p₀ p = r)) :=
        Finset.card_le_card hsub
    _ ≤ ∑ d ∈ dispDistSet P g,
          #((dispFiber P g d).filter fun p => dist p₀ p = r) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ dispDistSet P g, 4 :=
        Finset.sum_le_sum (fun d _ =>
          card_dispFiber_inter_internalDist_le_four_of_improper P himp p₀ r d)
    _ = 4 * #(dispDistSet P g) := by
      simp [mul_comm]

/-- For any improper rigid motion `g` (`g.proper = false`) and any internal distance `r`,
`orderedDistMult (overlapSet P g) r ≤ 4 * #(overlapSet P g) * #(dispDistSet P g)`. -/
theorem orderedDistMult_overlapSet_le_of_improper (P : Finset ℝ²) {g : RigidMotion}
    (himp : g.proper = false) (r : ℝ) :
    orderedDistMult (overlapSet P g) r ≤
      4 * #(overlapSet P g) * #(dispDistSet P g) := by
  classical
  let S := overlapSet P g
  have hsub : orderedPairsAtDist S r ⊆
      S.biUnion (fun p₀ => (S.filter fun p => dist p₀ p = r).map
        ⟨fun p => (p₀, p), fun a b h => Prod.ext_iff.mp h |>.2⟩) := by
    intro pq hpq
    simp only [orderedPairsAtDist, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_biUnion, Finset.mem_map] at hpq ⊢
    exact ⟨pq.1, hpq.1.1, pq.2, ⟨hpq.1.2.1, hpq.2⟩, rfl⟩
  calc
    orderedDistMult S r
      ≤ #(S.biUnion (fun p₀ => (S.filter fun p => dist p₀ p = r).map
          ⟨fun p => (p₀, p), fun a b h => Prod.ext_iff.mp h |>.2⟩)) :=
        Finset.card_le_card hsub
    _ ≤ ∑ p₀ ∈ S, #((S.filter fun p => dist p₀ p = r).map
          ⟨fun p => (p₀, p), fun a b h => Prod.ext_iff.mp h |>.2⟩) :=
        Finset.card_biUnion_le
    _ = ∑ p₀ ∈ S, #(S.filter fun p => dist p₀ p = r) := by
        simp
    _ ≤ ∑ _p₀ ∈ S, (4 * #(dispDistSet P g)) :=
        Finset.sum_le_sum (fun p₀ _ =>
          card_filter_internalDist_le_four_mul_dispDistSet_of_improper P himp p₀ r)
    _ = 4 * #S * #(dispDistSet P g) := by
      simp only [Finset.sum_const, smul_eq_mul]
      ring

/-- The unique fixed point (center of rotation) of a non-translation proper rigid motion `g`. -/
noncomputable def rotCenter (g : RigidMotion) : ℝ² :=
  mkPt (((1 - g.c) * g.tx - g.s * g.ty) / (2 * (1 - g.c)))
    ((g.s * g.tx + (1 - g.c) * g.ty) / (2 * (1 - g.c)))

theorem two_mul_one_sub_c_pos {g : RigidMotion} (hc : g.c ≠ 1) :
    0 < 2 * (1 - g.c) := by
  have hle : g.c ^ 2 ≤ 1 := by linarith [g.unit_norm, sq_nonneg g.s]
  have hc1 : g.c ≤ 1 := by nlinarith [sq_nonneg (g.c - 1)]
  have hlt : g.c < 1 := lt_of_le_of_ne hc1 hc
  linarith

theorem dispVec_rotCenter_of_proper {g : RigidMotion} (hprop : g.proper = true) (hc : g.c ≠ 1) :
    dispVec g (rotCenter g) = 0 := by
  have hne : 2 * (1 - g.c) ≠ 0 := ne_of_gt (two_mul_one_sub_c_pos hc)
  apply ext_pt
  · simp only [dispVec_apply, RigidMotion.apply, hprop, ↓reduceIte, rotCenter,
      mkPt_zero, mkPt_one, PiLp.zero_apply]
    field_simp [hne]
    linear_combination -g.tx * g.unit_norm
  · simp only [dispVec_apply, RigidMotion.apply, hprop, ↓reduceIte, rotCenter,
      mkPt_zero, mkPt_one, PiLp.zero_apply]
    field_simp [hne]
    linear_combination -g.ty * g.unit_norm

theorem dist_sq_rotCenter_of_proper {g : RigidMotion} (hprop : g.proper = true) (hc : g.c ≠ 1)
    (p : ℝ²) :
    dist p (g.apply p) ^ 2 = 2 * (1 - g.c) * dist (rotCenter g) p ^ 2 := by
  have hsq := dist_sq_dispVec_of_proper hprop (rotCenter g) p
  rw [dispVec_rotCenter_of_proper hprop hc] at hsq
  have h0 : dist (0 : ℝ²) (dispVec g p) ^ 2 = dist p (g.apply p) ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    simp only [dispVec_apply, PiLp.zero_apply]
    ring
  exact h0.symm.trans hsq

theorem dist_rotCenter_of_mem_dispFiber {P : Finset ℝ²} {g : RigidMotion}
    (hprop : g.proper = true) (hc : g.c ≠ 1) {d : ℝ} {p : ℝ²}
    (hp : p ∈ dispFiber P g d) :
    dist (rotCenter g) p = d / Real.sqrt (2 * (1 - g.c)) := by
  have hpd : dist p (g.apply p) = d := (Finset.mem_filter.mp hp).2
  have hd_nonneg : 0 ≤ d := hpd ▸ dist_nonneg
  have hpos := two_mul_one_sub_c_pos hc
  have hsqrt_pos : 0 < Real.sqrt (2 * (1 - g.c)) := Real.sqrt_pos.mpr hpos
  have hsq := dist_sq_rotCenter_of_proper hprop hc p
  rw [hpd] at hsq
  have hsq' : (dist (rotCenter g) p * Real.sqrt (2 * (1 - g.c))) ^ 2 = d ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hpos), mul_comm]
    exact hsq.symm
  have heq : dist (rotCenter g) p * Real.sqrt (2 * (1 - g.c)) = d := by
    have hnonneg : 0 ≤ dist (rotCenter g) p * Real.sqrt (2 * (1 - g.c)) :=
      mul_nonneg dist_nonneg (le_of_lt hsqrt_pos)
    nlinarith [sq_nonneg (dist (rotCenter g) p * Real.sqrt (2 * (1 - g.c)) - d)]
  exact (eq_div_iff (ne_of_gt hsqrt_pos)).mpr heq

/-- **Circle-Line Fiber Intersection Theorem**: For any non-translation proper rotation `gp`
(`gp.proper = true`, `gp.c ≠ 1`), any improper rigid motion `gm` (`gm.proper = false`), and any
displacement distances `d₁, d₂ : ℝ`, at most 4 points belong to both `dispFiber P gp d₁` and
`dispFiber P gm d₂`. -/
theorem card_dispFiber_proper_inter_improper_le_four (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) (d₁ d₂ : ℝ) :
    #(dispFiber P gp d₁ ∩ dispFiber P gm d₂) ≤ 4 := by
  classical
  let r := d₁ / Real.sqrt (2 * (1 - gp.c))
  have hsub : dispFiber P gp d₁ ∩ dispFiber P gm d₂ ⊆
      (dispFiber P gm d₂).filter (fun p => dist (rotCenter gp) p = r) := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hp₁, hp₂⟩
    exact Finset.mem_filter.mpr ⟨hp₂, dist_rotCenter_of_mem_dispFiber hprop hc hp₁⟩
  exact (Finset.card_le_card hsub).trans
    (card_dispFiber_inter_internalDist_le_four_of_improper P himp (rotCenter gp) r d₂)

/-- **Circle-Line Overlap Intersection Theorem**: For any non-translation proper rotation `gp`
(`gp.proper = true`, `gp.c ≠ 1`) and any improper rigid motion `gm` (`gm.proper = false`),
`#(overlapSet P gp ∩ overlapSet P gm) ≤ 4 * #(dispDistSet P gp) * #(dispDistSet P gm)`. -/
theorem card_overlapSet_proper_inter_improper_le (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    #(overlapSet P gp ∩ overlapSet P gm) ≤
      4 * #(dispDistSet P gp) * #(dispDistSet P gm) := by
  classical
  have hsub : overlapSet P gp ∩ overlapSet P gm ⊆
      (dispDistSet P gp).biUnion (fun d₁ =>
        (dispDistSet P gm).biUnion (fun d₂ =>
          dispFiber P gp d₁ ∩ dispFiber P gm d₂)) := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_biUnion]
    refine ⟨dist p (gp.apply p), Finset.mem_image_of_mem _ hp₁, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨dist p (gm.apply p), Finset.mem_image_of_mem _ hp₂, ?_⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hp₁, rfl⟩,
      Finset.mem_filter.mpr ⟨hp₂, rfl⟩⟩
  calc
    #(overlapSet P gp ∩ overlapSet P gm)
      ≤ #((dispDistSet P gp).biUnion (fun d₁ =>
          (dispDistSet P gm).biUnion (fun d₂ =>
            dispFiber P gp d₁ ∩ dispFiber P gm d₂))) :=
        Finset.card_le_card hsub
    _ ≤ ∑ d₁ ∈ dispDistSet P gp,
          #((dispDistSet P gm).biUnion (fun d₂ =>
            dispFiber P gp d₁ ∩ dispFiber P gm d₂)) :=
        Finset.card_biUnion_le
    _ ≤ ∑ d₁ ∈ dispDistSet P gp, ∑ d₂ ∈ dispDistSet P gm,
          #(dispFiber P gp d₁ ∩ dispFiber P gm d₂) :=
        Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ _d₁ ∈ dispDistSet P gp, ∑ _d₂ ∈ dispDistSet P gm, 4 :=
        Finset.sum_le_sum (fun d₁ _ => Finset.sum_le_sum (fun d₂ _ =>
          card_dispFiber_proper_inter_improper_le_four P hprop hc himp d₁ d₂))
    _ = 4 * #(dispDistSet P gp) * #(dispDistSet P gm) := by
      simp only [Finset.sum_const, smul_eq_mul]
      ring

end Erdos89
