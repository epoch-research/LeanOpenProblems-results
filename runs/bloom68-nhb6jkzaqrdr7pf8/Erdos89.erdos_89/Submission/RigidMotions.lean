import Submission.Basic

/-!
# Planar Rigid Motions and the Universal Displacement Theorem

This file formalizes planar rigid motions (`SE(2)` and `E(2) \ SE(2)`) via explicit algebraic
coordinates, proves existence and uniqueness of proper and improper motions mapping one
non-degenerate segment to another of equal length, defines the overlap set `S_g^*`, the
displacement distance set `Δ_disp(g)`, and the collision count `D_coll(g)`, and establishes
the Universal Displacement Theorem and the injection into `Q_opp`.
-/

open scoped Finset EuclideanGeometry

namespace Erdos89

/-- Helper to construct a point in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) from coordinates `(x, y)`. -/
noncomputable def mkPt (x y : ℝ) : ℝ² :=
  !₂[x, y]

@[simp]
theorem mkPt_zero (x y : ℝ) : (mkPt x y) 0 = x := rfl

@[simp]
theorem mkPt_one (x y : ℝ) : (mkPt x y) 1 = y := rfl

theorem ext_pt {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Squared Euclidean distance in `ℝ²` equals `(p 0 - q 0)^2 + (p 1 - q 1)^2`. -/
theorem dist_sq_eq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem dist_eq_iff_dist_sq_eq (p q r s : ℝ²) :
    dist p q = dist r s ↔ dist p q ^ 2 = dist r s ^ 2 := by
  constructor
  · intro h; rw [h]
  · intro h
    have h1 : 0 ≤ dist p q := dist_nonneg
    have h2 : 0 ≤ dist r s := dist_nonneg
    nlinarith [sq_nonneg (dist p q - dist r s)]

/-- Explicit algebraic representation of a planar rigid motion in `E(2)`.
When `proper = true`, it acts by `(x, y) ↦ (c*x - s*y + tx, s*x + c*y + ty)`.
When `proper = false`, it acts by `(x, y) ↦ (c*x + s*y + tx, s*x - c*y + ty)`. -/
@[ext]
structure RigidMotion where
  proper : Bool
  c : ℝ
  s : ℝ
  tx : ℝ
  ty : ℝ
  unit_norm : c ^ 2 + s ^ 2 = 1

namespace RigidMotion

/-- Action of a `RigidMotion` on `ℝ²`. -/
noncomputable def apply (g : RigidMotion) (p : ℝ²) : ℝ² :=
  if g.proper then
    mkPt (g.c * p 0 - g.s * p 1 + g.tx) (g.s * p 0 + g.c * p 1 + g.ty)
  else
    mkPt (g.c * p 0 + g.s * p 1 + g.tx) (g.s * p 0 - g.c * p 1 + g.ty)

/-- Every `RigidMotion` preserves Euclidean distance. -/
theorem dist_apply (g : RigidMotion) (p q : ℝ²) :
    dist (g.apply p) (g.apply q) = dist p q := by
  rw [dist_eq_iff_dist_sq_eq, dist_sq_eq, dist_sq_eq]
  unfold apply
  cases g.proper
  · simp only [Bool.false_eq_true, ite_false, mkPt_zero, mkPt_one]
    calc
      (g.c * p 0 + g.s * p 1 + g.tx - (g.c * q 0 + g.s * q 1 + g.tx)) ^ 2 +
          (g.s * p 0 - g.c * p 1 + g.ty - (g.s * q 0 - g.c * q 1 + g.ty)) ^ 2
        = (g.c ^ 2 + g.s ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
      _ = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [g.unit_norm, one_mul]
  · simp only [ite_true, mkPt_zero, mkPt_one]
    calc
      (g.c * p 0 - g.s * p 1 + g.tx - (g.c * q 0 - g.s * q 1 + g.tx)) ^ 2 +
          (g.s * p 0 + g.c * p 1 + g.ty - (g.s * q 0 + g.c * q 1 + g.ty)) ^ 2
        = (g.c ^ 2 + g.s ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
      _ = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [g.unit_norm, one_mul]

/-- A `RigidMotion` is injective on `ℝ²`. -/
theorem apply_injective (g : RigidMotion) : Function.Injective g.apply := by
  intro p q hpq
  rw [← dist_eq_zero, ← g.dist_apply p q, hpq, dist_self]

/-- Uniqueness of a `RigidMotion` with given `proper` flag mapping two distinct points `p₁ ≠ p₂`
to `p₃, p₄`. -/
theorem eq_of_apply_eq {g₁ g₂ : RigidMotion} (hprop : g₁.proper = g₂.proper)
    {p₁ p₂ : ℝ²} (hp : p₁ ≠ p₂)
    (h1 : g₁.apply p₁ = g₂.apply p₁) (h2 : g₁.apply p₂ = g₂.apply p₂) :
    g₁ = g₂ := by
  have hr2 : (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 ≠ 0 := by
    intro h0
    apply hp
    apply ext_pt
    · nlinarith [sq_nonneg (p₂ 0 - p₁ 0), sq_nonneg (p₂ 1 - p₁ 1)]
    · nlinarith [sq_nonneg (p₂ 0 - p₁ 0), sq_nonneg (p₂ 1 - p₁ 1)]
  have h10 : (g₁.apply p₁) 0 = (g₂.apply p₁) 0 := congrArg (fun x => x 0) h1
  have h11 : (g₁.apply p₁) 1 = (g₂.apply p₁) 1 := congrArg (fun x => x 1) h1
  have h20 : (g₁.apply p₂) 0 = (g₂.apply p₂) 0 := congrArg (fun x => x 0) h2
  have h21 : (g₁.apply p₂) 1 = (g₂.apply p₂) 1 := congrArg (fun x => x 1) h2
  unfold apply at h10 h11 h20 h21
  rw [← hprop] at h10 h11 h20 h21
  cases hp_flag : g₁.proper
  · simp only [hp_flag, Bool.false_eq_true, ite_false, mkPt_zero, mkPt_one] at h10 h11 h20 h21
    have hc : (g₁.c - g₂.c) * ((p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2) = 0 := by
      linear_combination (p₂ 0 - p₁ 0) * (h20 - h10) - (p₂ 1 - p₁ 1) * (h21 - h11)
    have hs : (g₁.s - g₂.s) * ((p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2) = 0 := by
      linear_combination (p₂ 1 - p₁ 1) * (h20 - h10) + (p₂ 0 - p₁ 0) * (h21 - h11)
    have hceq : g₁.c = g₂.c := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hr2)
    have hseq : g₁.s = g₂.s := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hr2)
    rw [hceq, hseq] at h10 h11
    have htx : g₁.tx = g₂.tx := by linarith
    have hty : g₁.ty = g₂.ty := by linarith
    exact RigidMotion.ext hprop hceq hseq htx hty
  · simp only [hp_flag, ite_true, mkPt_zero, mkPt_one] at h10 h11 h20 h21
    have hc : (g₁.c - g₂.c) * ((p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2) = 0 := by
      linear_combination (p₂ 0 - p₁ 0) * (h20 - h10) + (p₂ 1 - p₁ 1) * (h21 - h11)
    have hs : (g₁.s - g₂.s) * ((p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2) = 0 := by
      linear_combination -(p₂ 1 - p₁ 1) * (h20 - h10) + (p₂ 0 - p₁ 0) * (h21 - h11)
    have hceq : g₁.c = g₂.c := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hr2)
    have hseq : g₁.s = g₂.s := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hr2)
    rw [hceq, hseq] at h10 h11
    have htx : g₁.tx = g₂.tx := by linarith
    have hty : g₁.ty = g₂.ty := by linarith
    exact RigidMotion.ext hprop hceq hseq htx hty

end RigidMotion

/-- The non-fixed overlap set `S_g^* = {p ∈ P : g(p) ∈ P ∧ g(p) ≠ p}`. -/
noncomputable def overlapSet (P : Finset ℝ²) (g : RigidMotion) : Finset ℝ² :=
  P.filter fun p => g.apply p ∈ P ∧ g.apply p ≠ p

/-- The displacement distance set `Δ_disp(g) = {dist p (g(p)) : p ∈ S_g^*}`. -/
noncomputable def dispDistSet (P : Finset ℝ²) (g : RigidMotion) : Finset ℝ :=
  (overlapSet P g).image fun p => dist p (g.apply p)

theorem dispDistSet_subset_distanceSet (P : Finset ℝ²) (g : RigidMotion) :
    dispDistSet P g ⊆ distanceSet P := by
  intro d hd
  unfold dispDistSet at hd
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hpP, hgpP, hne⟩ := Finset.mem_filter.mp hp
  unfold distanceSet
  exact Finset.mem_image.mpr ⟨(p, g.apply p), Finset.mem_offDiag.mpr ⟨hpP, hgpP, hne.symm⟩, rfl⟩

/-- The displacement fiber `F_g(d) = {p ∈ S_g^* : dist p (g(p)) = d}`. -/
noncomputable def dispFiber (P : Finset ℝ²) (g : RigidMotion) (d : ℝ) : Finset ℝ² :=
  (overlapSet P g).filter fun p => dist p (g.apply p) = d

theorem sum_card_dispFiber (P : Finset ℝ²) (g : RigidMotion) :
    ∑ d ∈ dispDistSet P g, #(dispFiber P g d) = #(overlapSet P g) := by
  unfold dispDistSet dispFiber
  exact (Finset.card_eq_sum_card_image (fun p : ℝ² => dist p (g.apply p)) (overlapSet P g)).symm

/-- Ordered pairs of distinct points in `S_g^*` with the same displacement distance. -/
noncomputable def collPairs (P : Finset ℝ²) (g : RigidMotion) : Finset (ℝ² × ℝ²) :=
  (overlapSet P g).offDiag.filter fun pq => dist pq.1 (g.apply pq.1) = dist pq.2 (g.apply pq.2)

/-- Ordered pairs of distinct points in `dispFiber P g d`. -/
noncomputable def collPairsAtDist (P : Finset ℝ²) (g : RigidMotion) (d : ℝ) : Finset (ℝ² × ℝ²) :=
  (dispFiber P g d).offDiag

theorem card_collPairsAtDist (P : Finset ℝ²) (g : RigidMotion) (d : ℝ) :
    #(collPairsAtDist P g d) = #(dispFiber P g d) * (#(dispFiber P g d) - 1) := by
  unfold collPairsAtDist
  rw [Finset.offDiag_card, ← Nat.mul_sub_one]

theorem collPairs_eq_biUnion (P : Finset ℝ²) (g : RigidMotion) :
    collPairs P g = (dispDistSet P g).biUnion (collPairsAtDist P g) := by
  ext ⟨p₁, p₂⟩
  simp only [collPairs, dispDistSet, collPairsAtDist, dispFiber, Finset.mem_filter,
    Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨⟨hp₁, hp₂, hne⟩, hdist⟩
    refine ⟨dist p₁ (g.apply p₁), ⟨p₁, hp₁, rfl⟩, ⟨hp₁, rfl⟩, ⟨hp₂, hdist.symm⟩, hne⟩
  · rintro ⟨d, -, ⟨hp₁, hd₁⟩, ⟨hp₂, hd₂⟩, hne⟩
    exact ⟨⟨hp₁, hp₂, hne⟩, hd₁.trans hd₂.symm⟩

theorem pairwiseDisjoint_collPairsAtDist (P : Finset ℝ²) (g : RigidMotion) :
    (dispDistSet P g : Set ℝ).PairwiseDisjoint (collPairsAtDist P g) := by
  intro d₁ _ d₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro ⟨p₁, p₂⟩ h1 h2
  simp only [collPairsAtDist, dispFiber, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
  exact hne (h1.1.2.symm.trans h2.1.2)

theorem card_collPairs_eq_sum (P : Finset ℝ²) (g : RigidMotion) :
    #(collPairs P g) =
      ∑ d ∈ dispDistSet P g, #(dispFiber P g d) * (#(dispFiber P g d) - 1) := by
  rw [collPairs_eq_biUnion, Finset.card_biUnion (pairwiseDisjoint_collPairsAtDist P g)]
  exact Finset.sum_congr rfl fun d _ => card_collPairsAtDist P g d

theorem sum_sq_card_dispFiber (P : Finset ℝ²) (g : RigidMotion) :
    ∑ d ∈ dispDistSet P g, (#(dispFiber P g d)) ^ 2 =
      #(overlapSet P g) + #(collPairs P g) := by
  rw [ ← sum_card_dispFiber P g, card_collPairs_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hpos : 1 ≤ #(dispFiber P g d) := by
    unfold dispDistSet at hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  zify [hpos]
  ring

/-- **The Universal Displacement Theorem**: For every planar rigid motion `g`,
`(#(overlapSet P g)) ^ 2 ≤ #(dispDistSet P g) * (#(overlapSet P g) + #(collPairs P g))`. -/
theorem sq_card_overlapSet_le_card_dispDistSet_mul (P : Finset ℝ²) (g : RigidMotion) :
    (#(overlapSet P g)) ^ 2 ≤
      #(dispDistSet P g) * (#(overlapSet P g) + #(collPairs P g)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (dispDistSet P g) (fun _ => (1 : ℝ))
    (fun d => (#(dispFiber P g d) : ℝ))
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
  have h1 : (∑ x ∈ dispDistSet P g, (#(dispFiber P g x) : ℝ)) = (#(overlapSet P g) : ℕ) := by
    exact_mod_cast sum_card_dispFiber P g
  have h2 : (∑ x ∈ dispDistSet P g, (#(dispFiber P g x) : ℝ) ^ 2) =
      (#(overlapSet P g) + #(collPairs P g) : ℕ) := by
    exact_mod_cast sum_sq_card_dispFiber P g
  rw [h1, h2] at hcs
  exact_mod_cast hcs

/-- Map a collision pair `(p₁, p₂) ∈ collPairsAtDist P g d` to an element of `Q_opp_dist P d`. -/
noncomputable def toQOpp (g : RigidMotion) (pq : ℝ² × ℝ²) : (ℝ² × ℝ²) × (ℝ² × ℝ²) :=
  ((pq.1, g.apply pq.1), (pq.2, g.apply pq.2))

theorem toQOpp_mem_Q_opp_dist {P : Finset ℝ²} {g : RigidMotion} {d : ℝ}
    {pq : ℝ² × ℝ²} (hpq : pq ∈ collPairsAtDist P g d) :
    toQOpp g pq ∈ Q_opp_dist P d := by
  rcases pq with ⟨p₁, p₂⟩
  simp only [collPairsAtDist, dispFiber, overlapSet, Finset.mem_offDiag,
    Finset.mem_filter] at hpq
  rcases hpq with ⟨⟨⟨hp₁P, hgp₁P, hgp₁ne⟩, hd₁⟩, ⟨⟨hp₂P, hgp₂P, _⟩, hd₂⟩, hp12⟩
  unfold Q_opp_dist toQOpp orderedPairsAtDist
  rw [Finset.mem_biUnion]
  refine ⟨(p₁, g.apply p₁), ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp₁P, hgp₁P, hgp₁ne.symm⟩, hd₁⟩
  · rw [Finset.mem_map]
    refine ⟨(p₂, g.apply p₂), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hp12.symm, hp₂P⟩, hgp₂P⟩, ?_, ?_⟩
    · rw [g.dist_apply p₁ p₂]
    · exact hd₂.trans hd₁.symm

/-- For any finite set `G` of rigid motions all sharing the same orientation flag `b`,
the sum of `#(dispFiber P g d) * (#(dispFiber P g d) - 1)` over `g ∈ G` is at most
`3 * #P * orderedDistMult P d`. -/
theorem sum_collPairsAtDist_le (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (d : ℝ) :
    ∑ g ∈ G, #(dispFiber P g d) * (#(dispFiber P g d) - 1) ≤
      3 * #P * orderedDistMult P d := by
  classical
  have h : ∑ g ∈ G, #(dispFiber P g d) * (#(dispFiber P g d) - 1) =
      ∑ g ∈ G, #(collPairsAtDist P g d) :=
    Finset.sum_congr rfl fun g _ => (card_collPairsAtDist P g d).symm
  rw [h]
  let S := G.biUnion fun g => (collPairsAtDist P g d).image (toQOpp g)
  have hsub : S ⊆ Q_opp_dist P d := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨g, -, hx⟩
    rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
    exact toQOpp_mem_Q_opp_dist hpq
  have hdisj : (G : Set RigidMotion).PairwiseDisjoint
      (fun g => (collPairsAtDist P g d).image (toQOpp g)) := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨⟨p₁, p₂⟩, hpq₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨⟨q₁, q₂⟩, _, heq⟩
    simp only [toQOpp, Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, hgp₁⟩, ⟨rfl, hgp₂⟩⟩
    simp only [collPairsAtDist, Finset.mem_offDiag] at hpq₁
    exact hne (RigidMotion.eq_of_apply_eq ((hG g₁ hg₁).trans (hG g₂ hg₂).symm)
      hpq₁.2.2 hgp₁.symm hgp₂.symm)
  have hinj : ∀ g ∈ G, #(collPairsAtDist P g d) =
      #((collPairsAtDist P g d).image (toQOpp g)) := by
    intro g _
    symm
    apply Finset.card_image_of_injective
    intro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ heq
    simp only [toQOpp, Prod.mk.injEq] at heq
    exact Prod.ext heq.1.1 heq.2.1
  calc
    ∑ g ∈ G, #(collPairsAtDist P g d)
      = ∑ g ∈ G, #((collPairsAtDist P g d).image (toQOpp g)) := Finset.sum_congr rfl hinj
    _ = #S := (Finset.card_biUnion hdisj).symm
    _ ≤ #(Q_opp_dist P d) := Finset.card_le_card hsub
    _ ≤ 3 * #P * orderedDistMult P d := card_Q_opp_dist_le P d

/-- For any finite set `G` of rigid motions all sharing the same orientation flag `b`,
the total collision count `∑ g ∈ G, #(collPairs P g)` is at most `3 * #P * (#P * (#P - 1))`. -/
theorem sum_card_collPairs_le (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) :
    ∑ g ∈ G, #(collPairs P g) ≤ 3 * #P * (#P * (#P - 1)) := by
  classical
  have h1 : ∀ g ∈ G, #(collPairs P g) ≤
      ∑ d ∈ distanceSet P, #(dispFiber P g d) * (#(dispFiber P g d) - 1) := by
    intro g _
    rw [card_collPairs_eq_sum]
    exact Finset.sum_le_sum_of_subset (dispDistSet_subset_distanceSet P g)
  calc
    ∑ g ∈ G, #(collPairs P g)
      ≤ ∑ g ∈ G, ∑ d ∈ distanceSet P, #(dispFiber P g d) * (#(dispFiber P g d) - 1) :=
        Finset.sum_le_sum h1
    _ = ∑ d ∈ distanceSet P, ∑ g ∈ G, #(dispFiber P g d) * (#(dispFiber P g d) - 1) :=
        Finset.sum_comm
    _ ≤ ∑ d ∈ distanceSet P, (3 * #P * orderedDistMult P d) :=
        Finset.sum_le_sum fun d _ => sum_collPairsAtDist_le P G b hG d
    _ = 3 * #P * ∑ d ∈ distanceSet P, orderedDistMult P d := by
        rw [← Finset.mul_sum]
    _ = 3 * #P * (#P * (#P - 1)) := by
        rw [sum_orderedDistMult]

/-- Default rigid motion with orientation flag `b`. -/
def defaultMotion (b : Bool) : RigidMotion where
  proper := b
  c := 1
  s := 0
  tx := 0
  ty := 0
  unit_norm := by norm_num

/-- Construct the unique rigid motion with orientation flag `b` mapping `(p₁, p₂)` to `(p₃, p₄)`
when `p₁ ≠ p₂` and `dist p₁ p₂ = dist p₃ p₄`. -/
noncomputable def motionOfSegments (b : Bool) (p₁ p₂ p₃ p₄ : ℝ²) : RigidMotion := by
  classical
  exact if h : p₁ ≠ p₂ ∧ dist p₁ p₂ = dist p₃ p₄ then
    let dx := p₂ 0 - p₁ 0
    let dy := p₂ 1 - p₁ 1
    let du := p₄ 0 - p₃ 0
    let dv := p₄ 1 - p₃ 1
    let r2 := dx ^ 2 + dy ^ 2
    if b then
      let c := (dx * du + dy * dv) / r2
      let s := (dx * dv - dy * du) / r2
      { proper := true
        c := c
        s := s
        tx := p₃ 0 - (c * p₁ 0 - s * p₁ 1)
        ty := p₃ 1 - (s * p₁ 0 + c * p₁ 1)
        unit_norm := by
          have hr2 : r2 ≠ 0 := by
            intro h0
            apply h.1
            ext i
            fin_cases i
            · simp only [Fin.zero_eta]
              nlinarith [sq_nonneg dx, sq_nonneg dy]
            · simp only [Fin.mk_one]
              nlinarith [sq_nonneg dx, sq_nonneg dy]
          have hdist_sq : dx ^ 2 + dy ^ 2 = du ^ 2 + dv ^ 2 := by
            have hd := (dist_eq_iff_dist_sq_eq p₁ p₂ p₃ p₄).mp h.2
            rw [dist_sq_eq, dist_sq_eq] at hd
            dsimp [dx, dy, du, dv]
            linarith
          dsimp [c, s, r2]
          rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hr2)]
          linear_combination -(dx ^ 2 + dy ^ 2) * hdist_sq }
    else
      let c := (dx * du - dy * dv) / r2
      let s := (dy * du + dx * dv) / r2
      { proper := false
        c := c
        s := s
        tx := p₃ 0 - (c * p₁ 0 + s * p₁ 1)
        ty := p₃ 1 - (s * p₁ 0 - c * p₁ 1)
        unit_norm := by
          have hr2 : r2 ≠ 0 := by
            intro h0
            apply h.1
            ext i
            fin_cases i
            · simp only [Fin.zero_eta]
              nlinarith [sq_nonneg dx, sq_nonneg dy]
            · simp only [Fin.mk_one]
              nlinarith [sq_nonneg dx, sq_nonneg dy]
          have hdist_sq : dx ^ 2 + dy ^ 2 = du ^ 2 + dv ^ 2 := by
            have hd := (dist_eq_iff_dist_sq_eq p₁ p₂ p₃ p₄).mp h.2
            rw [dist_sq_eq, dist_sq_eq] at hd
            dsimp [dx, dy, du, dv]
            linarith
          dsimp [c, s, r2]
          rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hr2)]
          linear_combination -(dx ^ 2 + dy ^ 2) * hdist_sq }
  else
    defaultMotion b

@[simp]
theorem motionOfSegments_proper (b : Bool) (p₁ p₂ p₃ p₄ : ℝ²) :
    (motionOfSegments b p₁ p₂ p₃ p₄).proper = b := by
  unfold motionOfSegments
  split_ifs with h hb
  · subst hb; rfl
  · cases b
    · rfl
    · exact False.elim (hb rfl)
  · rfl

theorem motionOfSegments_apply_left (b : Bool) {p₁ p₂ p₃ p₄ : ℝ²}
    (hne : p₁ ≠ p₂) (hdist : dist p₁ p₂ = dist p₃ p₄) :
    (motionOfSegments b p₁ p₂ p₃ p₄).apply p₁ = p₃ := by
  have h : p₁ ≠ p₂ ∧ dist p₁ p₂ = dist p₃ p₄ := ⟨hne, hdist⟩
  unfold motionOfSegments
  rw [dif_pos h]
  cases b <;> {
    ext i
    fin_cases i <;> {
      simp only [RigidMotion.apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Bool.false_eq_true, ↓reduceIte, mkPt_zero, mkPt_one]
      ring
    }
  }

theorem motionOfSegments_apply_right (b : Bool) {p₁ p₂ p₃ p₄ : ℝ²}
    (hne : p₁ ≠ p₂) (hdist : dist p₁ p₂ = dist p₃ p₄) :
    (motionOfSegments b p₁ p₂ p₃ p₄).apply p₂ = p₄ := by
  have h : p₁ ≠ p₂ ∧ dist p₁ p₂ = dist p₃ p₄ := ⟨hne, hdist⟩
  have hr2 : (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 ≠ 0 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    · simp only [Fin.zero_eta]
      nlinarith [sq_nonneg (p₂ 0 - p₁ 0), sq_nonneg (p₂ 1 - p₁ 1)]
    · simp only [Fin.mk_one]
      nlinarith [sq_nonneg (p₂ 0 - p₁ 0), sq_nonneg (p₂ 1 - p₁ 1)]
  unfold motionOfSegments
  rw [dif_pos h]
  cases b <;> {
    ext i
    fin_cases i <;> {
      simp only [RigidMotion.apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Bool.false_eq_true, ↓reduceIte, mkPt_zero, mkPt_one]
      field_simp [hr2]
      ring
    }
  }

theorem eq_motionOfSegments {g : RigidMotion} {p₁ p₂ p₃ p₄ : ℝ²}
    (hne : p₁ ≠ p₂) (h1 : g.apply p₁ = p₃) (h2 : g.apply p₂ = p₄) :
    g = motionOfSegments g.proper p₁ p₂ p₃ p₄ := by
  have hdist : dist p₁ p₂ = dist p₃ p₄ := by
    rw [← h1, ← h2, g.dist_apply]
  apply RigidMotion.eq_of_apply_eq (motionOfSegments_proper g.proper p₁ p₂ p₃ p₄).symm hne
  · rw [h1, motionOfSegments_apply_left g.proper hne hdist]
  · rw [h2, motionOfSegments_apply_right g.proper hne hdist]

end Erdos89
