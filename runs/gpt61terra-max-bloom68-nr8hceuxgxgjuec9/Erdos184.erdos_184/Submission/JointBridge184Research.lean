import Submission.SpectralBridge184Research

/-!
# Joint-bridge arithmetic certificates

This file formalizes only deterministic arithmetic and finite-set
ingredients: weighted collisions and geometric halving, the remaining edge
budget, parity for families of generic vertex sequences, odd-cut fibre
counting, and the obstruction from disjoint large footprints.  Connecting
these abstract hypotheses to graph edge partitions and quotient girth, or
proving probabilistic bridges and the class theorems, is not formalized.
See `JointBridge184Research.md`.
-/

open scoped BigOperators

namespace Erdos184.JointBridgeResearch

/-- A uniform per-path collision estimate controls *any* nonnegative
path weight, including its edge count and its clipped community incidence. -/
theorem uniform_collision_controls_weight {ι : Type*}
    (s : Finset ι) (w prob : ι → ℝ) (eps : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, prob i ≤ eps) :
    (∑ i ∈ s, w i * prob i) ≤ eps * (∑ i ∈ s, w i) := by
  calc
    _ ≤ ∑ i ∈ s, w i * eps := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hp i hi) (hw i hi)
    _ = eps * (∑ i ∈ s, w i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- The minimum of two simultaneous halving sequences also halves. -/
theorem min_halving (p m : ℕ → ℕ)
    (hp : ∀ j, 2 * p (j + 1) ≤ p j)
    (hm : ∀ j, 2 * m (j + 1) ≤ m j) :
    ∀ j, 2 * min (p (j + 1)) (m (j + 1)) ≤ min (p j) (m j) := by
  intro j
  apply le_min
  · exact (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)).trans (hp j)
  · exact (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)).trans (hm j)

/-- The weighted heat bound is a genuine geometric sum, including the
remainder: both the path count and the clipped incidence must halve. -/
theorem min_halving_sum_with_remainder (p m : ℕ → ℕ)
    (hp : ∀ j, 2 * p (j + 1) ≤ p j)
    (hm : ∀ j, 2 * m (j + 1) ≤ m j) (T : ℕ) :
    (∑ j ∈ Finset.range T, min (p j) (m j)) +
        2 * min (p T) (m T) ≤ 2 * min (p 0) (m 0) := by
  exact SpectralBridgeResearch.halving_mass_with_remainder
    (fun j ↦ min (p j) (m j)) (min_halving p m hp hm) T

/-- The same geometric minimum estimate for real-valued heat bounds. -/
theorem real_min_halving_sum (p m : ℕ → ℝ)
    (hp : ∀ j, 2 * p (j + 1) ≤ p j)
    (hm : ∀ j, 2 * m (j + 1) ≤ m j) (T : ℕ) :
    (∑ j ∈ Finset.range T, min (p j) (m j)) +
        2 * min (p T) (m T) ≤ 2 * min (p 0) (m 0) := by
  have hmin (j : ℕ) :
      2 * min (p (j + 1)) (m (j + 1)) ≤ min (p j) (m j) := by
    apply le_min
    · have := min_le_left (p (j + 1)) (m (j + 1))
      linarith [hp j]
    · have := min_le_right (p (j + 1)) (m (j + 1))
      linarith [hm j]
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ]
      linarith [hmin T]

/-- Multiplying the clipped-incidence sequence by any nonnegative heat
value preserves halving, so the bridge visit cost really has this bound. -/
theorem clipped_heat_sum (p m : ℕ → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hp : ∀ j, 2 * p (j + 1) ≤ p j)
    (hm : ∀ j, 2 * m (j + 1) ≤ m j) (T : ℕ) :
    (∑ j ∈ Finset.range T, min (p j) (h * m j)) +
        2 * min (p T) (h * m T) ≤ 2 * min (p 0) (h * m 0) := by
  apply real_min_halving_sum p (fun j ↦ h * m j) hp _ T
  intro j
  have hscaled := mul_le_mul_of_nonneg_left (hm j) hh
  nlinarith

/-- Halving an integer edge mass for `T` rounds gives a factor `2^T`.
This also holds if the path family happens to become empty earlier. -/
theorem halving_pow (w : ℕ → ℕ)
    (h : ∀ j, 2 * w (j + 1) ≤ w j) (T : ℕ) :
    2 ^ T * w T ≤ w 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
      have hs := Nat.mul_le_mul_left (2 ^ T) (h T)
      rw [pow_succ]
      calc
        2 ^ T * 2 * w (T + 1) = 2 ^ T * (2 * w (T + 1)) := by
          rw [Nat.mul_assoc]
        _ ≤ 2 ^ T * w T := hs
        _ ≤ w 0 := ih

/-- If the original edge mass is at most `nd/2` and `2^T ≥ d`, then
all unclosed source edges can be paid individually for at most `n/2`.
No claim about the number or lengths of the remaining paths is used. -/
theorem leftover_edges_at_most_half (w : ℕ → ℕ) (n d T : ℕ)
    (hd : 0 < d)
    (h : ∀ j, 2 * w (j + 1) ≤ w j)
    (hinit : 2 * w 0 ≤ n * d)
    (hlayers : d ≤ 2 ^ T) :
    2 * w T ≤ n := by
  have hpow := halving_pow w h T
  have hcap : d * w T ≤ w 0 :=
    (Nat.mul_le_mul_right (w T) hlayers).trans hpow
  have hcap2 := Nat.mul_le_mul_left 2 hcap
  have hmul : d * (2 * w T) ≤ d * n := by nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hd

def trailEnd {α : Type*} (x : α) : List α → α
  | [] => x
  | y :: ys => trailEnd y ys

def toggleSum {α : Type*} (f : α → ZMod 2) (x : α) : List α → ZMod 2
  | [] => 0
  | y :: ys => (f x + f y) + toggleSum f y ys

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc
    x + x = (2 : ZMod 2) * x := by ring
    _ = 0 := by rw [h2]; simp

/-- Telescoping in `ZMod 2` checks cut parity for any vertex sequence.
The user must still identify actual cut edges and edge partitions. -/
theorem toggleSum_eq_endpoints {α : Type*} (f : α → ZMod 2) (x : α)
    (ys : List α) : toggleSum f x ys = f x + f (trailEnd x ys) := by
  induction ys generalizing x with
  | nil =>
      simp only [toggleSum, trailEnd]
      exact (zmod2_add_self (f x)).symm
  | cons y ys ih =>
      simp only [toggleSum, trailEnd, ih]
      have h : f y + f y = 0 := by
        have h2 : (2 : ZMod 2) = 0 := by decide
        calc
          f y + f y = (2 : ZMod 2) * f y := by ring
          _ = 0 := by rw [h2]; simp
      calc
        (f x + f y) + (f y + f (trailEnd y ys)) =
            f x + (f y + f y) + f (trailEnd y ys) := by ring
        _ = f x + f (trailEnd y ys) := by rw [h]; simp

/-- For a Boolean vertex predicate, an edge contributes one exactly when
its endpoints lie on opposite sides of the cut. -/
theorem cut_toggle_value {α : Type*} (inside : α → Prop)
    [DecidablePred inside] (u v : α) :
    (if (inside u ↔ inside v) then (0 : ZMod 2) else 1) =
       (if inside u then 1 else 0) + (if inside v then 1 else 0) := by
  by_cases hu : inside u <;> by_cases hv : inside v
  all_goals simp [hu, hv]
  all_goals decide


/-- Number of side changes along a vertex sequence, with the first vertex
provided separately. -/
def cutCrossings {α : Type*} (inside : α → Prop) [DecidablePred inside]
    (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => (if (inside x ↔ inside y) then 0 else 1) + cutCrossings inside y ys

/-- The number of cut crossings has the parity of the endpoints. -/
theorem cutCrossings_mod_two {α : Type*} (inside : α → Prop)
    [DecidablePred inside] (x : α) (ys : List α) :
    ((cutCrossings inside x ys : ℕ) : ZMod 2) =
      (if inside x then 1 else 0) +
      (if inside (trailEnd x ys) then 1 else 0) := by
  let f : α → ZMod 2 := fun z ↦ if inside z then 1 else 0
  have h : ∀ (x : α) (ys : List α),
      ((cutCrossings inside x ys : ℕ) : ZMod 2) = toggleSum f x ys := by
    intro x ys
    induction ys generalizing x with
    | nil => simp [cutCrossings, toggleSum]
    | cons y ys ih =>
        simp only [cutCrossings, toggleSum, Nat.cast_add, ih]
        have hz : (((if (inside x ↔ inside y) then 0 else 1) : ℕ) : ZMod 2) =
            (if (inside x ↔ inside y) then (0 : ZMod 2) else 1) := by
              split_ifs <;> rfl
        rw [hz, cut_toggle_value]
  rw [h, toggleSum_eq_endpoints]

/-- A cut is crossed oddly exactly when the endpoint sides differ. -/
theorem cutCrossings_odd_iff {α : Type*} (inside : α → Prop)
    [DecidablePred inside] (x : α) (ys : List α) :
    Odd (cutCrossings inside x ys) ↔
      ¬ (inside x ↔ inside (trailEnd x ys)) := by
  rw [Nat.odd_iff]
  have h := congrArg ZMod.val (cutCrossings_mod_two inside x ys)
  simp only [ZMod.val_natCast] at h
  have h11 : ((1 + 1 : ZMod 2)).val = 0 := by decide
  have h1 : ((1 : ZMod 2)).val = 1 := by decide
  by_cases hx : inside x <;> by_cases hy : inside (trailEnd x ys)
  all_goals simp [hx, hy, h11, h1] at h ⊢
  all_goals exact h


/-- A closed vertex sequence crosses every cut an even number of times. -/
theorem closed_trail_cut_even {α : Type*} (inside : α → Prop)
    [DecidablePred inside] (x : α) (ys : List α)
    (hclosed : trailEnd x ys = x) : Even (cutCrossings inside x ys) := by
  have hz : ((cutCrossings inside x ys : ℕ) : ZMod 2) = 0 := by
    rw [cutCrossings_mod_two, hclosed]
    exact zmod2_add_self _
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hz)


/-- Fibres with odd endpoint count must be hit by inter-fibre paths.
This theorem is purely about endpoint counts; identifying them with cut
parities in a graph remains a separate graph-theoretic step. -/
theorem odd_endpoint_fibres_le_twice_crossings {ι α : Type*}
    [DecidableEq ι] [DecidableEq α] (s : Finset ι) (Z : Finset α)
    (f g : ι → α)
    (hodd : ∀ a ∈ Z, Odd (((s.filter (fun i ↦ f i = a)).card) +
      ((s.filter (fun i ↦ g i = a)).card))) :
    Z.card ≤ 2 * (s.filter (fun i ↦ f i ≠ g i)).card := by
  let C := s.filter (fun i ↦ f i ≠ g i)
  have hhit : ∀ a ∈ Z, ∃ i ∈ C, f i = a ∨ g i = a := by
    intro a ha
    by_contra hno
    have heq : s.filter (fun i ↦ f i = a) = s.filter (fun i ↦ g i = a) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hf⟩
        refine ⟨hi, ?_⟩
        by_contra hg
        have hne : f i ≠ g i := by
          intro he
          apply hg
          rw [← he]
          exact hf
        exact hno ⟨i, by simp [C, hi, hne], Or.inl hf⟩
      · rintro ⟨hi, hg⟩
        refine ⟨hi, ?_⟩
        by_contra hf
        have hne : f i ≠ g i := by
          intro he
          apply hf
          rw [he]
          exact hg
        exact hno ⟨i, by simp [C, hi, hne], Or.inr hg⟩
    have ho := Nat.odd_iff.mp (hodd a ha)
    rw [heq] at ho
    omega
  have hsub : Z ⊆ C.image f ∪ C.image g := by
    intro a ha
    obtain ⟨i, hi, hf | hg⟩ := hhit a ha
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, hf⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, hg⟩)
  calc
    Z.card ≤ (C.image f ∪ C.image g).card := Finset.card_le_card hsub
    _ ≤ (C.image f).card + (C.image g).card := Finset.card_union_le _ _
    _ ≤ C.card + C.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (s.filter (fun i ↦ f i ≠ g i)).card := by simp [C, two_mul]

/-- Pairwise disjoint edge footprints of size at least `g` consume `g`
edges per piece.  The fact that a quotient-crossing cycle has `g` edges is
not encoded here. -/
theorem disjoint_footprints_capacity {ι E : Type*} [DecidableEq E]
    (s : Finset ι) (U : Finset E) (foot : ι → Finset E) (g : ℕ)
    (hdisj : (↑s : Set ι).PairwiseDisjoint foot)
    (hsub : ∀ i ∈ s, foot i ⊆ U)
    (hsize : ∀ i ∈ s, g ≤ (foot i).card) :
    s.card * g ≤ U.card := by
  have hunion : s.biUnion foot ⊆ U := by
    intro e he
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
    exact hsub i hi he
  calc
    s.card * g = ∑ _i ∈ s, g := by simp
    _ ≤ ∑ i ∈ s, (foot i).card := Finset.sum_le_sum hsize
    _ = (s.biUnion foot).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card hunion

/-- If `total` counts the cut traversals in a family of arbitrary paths
and closed trails, its parity is the total endpoint parity of the paths.
A separate graph argument must identify `total` with a cut-edge count. -/
theorem path_cycle_family_cut_parity {α ι κ : Type*}
    (inside : α → Prop) [DecidablePred inside]
    (ps : Finset ι) (cs : Finset κ)
    (pstart : ι → α) (pstep : ι → List α)
    (cstart : κ → α) (cstep : κ → List α)
    (hclosed : ∀ j ∈ cs, trailEnd (cstart j) (cstep j) = cstart j)
    (total : ℕ)
    (htotal : total = (∑ i ∈ ps, cutCrossings inside (pstart i) (pstep i)) +
                     (∑ j ∈ cs, cutCrossings inside (cstart j) (cstep j))) :
    Odd total ↔ Odd ((ps.filter (fun i ↦ inside (pstart i))).card +
      (ps.filter (fun i ↦ inside (trailEnd (pstart i) (pstep i)))).card) := by
  have hc : (∑ j ∈ cs, ((cutCrossings inside (cstart j) (cstep j) : ℕ) : ZMod 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have he := closed_trail_cut_even inside (cstart j) (cstep j) (hclosed j hj)
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp he)
  have hp : (∑ i ∈ ps, ((cutCrossings inside (pstart i) (pstep i) : ℕ) : ZMod 2)) =
       ((ps.filter (fun i ↦ inside (pstart i))).card : ZMod 2) +
       ((ps.filter (fun i ↦ inside (trailEnd (pstart i) (pstep i)))).card : ZMod 2) := by
    calc
      _ = ∑ i ∈ ps, ((if inside (pstart i) then (1 : ZMod 2) else 0) +
             (if inside (trailEnd (pstart i) (pstep i)) then (1 : ZMod 2) else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact cutCrossings_mod_two inside (pstart i) (pstep i)
      _ = (∑ i ∈ ps, (if inside (pstart i) then (1 : ZMod 2) else 0)) +
          (∑ i ∈ ps, (if inside (trailEnd (pstart i) (pstep i)) then (1 : ZMod 2) else 0)) := by
        rw [Finset.sum_add_distrib]
      _ = _ := by simp
  have hcast : (total : ZMod 2) =
      (((ps.filter (fun i ↦ inside (pstart i))).card +
       (ps.filter (fun i ↦ inside (trailEnd (pstart i) (pstep i)))).card : ℕ) : ZMod 2) := by
    rw [htotal, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, hp, hc]
    simp
  have hval := congrArg ZMod.val hcast
  simp only [ZMod.val_natCast] at hval
  rw [Nat.odd_iff, Nat.odd_iff]
  rw [hval]

/-- Abstract cut-fibre obstruction.  Whenever actual cut counts can be
represented as the sum of the given path and closed-trail crossings, odd
cut fibres force at least half as many inter-fibre paths. -/
theorem odd_cut_fibres_force_paths {α ι κ β : Type*} [DecidableEq ι]
    [DecidableEq β] (fiber : α → β) (ps : Finset ι) (cs : Finset κ)
    (pstart : ι → α) (pstep : ι → List α)
    (cstart : κ → α) (cstep : κ → List α)
    (hclosed : ∀ j ∈ cs, trailEnd (cstart j) (cstep j) = cstart j)
    (Z : Finset β) (cutCount : β → ℕ)
    (hcut : ∀ a ∈ Z, cutCount a =
      (∑ i ∈ ps, cutCrossings (fun v ↦ fiber v = a) (pstart i) (pstep i)) +
      (∑ j ∈ cs, cutCrossings (fun v ↦ fiber v = a) (cstart j) (cstep j)))
    (hodd : ∀ a ∈ Z, Odd (cutCount a)) :
    Z.card ≤ 2 * (ps.filter (fun i ↦ fiber (pstart i) ≠
      fiber (trailEnd (pstart i) (pstep i)))).card := by
  apply odd_endpoint_fibres_le_twice_crossings ps Z
    (fun i ↦ fiber (pstart i)) (fun i ↦ fiber (trailEnd (pstart i) (pstep i)))
  intro a ha
  have hp := path_cycle_family_cut_parity (fun v ↦ fiber v = a) ps cs
    pstart pstep cstart cstep hclosed (cutCount a) (hcut a ha)
  exact hp.mp (hodd a ha)

/-- Combining odd cut parity and pairwise-disjoint large footprints:
if every inter-fibre path is individually routed under these abstract
hypotheses, `g * number of odd cuts ≤ 2 * number of available edges`. -/
theorem odd_cut_capacity_obstruction {α ι κ β E : Type*}
    [DecidableEq ι] [DecidableEq β] [DecidableEq E]
    (fiber : α → β) (ps : Finset ι) (cs : Finset κ)
    (pstart : ι → α) (pstep : ι → List α)
    (cstart : κ → α) (cstep : κ → List α)
    (hclosed : ∀ j ∈ cs, trailEnd (cstart j) (cstep j) = cstart j)
    (Z : Finset β) (cutCount : β → ℕ)
    (hcut : ∀ a ∈ Z, cutCount a =
      (∑ i ∈ ps, cutCrossings (fun v ↦ fiber v = a) (pstart i) (pstep i)) +
      (∑ j ∈ cs, cutCrossings (fun v ↦ fiber v = a) (cstart j) (cstep j)))
    (hodd : ∀ a ∈ Z, Odd (cutCount a))
    (U : Finset E) (foot : ι → Finset E) (g : ℕ)
    (hdisj : (↑(ps.filter (fun i ↦ fiber (pstart i) ≠
      fiber (trailEnd (pstart i) (pstep i)))) : Set ι).PairwiseDisjoint foot)
    (hsub : ∀ i ∈ ps.filter (fun i ↦ fiber (pstart i) ≠
      fiber (trailEnd (pstart i) (pstep i))), foot i ⊆ U)
    (hsize : ∀ i ∈ ps.filter (fun i ↦ fiber (pstart i) ≠
      fiber (trailEnd (pstart i) (pstep i))), g ≤ (foot i).card) :
    Z.card * g ≤ 2 * U.card := by
  have hz := odd_cut_fibres_force_paths fiber ps cs pstart pstep
    cstart cstep hclosed Z cutCount hcut hodd
  have hc := disjoint_footprints_capacity
    (ps.filter (fun i ↦ fiber (pstart i) ≠ fiber (trailEnd (pstart i) (pstep i))))
    U foot g hdisj hsub hsize
  nlinarith

#print axioms uniform_collision_controls_weight
#print axioms min_halving
#print axioms min_halving_sum_with_remainder
#print axioms real_min_halving_sum
#print axioms clipped_heat_sum
#print axioms halving_pow
#print axioms leftover_edges_at_most_half
#print axioms toggleSum_eq_endpoints
#print axioms cut_toggle_value
#print axioms cutCrossings_mod_two
#print axioms cutCrossings_odd_iff
#print axioms closed_trail_cut_even
#print axioms odd_endpoint_fibres_le_twice_crossings
#print axioms disjoint_footprints_capacity
#print axioms path_cycle_family_cut_parity
#print axioms odd_cut_fibres_force_paths
#print axioms odd_cut_capacity_obstruction

end Erdos184.JointBridgeResearch
