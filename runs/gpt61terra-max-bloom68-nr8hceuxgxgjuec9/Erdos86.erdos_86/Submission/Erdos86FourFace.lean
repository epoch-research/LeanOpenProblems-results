import Mathlib
import Submission.Erdos86FourCube
import Submission.Erdos86ThreeCube

/-!
# Four-face moment and density bounds for square-free hypercube subgraphs

The kernel-checked Q4 inequality is averaged over all four-dimensional
faces.  With `d(v)` denoting the number of occupied coordinate edges at `v`,
this gives the exact inequality

    choose (n-2) 2 * ∑ v, choose (d(v)) 2 + ∑ v, choose (d(v)) 4
      ≤ choose (n-1) 3 * ∑ v, d(v).

A tangent bound on the fourth factorial moment then gives an asymptotic density
coefficient equal to the unique nonnegative root `α` of `α³ + 6α = 4`, where
`0.6258168 < α < 0.6258169`.  For every square-free subgraph of Qn, n ≥ 4,
the normalized edge density is at most `α + (15/8 - α)/n`.  The bound is
strictly better than the simple three-face estimate from n ≥ 38 onward.

This file does not import the original conjecture or its specification.
-/

open SimpleGraph Finset Erdos86Partial Erdos86TwoThirds Erdos86ThreeCube
namespace Erdos86FourFace
set_option maxRecDepth 100000
set_option maxHeartbeats 0


/- ## Faces and local Q4 restrictions -/

/-- The mask specified by four distinct selected directions. -/
noncomputable def mask {n : ℕ} (f : Fin 4 ↪ Fin n) (b : Fin 4 → Bool) (j : Fin n) : Bool := by
  classical
  exact if h : ∃ i, f i = j then b (Classical.choose h) else false

@[simp] lemma mask_at {n : ℕ} (f : Fin 4 ↪ Fin n) (b : Fin 4 → Bool) (i : Fin 4) :
    mask f b (f i) = b i := by
  classical
  unfold mask
  simp only [dif_pos (show ∃ j, f j = f i from ⟨i, rfl⟩)]
  congr 1
  exact f.injective (Classical.choose_spec (show ∃ j : Fin 4, f j = f i from ⟨i, rfl⟩))

lemma mask_off {n : ℕ} (f : Fin 4 ↪ Fin n) (b : Fin 4 → Bool) (j : Fin n)
    (hj : ¬ ∃ i, f i = j) : mask f b j = false := by
  classical
  simp [mask, hj]

/-- Parametrization of a four-dimensional face by a base point and four bits. -/
noncomputable def faceMap {n : ℕ} (f : Fin 4 ↪ Fin n) (u : Fin n → Bool)
    (b : Fin 4 → Bool) : Fin n → Bool := fun j => u j ^^ mask f b j

@[simp] lemma faceMap_at {n : ℕ} (f : Fin 4 ↪ Fin n) (u : Fin n → Bool)
    (b : Fin 4 → Bool) (i : Fin 4) : faceMap f u b (f i) = (u (f i) ^^ b i) := by
  simp [faceMap]

lemma faceMap_injective {n : ℕ} (f : Fin 4 ↪ Fin n) (u : Fin n → Bool) :
    Function.Injective (faceMap f u) := by
  intro a b h
  funext i
  have hh := congrFun h (f i)
  simp only [faceMap_at] at hh
  cases hu : u (f i) <;> cases ha : a i <;> cases hb : b i <;> simp_all

lemma faceMap_involutive {n : ℕ} (f : Fin 4 ↪ Fin n) (b : Fin 4 → Bool) :
    Function.Involutive (fun u => faceMap f u b) := by
  intro u
  funext j
  simp only [faceMap]
  cases u j <;> cases mask f b j <;> rfl

lemma faceMap_flip {n : ℕ} (f : Fin 4 ↪ Fin n) (u : Fin n → Bool)
    (b : Fin 4 → Bool) (i : Fin 4) : faceMap f u (Erdos86Partial.flip b i) = Erdos86Partial.flip (faceMap f u b) (f i) := by
  classical
  funext j
  by_cases hj : ∃ k, f k = j
  · obtain ⟨k, rfl⟩ := hj
    by_cases hk : k = i
    · subst k
      simp only [faceMap_at, Erdos86Partial.flip, Function.update_self]
      cases u (f i) <;> cases b i <;> rfl
    · have hki : f k ≠ f i := f.injective.ne hk
      simp only [faceMap_at, Erdos86Partial.flip, Function.update_of_ne hki, Function.update_of_ne hk]
  · have hne : j ≠ f i := by
      intro hh
      apply hj
      exact ⟨i, hh.symm⟩
    simp [faceMap, mask_off f _ j hj, Erdos86Partial.flip, hne]

noncomputable def faceGraph {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (f : Fin 4 ↪ Fin n) (u : Fin n → Bool) : SimpleGraph (Fin 4 → Bool) :=
  (H.comap (faceMap f u)) ⊓ hypercube 4

lemma faceGraph_le {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (f : Fin 4 ↪ Fin n) (u : Fin n → Bool) : faceGraph H f u ≤ hypercube 4 := inf_le_right

lemma faceGraph_free {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hf : ¬ cycleGraph 4 ⊑ H) (f : Fin 4 ↪ Fin n) (u : Fin n → Bool) :
    ¬ cycleGraph 4 ⊑ faceGraph H f u := by
  intro h
  apply hf
  apply h.trans
  apply SimpleGraph.isContained_iff_exists_le_comap.mpr
  refine ⟨⟨faceMap f u, faceMap_injective f u⟩, ?_⟩
  exact inf_le_left

/-- The directions of the face, as a finset. -/
noncomputable def coordSet {n : ℕ} (f : Fin 4 ↪ Fin n) : Finset (Fin n) := univ.image f

noncomputable def faceDegree {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (s : Finset (Fin n))
    (u : Fin n → Bool) : ℕ := (directions H u ∩ s).card

lemma faceGraph_degree {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (f : Fin 4 ↪ Fin n) (u : Fin n → Bool) (b : Fin 4 → Bool) :
    (directions (faceGraph H f u) b).card = faceDegree H (coordSet f) (faceMap f u b) := by
  classical
  rw [← sum_edgeIndicator]
  unfold faceDegree coordSet
  have h : (directions H (faceMap f u b) ∩ univ.image f).card =
      ∑ i : Fin 4, edgeIndicator H (faceMap f u b) (f i) := by
    calc
      _ = ∑ x ∈ univ.image f, edgeIndicator H (faceMap f u b) x := by
        have heq : directions H (faceMap f u b) ∩ univ.image f =
            (univ.image f).filter (fun j => H.Adj (faceMap f u b) (Erdos86Partial.flip (faceMap f u b) j)) := by
          ext j
          simp only [mem_inter, mem_directions, mem_filter, and_comm]
        rw [heq, Finset.card_filter]
        rfl
      _ = _ := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        exact f.injective hxy
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have hg := flip_adj b i
  simp only [edgeIndicator, faceGraph, inf_adj, comap_adj, faceMap_flip, hg, and_true]

/-- A copy of Q4 through each basepoint, with degrees measured in four directions. -/
theorem local_face_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hf : ¬ cycleGraph 4 ⊑ H) (f : Fin 4 ↪ Fin n) (u : Fin n → Bool) :
    (∑ b : Fin 4 → Bool, ((faceDegree H (coordSet f) (faceMap f u b)).choose 2 +
      (faceDegree H (coordSet f) (faceMap f u b)).choose 4)) ≤
    ∑ b : Fin 4 → Bool, faceDegree H (coordSet f) (faceMap f u b) := by
  classical
  have h := Erdos86FourCube.q4_moment_inequality (faceGraph H f u) (faceGraph_le H f u) (faceGraph_free H hf f u)
  simp only [Erdos86FourCube.q4Moment, Nat.choose_one_right] at h
  simp_rw [← card_directions_eq_degree (faceGraph H f u) (faceGraph_le H f u), faceGraph_degree] at h
  simpa only [Finset.sum_add_distrib] using h


/- ## Averaging over faces in fixed directions -/

lemma sum_faceMap {n : ℕ} (f : Fin 4 ↪ Fin n) (b : Fin 4 → Bool)
    (F : (Fin n → Bool) → ℕ) :
    (∑ u, F (faceMap f u b)) = ∑ u, F u := by
  classical
  exact Fintype.sum_bijective (fun u => faceMap f u b) (faceMap_involutive f b).bijective
    (fun u => F (faceMap f u b)) F (fun _ => rfl)

lemma sum_faceMap_all {n : ℕ} (f : Fin 4 ↪ Fin n) (F : (Fin n → Bool) → ℕ) :
    (∑ u : Fin n → Bool, ∑ b : Fin 4 → Bool, F (faceMap f u b)) =
      16 * ∑ u, F u := by
  classical
  rw [Finset.sum_comm]
  simp only [sum_faceMap, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  norm_num

/-- The Q4 moment inequality averaged over all faces in four fixed directions. -/
theorem four_directions_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hf : ¬ cycleGraph 4 ⊑ H) (f : Fin 4 ↪ Fin n) :
    (∑ u : Fin n → Bool, (faceDegree H (coordSet f) u).choose 2) +
      (∑ u : Fin n → Bool, (faceDegree H (coordSet f) u).choose 4) ≤
    ∑ u : Fin n → Bool, faceDegree H (coordSet f) u := by
  classical
  have hs := Finset.sum_le_sum (s := (univ : Finset (Fin n → Bool)))
    (fun u _ => local_face_bound H hf f u)
  simp only [Finset.sum_add_distrib] at hs
  rw [sum_faceMap_all f (fun u => (faceDegree H (coordSet f) u).choose 2),
      sum_faceMap_all f (fun u => (faceDegree H (coordSet f) u).choose 4),
      sum_faceMap_all f (fun u => faceDegree H (coordSet f) u)] at hs
  omega

/-- Equivalent formulation indexed by an unordered 4-set of directions. -/
theorem four_set_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hf : ¬ cycleGraph 4 ⊑ H) (s : Finset (Fin n)) (hs : s.card = 4) :
    (∑ u : Fin n → Bool, (faceDegree H s u).choose 2) +
      (∑ u : Fin n → Bool, (faceDegree H s u).choose 4) ≤
    ∑ u : Fin n → Bool, faceDegree H s u := by
  classical
  let f : Fin 4 ↪ Fin n := (s.orderEmbOfFin hs).toEmbedding
  have hset : coordSet f = s := by
    exact Finset.image_orderEmbOfFin_univ s hs
  simpa only [hset] using four_directions_bound H hf f


/- ## Averaging over all four-element direction sets -/

/-- Double count the pairs consisting of a `k`-subset of `d` and a
four-element set containing it. -/
lemma sum_choose_inter {n k : ℕ} (d : Finset (Fin n)) (hk : k ≤ 4) :
    (∑ s ∈ (univ : Finset (Fin n)).powersetCard 4, (d ∩ s).card.choose k) =
      d.card.choose k * (n - k).choose (4 - k) := by
  classical
  calc
    _ = ∑ s ∈ (univ : Finset (Fin n)).powersetCard 4,
        ∑ t ∈ d.powersetCard k, if t ⊆ s then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      have heq : (d ∩ s).powersetCard k = (d.powersetCard k).filter (fun t => t ⊆ s) := by
        ext t
        simp only [mem_powersetCard, mem_filter, subset_inter_iff]
        tauto
      rw [← Finset.card_powersetCard, heq, Finset.card_filter]
    _ = ∑ t ∈ d.powersetCard k,
        ∑ s ∈ (univ : Finset (Fin n)).powersetCard 4, if t ⊆ s then 1 else 0 := by
      exact Finset.sum_comm
    _ = ∑ _t ∈ d.powersetCard k, (n - k).choose (4 - k) := by
      apply Finset.sum_congr rfl
      intro t ht
      have htcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
      rw [← Finset.card_filter, Finset.card_filter_powersetCard_subset t univ 4 (Finset.subset_univ t) (by omega)]
      simp [htcard]
    _ = _ := by simp [Finset.card_powersetCard]

/-- Averaging the exact Q4 inequality over all four-coordinate faces. -/
theorem averaged_q4_choose_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hf : ¬ cycleGraph 4 ⊑ H) :
    (n - 2).choose 2 * (∑ u : Fin n → Bool, (directions H u).card.choose 2) +
      (∑ u : Fin n → Bool, (directions H u).card.choose 4) ≤
    (n - 1).choose 3 * (∑ u : Fin n → Bool, (directions H u).card) := by
  classical
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin n)).powersetCard 4)
    (fun s hs => four_set_bound H hf s (Finset.mem_powersetCard.mp hs).2)
  simp only [Finset.sum_add_distrib] at h
  have swap2 : (∑ s ∈ (univ : Finset (Fin n)).powersetCard 4,
      ∑ u : Fin n → Bool, (faceDegree H s u).choose 2) =
      ∑ u : Fin n → Bool, ∑ s ∈ (univ : Finset (Fin n)).powersetCard 4,
        (faceDegree H s u).choose 2 := Finset.sum_comm
  have swap4 : (∑ s ∈ (univ : Finset (Fin n)).powersetCard 4,
      ∑ u : Fin n → Bool, (faceDegree H s u).choose 4) =
      ∑ u : Fin n → Bool, ∑ s ∈ (univ : Finset (Fin n)).powersetCard 4,
        (faceDegree H s u).choose 4 := Finset.sum_comm
  have swap1 : (∑ s ∈ (univ : Finset (Fin n)).powersetCard 4,
      ∑ u : Fin n → Bool, faceDegree H s u) =
      ∑ u : Fin n → Bool, ∑ s ∈ (univ : Finset (Fin n)).powersetCard 4,
        faceDegree H s u := Finset.sum_comm
  rw [swap2, swap4, swap1] at h
  have hr : ∀ u : Fin n → Bool,
      (∑ s ∈ (univ : Finset (Fin n)).powersetCard 4, faceDegree H s u) =
      (directions H u).card * (n - 1).choose 3 := by
    intro u
    simpa only [faceDegree, Nat.choose_one_right] using
      (sum_choose_inter (k := 1) (directions H u) (by decide))
  simp only [hr] at h
  simp only [faceDegree, sum_choose_inter (k := 2) _ (by decide),
    sum_choose_inter (k := 4) _ (by decide), Nat.sub_self, Nat.choose_zero_right,
    mul_one, ← Finset.sum_mul] at h
  simpa only [mul_comm, Nat.reduceSub] using h


/- ## Binomial and factorial moments -/

lemma choose_two_poly (d : ℕ) : 2 * (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
  rw [Nat.cast_choose_two]
  ring

lemma choose_three_poly (d : ℕ) :
    6 * (d.choose 3 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
  by_cases hd : 2 ≤ d
  · have hc := Nat.descFactorial_eq_factorial_mul_choose d 3
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero] at hc
    have hcR := congrArg (fun a : ℕ => (a : ℝ)) hc
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub hd] at hcR
    norm_num at hcR
    nlinarith [hcR]
  · have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> norm_num [Nat.choose]

lemma choose_four_poly (d : ℕ) :
    24 * (d.choose 4 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
  by_cases hd : 3 ≤ d
  · have hc := Nat.descFactorial_eq_factorial_mul_choose d 4
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero] at hc
    have hcR := congrArg (fun a : ℕ => (a : ℝ)) hc
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ d by omega),
      Nat.cast_sub (show 2 ≤ d by omega), Nat.cast_sub hd] at hcR
    norm_num at hcR
    nlinarith [hcR]
  · have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num [Nat.choose]


/- ## The real-valued factorial inequality -/

/-- Degree falling-factorial moments after averaging over all Q4 faces. -/
theorem factorial_q4_bound {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hf : ¬ cycleGraph 4 ⊑ H) :
    6 * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      (∑ u : Fin n → Bool, ((directions H u).card : ℝ) *
        (((directions H u).card : ℝ) - 1)) +
      (∑ u : Fin n → Bool, ((directions H u).card : ℝ) *
        (((directions H u).card : ℝ) - 1) * (((directions H u).card : ℝ) - 2) *
        (((directions H u).card : ℝ) - 3)) ≤
    4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * degreeSum H := by
  classical
  have h2 : (∑ u : Fin n → Bool, ((directions H u).card : ℝ) *
      (((directions H u).card : ℝ) - 1)) =
      2 * ∑ u : Fin n → Bool, (((directions H u).card.choose 2 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    exact (choose_two_poly _).symm
  have h4 : (∑ u : Fin n → Bool, ((directions H u).card : ℝ) *
        (((directions H u).card : ℝ) - 1) * (((directions H u).card : ℝ) - 2) *
        (((directions H u).card : ℝ) - 3)) =
      24 * ∑ u : Fin n → Bool, (((directions H u).card.choose 4 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    exact (choose_four_poly _).symm
  have hc2 : 2 * (((n - 2).choose 2 : ℕ) : ℝ) =
      ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    have hc := choose_two_poly (n - 2)
    rw [Nat.cast_sub (by omega : 2 ≤ n)] at hc
    norm_num at hc
    nlinarith [hc]
  have hc3 : 6 * (((n - 1).choose 3 : ℕ) : ℝ) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    have hc := choose_three_poly (n - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at hc
    norm_num at hc
    nlinarith [hc]
  have hav : (((n - 2).choose 2 : ℕ) : ℝ) *
      (∑ u : Fin n → Bool, (((directions H u).card.choose 2 : ℕ) : ℝ)) +
      (∑ u : Fin n → Bool, (((directions H u).card.choose 4 : ℕ) : ℝ)) ≤
      (((n - 1).choose 3 : ℕ) : ℝ) * degreeSum H := by
    unfold degreeSum
    exact_mod_cast averaged_q4_choose_bound H hf
  rw [h2, h4]
  calc
    _ = 12 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) *
          (∑ u : Fin n → Bool, (((directions H u).card.choose 2 : ℕ) : ℝ)) +
        24 * (∑ u : Fin n → Bool, (((directions H u).card.choose 4 : ℕ) : ℝ)) := by ring
    _ = 24 * ((((n - 2).choose 2 : ℕ) : ℝ) *
          (∑ u : Fin n → Bool, (((directions H u).card.choose 2 : ℕ) : ℝ)) +
        (∑ u : Fin n → Bool, (((directions H u).card.choose 4 : ℕ) : ℝ))) := by
      rw [← hc2]; ring
    _ ≤ 24 * ((((n - 1).choose 3 : ℕ) : ℝ) * degreeSum H) := by
      exact mul_le_mul_of_nonneg_left hav (by norm_num)
    _ = 4 * (6 * (((n - 1).choose 3 : ℕ) : ℝ)) * degreeSum H := by ring
    _ = _ := by rw [hc3]; ring


/- ## A lower tangent for the fourth factorial moment -/

/-- A lower tangent to the fourth factorial, with a finite-sampling correction. -/
lemma weighted_cubic_tangent (n d : ℕ) (hn : 4 ≤ n) (hd : d ≤ n)
    (c : ℝ) (hc : 0 ≤ c) :
    (3 * (c * ((n : ℝ) - 1)) ^ 2 - 3 * ((n : ℝ) - 1)) *
      ((d : ℝ) * ((d : ℝ) - 1)) - 2 * (c * ((n : ℝ) - 1)) ^ 3 * (d : ℝ) ≤
    (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
  by_cases hz : d = 0
  · simp [hz]
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hdR : (d : ℝ) ≤ n := by exact_mod_cast hd
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    let r : ℝ := (d : ℝ) - 1
    let N : ℝ := (n : ℝ) - 1
    let t : ℝ := c * N
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hrN : r ≤ N := by dsimp [r, N]; linarith
    have hN : 0 ≤ N := by dsimp [N]; linarith
    have ht : 0 ≤ t := mul_nonneg hc hN
    have h1 : 0 ≤ (r - t) ^ 2 * (r + 2 * t) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    have h2 : 0 ≤ r * (N - r) := mul_nonneg hr (sub_nonneg.mpr hrN)
    have hbase : 0 ≤ r * (r - 1) * (r - 2) -
        ((3 * t^2 - 3*N) * r - 2*t^3) := by nlinarith [h1, h2]
    have hp := mul_nonneg (show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg _) hbase
    dsimp [r, N, t] at hp
    nlinarith [hp]


/- ## A general cubic-parameter bound -/

/-- A division-free size-biased moment bound.  It holds for every real
`c ≥ 1/2` satisfying `c³ + 6c ≥ 4`, hence in particular for the positive
root of that cubic.  The explicit finite correction is `15/8 - c`. -/
theorem moment_bound_of_cubic {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hf : ¬ cycleGraph 4 ⊑ H)
    (c : ℝ) (hc : (1 / 2 : ℝ) ≤ c) (hroot : 4 ≤ c^3 + 6*c) :
    degreeSquareSum H ≤ (c * ((n : ℝ) - 1) + 15 / 8) * degreeSum H := by
  classical
  let N : ℝ := (n : ℝ) - 1
  let t : ℝ := c * N
  let S : ℝ := degreeSum H
  let T2 : ℝ := ∑ u : Fin n → Bool,
    ((directions H u).card : ℝ) * (((directions H u).card : ℝ) - 1)
  let T4 : ℝ := ∑ u : Fin n → Bool,
    ((directions H u).card : ℝ) * (((directions H u).card : ℝ) - 1) *
      (((directions H u).card : ℝ) - 2) * (((directions H u).card : ℝ) - 3)
  let A : ℝ := 6 * ((n : ℝ) - 2) * ((n : ℝ) - 3) + 3*t^2 - 3*N
  let R : ℝ := 4 * N * ((n : ℝ) - 2) * ((n : ℝ) - 3) + 2*t^3
  have hc0 : 0 ≤ c := by linarith
  have hS : 0 ≤ S := degreeSum_nonneg H
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hface : 6 * ((n : ℝ) - 2) * ((n : ℝ) - 3) * T2 + T4 ≤
      4 * N * ((n : ℝ) - 2) * ((n : ℝ) - 3) * S := factorial_q4_bound hn H hf
  have htan := Finset.sum_le_sum (s := (univ : Finset (Fin n → Bool))) (fun u _ =>
    weighted_cubic_tangent n (directions H u).card hn (by
      calc
        _ ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp) c hc0)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at htan
  change (3*t^2 - 3*N) * T2 - 2*t^3*S ≤ T4 at htan
  have hAT : A * T2 ≤ R * S := by
    dsimp [A, R]
    nlinarith [hface, htan]
  have hA : 0 < A := by
    dsimp [A, N]
    nlinarith [sq_nonneg ((n : ℝ) - 4), sq_nonneg t]
  let x : ℝ := (n : ℝ) - 4
  have hx : 0 ≤ x := by dsimp [x]; linarith
  -- The cubic hypothesis puts `c` above 5/8.  At that convenient
  -- rational point every lower-order coefficient below is nonnegative.
  have hc5 : (5 / 8 : ℝ) ≤ c := by
    by_contra hnot
    have hcle : c ≤ (5 / 8 : ℝ) := le_of_not_ge hnot
    have hp := pow_le_pow_left₀ hc0 hcle 3
    norm_num at hp
    linarith [hroot]
  have hc2 : (25 / 64 : ℝ) ≤ c^2 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 8) hc5 2
    norm_num at hp ⊢
    exact hp
  have hc3 : (125 / 512 : ℝ) ≤ c^3 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 8) hc5 3
    norm_num at hp ⊢
    exact hp
  have hcoef3 : 0 ≤ c^3 + 6*c - 4 := by linarith
  have hcoef2 : 0 ≤ 9*c^3 + (21/8)*c^2 + 33*c - 75/4 := by linarith
  have hcoef1 : 0 ≤ 27*c^3 + (63/4)*c^2 + 48*c - 247/8 := by linarith
  have hcoef0 : 0 ≤ 27*c^3 + (189/8)*c^2 + 9*c - 171/8 := by linarith
  have hrmajor : R ≤ A * (c*N + 7/8) := by
    have hid : A * (c*N+7/8) - R =
        (c^3+6*c-4)*x^3 + (9*c^3+(21/8)*c^2+33*c-75/4)*x^2 +
        (27*c^3+(63/4)*c^2+48*c-247/8)*x +
        (27*c^3+(189/8)*c^2+9*c-171/8) := by
      dsimp [A, R, N, t, x]
      ring
    have hnonneg : 0 ≤ (c^3+6*c-4)*x^3 +
        (9*c^3+(21/8)*c^2+33*c-75/4)*x^2 +
        (27*c^3+(63/4)*c^2+48*c-247/8)*x +
        (27*c^3+(189/8)*c^2+9*c-171/8) := by positivity
    linarith
  have hbound : T2 ≤ (c*N + 7/8) * S := by
    have hrS := mul_le_mul_of_nonneg_right hrmajor hS
    have hlarge : A * T2 ≤ A * ((c*N+7/8) * S) := by nlinarith [hAT, hrS]
    exact le_of_mul_le_mul_left hlarge hA
  have hT2 : T2 = degreeSquareSum H - S := by
    dsimp [T2, S, degreeSquareSum, degreeSum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hT2] at hbound
  dsimp [N, S] at hbound
  nlinarith [hbound]


/- ## The optimal asymptotic cubic root -/

lemma cubic_root_exists : ∃ c : ℝ, (1 / 2 : ℝ) ≤ c ∧ c ≤ 1 ∧ c^3 + 6*c = 4 := by
  have hcont : Continuous (fun x : ℝ => x^3 + 6*x) := by fun_prop
  have hin : (4 : ℝ) ∈ Set.Icc ((1 / 2 : ℝ)^3 + 6*(1/2)) ((1 : ℝ)^3 + 6*1) := by
    norm_num
  obtain ⟨c, hc, heq⟩ := intermediate_value_Icc (by norm_num : (1/2 : ℝ) ≤ 1)
    hcont.continuousOn hin
  exact ⟨c, hc.1, hc.2, heq⟩

/-- The unique positive real root of `c³+6c=4`, approximately 0.6258168. -/
noncomputable def fourCubeConstant : ℝ := Classical.choose cubic_root_exists

lemma fourCubeConstant_lower : (1/2 : ℝ) ≤ fourCubeConstant :=
  (Classical.choose_spec cubic_root_exists).1

lemma fourCubeConstant_upper : fourCubeConstant ≤ 1 :=
  (Classical.choose_spec cubic_root_exists).2.1

lemma fourCubeConstant_cubic : fourCubeConstant^3 + 6*fourCubeConstant = 4 :=
  (Classical.choose_spec cubic_root_exists).2.2

lemma fourCubeConstant_unique (c : ℝ) (hc : 0 ≤ c) (heq : c^3 + 6*c = 4) :
    c = fourCubeConstant := by
  have hroot0 : 0 ≤ fourCubeConstant := by linarith [fourCubeConstant_lower]
  have hid : 0 = (c - fourCubeConstant) *
      (c^2 + c*fourCubeConstant + fourCubeConstant^2 + 6) := by
    have := fourCubeConstant_cubic
    nlinarith [heq, this]
  have hpos : 0 < c^2 + c*fourCubeConstant + fourCubeConstant^2 + 6 := by positivity
  exact sub_eq_zero.mp (by nlinarith [hid])

lemma fourCubeConstant_bounds :
    (6258168 / 10000000 : ℝ) < fourCubeConstant ∧ fourCubeConstant < (6258169 / 10000000 : ℝ) := by
  have hr : 0 ≤ fourCubeConstant := by linarith [fourCubeConstant_lower]
  have heq := fourCubeConstant_cubic
  constructor
  · by_contra hn
    have hle : fourCubeConstant ≤ (6258168 / 10000000 : ℝ) := le_of_not_gt hn
    have hp : fourCubeConstant^3 ≤ (6258168 / 10000000 : ℝ)^3 := by
      exact pow_le_pow_left₀ hr hle 3
    norm_num at hp ⊢
    nlinarith [hp, hle, heq]
  · by_contra hn
    have hle : (6258169 / 10000000 : ℝ) ≤ fourCubeConstant := le_of_not_gt hn
    have hp : (6258169 / 10000000 : ℝ)^3 ≤ fourCubeConstant^3 := by
      exact pow_le_pow_left₀ (by norm_num) hle 3
    norm_num at hp ⊢
    nlinarith [hp, hle, heq]

/-- The four-face asymptotic coefficient for the size-biased degree. -/
theorem degree_moment_bound {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hf : ¬ cycleGraph 4 ⊑ H) :
    degreeSquareSum H ≤ (fourCubeConstant * ((n : ℝ) - 1) + 15 / 8) * degreeSum H :=
  moment_bound_of_cubic hn H hf fourCubeConstant fourCubeConstant_lower
    (by rw [fourCubeConstant_cubic])


/- ## Graph degrees, density, and eventual squares -/

/-- The exact averaged Q4 inequality, written with ordinary graph degrees. -/
theorem graph_averaged_q4_choose_bound {n : ℕ}
    (H : SimpleGraph (Fin n → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    (n - 2).choose 2 * (∑ u : Fin n → Bool, (H.degree u).choose 2) +
      (∑ u : Fin n → Bool, (H.degree u).choose 4) ≤
    (n - 1).choose 3 * (∑ u : Fin n → Bool, H.degree u) := by
  have h := averaged_q4_choose_bound H hfree
  simp_rw [card_directions_eq_degree H hle] at h
  exact h

/-- A degree-moment bound in terms of ordinary graph degrees. -/
theorem graph_degree_moment_bound {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    (∑ u : Fin n → Bool, (H.degree u : ℝ) ^ 2) ≤
      (fourCubeConstant * ((n : ℝ) - 1) + 15 / 8) *
        (∑ u : Fin n → Bool, (H.degree u : ℝ)) := by
  have h := Erdos86FourFace.degree_moment_bound hn H hfree
  unfold degreeSum degreeSquareSum at h
  simp_rw [card_directions_eq_degree H hle] at h
  exact h

/-- The size-biased mean degree divided by `n`, in the nonempty case. -/
theorem relative_degree_moment_bound {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hfree : ¬ cycleGraph 4 ⊑ H)
    (hS : 0 < degreeSum H) :
    degreeSquareSum H / ((n : ℝ) * degreeSum H) ≤
      fourCubeConstant + (15 / 8 - fourCubeConstant) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀ (mul_pos hnR hS)).2
  have hid : (fourCubeConstant + (15 / 8 - fourCubeConstant) / (n : ℝ)) *
      ((n : ℝ) * degreeSum H) =
      (fourCubeConstant * ((n : ℝ) - 1) + 15 / 8) * degreeSum H := by
    field_simp [ne_of_gt hnR]
    ring
  rw [hid]
  exact Erdos86FourFace.degree_moment_bound hn H hfree

/-- Explicit density bound from the Q4 moment inequality. -/
theorem square_free_density_bound {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤
      fourCubeConstant + (15 / 8 - fourCubeConstant) / (n : ℝ) := by
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcpos : 0 ≤ fourCubeConstant := by linarith [fourCubeConstant_lower]
  have hb : 0 ≤ fourCubeConstant * ((n : ℝ) - 1) + 15 / 8 := by positivity
  have hs := sum_degree_le_of_moment H _ hb (Erdos86FourFace.degree_moment_bound hn H hfree)
  rw [degreeSum_eq_twice_edges H hle] at hs
  rw [← edgeDensity_eq_normalized hnpos H]
  change (2 * (H.edgeSet.ncard : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ n) ≤ _
  apply (div_le_iff₀ (mul_pos hnR hN)).2
  have hid : (fourCubeConstant + (15 / 8 - fourCubeConstant) / (n : ℝ)) *
      ((n : ℝ) * (2 : ℝ) ^ n) =
      (fourCubeConstant * ((n : ℝ) - 1) + 15 / 8) * (2 : ℝ) ^ n := by
    field_simp [ne_of_gt hnR]
    ring
  rw [hid]
  exact hs

/-- The same density bound with the actual number of Qn edges in the denominator. -/
theorem square_free_density_ratio_bound {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((hypercube n).edgeSet.ncard : ℝ) ≤
      fourCubeConstant + (15 / 8 - fourCubeConstant) / (n : ℝ) := by
  simpa only [cube_edges, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    Erdos86FourFace.square_free_density_bound hn H hle hfree

/-- A compact correction term, using `5/8 < fourCubeConstant`. -/
theorem square_free_density_bound_simple {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤
      fourCubeConstant + (5 / 4) / (n : ℝ) := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (5 / 8 : ℝ) ≤ fourCubeConstant := by
    linarith [fourCubeConstant_bounds.1]
  have hcor := div_le_div_of_nonneg_right (show 15 / 8 - fourCubeConstant ≤ (5/4 : ℝ) by linarith) hnR
  have hs := Erdos86FourFace.square_free_density_bound hn H hle hfree
  linarith [hcor, hs]

/-- An entirely rational upper bound with the same `O(1/n)` correction. -/
theorem square_free_density_bound_rational {n : ℕ} (hn : 4 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤
      (6258169 / 10000000 : ℝ) + (5 / 4) / (n : ℝ) := by
  have h := square_free_density_bound_simple hn H hle hfree
  linarith [fourCubeConstant_bounds.2]

/-- The new asymptotic coefficient is strictly smaller than the three-face one. -/
theorem fourCubeConstant_lt_threeCube : fourCubeConstant < Real.sqrt 7 - 2 := by
  have hs : (66 / 25 : ℝ) ≤ Real.sqrt 7 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  linarith [fourCubeConstant_bounds.2]

/-- From dimension 38 onward the Q4 density bound is already strictly
smaller than the explicit three-face `√7 - 2 + 1/(2n)` bound. -/
theorem four_cube_bound_lt_three_cube {n : ℕ} (hn : 38 ≤ n) :
    fourCubeConstant + (15 / 8 - fourCubeConstant) / (n : ℝ) <
      Real.sqrt 7 - 2 + 1 / (2 * (n : ℝ)) := by
  have hnR : (38 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hc : (5 / 8 : ℝ) ≤ fourCubeConstant := by
    linarith [fourCubeConstant_bounds.1]
  have hcor := div_le_div_of_nonneg_right
    (show 15 / 8 - fourCubeConstant ≤ (5/4 : ℝ) by linarith) hnpos.le
  have hsmall : (3/4 : ℝ) / (n : ℝ) ≤ (3/4 : ℝ) / 38 := by
    apply (div_le_iff₀ hnpos).2
    nlinarith [hnR]
  have hs : (26457 / 10000 : ℝ) ≤ Real.sqrt 7 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hgap : fourCubeConstant + (3/4 : ℝ) / 38 < Real.sqrt 7 - 2 := by
    linarith [fourCubeConstant_bounds.2]
  have hid : (5/4 : ℝ) / (n : ℝ) = 1 / (2 * (n : ℝ)) + (3/4) / (n : ℝ) := by
    field_simp [ne_of_gt hnpos]
    ring
  linarith

/-- The resulting density estimate is strictly better than the simple
three-face upper bound from dimension 38 onward. -/
theorem square_free_density_lt_three_cube_bound {n : ℕ} (hn : 38 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) <
      Real.sqrt 7 - 2 + 1 / (2 * (n : ℝ)) := by
  exact lt_of_le_of_lt (Erdos86FourFace.square_free_density_bound (by omega) H hle hfree)
    (four_cube_bound_lt_three_cube hn)

/-- Every density strictly above the Q4 coefficient forces a square eventually. -/
theorem square_in_dense_subgraph_eventually (δ : ℝ) (hδ : fourCubeConstant < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      δ * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  have hgap : 0 < δ - fourCubeConstant := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((5 / 4 : ℝ) / (δ - fourCubeConstant))
  filter_upwards [Filter.eventually_ge_atTop (max m 4)] with n hn H hle hsize
  by_contra hfree
  have hn4 : 4 ≤ n := le_trans (le_max_right m 4) hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hnm : m ≤ n := le_trans (le_max_left m 4) hn
  have hnmR : (m : ℝ) ≤ n := by exact_mod_cast hnm
  have hnlarge : (5 / 4 : ℝ) / (δ - fourCubeConstant) < n := lt_of_lt_of_le hm hnmR
  have hsmall : (5 / 4 : ℝ) / (n : ℝ) < δ - fourCubeConstant := by
    apply (div_lt_iff₀ hnR).2
    have ht := (div_lt_iff₀ hgap).1 hnlarge
    nlinarith [ht]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (n - 1 : ℕ) := by positivity
  have hdensity : δ ≤ (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1 : ℕ)) := by
    apply (le_div_iff₀ (mul_pos hnR hp)).2
    simpa only [mul_assoc] using hsize
  have hupper := square_free_density_bound_simple hn4 H hle hfree
  linarith

/-- Uniform `fourCubeConstant + o(1)` upper bound on square-free density. -/
theorem density_eventually_lt_four_cube_add (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n → ¬ cycleGraph 4 ⊑ H → edgeDensity H < fourCubeConstant + ε := by
  have hδ : fourCubeConstant < fourCubeConstant + ε := by linarith
  filter_upwards [Erdos86FourFace.square_in_dense_subgraph_eventually (fourCubeConstant + ε) hδ,
    Filter.eventually_ge_atTop 1] with n hforce hn H hle hfree
  by_contra hnot
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hp : (0 : ℝ) < (2 : ℝ) ^ (n - 1 : ℕ) := by positivity
  have hdens : fourCubeConstant + ε ≤
      (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
    rw [← edgeDensity_eq_normalized hnpos H]
    exact le_of_not_gt hnot
  have hsize : (fourCubeConstant + ε) * n * 2 ^ (n - 1 : ℕ) ≤
      (H.edgeSet.ncard : ℝ) := by
    simpa only [mul_assoc] using (le_div_iff₀ (mul_pos hnR hp)).1 hdens
  exact hfree (hforce H hle hsize)

/-- In the original question's epsilon notation, this proves the conclusion
for `ε > fourCubeConstant - 1/2`. -/
theorem erdos86_above_four_cube_threshold (ε : ℝ) (hε : fourCubeConstant - 1 / 2 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  apply Erdos86FourFace.square_in_dense_subgraph_eventually (1 / 2 + ε)
  linarith

/-- A fully rational version: every `ε ≥ 0.1258169` satisfies the
conclusion of the Erdős question in all sufficiently large dimensions. -/
theorem erdos86_above_rational_threshold (ε : ℝ)
    (hε : (1258169 / 10000000 : ℝ) ≤ ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  apply erdos86_above_four_cube_threshold ε
  linarith [fourCubeConstant_bounds.2]

#print axioms local_face_bound
#print axioms four_set_bound
#print axioms averaged_q4_choose_bound
#print axioms graph_averaged_q4_choose_bound
#print axioms factorial_q4_bound
#print axioms weighted_cubic_tangent
#print axioms moment_bound_of_cubic
#print axioms fourCubeConstant_unique
#print axioms fourCubeConstant_bounds
#print axioms degree_moment_bound
#print axioms graph_degree_moment_bound
#print axioms relative_degree_moment_bound
#print axioms square_free_density_bound
#print axioms square_free_density_ratio_bound
#print axioms square_free_density_bound_simple
#print axioms square_free_density_bound_rational
#print axioms fourCubeConstant_lt_threeCube
#print axioms four_cube_bound_lt_three_cube
#print axioms square_free_density_lt_three_cube_bound
#print axioms square_in_dense_subgraph_eventually
#print axioms density_eventually_lt_four_cube_add
#print axioms erdos86_above_four_cube_threshold
#print axioms erdos86_above_rational_threshold

end Erdos86FourFace
