import Submission.ClusterDefs

/-! # Contraction of disjoint bags

Only complete, off-diagonal cells survive in `quotient`. We count the incidences lost in
contraction via the individual neighborhood differences `rowDefect`. The uncovered vertices
are charged their degrees (at most twice), so their cost admits a Cauchy–Schwarz bound.
-/

open Finset SimpleGraph
open scoped Classical

namespace E713.Cluster

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℕ} {rel : V → V → Prop}

/-- Neighbors of `u` that are not adjacent to every vertex of `F`. -/
noncomputable def rowDefect (G : SimpleGraph V) (F : Finset V) (u : V) : Finset V :=
  G.neighborFinset u \ common G F

theorem card_rowDefect_add_common {F : Finset V} {u : V} (hu : u ∈ F) :
    (rowDefect G F u).card + (common G F).card = G.degree u :=
  card_sdiff_add_card_eq_card (common_subset G hu)

/-- A lower bound on the common neighborhood and an upper degree bound control lost neighbors. -/
theorem card_rowDefect_le {d η : ℝ} {F : Finset V} {v : V} (hv : v ∈ F)
    (hcommon : (1 - η) * d ≤ ((common G F).card : ℝ))
    (hdeg : (G.degree v : ℝ) ≤ (1 + η) * d) :
    ((rowDefect G F v).card : ℝ) ≤ 2 * η * d := by
  have he : ((rowDefect G F v).card : ℝ) + (common G F).card = G.degree v := by
    exact_mod_cast card_rowDefect_add_common (G := G) hv
  linarith

/-- Cauchy–Schwarz on a portion of the vertices, using the second moment on the entire graph. -/
theorem sum_on_le_sqrt_card_mul_energy (S : Finset V) (f : V → ℝ) :
    ∑ v ∈ S, f v ≤ Real.sqrt S.card * Real.sqrt (∑ v : V, (f v)^2) := by
  calc
    _ ≤ Real.sqrt S.card * Real.sqrt (∑ v ∈ S, (f v)^2) := by
      simpa using Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => 1) f
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun v _ _ => sq_nonneg (f v)))

private theorem mem_pair_of_ne {u v x : V} (hne : u ≠ v) :
    x ∈ pair G u v ↔ G.Adj u x ∧ G.Adj v x := by
  simp [pair, hne]

private theorem failMass_nonneg (G : SimpleGraph V) (bad : Finset V → Prop) : 0 ≤ failMass G bad := by
  unfold failMass
  apply sum_nonneg; intro x _; apply sum_nonneg; intro y _
  split_ifs <;> positivity

namespace Bags

variable (B : Bags G t rel)

section Family
omit [Fintype V]

theorem disjoint_of_ne {F H : ↥B.blocks} (h : F ≠ H) : Disjoint F.val H.val :=
  B.disj F.property H.property (fun e => h (Subtype.ext e))

theorem eq_of_mem_of_mem {F H : ↥B.blocks} {v : V} (hF : v ∈ F.val) (hH : v ∈ H.val) :
    F = H := by
  by_contra hn
  exact disjoint_left.mp (B.disjoint_of_ne hn) hF hH

/-- Expand any collection of quotient vertices into original vertices. -/
noncomputable def expand (S : Finset ↥B.blocks) : Finset V := S.biUnion Subtype.val

@[simp] theorem mem_expand {S : Finset ↥B.blocks} {v : V} :
    v ∈ B.expand S ↔ ∃ F ∈ S, v ∈ F.val := mem_biUnion

private theorem disj_family (S : Finset ↥B.blocks) :
    (S : Set ↥B.blocks).PairwiseDisjoint Subtype.val :=
  fun _ _ _ _ h => B.disjoint_of_ne h

theorem sum_expand {M : Type*} [AddCommMonoid M] (S : Finset ↥B.blocks) (f : V → M) :
    ∑ x ∈ B.expand S, f x = ∑ F ∈ S, ∑ x ∈ F.val, f x :=
  sum_biUnion (B.disj_family S)

@[simp] theorem card_expand (S : Finset ↥B.blocks) : (B.expand S).card = t * S.card := by
  rw [expand, card_biUnion (B.disj_family S)]
  simp [fun F : ↥B.blocks => B.size F.val F.property, Nat.mul_comm]

/-- All covered vertices. -/
noncomputable def covered : Finset V := B.expand univ

@[simp] theorem card_covered : B.covered.card = t * B.blocks.card := by simp [covered]

end Family

/-- Vertices that lie in no bag. -/
noncomputable def uncovered : Finset V := B.coveredᶜ

@[simp] theorem card_uncovered : B.uncovered.card = Fintype.card V - t * B.blocks.card := by
  rw [uncovered, compl_eq_univ_sdiff, card_sdiff_of_subset (subset_univ _), card_univ, B.card_covered]

theorem mul_card_blocks_le : t * B.blocks.card ≤ Fintype.card V :=
  B.card_covered ▸ card_le_univ B.covered

theorem sum_split {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ x, f x = (∑ F : ↥B.blocks, ∑ x ∈ F.val, f x) + ∑ x ∈ B.uncovered, f x := by
  rw [← B.sum_expand]
  exact (sum_add_sum_compl B.covered f).symm

omit [Fintype V] in
/-- If every member of `S` meets `U`, distinct members consume distinct elements of `U`. -/
theorem card_le_of_meets {S : Finset ↥B.blocks} {U : Finset V}
    (h : ∀ F ∈ S, ∃ x ∈ F.val, x ∈ U) : S.card ≤ U.card := by
  choose pick hpF hpU using fun i : ↥S => h i.val i.property
  let f (i : ↥S) : ↥U := ⟨pick i, hpU i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have he : pick i = pick j := congrArg Subtype.val hij
    exact Subtype.ext (B.eq_of_mem_of_mem (hpF i) (he ▸ hpF j))
  simpa using Fintype.card_le_of_injective f hinj

/-- Bags whose common neighborhood contains `v`. -/
noncomputable def commonAt (v : V) : Finset ↥B.blocks := univ.filter (fun F => v ∈ common G F.val)

@[simp] theorem mem_commonAt {F : ↥B.blocks} {v : V} : F ∈ B.commonAt v ↔ v ∈ common G F.val := by
  simp [commonAt]

theorem sum_card_common_eq : (∑ F : ↥B.blocks, (common G F.val).card) =
    ∑ v : V, (B.commonAt v).card := by
  let r (F : ↥B.blocks) (v : V) := v ∈ common G F.val
  have hr (F : ↥B.blocks) : univ.bipartiteAbove r F = common G F.val := by ext; simp [r]
  simpa only [hr, bipartiteBelow, commonAt, r] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ) r)

/-- A common incidence with one bag accounts for `t` neighbors. -/
theorem mul_card_commonAt_le_degree (v : V) : t * (B.commonAt v).card ≤ G.degree v := by
  rw [← B.card_expand, ← card_neighborFinset_eq_degree]
  refine card_le_card fun x hx => ?_
  obtain ⟨F, hF, hx⟩ := (B.mem_expand.mp hx)
  exact (G.mem_neighborFinset _ _).mpr (((mem_common ..).mp (B.mem_commonAt.mp hF) _ hx).symm)

/-- At a vertex `v` of `H`, a common incidence with `F` not adjacent to `H` in the quotient
provides a witness in `F ∩ rowDefect G H v`. Disjointness makes these witnesses private. -/
theorem card_commonAt_le (H : ↥B.blocks) {v : V} (hv : v ∈ H.val) :
    (B.commonAt v).card ≤ (quotient G B.blocks).degree H + (rowDefect G H.val v).card := by
  let N := (quotient G B.blocks).neighborFinset H
  have hbad : (B.commonAt v \ N).card ≤ (rowDefect G H.val v).card := by
    apply B.card_le_of_meets
    intro F hF
    obtain ⟨hF, hN⟩ := mem_sdiff.mp hF
    have hc := (mem_common ..).mp (B.mem_commonAt.mp hF)
    have hHF : H ≠ F := by rintro rfl; exact G.irrefl (hc _ hv)
    have hn : ¬ F.val ⊆ common G H.val := by
      intro hs
      exact hN (((quotient G B.blocks).mem_neighborFinset _ _).mpr
        ⟨hHF, fun x hx y hy => (mem_common ..).mp (hs hy) x hx⟩)
    obtain ⟨x, hx, hnx⟩ := Finset.not_subset.mp hn
    exact ⟨x, hx, mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (hc _ hx).symm, hnx⟩⟩
  have hN : (B.commonAt v ∩ N).card ≤ (quotient G B.blocks).degree H :=
    card_le_card inter_subset_right
  have he := card_sdiff_add_card_inter (B.commonAt v) N
  omega

/-- Total number of row-disagreement incidences, in volume units. -/
noncomputable def defectSum : ℝ :=
  ∑ F : ↥B.blocks, ∑ v ∈ F.val, ((rowDefect G F.val v).card : ℝ)

/-- Volume incident at uncovered vertices, counted by the uncovered endpoint. -/
noncomputable def uncoveredVol : ℝ := ∑ v ∈ B.uncovered, (G.degree v : ℝ)

private theorem covered_volume_eq :
    (∑ F : ↥B.blocks, ∑ v ∈ F.val, (G.degree v : ℝ)) =
      (t : ℝ) * (∑ F : ↥B.blocks, ((common G F.val).card : ℝ)) + B.defectSum := by
  calc
    _ = ∑ F : ↥B.blocks, ∑ v ∈ F.val,
        (((common G F.val).card : ℝ) + (rowDefect G F.val v).card) := by
      refine sum_congr rfl fun F _ => sum_congr rfl fun v hv => ?_
      exact_mod_cast (card_rowDefect_add_common (G := G) hv).symm.trans (Nat.add_comm ..)
    _ = _ := by
      simp [sum_add_distrib, defectSum, nsmul_eq_mul, mul_sum,
        fun F : ↥B.blocks => B.size F.val F.property]

private theorem common_charge :
    (t : ℝ) * (∑ F : ↥B.blocks, ((common G F.val).card : ℝ)) ≤
      (t : ℝ)^2 * volume (quotient G B.blocks) + (t : ℝ) * B.defectSum + B.uncoveredVol := by
  have hcnt : (∑ F : ↥B.blocks, ((common G F.val).card : ℝ)) =
      ∑ v : V, ((B.commonAt v).card : ℝ) := by exact_mod_cast B.sum_card_common_eq
  rw [hcnt, mul_sum, B.sum_split]
  apply add_le_add
  · calc
      _ ≤ ∑ F : ↥B.blocks, ∑ v ∈ F.val, (t : ℝ) *
          (((quotient G B.blocks).degree F : ℝ) + (rowDefect G F.val v).card) := by
        refine sum_le_sum fun F _ => sum_le_sum fun v hv => ?_
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast B.card_commonAt_le F hv) (by positivity)
      _ = _ := by
        simp [mul_add, sum_add_distrib, nsmul_eq_mul, fun F : ↥B.blocks => B.size F.val F.property,
          volume, defectSum, mul_sum, pow_two, mul_assoc]
  · exact sum_le_sum fun v _ => by exact_mod_cast B.mul_card_commonAt_le_degree v

/-- Unconditional, deterministic loss bound. Internal bag edges need no separate term. -/
theorem volume_le_quotient_add_defect :
    volume G ≤ (t : ℝ)^2 * volume (quotient G B.blocks) +
      (1 + (t : ℝ)) * B.defectSum + 2 * B.uncoveredVol := by
  have hvol : volume G = (t : ℝ) * (∑ F : ↥B.blocks, ((common G F.val).card : ℝ)) +
      B.defectSum + B.uncoveredVol := by
    rw [volume, B.sum_split, B.covered_volume_eq]; rfl
  linarith [B.common_charge]

/-- Aggregate the local row bounds only over covered vertices. -/
theorem defectSum_le {d η : ℝ}
    (hcommon : ∀ F ∈ B.blocks, (1 - η) * d ≤ ((common G F).card : ℝ))
    (hdeg : ∀ F ∈ B.blocks, ∀ v ∈ F, (G.degree v : ℝ) ≤ (1 + η) * d) :
    B.defectSum ≤ 2 * η * d * B.covered.card := by
  calc
    _ ≤ ∑ F : ↥B.blocks, ∑ _v ∈ F.val, 2 * η * d := by
      refine sum_le_sum fun F _ => sum_le_sum fun v hv => ?_
      exact card_rowDefect_le hv (hcommon F.val F.property) (hdeg F.val F.property v hv)
    _ = _ := by
      simp [nsmul_eq_mul, fun F : ↥B.blocks => B.size F.val F.property]; ring

/-- A moment bound for the cost of uncovered vertices; valid also when all are covered. -/
theorem uncoveredVol_le_sqrt :
    B.uncoveredVol ≤ Real.sqrt (Fintype.card V - t * B.blocks.card : ℕ) *
      Real.sqrt (∑ u : V, (G.degree u : ℝ)^2) := by
  simpa [uncoveredVol] using sum_on_le_sqrt_card_mul_energy B.uncovered (fun u => (G.degree u : ℝ))

/-- The alternative using the degree deviation energy from `ClusterDefs`. -/
theorem uncoveredVol_le_dev (d : ℝ) :
    B.uncoveredVol ≤ ((Fintype.card V - t * B.blocks.card : ℕ) : ℝ) * d +
      Real.sqrt (Fintype.card V - t * B.blocks.card : ℕ) * Real.sqrt (dev G d) := by
  have h := sum_on_le_sqrt_card_mul_energy B.uncovered (fun u => (G.degree u : ℝ) - d)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_uncovered] at h
  change (∑ u ∈ B.uncovered, (G.degree u : ℝ)) ≤ _
  unfold dev
  linarith

/-- Sharper version charging the proportional error on *covered* vertices only. This form
requires no sign hypothesis on either real parameter. -/
theorem volume_le_quotient_at_coverage {d η : ℝ}
    (hcommon : ∀ F ∈ B.blocks, (1 - η) * d ≤ ((common G F).card : ℝ))
    (hdeg : ∀ F ∈ B.blocks, ∀ v ∈ F, (G.degree v : ℝ) ≤ (1 + η) * d) :
    volume G ≤ (t : ℝ)^2 * volume (quotient G B.blocks) +
      2 * (1 + (t : ℝ)) * η * ((t * B.blocks.card : ℕ) : ℝ) * d +
      2 * Real.sqrt (Fintype.card V - t * B.blocks.card : ℕ) *
        Real.sqrt (∑ u : V, (G.degree u : ℝ)^2) := by
  have he := mul_le_mul_of_nonneg_left (B.defectSum_le hcommon hdeg)
    (show 0 ≤ 1 + (t : ℝ) by positivity)
  rw [B.card_covered] at he
  linarith [B.volume_le_quotient_add_defect, B.uncoveredVol_le_sqrt]

/-- Uniform contraction bound before estimating the uncovered volume. -/
theorem volume_le_quotient_with_uncovered {d η : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η)
    (hcommon : ∀ F ∈ B.blocks, (1 - η) * d ≤ ((common G F).card : ℝ))
    (hdeg : ∀ F ∈ B.blocks, ∀ v ∈ F, (G.degree v : ℝ) ≤ (1 + η) * d) :
    volume G ≤ (t : ℝ)^2 * volume (quotient G B.blocks) +
      2 * (1 + (t : ℝ)) * η * nV V * d + 2 * B.uncoveredVol := by
  have hsize : (B.covered.card : ℝ) ≤ nV V := by exact_mod_cast card_le_univ B.covered
  have herr := (B.defectSum_le hcommon hdeg).trans (mul_le_mul_of_nonneg_left hsize (by positivity))
  have hscaled := mul_le_mul_of_nonneg_left herr (show 0 ≤ 1 + (t : ℝ) by positivity)
  linarith [B.volume_le_quotient_add_defect]

/-- Quantitative contraction: loss at most `2(1+t)η n d` plus the uncovered second-moment
term. In particular no `O(t n)` term is needed. -/
theorem volume_le_quotient {d η : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η)
    (hcommon : ∀ F ∈ B.blocks, (1 - η) * d ≤ ((common G F).card : ℝ))
    (hdeg : ∀ F ∈ B.blocks, ∀ v ∈ F, (G.degree v : ℝ) ≤ (1 + η) * d) :
    volume G ≤ (t : ℝ)^2 * volume (quotient G B.blocks) +
      2 * (1 + (t : ℝ)) * η * nV V * d +
      2 * Real.sqrt (Fintype.card V - t * B.blocks.card : ℕ) *
        Real.sqrt (∑ u : V, (G.degree u : ℝ)^2) := by
  linarith [B.volume_le_quotient_with_uncovered hd hη hcommon hdeg, B.uncoveredVol_le_sqrt]

/-- Quantitative contraction in terms of `dev G d` instead of the raw second moment. -/
theorem volume_le_quotient_dev {d η : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η)
    (hcommon : ∀ F ∈ B.blocks, (1 - η) * d ≤ ((common G F).card : ℝ))
    (hdeg : ∀ F ∈ B.blocks, ∀ v ∈ F, (G.degree v : ℝ) ≤ (1 + η) * d) :
    volume G ≤ (t : ℝ)^2 * volume (quotient G B.blocks) +
      2 * (1 + (t : ℝ)) * η * nV V * d +
      2 * (((Fintype.card V - t * B.blocks.card : ℕ) : ℝ) * d +
        Real.sqrt (Fintype.card V - t * B.blocks.card : ℕ) * Real.sqrt (dev G d)) := by
  linarith [B.volume_le_quotient_with_uncovered hd hη hcommon hdeg, B.uncoveredVol_le_dev d]

/-- A sum of nonnegative weights over the bags counts each covered vertex only once. -/
theorem sum_bags_le_univ (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ F : ↥B.blocks, ∑ v ∈ F.val, f v) ≤ ∑ v : V, f v := by
  rw [← B.sum_expand]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hf v

/-- Every quotient neighbor expands to `t` actual neighbors of *each* vertex of the bag. -/
theorem expand_neighbors_subset (F : ↥B.blocks) {v : V} (hv : v ∈ F.val) :
    B.expand ((quotient G B.blocks).neighborFinset F) ⊆ G.neighborFinset v := by
  intro x hx
  obtain ⟨H, hH, hx⟩ := B.mem_expand.mp hx
  exact (G.mem_neighborFinset _ _).mpr
    ((((quotient G B.blocks).mem_neighborFinset _ _).mp hH).2 v hv x hx)

theorem mul_degree_quotient_le (F : ↥B.blocks) {v : V} (hv : v ∈ F.val) :
    t * (quotient G B.blocks).degree F ≤ G.degree v := by
  simpa only [card_expand, card_neighborFinset_eq_degree] using
    card_le_card (B.expand_neighbors_subset F hv)

/-- The complete cells contribute exactly `t²` old incidences per quotient incidence. -/
theorem quotient_volume_le : (t : ℝ)^2 * volume (quotient G B.blocks) ≤ volume G := by
  calc
    _ = ∑ F : ↥B.blocks, ∑ _v ∈ F.val, (t : ℝ) * ((quotient G B.blocks).degree F : ℝ) := by
      simp [volume, nsmul_eq_mul, fun F : ↥B.blocks => B.size F.val F.property,
        mul_sum, pow_two, mul_assoc]
    _ ≤ ∑ F : ↥B.blocks, ∑ v ∈ F.val, (G.degree v : ℝ) := by
      refine sum_le_sum fun F _ => sum_le_sum fun v hv => ?_
      exact_mod_cast B.mul_degree_quotient_le F hv
    _ ≤ _ := B.sum_bags_le_univ _ (fun _ => Nat.cast_nonneg _)

/-- All `t` vertices of every quotient common neighbor lift simultaneously. This works also
on the diagonal, where `pair` was defined to be empty. -/
theorem expand_pair_subset {F H : ↥B.blocks} {u v : V} (hu : u ∈ F.val) (hv : v ∈ H.val) :
    B.expand (pair (quotient G B.blocks) F H) ⊆ pair G u v := by
  by_cases he : F = H
  · subst H; simp [pair, expand]
  · have huv : u ≠ v := by rintro rfl; exact he (B.eq_of_mem_of_mem hu hv)
    intro x hx
    obtain ⟨K, hK, hx⟩ := B.mem_expand.mp hx
    have hs := (mem_pair_of_ne he).mp hK
    exact (mem_pair_of_ne huv).mpr ⟨hs.1.2 u hu x hx, hs.2.2 v hv x hx⟩

theorem mul_card_pair_quotient_le {F H : ↥B.blocks} {u v : V} (hu : u ∈ F.val) (hv : v ∈ H.val) :
    t * (pair (quotient G B.blocks) F H).card ≤ (pair G u v).card := by
  simpa only [card_expand] using card_le_card (B.expand_pair_subset hu hv)

/-- A cap on even one representative pair gives the appropriately rescaled quotient cap. -/
theorem pair_quotient_cap (ht : 0 < t) {k : ℕ} {F H : ↥B.blocks} {u v : V}
    (hu : u ∈ F.val) (hv : v ∈ H.val) (hcap : (pair G u v).card ≤ t * k) :
    (pair (quotient G B.blocks) F H).card ≤ k :=
  le_of_mul_le_mul_left ((B.mul_card_pair_quotient_le hu hv).trans hcap) ht

private noncomputable def capWeight {W : Type*} [Fintype W] (K : SimpleGraph W)
    (k : ℕ) (x y : W) : ℝ := if k < (pair K x y).card then ((pair K x y).card : ℝ) else 0

private theorem failMass_cap_eq {W : Type*} [Fintype W] (K : SimpleGraph W) (k : ℕ) :
    failMass K (fun S => k < S.card) = ∑ x, ∑ y, capWeight K k x y := by
  unfold failMass capWeight
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : k < (pair K x y).card <;> simp [h]

private theorem capWeight_nonneg {W : Type*} [Fintype W] (K : SimpleGraph W) (k : ℕ) (x y : W) :
    0 ≤ capWeight K k x y := by unfold capWeight; split_ifs <;> positivity

private theorem capWeight_lift (ht : 0 < t) (k : ℕ) {F H : ↥B.blocks} {u v : V}
    (hu : u ∈ F.val) (hv : v ∈ H.val) :
    (t : ℝ) * capWeight (quotient G B.blocks) k F H ≤ capWeight G (t * k) u v := by
  have hle := B.mul_card_pair_quotient_le hu hv
  by_cases hb : k < (pair (quotient G B.blocks) F H).card
  · have hbig : t * k < (pair G u v).card := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb ht) hle
    simp only [capWeight, if_pos hb, if_pos hbig]
    exact_mod_cast hle
  · rw [capWeight, if_neg hb, mul_zero]
    exact capWeight_nonneg ..

/-- Lifting *all* choices of representatives gives a cubic saving: a quotient bad ordered pair
has `t²` representative pairs, each carrying at least `t` times its mass. -/
theorem mul_failMass_quotient_le (ht : 0 < t) (k : ℕ) :
    (t : ℝ)^3 * failMass (quotient G B.blocks) (fun S => k < S.card) ≤
      failMass G (fun S => t * k < S.card) := by
  rw [failMass_cap_eq, failMass_cap_eq]
  calc
    _ = ∑ F : ↥B.blocks, ∑ H : ↥B.blocks, ∑ _u ∈ F.val, ∑ _v ∈ H.val,
        (t : ℝ) * capWeight (quotient G B.blocks) k F H := by
      simp only [sum_const, nsmul_eq_mul, fun F : ↥B.blocks => B.size F.val F.property, mul_sum]
      refine sum_congr rfl fun F _ => sum_congr rfl fun H _ => ?_
      ring
    _ ≤ ∑ F : ↥B.blocks, ∑ H : ↥B.blocks, ∑ u ∈ F.val, ∑ v ∈ H.val,
        capWeight G (t * k) u v := by
      exact sum_le_sum fun F _ => sum_le_sum fun H _ => sum_le_sum fun u hu =>
        sum_le_sum fun v hv => B.capWeight_lift ht k hu hv
    _ = ∑ F : ↥B.blocks, ∑ u ∈ F.val, ∑ H : ↥B.blocks, ∑ v ∈ H.val,
        capWeight G (t * k) u v := sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ F : ↥B.blocks, ∑ u ∈ F.val, ∑ v : V, capWeight G (t * k) u v := by
      exact sum_le_sum fun F _ => sum_le_sum fun u _ =>
        B.sum_bags_le_univ _ (capWeight_nonneg G (t * k) u)
    _ ≤ _ := B.sum_bags_le_univ _ fun u => sum_nonneg fun v _ => capWeight_nonneg G (t * k) u v

/-- In particular the failure mass above the cap `1` cannot exceed the old failure mass above `t`. -/
theorem failMass_quotient_le (ht : 0 < t) :
    failMass (quotient G B.blocks) (fun S => 1 < S.card) ≤ failMass G (fun S => t < S.card) := by
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t from ht)
  exact (le_mul_of_one_le_left (failMass_nonneg _ _) (one_le_pow₀ (n := 3) ht')).trans
    (by simpa using B.mul_failMass_quotient_le ht 1)

section TileMap
omit [Fintype V]

/-- Number the vertices of each bag; no choices must be coordinated across different bags. -/
noncomputable def fiberEquiv (F : ↥B.blocks) : Fin t ≃ ↥F.val :=
  (Finset.equivFinOfCardEq (B.size F.val F.property)).symm

/-- The simultaneous vertex map on all bags and all slots. -/
noncomputable def tileMap : (↥B.blocks × Fin t) ↪ V where
  toFun p := (B.fiberEquiv p.1 p.2).val
  inj' := by
    rintro ⟨F, i⟩ ⟨H, j⟩ hij
    change (B.fiberEquiv F i).val = (B.fiberEquiv H j).val at hij
    have he := B.eq_of_mem_of_mem (B.fiberEquiv F i).property (hij ▸ (B.fiberEquiv H j).property)
    subst H
    exact congrArg (fun a => (F, a)) ((B.fiberEquiv F).injective (Subtype.ext hij))

theorem tileMap_mem (F : ↥B.blocks) (i : Fin t) : B.tileMap (F, i) ∈ F.val :=
  (B.fiberEquiv F i).property

/-- Any choice of slots over a quotient edge gives an edge of the original graph. -/
theorem tileMap_adj {F H : ↥B.blocks} (h : (quotient G B.blocks).Adj F H) (i j : Fin t) :
    G.Adj (B.tileMap (F, i)) (B.tileMap (H, j)) :=
  h.2 _ (B.tileMap_mem F i) _ (B.tileMap_mem H j)

/-- Lift a whole configuration at once. Its bag map need not be injective: it suffices that
vertices mapping to the same bag use distinct slots and that every required cell is complete. -/
noncomputable def copyOfTileMap {W : Type*} (L : SimpleGraph W) (f : W → ↥B.blocks)
    (slot : W → Fin t) (hinj : Function.Injective (fun x => (f x, slot x)))
    (hadj : ∀ ⦃x y⦄, L.Adj x y → (quotient G B.blocks).Adj (f x) (f y)) : L.Copy G where
  toHom := ⟨fun x => B.tileMap (f x, slot x), fun h => B.tileMap_adj (hadj h) _ _⟩
  injective' := B.tileMap.injective.comp hinj

/-- In particular the quotient itself has a not-necessarily-induced copy in `G`. -/
noncomputable def quotientCopy (ht : 0 < t) : (quotient G B.blocks).Copy G :=
  B.copyOfTileMap _ id (fun _ => ⟨0, ht⟩) (fun _ _ he => congrArg Prod.fst he) (fun _ _ h => h)

end TileMap
end Bags
end E713.Cluster
