import Submission.Erdos3.RamseyMidpointForest

/-!
# Iterated midpoint-star forests and an exact conditional reduction

This module defines genuine proper finite q-star trees and forests, iterates
the disjoint one-step packing, and proves the explicit finite loss bound.
It then proves that, whenever the displayed normalized 3-AP error is
summable, forest-restricted dyadic extremal densities are summable exactly
when the ordinary extremal densities are summable. The latter statement
is a conditional equivalence, not a proof of the Erdős conjecture.

The definition `Erdos3Reduction.Target` is independently stated with the
same proposition as the specification; this module does not import the
specification or either of its admitted declarations. The summability of
any growing-parameter error is not assumed as an axiom or proved here.
-/
namespace Erdos3ForestIteration

open Erdos3Reduction Erdos3ForestAP Erdos3ForestStar Erdos3ForestPacking
open scoped BigOperators

/-- A q-star tree has a repeated middle-child label but pairwise disjoint
leaf sets for its different children. -/
def qTree (q : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | 0, x, L => L = {x}
  | t+1, x, L =>
      ∃ D : Finset ℕ, D.card = q ∧ (∀ d ∈ D, 1 ≤ d ∧ d ≤ x) ∧
      ∃ B : ℕ → Finset ℕ,
        ((starSet x D : Finset ℕ) : Set ℕ).PairwiseDisjoint B ∧
        (∀ y ∈ starSet x D, qTree q t y (B y)) ∧
        L = (starSet x D).biUnion B

theorem tree_root_mem {q t x : ℕ} {L : Finset ℕ} (h : qTree q t x L) : x ∈ L := by
  induction t generalizing x L with
  | zero =>
      simp only [qTree] at h
      simp [h]
  | succ t ih =>
      obtain ⟨D, _, _, B, _, hchild, rfl⟩ := h
      apply Finset.mem_biUnion.mpr
      refine ⟨x, ?_, ?_⟩
      · simp [starSet]
      · apply ih
        exact hchild x (by simp [starSet])

theorem tree_card {q t x : ℕ} {L : Finset ℕ} (h : qTree q t x L) :
    L.card = (2*q+1)^t := by
  induction t generalizing x L with
  | zero =>
      simp only [qTree] at h
      simp [h]
  | succ t ih =>
      obtain ⟨D, hD, hDb, B, hpair, hchild, rfl⟩ := h
      rw [Finset.card_biUnion hpair]
      calc
        _ = ∑ _y ∈ starSet x D, (2*q+1)^t := by
          apply Finset.sum_congr rfl
          intro y hy
          exact ih (hchild y hy)
        _ = (starSet x D).card * (2*q+1)^t := by simp
        _ = (2*q+1)^(t+1) := by rw [starSet_card hDb, hD, pow_succ]; ring

/-- A forest has disjoint leaf sets indexed by the root labels. -/
def qForest (q t : ℕ) (R : Finset ℕ) (B : ℕ → Finset ℕ) : Prop :=
  (R : Set ℕ).PairwiseDisjoint B ∧ ∀ x ∈ R, qTree q t x (B x)

lemma singleton_forest (q : ℕ) (F : Finset ℕ) :
    qForest q 0 F (fun x => {x}) := by
  constructor
  · intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [Finset.mem_singleton] at hz hz'
    omega
  · intro x hx
    rfl

lemma singleton_forest_union (F : Finset ℕ) : F.biUnion (fun x => {x}) = F := by
  ext x
  simp

theorem forest_roots_subset_leaves {q t : ℕ} {R : Finset ℕ} {B : ℕ → Finset ℕ}
    (hforest : qForest q t R B) : R ⊆ R.biUnion B := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨x, hx, tree_root_mem (hforest.2 x hx)⟩

theorem forest_card {q t : ℕ} {R : Finset ℕ} {B : ℕ → Finset ℕ}
    (hforest : qForest q t R B) :
    (R.biUnion B).card = R.card * (2*q+1)^t := by
  rw [Finset.card_biUnion hforest.1]
  calc
    _ = ∑ _x ∈ R, (2*q+1)^t := by
      apply Finset.sum_congr rfl
      intro x hx
      exact tree_card (hforest.2 x hx)
    _ = R.card * (2*q+1)^t := by simp



/-- Choose an actual star-center from a member of the q-star family. -/
noncomputable def chosenCenter (F : Finset ℕ) (q : ℕ) (S : Finset ℕ) : ℕ :=
  if h : ∃ x ∈ F, ∃ D : Finset ℕ,
      D ⊆ centerGaps F x ∧ D.card = q ∧ S = starSet x D
  then Classical.choose h else 0

lemma chosenCenter_spec {F S : Finset ℕ} {q : ℕ} (hS : S ∈ qStars F q) :
    chosenCenter F q S ∈ F ∧ ∃ D : Finset ℕ,
      D ⊆ centerGaps F (chosenCenter F q S) ∧ D.card = q ∧
      S = starSet (chosenCenter F q S) D := by
  have hw : ∃ x ∈ F, ∃ D : Finset ℕ,
      D ⊆ centerGaps F x ∧ D.card = q ∧ S = starSet x D :=
    (Finset.mem_filter.mp hS).2
  unfold chosenCenter
  rw [dif_pos hw]
  exact Classical.choose_spec hw

lemma chosenCenter_mem {F S : Finset ℕ} {q : ℕ} (hS : S ∈ qStars F q) :
    chosenCenter F q S ∈ S := by
  obtain ⟨_, D, _, _, heq⟩ := chosenCenter_spec hS
  have hm : chosenCenter F q S ∈ starSet (chosenCenter F q S) D := by simp [starSet]
  rw [← heq] at hm
  exact hm

lemma chosenCenter_inj {F : Finset ℕ} {q : ℕ} {M : Finset (Finset ℕ)}
    (hM : M ⊆ qStars F q) (hpair : (M : Set (Finset ℕ)).PairwiseDisjoint id) :
    Set.InjOn (chosenCenter F q) (M : Set (Finset ℕ)) := by
  intro S hS T hT heq
  by_contra hne
  have hdis : Disjoint S T := hpair hS hT hne
  have hs : chosenCenter F q S ∈ S := chosenCenter_mem (hM hS)
  have ht : chosenCenter F q S ∈ T := by
    rw [heq]
    exact chosenCenter_mem (hM hT)
  exact Finset.disjoint_left.mp hdis hs ht

noncomputable def chosenRoots (F : Finset ℕ) (q : ℕ) (M : Finset (Finset ℕ)) : Finset ℕ :=
  M.image (chosenCenter F q)

noncomputable def chosenStar (F : Finset ℕ) (q : ℕ)
    (M : Finset (Finset ℕ)) (x : ℕ) : Finset ℕ :=
  if h : ∃ S ∈ M, chosenCenter F q S = x then Classical.choose h else ∅

lemma chosenStar_spec {F : Finset ℕ} {q : ℕ} {M : Finset (Finset ℕ)} {x : ℕ}
    (hx : x ∈ chosenRoots F q M) :
    chosenStar F q M x ∈ M ∧ chosenCenter F q (chosenStar F q M x) = x := by
  have he : ∃ S ∈ M, chosenCenter F q S = x := Finset.mem_image.mp hx
  unfold chosenStar
  rw [dif_pos he]
  exact Classical.choose_spec he

lemma chosenStar_of_center {F : Finset ℕ} {q : ℕ} {M : Finset (Finset ℕ)}
    (hinj : Set.InjOn (chosenCenter F q) (M : Set (Finset ℕ)))
    {S : Finset ℕ} (hS : S ∈ M) : chosenStar F q M (chosenCenter F q S) = S := by
  have hx : chosenCenter F q S ∈ chosenRoots F q M :=
    Finset.mem_image.mpr ⟨S, hS, rfl⟩
  have hs := chosenStar_spec hx
  exact hinj hs.1 hS hs.2

lemma chosenRoots_card {F : Finset ℕ} {q : ℕ} {M : Finset (Finset ℕ)}
    (hM : M ⊆ qStars F q) (hpair : (M : Set (Finset ℕ)).PairwiseDisjoint id) :
    (chosenRoots F q M).card = M.card :=
  Finset.card_image_iff.mpr (chosenCenter_inj hM hpair)

lemma chosenStars_union {F : Finset ℕ} {q : ℕ} {M : Finset (Finset ℕ)}
    (hM : M ⊆ qStars F q) (hpair : (M : Set (Finset ℕ)).PairwiseDisjoint id) :
    (chosenRoots F q M).biUnion (chosenStar F q M) = M.biUnion id := by
  have hi := chosenCenter_inj hM hpair
  ext n
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨x, hx, hn⟩
    have hs := chosenStar_spec hx
    exact ⟨chosenStar F q M x, hs.1, hn⟩
  · rintro ⟨S, hS, hn⟩
    refine ⟨chosenCenter F q S, Finset.mem_image.mpr ⟨S,hS,rfl⟩, ?_⟩
    rwa [chosenStar_of_center hi hS]

lemma chosenStars_pairwise {F : Finset ℕ} {q : ℕ} {M : Finset (Finset ℕ)}
    (hpair : (M : Set (Finset ℕ)).PairwiseDisjoint id) :
    (chosenRoots F q M : Set ℕ).PairwiseDisjoint (chosenStar F q M) := by
  intro x hx y hy hxy
  have hs := chosenStar_spec hx
  have ht := chosenStar_spec hy
  have hne : chosenStar F q M x ≠ chosenStar F q M y := by
    intro heq
    apply hxy
    rw [← hs.2, ← ht.2, heq]
  exact hpair hs.1 ht.1 hne

lemma chosenStar_shape {F : Finset ℕ} {q : ℕ} {M : Finset (Finset ℕ)}
    (hM : M ⊆ qStars F q) {x : ℕ} (hx : x ∈ chosenRoots F q M) :
    ∃ D : Finset ℕ, D.card = q ∧ (∀ d ∈ D, 1 ≤ d ∧ d ≤ x) ∧
      chosenStar F q M x = starSet x D := by
  have hs := chosenStar_spec hx
  obtain ⟨_, D, hD, hcard, heq⟩ := chosenCenter_spec (hM hs.1)
  rw [hs.2] at hD heq
  refine ⟨D, hcard, ?_, heq⟩
  intro d hd
  exact Finset.mem_Icc.mp (Finset.mem_filter.mp (hD hd)).1


/-- When the current roots themselves admit disjoint q-stars, expanding each
child by its previous tree creates disjoint trees one level taller. -/
theorem forest_lift {q t : ℕ} {F : Finset ℕ} {B : ℕ → Finset ℕ}
    (hforest : qForest q t F B) {M : Finset (Finset ℕ)}
    (hM : M ⊆ qStars F q) (hpair : (M : Set (Finset ℕ)).PairwiseDisjoint id) :
    qForest q (t+1) (chosenRoots F q M)
      (fun x => (chosenStar F q M x).biUnion B) := by
  constructor
  · intro x hx y hy hxy
    have hxyStars := chosenStars_pairwise hpair hx hy hxy
    have hxS := (chosenStar_spec hx).1
    have hyS := (chosenStar_spec hy).1
    have hxsub : chosenStar F q M x ⊆ F := qStars_subset (hM hxS)
    have hysub : chosenStar F q M y ⊆ F := qStars_subset (hM hyS)
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    obtain ⟨u, hu, hnu⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨v, hv, hnv⟩ := Finset.mem_biUnion.mp hn'
    have huv : u ≠ v := by
      intro heq
      subst v
      exact Finset.disjoint_left.mp hxyStars hu hv
    have hBd := hforest.1 (hxsub hu) (hysub hv) huv
    exact Finset.disjoint_left.mp hBd hnu hnv
  · intro x hx
    have hxS := (chosenStar_spec hx).1
    have hsub : chosenStar F q M x ⊆ F := qStars_subset (hM hxS)
    obtain ⟨D, hcard, hDb, heq⟩ := chosenStar_shape hM hx
    refine ⟨D, hcard, hDb, B, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      apply hforest.1
      · apply hsub
        rw [heq]
        exact hu
      · apply hsub
        rw [heq]
        exact hv
      · exact huv
    · intro y hy
      apply hforest.2
      apply hsub
      rw [heq]
      exact hy
    · change (chosenStar F q M x).biUnion B = (starSet x D).biUnion B
      rw [heq]


/-- The lifted forest's leaves are exactly the old trees indexed by vertices
covered by the current matching. -/
lemma forest_lift_union {F : Finset ℕ} {q : ℕ} {M : Finset (Finset ℕ)}
    (hM : M ⊆ qStars F q) (hpair : (M : Set (Finset ℕ)).PairwiseDisjoint id)
    (B : ℕ → Finset ℕ) :
    (chosenRoots F q M).biUnion (fun x => (chosenStar F q M x).biUnion B) =
      (M.biUnion id).biUnion B := by
  rw [← Finset.biUnion_biUnion, chosenStars_union hM hpair]

/-- Quantitative loss in one forest-lifting step. -/
theorem forest_lift_loss {q t e : ℕ} {F : Finset ℕ} {B : ℕ → Finset ℕ}
    (hforest : qForest q t F B) {M : Finset (Finset ℕ)}
    (hM : M ⊆ qStars F q) (hpair : (M : Set (Finset ℕ)).PairwiseDisjoint id)
    (hres : (F \ M.biUnion id).card ≤ e) :
    ((F.biUnion B) \ ((chosenRoots F q M).biUnion
      (fun x => (chosenStar F q M x).biUnion B))).card ≤ e*(2*q+1)^t := by
  rw [forest_lift_union hM hpair]
  let R := F \ M.biUnion id
  have hsub : (F.biUnion B) \ ((M.biUnion id).biUnion B) ⊆ R.biUnion B := by
    intro z hz
    obtain ⟨hzold, hznot⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨x, hxF, hzB⟩ := Finset.mem_biUnion.mp hzold
    have hxnot : x ∉ M.biUnion id := by
      intro hxU
      apply hznot
      exact Finset.mem_biUnion.mpr ⟨x, hxU, hzB⟩
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxF,hxnot⟩, hzB⟩
  have hpairR : (R : Set ℕ).PairwiseDisjoint B := by
    intro x hx y hy hxy
    exact hforest.1 (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  have hcardR : (R.biUnion B).card = R.card*(2*q+1)^t := by
    rw [Finset.card_biUnion hpairR]
    calc
      _ = ∑ _x ∈ R, (2*q+1)^t := by
        apply Finset.sum_congr rfl
        intro x hx
        exact tree_card (hforest.2 x (Finset.mem_sdiff.mp hx).1)
      _ = R.card*(2*q+1)^t := by simp
  calc
    _ ≤ (R.biUnion B).card := Finset.card_le_card hsub
    _ = R.card*(2*q+1)^t := hcardR
    _ ≤ e*(2*q+1)^t := Nat.mul_le_mul_right _ hres


/-- Every finite subset of [1,N] admits a q-star forest of arbitrary prescribed
height, with the explicit Roth-extremal bound for its discarded vertices. -/
theorem finite_q_forest_packing (F : Finset ℕ) (N q t : ℕ)
    (hq : 1 ≤ q) (hF : F ⊆ Finset.Icc 1 N) :
    ∃ (R : Finset ℕ) (B : ℕ → Finset ℕ),
      qForest q t R B ∧ R.biUnion B ⊆ F ∧
      (F \ R.biUnion B).card ≤
        ((3*q-2) * Harmonic.extremal 3 N) *
          ∑ i ∈ Finset.range t, (2*q+1)^i := by
  induction t with
  | zero =>
      refine ⟨F, fun x => {x}, singleton_forest q F, ?_, ?_⟩
      · rw [singleton_forest_union]
      · simp
  | succ t ih =>
      obtain ⟨R, B, hforest, hsub, hloss⟩ := ih
      have hRF : R ⊆ F := (forest_roots_subset_leaves hforest).trans hsub
      obtain ⟨M, hM, hpair, _, _, hres, _⟩ :=
        one_step_star_packing R N q hq (hRF.trans hF)
      let C := chosenRoots R q M
      let T : ℕ → Finset ℕ := fun x => (chosenStar R q M x).biUnion B
      have hforest' : qForest q (t+1) C T := forest_lift hforest hM hpair
      have hUsub : M.biUnion id ⊆ R := by
        apply Finset.biUnion_subset.mpr
        intro S hS
        exact qStars_subset (hM hS)
      have hnewEq : C.biUnion T = (M.biUnion id).biUnion B :=
        forest_lift_union hM hpair B
      have hnewOld : C.biUnion T ⊆ R.biUnion B := by
        rw [hnewEq]
        intro x hx
        obtain ⟨r, hr, hxB⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨r, hUsub hr, hxB⟩
      have hstep : ((R.biUnion B) \ (C.biUnion T)).card ≤
          ((3*q-2)*Harmonic.extremal 3 N)*(2*q+1)^t :=
        forest_lift_loss hforest hM hpair hres
      have hdiff : F \ (C.biUnion T) ⊆
          (F \ R.biUnion B) ∪ ((R.biUnion B) \ (C.biUnion T)) := by
        intro x hx
        obtain ⟨hxF, hxnot⟩ := Finset.mem_sdiff.mp hx
        by_cases hxold : x ∈ R.biUnion B
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxold,hxnot⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxF,hxold⟩))
      refine ⟨C, T, hforest', hnewOld.trans hsub, ?_⟩
      calc
        _ ≤ ((F \ R.biUnion B) ∪ ((R.biUnion B) \ (C.biUnion T))).card :=
          Finset.card_le_card hdiff
        _ ≤ (F \ R.biUnion B).card + ((R.biUnion B) \ (C.biUnion T)).card :=
          Finset.card_union_le _ _
        _ ≤ ((3*q-2)*Harmonic.extremal 3 N) * ∑ i ∈ Finset.range t, (2*q+1)^i +
            ((3*q-2)*Harmonic.extremal 3 N)*(2*q+1)^t := Nat.add_le_add hloss hstep
        _ = ((3*q-2)*Harmonic.extremal 3 N) *
            ∑ i ∈ Finset.range (t+1), (2*q+1)^i := by
          rw [Finset.sum_range_succ]
          ring



/-- A finite set is exactly a forest's leaf set. -/
def forestEligible (F : Finset ℕ) (q t : ℕ) : Prop :=
  ∃ (R : Finset ℕ) (B : ℕ → Finset ℕ), qForest q t R B ∧ R.biUnion B = F

/-- Extremal size of a kAP-free q-star forest of depth t in [1,N]. -/
noncomputable def forestExtremal (k q t N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter (fun F : Finset ℕ =>
    ¬ standardAP (F : Set ℕ) k ∧ forestEligible F q t)).sup Finset.card

lemma forest_card_le_extremal (F : Finset ℕ) (k q t N : ℕ)
    (hF : F ⊆ Finset.Icc 1 N) (hfree : ¬ standardAP (F : Set ℕ) k)
    (hforest : forestEligible F q t) : F.card ≤ forestExtremal k q t N := by
  classical
  unfold forestExtremal
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF, hfree, hforest⟩

lemma forestExtremal_le_extremal (k q t N : ℕ) :
    forestExtremal k q t N ≤ Harmonic.extremal k N := by
  classical
  unfold forestExtremal
  apply Finset.sup_le
  intro F hF
  obtain ⟨hsub, hfree, _⟩ := Finset.mem_filter.mp hF
  exact Harmonic.card_le_extremal F k N (Finset.mem_powerset.mp hsub) hfree

/-- The ordinary kAP extremum and its forest-restricted analogue differ by
at most a geometric multiple of the 3AP extremum. -/
theorem extremal_le_forest_add_loss (k q t N : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    Harmonic.extremal k N ≤ forestExtremal k q t N +
      ((3*q-2)*Harmonic.extremal 3 N)*∑ i ∈ Finset.range t, (2*q+1)^i := by
  obtain ⟨F, hF, hfree, hcard⟩ := Harmonic.extremal_achieved k N hk
  obtain ⟨R, B, hforest, hsub, hloss⟩ := finite_q_forest_packing F N q t hq hF
  let U := R.biUnion B
  have hUfree : ¬ standardAP (U : Set ℕ) k := by
    rintro ⟨a, d, hd, hm⟩
    apply hfree
    exact ⟨a, d, hd, fun i hi => hsub (hm i hi)⟩
  have hUbound : U.card ≤ forestExtremal k q t N :=
    forest_card_le_extremal U k q t N (hsub.trans hF) hUfree ⟨R,B,hforest,rfl⟩
  change (R.biUnion B).card ≤ forestExtremal k q t N at hUbound
  have hpart := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- Forest extremal density at dyadic scale j, with scale-dependent parameters. -/
noncomputable def forestDensity (k : ℕ) (q t : ℕ → ℕ) (j : ℕ) : ℝ :=
  (forestExtremal k (q j) (t j) (2^j) : ℝ) / ((2^j : ℕ) : ℝ)

/-- Explicit normalized cost of the discarded tree layers. -/
noncomputable def forestError (q t : ℕ → ℕ) (j : ℕ) : ℝ :=
  ((((3*(q j)-2)*Harmonic.extremal 3 (2^j)) *
      ∑ i ∈ Finset.range (t j), (2*(q j)+1)^i : ℕ) : ℝ) /
        ((2^j : ℕ) : ℝ)

lemma forest_density_le (k : ℕ) (q t : ℕ → ℕ) (j : ℕ) :
    forestDensity k q t j ≤ Harmonic.extremalDensity k j := by
  unfold forestDensity Harmonic.extremalDensity
  apply div_le_div_of_nonneg_right
  · exact_mod_cast forestExtremal_le_extremal k (q j) (t j) (2^j)
  · positivity

lemma extremal_density_le_forest_add_error (k : ℕ) (q t : ℕ → ℕ) (j : ℕ)
    (hk : 1 ≤ k) (hq : 1 ≤ q j) :
    Harmonic.extremalDensity k j ≤ forestDensity k q t j + forestError q t j := by
  have hn := extremal_le_forest_add_loss k (q j) (t j) (2^j) hk hq
  have hr : (Harmonic.extremal k (2^j) : ℝ) ≤
      (forestExtremal k (q j) (t j) (2^j) : ℝ) +
      ((((3*(q j)-2)*Harmonic.extremal 3 (2^j)) *
        ∑ i ∈ Finset.range (t j), (2*(q j)+1)^i : ℕ) : ℝ) := by exact_mod_cast hn
  have hd := div_le_div_of_nonneg_right hr (show (0:ℝ) ≤ ((2^j : ℕ) : ℝ) by positivity)
  simpa [Harmonic.extremalDensity, forestDensity, forestError, add_div] using hd

/-- Conditional only on a summable explicit 3AP error, the forest-restricted
and ordinary extremal-density series converge simultaneously. -/
theorem forest_density_summable_iff (k : ℕ) (q t : ℕ → ℕ)
    (hk : 1 ≤ k) (hq : ∀ j, 1 ≤ q j) (he : Summable (forestError q t)) :
    Summable (forestDensity k q t) ↔ Summable (Harmonic.extremalDensity k) := by
  apply Erdos3HighDegree.summable_iff_of_summable_error
    (forestDensity k q t) (Harmonic.extremalDensity k) (forestError q t)
  · intro j
    unfold forestDensity
    positivity
  · intro j
    unfold Harmonic.extremalDensity
    positivity
  · exact forest_density_le k q t
  · intro j
    exact extremal_density_le_forest_add_error k q t j hk (hq j)
  · exact he

/-- The independently stated target proposition is equivalent to summability of the
forest-restricted extrema, once the explicit error has been independently
proved summable. This conditional theorem is not a proof of the conjecture. -/
theorem target_iff_forest_densities (q t : ℕ → ℕ) (hq : ∀ j, 1 ≤ q j)
    (he : Summable (forestError q t)) :
    Target ↔ ∀ k : ℕ, 3 ≤ k → Summable (forestDensity k q t) := by
  rw [target_iff_extremal_density]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hk
  exact (forest_density_summable_iff k q t (by omega) hq he).symm

/-! Link the explicit finite construction from the one-step module to the
recursive `qTree` predicate used in the iteration theorem. -/
open Erdos3ForestWitness

lemma starSet_pair (x d e : ℕ) : starSet x ({d,e} : Finset ℕ) = star2 x d e := by
  ext y
  simp [starSet, star2, or_comm, or_left_comm, or_assoc]

lemma witness_low (x : ℕ) (hx : x ∈ centers) : 5 ≤ x := by
  rw [centers_eq] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  omega

lemma witness_child_tree (x : ℕ) (hx : x ∈ centers) : qTree 2 1 x (star2 x 1 5) := by
  have hl : 5 ≤ x := witness_low x hx
  change ∃ D : Finset ℕ, D.card = 2 ∧ (∀ d ∈ D, 1 ≤ d ∧ d ≤ x) ∧
    ∃ B : ℕ → Finset ℕ,
      ((starSet x D : Finset ℕ) : Set ℕ).PairwiseDisjoint B ∧
      (∀ y ∈ starSet x D, qTree 2 0 y (B y)) ∧
      star2 x 1 5 = (starSet x D).biUnion B
  refine ⟨{1,5}, by decide, ?_, fun y => {y}, ?_, ?_, ?_⟩
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  · exact (singleton_forest 2 (starSet x {1,5})).1
  · intro y hy
    rfl
  · rw [singleton_forest_union, starSet_pair]

lemma witness_root_star : starSet 781 ({25,125} : Finset ℕ) = centers := by
  rw [starSet_pair]
  exact root_star

/-- A genuine depth-two binary-gap star tree whose 25 leaves contain no 4-AP. -/
theorem witness_4free_qTree : qTree 2 2 781 leaves ∧ ¬ standardAP (leaves : Set ℕ) 4 := by
  refine ⟨?_, leaves_four_free⟩
  change ∃ D : Finset ℕ, D.card = 2 ∧ (∀ d ∈ D, 1 ≤ d ∧ d ≤ 781) ∧
    ∃ B : ℕ → Finset ℕ,
      ((starSet 781 D : Finset ℕ) : Set ℕ).PairwiseDisjoint B ∧
      (∀ y ∈ starSet 781 D, qTree 2 1 y (B y)) ∧
      leaves = (starSet 781 D).biUnion B
  refine ⟨{25,125}, by decide, ?_, fun y => star2 y 1 5, ?_, ?_, ?_⟩
  · decide
  · rw [witness_root_star]
    exact children_pairwise_disjoint
  · rw [witness_root_star]
    exact witness_child_tree
  · rw [witness_root_star, leaves_are_exact_union]

#print axioms witness_4free_qTree
#print axioms forest_card
#print axioms finite_q_forest_packing
#print axioms extremal_le_forest_add_loss
#print axioms forest_density_summable_iff
#print axioms target_iff_forest_densities
end Erdos3ForestIteration
