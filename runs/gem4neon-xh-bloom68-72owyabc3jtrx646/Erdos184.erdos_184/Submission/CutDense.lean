import Submission.Basic

/-!
# Cut-Dense Subgraphs, CFS14 Partitioning, and Short Diameter After Deletion

Provides:
- `IsCutDense` and basic monotonicity / minimum-degree lemmas
- `keylong`: CFS14 Lemma 4.2 (splitting a non-cut-dense graph of large minimum degree)
- `lempartcutdense`: partitioning a graph of large minimum degree into cut-dense pieces
- `short_diameter_after_deletion`: short paths in a cut-dense piece after small vertex/edge deletion
-/

open SimpleGraph Finset

namespace Erdos184

section CutDenseDefs

/-- `G` is `d`-cut-dense on vertex subset `S` if for every subset `A ⊆ S`,
`cutEdges G A (S \ A) ≥ d * |A| * |S \ A|`. -/
def IsCutDense {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (d : ℝ) : Prop :=
  ∀ A ⊆ S, d * (A.card : ℝ) * ((S \ A).card : ℝ) ≤ (cutEdges G A (S \ A) : ℝ)

/-- Equivalence between `IsCutDense` and the bipartition formulation `S = A ⊔ B`. -/
lemma isCutDense_iff_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {d : ℝ} :
    IsCutDense G S d ↔
      ∀ A B : Finset V, A ⊆ S → B ⊆ S → Disjoint A B → A ∪ B = S →
        d * (A.card : ℝ) * (B.card : ℝ) ≤ (cutEdges G A B : ℝ) := by
  constructor
  · intro h A B hA _hB hdisj hAB
    have hB_eq : B = S \ A := by
      rw [← hAB, Finset.union_sdiff_cancel_left hdisj]
    rw [hB_eq]
    exact h A hA
  · intro h A hA
    exact h A (S \ A) hA Finset.sdiff_subset Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hA)

lemma IsCutDense.mono_d {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {d₁ d₂ : ℝ}
    (hd : d₁ ≤ d₂) (h : IsCutDense G S d₂) : IsCutDense G S d₁ := by
  intro A hA
  calc d₁ * (A.card : ℝ) * ((S \ A).card : ℝ)
      ≤ d₂ * (A.card : ℝ) * ((S \ A).card : ℝ) := by
        gcongr
    _ ≤ (cutEdges G A (S \ A) : ℝ) := h A hA

lemma IsCutDense.mono_graph {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} {S : Finset V} {d : ℝ}
    (hG : G₁ ≤ G₂) (h : IsCutDense G₁ S d) : IsCutDense G₂ S d := by
  intro A hA
  calc d * (A.card : ℝ) * ((S \ A).card : ℝ)
      ≤ (cutEdges G₁ A (S \ A) : ℝ) := h A hA
    _ ≤ (cutEdges G₂ A (S \ A) : ℝ) := Nat.cast_le.mpr (cutEdges_mono_graph hG A (S \ A))

lemma cutEdges_mono_left {V : Type*} [Fintype V] (G : SimpleGraph V)
    {A₁ A₂ B : Finset V} (h : A₁ ⊆ A₂) : cutEdges G A₁ B ≤ cutEdges G A₂ B := by
  classical
  unfold cutEdges
  exact Finset.sum_le_sum_of_subset h

lemma cutEdges_mono_right {V : Type*} [Fintype V] (G : SimpleGraph V)
    {A B₁ B₂ : Finset V} (h : B₁ ⊆ B₂) : cutEdges G A B₁ ≤ cutEdges G A B₂ := by
  rw [cutEdges_comm, cutEdges_comm G A B₂]
  exact cutEdges_mono_left G h

lemma cutEdges_empty_left {V : Type*} [Fintype V] (G : SimpleGraph V) (B : Finset V) :
    cutEdges G ∅ B = 0 := by
  classical
  unfold cutEdges
  simp

lemma cutEdges_empty_right {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    cutEdges G A ∅ = 0 := by
  rw [cutEdges_comm, cutEdges_empty_left]

open Classical in
lemma cutEdges_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) :
    cutEdges G A B = ∑ a ∈ A, (G.neighborFinset a ∩ B).card := by
  unfold cutEdges
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ext x
  simp

open Classical in
lemma cutEdges_singleton_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (B : Finset V) :
    cutEdges G {v} B = (G.neighborFinset v ∩ B).card := by
  rw [cutEdges_eq_sum]
  simp

lemma cutEdges_biUnion_left {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (s : Finset ι) (f : ι → Finset V) (B : Finset V)
    (hpd : Set.PairwiseDisjoint (s : Set ι) f) :
    cutEdges G (s.biUnion f) B = ∑ i ∈ s, cutEdges G (f i) B := by
  classical
  unfold cutEdges
  exact Finset.sum_biUnion hpd

lemma cutEdges_biUnion_right {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (A : Finset V) (s : Finset ι) (f : ι → Finset V)
    (hpd : Set.PairwiseDisjoint (s : Set ι) f) :
    cutEdges G A (s.biUnion f) = ∑ i ∈ s, cutEdges G A (f i) := by
  rw [cutEdges_comm, cutEdges_biUnion_left G s f A hpd]
  exact Finset.sum_congr rfl fun i _ => cutEdges_comm G (f i) A

open Classical in
lemma neighborFinset_inter_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) {A B : Finset V} (h : Disjoint A B) :
    (G.neighborFinset v ∩ (A ∪ B)).card =
      (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ B).card := by
  rw [Finset.inter_union_distrib_left]
  exact Finset.card_union_of_disjoint (h.mono Finset.inter_subset_right Finset.inter_subset_right)

open Classical in
lemma IsCutDense.min_deg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {d : ℝ}
    (h : IsCutDense G S d) {v : V} (hv : v ∈ S) :
    d * ((S.card : ℝ) - 1) ≤ ((G.neighborFinset v ∩ S).card : ℝ) := by
  have h1 := h {v} (Finset.singleton_subset_iff.mpr hv)
  have hcard_sdiff : ((S \ {v}).card : ℝ) = (S.card : ℝ) - 1 := by
    have hsub : (S \ {v}).card + ({v} : Finset V).card = S.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hv)
    rw [Finset.card_singleton] at hsub
    have hsubR : ((S \ {v}).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hsub
    linarith
  have hcut : cutEdges G {v} (S \ {v}) = (G.neighborFinset v ∩ S).card := by
    rw [cutEdges_singleton_left]
    congr 1
    ext w
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨hw, hwS, _⟩ => ⟨hw, hwS⟩, fun ⟨hw, hwS⟩ => ⟨hw, hwS, hw.ne'⟩⟩
  rw [Finset.card_singleton, Nat.cast_one, mul_one, hcard_sdiff, hcut] at h1
  exact h1

lemma IsCutDense.d_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {d : ℝ}
    (h : IsCutDense G S d) (hcard : 2 ≤ S.card) : d ≤ 1 := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hne
  have hmin := h.min_deg hv
  have hsub : G.neighborFinset v ∩ S ⊆ S.erase v := by
    intro w hw
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase] at hw ⊢
    exact ⟨hw.1.ne', hw.2⟩
  have hdeg_le : ((G.neighborFinset v ∩ S).card : ℝ) ≤ (S.card : ℝ) - 1 := by
    have h1 : (G.neighborFinset v ∩ S).card ≤ (S.erase v).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv] at h1
    have hpos : 1 ≤ S.card := by omega
    have h2 : ((G.neighborFinset v ∩ S).card : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    rwa [Nat.cast_sub hpos, Nat.cast_one] at h2
  have hS1 : (0 : ℝ) < (S.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hcard
    linarith
  nlinarith

end CutDenseDefs

section KeyLong

open Classical in
/-- One-sided estimate for `keylong`: given a sparse bipartition `S = V₁ ⊔ V₂` of a graph with
minimum degree `≥ c |S|`, swapping the low-degree vertices `X₁ ⊆ V₁` and `X₂ ⊆ V₂` yields
`U₁ = (V₁ \ X₁) ∪ X₂` of size `≥ c |S| / 4` and internal minimum degree `≥ (c - 5 d / c) |U₁|`. -/
private lemma keylong_side {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S V₁ V₂ : Finset V} {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hdc : d ≤ c / 3)
    (hdeg : ∀ v ∈ S, c * (S.card : ℝ) ≤ ((G.neighborFinset v ∩ S).card : ℝ))
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = S)
    (hV₁_pos : 0 < V₁.card) (hV₂_pos : 0 < V₂.card)
    (hcut : (cutEdges G V₁ V₂ : ℝ) < d * (V₁.card : ℝ) * (V₂.card : ℝ)) :
    let X₁ := V₁.filter (fun v => ((G.neighborFinset v ∩ V₁).card : ℝ) < c * (V₁.card : ℝ))
    let X₂ := V₂.filter (fun v => ((G.neighborFinset v ∩ V₂).card : ℝ) < c * (V₂.card : ℝ))
    let U₁ := (V₁ \ X₁) ∪ X₂
    (X₁.card : ℝ) < (d / c) * (V₁.card : ℝ) ∧
    (X₂.card : ℝ) < (d / c) * (V₂.card : ℝ) ∧
    c * (S.card : ℝ) / 4 ≤ (U₁.card : ℝ) ∧
    (∀ v ∈ U₁, (c - 5 * d / c) * (U₁.card : ℝ) ≤ ((G.neighborFinset v ∩ U₁).card : ℝ)) := by
  intro X₁ X₂ U₁
  have hS_card : (S.card : ℝ) = (V₁.card : ℝ) + (V₂.card : ℝ) := by
    have : S.card = V₁.card + V₂.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast this
  have hS_mul : c * (S.card : ℝ) = c * (V₁.card : ℝ) + c * (V₂.card : ℝ) := by
    rw [hS_card]; ring
  have hV₁_posR : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.mpr hV₁_pos
  have hV₂_posR : (0 : ℝ) < (V₂.card : ℝ) := Nat.cast_pos.mpr hV₂_pos
  have hS_posR : (0 : ℝ) < (S.card : ℝ) := by linarith
  have hV₁_sub : V₁ ⊆ S := by rw [← hunion]; exact Finset.subset_union_left
  have hV₂_sub : V₂ ⊆ S := by rw [← hunion]; exact Finset.subset_union_right
  have hX₁_sub : X₁ ⊆ V₁ := Finset.filter_subset _ _
  have hX₂_sub : X₂ ⊆ V₂ := Finset.filter_subset _ _
  -- Step 1: lower bound |V₁| > (c - d) |S|
  have hV₁_lb : (c - d) * (S.card : ℝ) < (V₁.card : ℝ) := by
    have hsum : (V₁.card : ℝ) * (c * (S.card : ℝ) - (V₁.card : ℝ)) ≤
        (cutEdges G V₁ V₂ : ℝ) := by
      have h1 : ∑ _v ∈ V₁, (c * (S.card : ℝ) - (V₁.card : ℝ)) ≤
          ∑ v ∈ V₁, ((G.neighborFinset v ∩ V₂).card : ℝ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hdv := hdeg v (hV₁_sub hv)
        have hsplit : (G.neighborFinset v ∩ S).card =
            (G.neighborFinset v ∩ V₁).card + (G.neighborFinset v ∩ V₂).card := by
          rw [← hunion]
          exact neighborFinset_inter_union G v hdisj
        have hle : ((G.neighborFinset v ∩ V₁).card : ℝ) ≤ (V₁.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
        have hsplitR : ((G.neighborFinset v ∩ S).card : ℝ) =
            ((G.neighborFinset v ∩ V₁).card : ℝ) + ((G.neighborFinset v ∩ V₂).card : ℝ) := by
          exact_mod_cast hsplit
        linarith
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcut_eq : (cutEdges G V₁ V₂ : ℝ) = ∑ v ∈ V₁, ((G.neighborFinset v ∩ V₂).card : ℝ) := by
        rw [cutEdges_eq_sum]
        push_cast
        rfl
      linarith
    have hV₂_le_S : (V₂.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hV₂_sub)
    have hmul : (V₁.card : ℝ) * (c * (S.card : ℝ) - (V₁.card : ℝ)) <
        d * (V₁.card : ℝ) * (S.card : ℝ) := by
      calc (V₁.card : ℝ) * (c * (S.card : ℝ) - (V₁.card : ℝ))
          ≤ (cutEdges G V₁ V₂ : ℝ) := hsum
        _ < d * (V₁.card : ℝ) * (V₂.card : ℝ) := hcut
        _ ≤ d * (V₁.card : ℝ) * (S.card : ℝ) := by gcongr
    nlinarith
  -- Step 2: upper bound |X₁| < (d / c) * |V₁| and |X₂| < (d / c) * |V₂|
  have hX₁_ub : (X₁.card : ℝ) < (d / c) * (V₁.card : ℝ) := by
    have hsum : (X₁.card : ℝ) * (c * (V₂.card : ℝ)) ≤ (cutEdges G V₁ V₂ : ℝ) := by
      have h1 : ∑ _v ∈ X₁, (c * (V₂.card : ℝ)) ≤
          ∑ v ∈ X₁, ((G.neighborFinset v ∩ V₂).card : ℝ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv₁ : v ∈ V₁ := hX₁_sub hv
        have hlt : ((G.neighborFinset v ∩ V₁).card : ℝ) < c * (V₁.card : ℝ) :=
          (Finset.mem_filter.mp hv).2
        have hdv := hdeg v (hV₁_sub hv₁)
        have hsplit : ((G.neighborFinset v ∩ S).card : ℝ) =
            ((G.neighborFinset v ∩ V₁).card : ℝ) + ((G.neighborFinset v ∩ V₂).card : ℝ) := by
          have := neighborFinset_inter_union G v hdisj
          rw [hunion] at this
          exact_mod_cast this
        linarith
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : ∑ v ∈ X₁, ((G.neighborFinset v ∩ V₂).card : ℝ) ≤
          ∑ v ∈ V₁, ((G.neighborFinset v ∩ V₂).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hX₁_sub fun _ _ _ => Nat.cast_nonneg _
      have hcut_eq : (cutEdges G V₁ V₂ : ℝ) = ∑ v ∈ V₁, ((G.neighborFinset v ∩ V₂).card : ℝ) := by
        rw [cutEdges_eq_sum]
        push_cast
        rfl
      linarith
    have hlt : (X₁.card : ℝ) * (c * (V₂.card : ℝ)) < d * (V₁.card : ℝ) * (V₂.card : ℝ) :=
      lt_of_le_of_lt hsum hcut
    have hlt2 : (X₁.card : ℝ) * c < d * (V₁.card : ℝ) := by nlinarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ hc]
    exact hlt2
  have hX₂_ub : (X₂.card : ℝ) < (d / c) * (V₂.card : ℝ) := by
    have hsum : (X₂.card : ℝ) * (c * (V₁.card : ℝ)) ≤ (cutEdges G V₂ V₁ : ℝ) := by
      have h1 : ∑ _v ∈ X₂, (c * (V₁.card : ℝ)) ≤
          ∑ v ∈ X₂, ((G.neighborFinset v ∩ V₁).card : ℝ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv₂ : v ∈ V₂ := hX₂_sub hv
        have hlt : ((G.neighborFinset v ∩ V₂).card : ℝ) < c * (V₂.card : ℝ) :=
          (Finset.mem_filter.mp hv).2
        have hdv := hdeg v (hV₂_sub hv₂)
        have hsplit : ((G.neighborFinset v ∩ S).card : ℝ) =
            ((G.neighborFinset v ∩ V₁).card : ℝ) + ((G.neighborFinset v ∩ V₂).card : ℝ) := by
          have := neighborFinset_inter_union G v hdisj
          rw [hunion] at this
          exact_mod_cast this
        linarith
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : ∑ v ∈ X₂, ((G.neighborFinset v ∩ V₁).card : ℝ) ≤
          ∑ v ∈ V₂, ((G.neighborFinset v ∩ V₁).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hX₂_sub fun _ _ _ => Nat.cast_nonneg _
      have hcut_eq : (cutEdges G V₂ V₁ : ℝ) = ∑ v ∈ V₂, ((G.neighborFinset v ∩ V₁).card : ℝ) := by
        rw [cutEdges_eq_sum]
        push_cast
        rfl
      linarith
    rw [cutEdges_comm G V₂ V₁] at hsum
    have hlt : (X₂.card : ℝ) * (c * (V₁.card : ℝ)) < d * (V₁.card : ℝ) * (V₂.card : ℝ) :=
      lt_of_le_of_lt hsum hcut
    have hlt2 : (X₂.card : ℝ) * c < d * (V₂.card : ℝ) := by nlinarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ hc]
    exact hlt2
  -- Step 3: card formula and size lower bound for U₁
  have hU₁_card : (U₁.card : ℝ) = (V₁.card : ℝ) - (X₁.card : ℝ) + (X₂.card : ℝ) := by
    have hdisjU : Disjoint (V₁ \ X₁) X₂ :=
      hdisj.mono Finset.sdiff_subset hX₂_sub
    have h1 : U₁.card = (V₁ \ X₁).card + X₂.card := Finset.card_union_of_disjoint hdisjU
    have h2 : (V₁ \ X₁).card + X₁.card = V₁.card := Finset.card_sdiff_add_card_eq_card hX₁_sub
    have h1R : (U₁.card : ℝ) = ((V₁ \ X₁).card : ℝ) + (X₂.card : ℝ) := by exact_mod_cast h1
    have h2R : ((V₁ \ X₁).card : ℝ) + (X₁.card : ℝ) = (V₁.card : ℝ) := by exact_mod_cast h2
    linarith
  have hdc_div : d / c ≤ 1 / 3 := by
    rw [div_le_iff₀ hc]
    linarith
  have hU₁_vs_V₁ : (2 / 3 : ℝ) * (V₁.card : ℝ) ≤ (U₁.card : ℝ) := by
    have hX₂_nn : (0 : ℝ) ≤ (X₂.card : ℝ) := Nat.cast_nonneg _
    have hX₁_le : (X₁.card : ℝ) ≤ (1 / 3 : ℝ) * (V₁.card : ℝ) := by
      calc (X₁.card : ℝ) ≤ (d / c) * (V₁.card : ℝ) := le_of_lt hX₁_ub
        _ ≤ (1 / 3 : ℝ) * (V₁.card : ℝ) := by gcongr
    linarith
  have hV₁_ge_S : (2 / 3 : ℝ) * c * (S.card : ℝ) ≤ (V₁.card : ℝ) := by
    have : (2 / 3 : ℝ) * c ≤ c - d := by linarith
    calc (2 / 3 : ℝ) * c * (S.card : ℝ) ≤ (c - d) * (S.card : ℝ) := by gcongr
      _ ≤ (V₁.card : ℝ) := le_of_lt hV₁_lb
  have hU₁_ge_S : (4 / 9 : ℝ) * c * (S.card : ℝ) ≤ (U₁.card : ℝ) := by
    nlinarith
  have hU₁_quarter : c * (S.card : ℝ) / 4 ≤ (U₁.card : ℝ) := by
    nlinarith
  -- Step 4: minimum degree inside U₁
  have hU₁_deg : ∀ v ∈ U₁,
      (c - 5 * d / c) * (U₁.card : ℝ) ≤ ((G.neighborFinset v ∩ U₁).card : ℝ) := by
    intro v hv
    have hdv_V₁ : c * (V₁.card : ℝ) ≤ ((G.neighborFinset v ∩ V₁).card : ℝ) := by
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · have hvV₁ : v ∈ V₁ := (Finset.mem_sdiff.mp hv1).1
        have hvnotX₁ : v ∉ X₁ := (Finset.mem_sdiff.mp hv1).2
        simp only [X₁, Finset.mem_filter, not_and, not_lt] at hvnotX₁
        exact hvnotX₁ hvV₁
      · have hvV₂ : v ∈ V₂ := hX₂_sub hv2
        have hlt : ((G.neighborFinset v ∩ V₂).card : ℝ) < c * (V₂.card : ℝ) :=
          (Finset.mem_filter.mp hv2).2
        have hdv := hdeg v (hV₂_sub hvV₂)
        have hsplit : ((G.neighborFinset v ∩ S).card : ℝ) =
            ((G.neighborFinset v ∩ V₁).card : ℝ) + ((G.neighborFinset v ∩ V₂).card : ℝ) := by
          have := neighborFinset_inter_union G v hdisj
          rw [hunion] at this
          exact_mod_cast this
        linarith
    have hV₁_sub_U₁X₁ : G.neighborFinset v ∩ V₁ ⊆ (G.neighborFinset v ∩ U₁) ∪ X₁ := by
      intro w hw
      simp only [Finset.mem_inter, Finset.mem_union] at hw ⊢
      by_cases hwX₁ : w ∈ X₁
      · exact Or.inr hwX₁
      · exact Or.inl ⟨hw.1, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw.2, hwX₁⟩)⟩
    have hcard_le : ((G.neighborFinset v ∩ V₁).card : ℝ) ≤
        ((G.neighborFinset v ∩ U₁).card : ℝ) + (X₁.card : ℝ) := by
      have h1 := Finset.card_le_card hV₁_sub_U₁X₁
      have h2 := Finset.card_union_le (G.neighborFinset v ∩ U₁) X₁
      exact_mod_cast le_trans h1 h2
    have hX₁_bound : (X₁.card : ℝ) ≤ (3 / 2 : ℝ) * (d / c) * (U₁.card : ℝ) := by
      have hdc_nn : (0 : ℝ) ≤ d / c := div_nonneg (le_of_lt hd) (le_of_lt hc)
      calc (X₁.card : ℝ) ≤ (d / c) * (V₁.card : ℝ) := le_of_lt hX₁_ub
        _ ≤ (d / c) * ((3 / 2 : ℝ) * (U₁.card : ℝ)) := by
            have : (V₁.card : ℝ) ≤ (3 / 2 : ℝ) * (U₁.card : ℝ) := by linarith
            gcongr
        _ = (3 / 2 : ℝ) * (d / c) * (U₁.card : ℝ) := by ring
    have hcX₂_bound : c * (X₂.card : ℝ) ≤ (9 / 4 : ℝ) * (d / c) * (U₁.card : ℝ) := by
      have hV₂_le_S : (V₂.card : ℝ) ≤ (S.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hV₂_sub)
      have h1 : c * (X₂.card : ℝ) ≤ d * (V₂.card : ℝ) := by
        calc c * (X₂.card : ℝ) ≤ c * ((d / c) * (V₂.card : ℝ)) := by gcongr
          _ = d * (V₂.card : ℝ) := by field_simp
      have h2 : d * (V₂.card : ℝ) ≤ d * (S.card : ℝ) := by gcongr
      have h3 : c * (S.card : ℝ) ≤ (9 / 4 : ℝ) * (U₁.card : ℝ) := by linarith
      have h4 : (d / c) * (c * (S.card : ℝ)) ≤ (d / c) * ((9 / 4 : ℝ) * (U₁.card : ℝ)) := by
        have hdc_nn : (0 : ℝ) ≤ d / c := div_nonneg (le_of_lt hd) (le_of_lt hc)
        gcongr
      have h5 : (d / c) * (c * (S.card : ℝ)) = d * (S.card : ℝ) := by
        field_simp
      linarith
    have hX₁_nn : (0 : ℝ) ≤ (X₁.card : ℝ) := Nat.cast_nonneg _
    have hU₁_nn : (0 : ℝ) ≤ (U₁.card : ℝ) := Nat.cast_nonneg _
    have hdc_nn : (0 : ℝ) ≤ d / c := div_nonneg (le_of_lt hd) (le_of_lt hc)
    have h5dc : (3 / 2 : ℝ) * (d / c) * (U₁.card : ℝ) + (9 / 4 : ℝ) * (d / c) * (U₁.card : ℝ) ≤
        (5 * d / c) * (U₁.card : ℝ) := by
      have : 5 * d / c = 5 * (d / c) := by ring
      rw [this]
      nlinarith
    have hV₁_eq : (V₁.card : ℝ) = (U₁.card : ℝ) + (X₁.card : ℝ) - (X₂.card : ℝ) := by linarith
    nlinarith
  exact ⟨hX₁_ub, hX₂_ub, hU₁_quarter, hU₁_deg⟩

open Classical in
/-- CFS14 Lemma 4.2: If `G[S]` has minimum degree at least `c |S|` and is not `d`-cut-dense
(with `0 < c`, `0 < d ≤ c / 3`), then `S` can be partitioned into `U₁ ⊔ (S \ U₁)` with both parts
of size at least `c |S| / 4`, at most `d |S|²` edges between them, and internal minimum degree
at least `(c - 5 d / c) |Uᵢ|` in each part. -/
theorem keylong {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hdc : d ≤ c / 3)
    (hdeg : ∀ v ∈ S, c * (S.card : ℝ) ≤ ((G.neighborFinset v ∩ S).card : ℝ))
    (hnot : ¬ IsCutDense G S d) :
    ∃ U₁ ⊆ S,
      c * (S.card : ℝ) / 4 ≤ (U₁.card : ℝ) ∧
      c * (S.card : ℝ) / 4 ≤ ((S \ U₁).card : ℝ) ∧
      (cutEdges G U₁ (S \ U₁) : ℝ) ≤ d * (S.card : ℝ) ^ 2 ∧
      (∀ v ∈ U₁, (c - 5 * d / c) * (U₁.card : ℝ) ≤ ((G.neighborFinset v ∩ U₁).card : ℝ)) ∧
      (∀ v ∈ S \ U₁,
        (c - 5 * d / c) * ((S \ U₁).card : ℝ) ≤ ((G.neighborFinset v ∩ (S \ U₁)).card : ℝ)) := by
  unfold IsCutDense at hnot
  push Not at hnot
  rcases hnot with ⟨V₁, hV₁_sub, hcut⟩
  set V₂ : Finset V := S \ V₁
  have hdisjV : Disjoint V₁ V₂ := Finset.disjoint_sdiff
  have hunionV : V₁ ∪ V₂ = S := Finset.union_sdiff_of_subset hV₁_sub
  have hV₁_pos : 0 < V₁.card := by
    by_contra h0
    have hcard0 : V₁.card = 0 := by omega
    rw [hcard0, Nat.cast_zero, mul_zero, zero_mul] at hcut
    linarith [Nat.cast_nonneg (α := ℝ) (cutEdges G V₁ V₂)]
  have hV₂_pos : 0 < V₂.card := by
    by_contra h0
    have hcard0 : V₂.card = 0 := by omega
    rw [hcard0, Nat.cast_zero, mul_zero] at hcut
    linarith [Nat.cast_nonneg (α := ℝ) (cutEdges G V₁ V₂)]
  let X₁ := V₁.filter (fun v => ((G.neighborFinset v ∩ V₁).card : ℝ) < c * (V₁.card : ℝ))
  let X₂ := V₂.filter (fun v => ((G.neighborFinset v ∩ V₂).card : ℝ) < c * (V₂.card : ℝ))
  let U₁ := (V₁ \ X₁) ∪ X₂
  let U₂ := (V₂ \ X₂) ∪ X₁
  have hX₁_sub : X₁ ⊆ V₁ := Finset.filter_subset _ _
  have hX₂_sub : X₂ ⊆ V₂ := Finset.filter_subset _ _
  have hside₁ := keylong_side hc hd hdc hdeg hdisjV hunionV hV₁_pos hV₂_pos hcut
  have hcut_sym : (cutEdges G V₂ V₁ : ℝ) < d * (V₂.card : ℝ) * (V₁.card : ℝ) := by
    rw [cutEdges_comm G V₂ V₁]
    linarith
  have hside₂ := keylong_side hc hd hdc hdeg hdisjV.symm (by rw [Finset.union_comm, hunionV])
    hV₂_pos hV₁_pos hcut_sym
  have hU₁_sub : U₁ ⊆ S := by
    refine Finset.union_subset ?_ ?_
    · exact Finset.Subset.trans Finset.sdiff_subset hV₁_sub
    · exact Finset.Subset.trans hX₂_sub Finset.sdiff_subset
  have hdisjU : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_union_right]
      exact ⟨hdisjV.mono Finset.sdiff_subset Finset.sdiff_subset, Finset.sdiff_disjoint⟩
    · rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_sdiff, hdisjV.symm.mono hX₂_sub hX₁_sub⟩
  have hunionU : U₁ ∪ U₂ = S := by
    rw [← hunionV]
    ext x
    simp only [U₁, U₂, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((⟨h1, _⟩ | h2) | (⟨h2, _⟩ | h1))
      · exact Or.inl h1
      · exact Or.inr (hX₂_sub h2)
      · exact Or.inr h2
      · exact Or.inl (hX₁_sub h1)
    · rintro (h1 | h2)
      · by_cases hx : x ∈ X₁
        · exact Or.inr (Or.inr hx)
        · exact Or.inl (Or.inl ⟨h1, hx⟩)
      · by_cases hx : x ∈ X₂
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (Or.inl ⟨h2, hx⟩)
  have hU₂_eq : S \ U₁ = U₂ := by
    rw [← hunionU, Finset.union_sdiff_cancel_left hdisjU]
  -- Bound cutEdges G U₁ U₂ ≤ d * |S|²
  have hcutU : (cutEdges G U₁ U₂ : ℝ) ≤ d * (S.card : ℝ) ^ 2 := by
    have hdisj1 : Disjoint (V₁ \ X₁) X₂ := hdisjV.mono Finset.sdiff_subset hX₂_sub
    have hdisj2 : Disjoint (V₂ \ X₂) X₁ := hdisjV.symm.mono Finset.sdiff_subset hX₁_sub
    have hexpand : cutEdges G U₁ U₂ =
        (cutEdges G (V₁ \ X₁) (V₂ \ X₂) + cutEdges G X₂ X₁) +
        cutEdges G (V₁ \ X₁) X₁ + cutEdges G X₂ (V₂ \ X₂) := by
      dsimp only [U₁, U₂]
      rw [cutEdges_union_left G hdisj1, cutEdges_union_right G hdisj2,
        cutEdges_union_right G hdisj2]
      omega
    have hpart1 : cutEdges G (V₁ \ X₁) (V₂ \ X₂) + cutEdges G X₂ X₁ ≤ cutEdges G V₁ V₂ := by
      rw [cutEdges_comm G X₂ X₁]
      calc cutEdges G (V₁ \ X₁) (V₂ \ X₂) + cutEdges G X₁ X₂
          ≤ cutEdges G (V₁ \ X₁) V₂ + cutEdges G X₁ V₂ :=
            add_le_add (cutEdges_mono_right G Finset.sdiff_subset)
              (cutEdges_mono_right G hX₂_sub)
        _ = cutEdges G ((V₁ \ X₁) ∪ X₁) V₂ := (cutEdges_union_left G Finset.sdiff_disjoint).symm
        _ = cutEdges G V₁ V₂ := by rw [Finset.sdiff_union_of_subset hX₁_sub]
    have hpart2 : (cutEdges G (V₁ \ X₁) X₁ : ℝ) ≤ d * (V₁.card : ℝ) ^ 2 := by
      have h1 : cutEdges G (V₁ \ X₁) X₁ ≤ cutEdges G X₁ V₁ := by
        rw [cutEdges_comm]
        exact cutEdges_mono_right G Finset.sdiff_subset
      have h2 : (cutEdges G X₁ V₁ : ℝ) ≤ (X₁.card : ℝ) * (c * (V₁.card : ℝ)) := by
        have hsum : ∑ v ∈ X₁, ((G.neighborFinset v ∩ V₁).card : ℝ) ≤
            ∑ _v ∈ X₁, (c * (V₁.card : ℝ)) :=
          Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        have hcut_eq : (cutEdges G X₁ V₁ : ℝ) =
            ∑ v ∈ X₁, ((G.neighborFinset v ∩ V₁).card : ℝ) := by
          rw [cutEdges_eq_sum]; push_cast; rfl
        linarith
      have hX₁_le : (X₁.card : ℝ) ≤ (d / c) * (V₁.card : ℝ) := le_of_lt hside₁.1
      have hcV₁_nn : (0 : ℝ) ≤ c * (V₁.card : ℝ) := by positivity
      calc (cutEdges G (V₁ \ X₁) X₁ : ℝ)
          ≤ (cutEdges G X₁ V₁ : ℝ) := Nat.cast_le.mpr h1
        _ ≤ (X₁.card : ℝ) * (c * (V₁.card : ℝ)) := h2
        _ ≤ ((d / c) * (V₁.card : ℝ)) * (c * (V₁.card : ℝ)) := by gcongr
        _ = d * (V₁.card : ℝ) ^ 2 := by field_simp
    have hpart3 : (cutEdges G X₂ (V₂ \ X₂) : ℝ) ≤ d * (V₂.card : ℝ) ^ 2 := by
      have h1 : cutEdges G X₂ (V₂ \ X₂) ≤ cutEdges G X₂ V₂ :=
        cutEdges_mono_right G Finset.sdiff_subset
      have h2 : (cutEdges G X₂ V₂ : ℝ) ≤ (X₂.card : ℝ) * (c * (V₂.card : ℝ)) := by
        have hsum : ∑ v ∈ X₂, ((G.neighborFinset v ∩ V₂).card : ℝ) ≤
            ∑ _v ∈ X₂, (c * (V₂.card : ℝ)) :=
          Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        have hcut_eq : (cutEdges G X₂ V₂ : ℝ) =
            ∑ v ∈ X₂, ((G.neighborFinset v ∩ V₂).card : ℝ) := by
          rw [cutEdges_eq_sum]; push_cast; rfl
        linarith
      have hX₂_le : (X₂.card : ℝ) ≤ (d / c) * (V₂.card : ℝ) := le_of_lt hside₁.2.1
      have hcV₂_nn : (0 : ℝ) ≤ c * (V₂.card : ℝ) := by positivity
      calc (cutEdges G X₂ (V₂ \ X₂) : ℝ)
          ≤ (cutEdges G X₂ V₂ : ℝ) := Nat.cast_le.mpr h1
        _ ≤ (X₂.card : ℝ) * (c * (V₂.card : ℝ)) := h2
        _ ≤ ((d / c) * (V₂.card : ℝ)) * (c * (V₂.card : ℝ)) := by gcongr
        _ = d * (V₂.card : ℝ) ^ 2 := by field_simp
    have hS_card : (S.card : ℝ) = (V₁.card : ℝ) + (V₂.card : ℝ) := by
      have : S.card = V₁.card + V₂.card := by
        rw [← hunionV, Finset.card_union_of_disjoint hdisjV]
      exact_mod_cast this
    have hexpandR : (cutEdges G U₁ U₂ : ℝ) =
        ((cutEdges G (V₁ \ X₁) (V₂ \ X₂) + cutEdges G X₂ X₁ : ℕ) : ℝ) +
        (cutEdges G (V₁ \ X₁) X₁ : ℝ) + (cutEdges G X₂ (V₂ \ X₂) : ℝ) := by
      exact_mod_cast hexpand
    have hpart1R : ((cutEdges G (V₁ \ X₁) (V₂ \ X₂) + cutEdges G X₂ X₁ : ℕ) : ℝ) ≤
        d * (V₁.card : ℝ) * (V₂.card : ℝ) :=
      le_trans (Nat.cast_le.mpr hpart1) (le_of_lt hcut)
    have hV₁_nn : (0 : ℝ) ≤ (V₁.card : ℝ) := Nat.cast_nonneg _
    have hV₂_nn : (0 : ℝ) ≤ (V₂.card : ℝ) := Nat.cast_nonneg _
    rw [hexpandR, hS_card]
    nlinarith
  refine ⟨U₁, hU₁_sub, hside₁.2.2.1, ?_, ?_, hside₁.2.2.2, ?_⟩
  · rw [hU₂_eq]; exact hside₂.2.2.1
  · rw [hU₂_eq]; exact hcutU
  · rw [hU₂_eq]; exact hside₂.2.2.2

end KeyLong

section LemPartCutDense

/-- Bernoulli's inequality: `1 - k * x ≤ (1 - x)^k` for `x ≤ 1`. -/
private lemma bernoulli_sub (k : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [pow_succ, Nat.cast_succ]
    have hkx : (0 : ℝ) ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- For any partition `parts` of `S` and any part `U ∈ parts`,
`2 * cutEdges G U (S \ U) ≤ ∑ B ∈ parts, cutEdges G B (S \ B)`. -/
private lemma two_mul_cutEdges_le_sum_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} {parts : Finset (Finset V)}
    (hpd : Set.PairwiseDisjoint (parts : Set (Finset V)) id)
    (hunion : parts.biUnion id = S) {U : Finset V} (hU : U ∈ parts) :
    2 * cutEdges G U (S \ U) ≤ ∑ B ∈ parts, cutEdges G B (S \ B) := by
  have hU_sub : U ⊆ S := by
    rw [← hunion]
    exact Finset.subset_biUnion_of_mem id hU
  have hsdiff_eq : S \ U = (parts.erase U).biUnion id := by
    rw [← hunion]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, id_eq, Finset.mem_erase]
    constructor
    · rintro ⟨⟨B, hB, hxB⟩, hxU⟩
      refine ⟨B, ⟨?_, hB⟩, hxB⟩
      rintro rfl
      exact hxU hxB
    · rintro ⟨B, ⟨hBU, hB⟩, hxB⟩
      refine ⟨⟨B, hB, hxB⟩, ?_⟩
      intro hxU
      exact Finset.disjoint_left.mp (hpd hB hU hBU) hxB hxU
  have hpd_erase : Set.PairwiseDisjoint ((parts.erase U : Finset (Finset V)) : Set (Finset V)) id :=
    hpd.subset (by intro B hB; exact Finset.mem_of_mem_erase hB)
  have hle : cutEdges G U (S \ U) ≤ ∑ B ∈ parts.erase U, cutEdges G B (S \ B) := by
    rw [hsdiff_eq, cutEdges_biUnion_right G U (parts.erase U) id hpd_erase]
    refine Finset.sum_le_sum fun B hB => ?_
    rw [cutEdges_comm]
    refine cutEdges_mono_right G ?_
    intro x hxU
    refine Finset.mem_sdiff.mpr ⟨hU_sub hxU, ?_⟩
    intro hxB
    exact Finset.disjoint_left.mp (hpd (Finset.mem_of_mem_erase hB) hU (Finset.ne_of_mem_erase hB))
      hxB hxU
  have hsum_split : ∑ B ∈ parts, cutEdges G B (S \ B) =
      cutEdges G U (S \ U) + ∑ B ∈ parts.erase U, cutEdges G B (S \ B) :=
    (Finset.add_sum_erase parts (fun B => cutEdges G B (S \ B)) hU).symm
  omega

/-- Splitting one part `W ∈ parts` into two nonempty disjoint parts `U₁ ⊔ U₂ = W` increments the
number of parts by `1` and increases `∑ B ∈ parts, cutEdges G B (S \ B)` by `2 * cutEdges G U₁ U₂`. -/
private lemma split_partition_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} {parts : Finset (Finset V)}
    (hne : ∀ B ∈ parts, B.Nonempty)
    (hpd : Set.PairwiseDisjoint (parts : Set (Finset V)) id)
    (hunion : parts.biUnion id = S)
    {W U₁ U₂ : Finset V} (hW : W ∈ parts)
    (hU₁_ne : U₁.Nonempty) (hU₂_ne : U₂.Nonempty)
    (hdisjU : Disjoint U₁ U₂) (hunionU : U₁ ∪ U₂ = W) :
    let parts' := insert U₁ (insert U₂ (parts.erase W))
    (∀ B ∈ parts', B.Nonempty) ∧
    Set.PairwiseDisjoint (parts' : Set (Finset V)) id ∧
    parts'.biUnion id = S ∧
    parts'.card = parts.card + 1 ∧
    ∑ B ∈ parts', cutEdges G B (S \ B) =
      (∑ B ∈ parts, cutEdges G B (S \ B)) + 2 * cutEdges G U₁ U₂ := by
  intro parts'
  have hU₁_sub_W : U₁ ⊆ W := by rw [← hunionU]; exact Finset.subset_union_left
  have hU₂_sub_W : U₂ ⊆ W := by rw [← hunionU]; exact Finset.subset_union_right
  have hW_sub_S : W ⊆ S := by rw [← hunion]; exact Finset.subset_biUnion_of_mem id hW
  have hU₁_ne_U₂ : U₁ ≠ U₂ := by
    intro h
    subst h
    obtain ⟨x, hx⟩ := hU₁_ne
    exact Finset.disjoint_left.mp hdisjU hx hx
  have hU₁_not_erase : U₁ ∉ parts.erase W := by
    intro h
    have hdisj := hpd (Finset.mem_of_mem_erase h) hW (Finset.ne_of_mem_erase h)
    obtain ⟨x, hx⟩ := hU₁_ne
    exact Finset.disjoint_left.mp hdisj hx (hU₁_sub_W hx)
  have hU₂_not_erase : U₂ ∉ parts.erase W := by
    intro h
    have hdisj := hpd (Finset.mem_of_mem_erase h) hW (Finset.ne_of_mem_erase h)
    obtain ⟨x, hx⟩ := hU₂_ne
    exact Finset.disjoint_left.mp hdisj hx (hU₂_sub_W hx)
  have hU₁_not_ins : U₁ ∉ insert U₂ (parts.erase W) := by
    rw [Finset.mem_insert]
    push Not
    exact ⟨hU₁_ne_U₂, hU₁_not_erase⟩
  have hne' : ∀ B ∈ parts', B.Nonempty := by
    intro B hB
    simp only [parts', Finset.mem_insert] at hB
    rcases hB with rfl | rfl | hB
    · exact hU₁_ne
    · exact hU₂_ne
    · exact hne B (Finset.mem_of_mem_erase hB)
  have hpd' : Set.PairwiseDisjoint (parts' : Set (Finset V)) id := by
    intro A hA B hB hAB
    simp only [parts', Finset.mem_coe, Finset.mem_insert] at hA hB
    rcases hA with rfl | rfl | hA <;> rcases hB with rfl | rfl | hB
    · exact (hAB rfl).elim
    · exact hdisjU
    · exact (hpd hW (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm).mono_left
        hU₁_sub_W
    · exact hdisjU.symm
    · exact (hAB rfl).elim
    · exact (hpd hW (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm).mono_left
        hU₂_sub_W
    · exact (hpd (Finset.mem_of_mem_erase hA) hW (Finset.ne_of_mem_erase hA)).mono_right hU₁_sub_W
    · exact (hpd (Finset.mem_of_mem_erase hA) hW (Finset.ne_of_mem_erase hA)).mono_right hU₂_sub_W
    · exact hpd (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB) hAB
  have hunion' : parts'.biUnion id = S := by
    rw [← hunion]
    dsimp only [parts']
    rw [Finset.biUnion_insert, Finset.biUnion_insert, id_eq, id_eq, ← Finset.union_assoc, hunionU]
    conv_rhs => rw [← Finset.insert_erase hW, Finset.biUnion_insert, id_eq]
  have hcard' : parts'.card = parts.card + 1 := by
    dsimp only [parts']
    rw [Finset.card_insert_of_notMem hU₁_not_ins, Finset.card_insert_of_notMem hU₂_not_erase,
      Finset.card_erase_of_mem hW]
    have hpos : 1 ≤ parts.card := Finset.one_le_card.mpr ⟨W, hW⟩
    omega
  have hsum' : ∑ B ∈ parts', cutEdges G B (S \ B) =
      (∑ B ∈ parts, cutEdges G B (S \ B)) + 2 * cutEdges G U₁ U₂ := by
    dsimp only [parts']
    rw [Finset.sum_insert hU₁_not_ins, Finset.sum_insert hU₂_not_erase]
    have hSU₁ : S \ U₁ = (S \ W) ∪ U₂ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxS, hxU₁⟩
        by_cases hxW : x ∈ W
        · rw [← hunionU, Finset.mem_union] at hxW
          exact Or.inr (hxW.resolve_left hxU₁)
        · exact Or.inl ⟨hxS, hxW⟩
      · rintro (⟨hxS, hxW⟩ | hxU₂)
        · exact ⟨hxS, fun hxU₁ => hxW (hU₁_sub_W hxU₁)⟩
        · exact ⟨hW_sub_S (hU₂_sub_W hxU₂), Finset.disjoint_right.mp hdisjU hxU₂⟩
    have hSU₂ : S \ U₂ = (S \ W) ∪ U₁ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxS, hxU₂⟩
        by_cases hxW : x ∈ W
        · rw [← hunionU, Finset.mem_union] at hxW
          exact Or.inr (hxW.resolve_right hxU₂)
        · exact Or.inl ⟨hxS, hxW⟩
      · rintro (⟨hxS, hxW⟩ | hxU₁)
        · exact ⟨hxS, fun hxU₂ => hxW (hU₂_sub_W hxU₂)⟩
        · exact ⟨hW_sub_S (hU₁_sub_W hxU₁), Finset.disjoint_left.mp hdisjU hxU₁⟩
    have hdisj_SW_U₂ : Disjoint (S \ W) U₂ := Finset.sdiff_disjoint.mono_right hU₂_sub_W
    have hdisj_SW_U₁ : Disjoint (S \ W) U₁ := Finset.sdiff_disjoint.mono_right hU₁_sub_W
    have h1 : cutEdges G U₁ (S \ U₁) = cutEdges G U₁ (S \ W) + cutEdges G U₁ U₂ := by
      rw [hSU₁, cutEdges_union_right G hdisj_SW_U₂]
    have h2 : cutEdges G U₂ (S \ U₂) = cutEdges G U₂ (S \ W) + cutEdges G U₂ U₁ := by
      rw [hSU₂, cutEdges_union_right G hdisj_SW_U₁]
    have h3 : cutEdges G U₁ (S \ W) + cutEdges G U₂ (S \ W) = cutEdges G W (S \ W) := by
      rw [← cutEdges_union_left G hdisjU, hunionU]
    have h4 : ∑ B ∈ parts, cutEdges G B (S \ B) =
        cutEdges G W (S \ W) + ∑ B ∈ parts.erase W, cutEdges G B (S \ B) :=
      (Finset.add_sum_erase parts (fun B => cutEdges G B (S \ B)) hW).symm
    rw [h1, h2, cutEdges_comm G U₂ U₁, h4]
    omega
  exact ⟨hne', hpd', hunion', hcard', hsum'⟩

open Classical in
/-- Invariant maintained during the iterative cut-dense partitioning in `lempartcutdense`. -/
private def ValidCutPart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (c d : ℝ) (parts : Finset (Finset V)) : Prop :=
  (∀ B ∈ parts, B.Nonempty) ∧
  Set.PairwiseDisjoint (parts : Set (Finset V)) id ∧
  parts.biUnion id = S ∧
  (∀ B ∈ parts, c * (S.card : ℝ) / 2 < (B.card : ℝ)) ∧
  (∀ B ∈ parts, ∀ v ∈ B,
    c * (1 - 20 * d / c ^ 2) ^ (parts.card - 1) * (B.card : ℝ) ≤
      ((G.neighborFinset v ∩ B).card : ℝ)) ∧
  ((∑ B ∈ parts, cutEdges G B (S \ B) : ℕ) : ℝ) ≤
    2 * ((parts.card : ℝ) - 1) * d * (S.card : ℝ) ^ 2

open Classical in
/-- Quantitative consequences of `ValidCutPart`: `1 ≤ #parts ≤ #S`, `#parts < 2 / c`,
and the decaying minimum-degree coefficient stays at least `c / 2`. -/
private lemma validCutPart_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : S.Nonempty)
    {c d : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 < d) (hdc : d ≤ c ^ 4 / 80)
    {parts : Finset (Finset V)} (hv : ValidCutPart G S c d parts) :
    1 ≤ parts.card ∧ parts.card ≤ S.card ∧ (parts.card : ℝ) < 2 / c ∧
    c / 2 ≤ c * (1 - 20 * d / c ^ 2) ^ (parts.card - 1) := by
  rcases hv with ⟨hne, hpd, hunion, hsize, _, _⟩
  have hS_posR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set x : ℝ := 20 * d / c ^ 2
  have hx_le_c4 : x ≤ c / 4 := by
    have hc2 : 0 < c ^ 2 := by positivity
    rw [show x = 20 * d / c ^ 2 from rfl, div_le_iff₀ hc2]
    have hc4_le : c ^ 4 ≤ c ^ 3 := by nlinarith [sq_nonneg c]
    nlinarith
  have hx1 : x ≤ 1 := by linarith
  have hparts_ne : parts.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.biUnion_empty] at hunion
    exact hS.ne_empty hunion.symm
  have hcard_ge1 : 1 ≤ parts.card := hparts_ne.card_pos
  have hsum_card : ∑ B ∈ parts, B.card = S.card := by
    rw [← hunion, Finset.card_biUnion hpd]
    rfl
  have hcard_le_S : parts.card ≤ S.card := by
    calc parts.card = ∑ _B ∈ parts, 1 := by simp
      _ ≤ ∑ B ∈ parts, B.card := Finset.sum_le_sum fun B hB => (hne B hB).card_pos
      _ = S.card := hsum_card
  have hcard_lt : (parts.card : ℝ) < 2 / c := by
    have hsum_lt : ∑ _B ∈ parts, (c * (S.card : ℝ) / 2) < ∑ B ∈ parts, (B.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hparts_ne fun B hB => hsize B hB
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have hsum_eqR : ∑ B ∈ parts, (B.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hsum_card
    rw [hsum_eqR] at hsum_lt
    rw [lt_div_iff₀ hc]
    nlinarith
  have hδ_ge : c / 2 ≤ c * (1 - x) ^ (parts.card - 1) := by
    have hbern := bernoulli_sub (parts.card - 1) hx1
    have hk_le : ((parts.card - 1 : ℕ) : ℝ) ≤ 2 / c := by
      rw [Nat.cast_sub hcard_ge1, Nat.cast_one]
      linarith
    have hkx : ((parts.card - 1 : ℕ) : ℝ) * x ≤ 1 / 2 := by
      have hx0 : 0 ≤ x := by positivity
      calc ((parts.card - 1 : ℕ) : ℝ) * x
          ≤ (2 / c) * (c / 4) := by gcongr
        _ = 1 / 2 := by field_simp; ring
    have hpow : (1 / 2 : ℝ) ≤ (1 - x) ^ (parts.card - 1) := by linarith
    nlinarith
  exact ⟨hcard_ge1, hcard_le_S, hcard_lt, hδ_ge⟩

open Classical in
/-- Single refinement step: splitting a non-`d`-cut-dense part `W ∈ parts` produces a new
`ValidCutPart` with `parts'.card = parts.card + 1`. -/
private lemma validCutPart_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : S.Nonempty)
    {c d : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 < d) (hdc : d ≤ c ^ 4 / 80)
    (hdeg : ∀ v ∈ S, c * (S.card : ℝ) ≤ ((G.neighborFinset v ∩ S).card : ℝ))
    {parts : Finset (Finset V)} (hv : ValidCutPart G S c d parts)
    {W : Finset V} (hW : W ∈ parts) (hW_not : ¬ IsCutDense G W d) :
    ∃ parts' : Finset (Finset V), ValidCutPart G S c d parts' ∧ parts'.card = parts.card + 1 := by
  obtain ⟨hcard_ge1, _, hcard_lt, hδ_ge⟩ := validCutPart_bounds hS hc hc1 hd hdc hv
  rcases hv with ⟨hne, hpd, hunion, hsize, hminDeg, hcross⟩
  have hS_posR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set x : ℝ := 20 * d / c ^ 2
  have hx0 : 0 ≤ x := by positivity
  set δ : ℝ := c * (1 - x) ^ (parts.card - 1)
  have hδ_pos : 0 < δ := by linarith
  have hd_le_δ3 : d ≤ δ / 3 := by
    have hc4_le_c : c ^ 4 ≤ c := by
      have h1 : c ^ 2 ≤ c := by nlinarith
      have h2 : c ^ 3 ≤ c ^ 2 := by nlinarith
      nlinarith
    linarith
  obtain ⟨U₁, hU₁_sub, hU₁_sz, hU₂_sz, hU_cut, hU₁_deg, hU₂_deg⟩ :=
    keylong hδ_pos hd hd_le_δ3 (hminDeg W hW) hW_not
  set U₂ : Finset V := W \ U₁
  have hW_posR : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (hne W hW).card_pos
  have hδW_pos : 0 < δ * (W.card : ℝ) := mul_pos hδ_pos hW_posR
  have hU₁_ne : U₁.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith))
  have hU₂_ne : U₂.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith))
  obtain ⟨hne', hpd', hunion', hcard', hsum'⟩ :=
    split_partition_props G hne hpd hunion hW hU₁_ne hU₂_ne Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hU₁_sub)
  set parts' := insert U₁ (insert U₂ (parts.erase W))
  -- Cross-edge bound for parts'
  have hcross' : ((∑ B ∈ parts', cutEdges G B (S \ B) : ℕ) : ℝ) ≤
      2 * ((parts'.card : ℝ) - 1) * d * (S.card : ℝ) ^ 2 := by
    have hW_sub_S : W ⊆ S := by rw [← hunion]; exact Finset.subset_biUnion_of_mem id hW
    have hW_le_S : (W.card : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hW_sub_S)
    have hcut_S : (cutEdges G U₁ U₂ : ℝ) ≤ d * (S.card : ℝ) ^ 2 := by
      calc (cutEdges G U₁ U₂ : ℝ) ≤ d * (W.card : ℝ) ^ 2 := hU_cut
        _ ≤ d * (S.card : ℝ) ^ 2 := by gcongr
    have hsum'R : ((∑ B ∈ parts', cutEdges G B (S \ B) : ℕ) : ℝ) =
        ((∑ B ∈ parts, cutEdges G B (S \ B) : ℕ) : ℝ) + 2 * (cutEdges G U₁ U₂ : ℝ) := by
      exact_mod_cast hsum'
    have hcard'R : (parts'.card : ℝ) = (parts.card : ℝ) + 1 := by exact_mod_cast hcard'
    rw [hsum'R, hcard'R]
    have hring : 2 * (((parts.card : ℝ) + 1) - 1) * d * (S.card : ℝ) ^ 2 =
        2 * ((parts.card : ℝ) - 1) * d * (S.card : ℝ) ^ 2 + 2 * (d * (S.card : ℝ) ^ 2) := by
      ring
    linarith
  -- Size lower bound > c |S| / 2 for any U ∈ parts' with |U| ≥ δ |W| / 4
  have hsize_new : ∀ U ∈ parts', δ * (W.card : ℝ) / 4 ≤ (U.card : ℝ) →
      c * (S.card : ℝ) / 2 < (U.card : ℝ) := by
    intro U hU_mem hU_lb
    by_contra hle_half
    push Not at hle_half
    have hU_sub_S : U ⊆ S := by
      rw [← hunion']
      exact Finset.subset_biUnion_of_mem id hU_mem
    have hcut_lb : (U.card : ℝ) * (c * (S.card : ℝ) / 2) ≤ (cutEdges G U (S \ U) : ℝ) := by
      have h1 : ∑ _v ∈ U, (c * (S.card : ℝ) / 2) ≤
          ∑ v ∈ U, ((G.neighborFinset v ∩ (S \ U)).card : ℝ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hdv := hdeg v (hU_sub_S hv)
        have hsplit : ((G.neighborFinset v ∩ S).card : ℝ) =
            ((G.neighborFinset v ∩ U).card : ℝ) +
            ((G.neighborFinset v ∩ (S \ U)).card : ℝ) := by
          have := neighborFinset_inter_union G v (Finset.disjoint_sdiff (s := U) (t := S))
          rw [Finset.union_sdiff_of_subset hU_sub_S] at this
          exact_mod_cast this
        have hdegU_le : ((G.neighborFinset v ∩ U).card : ℝ) ≤ (U.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
        linarith
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcut_eq : (cutEdges G U (S \ U) : ℝ) =
          ∑ v ∈ U, ((G.neighborFinset v ∩ (S \ U)).card : ℝ) := by
        rw [cutEdges_eq_sum]; push_cast; rfl
      linarith
    have hW_gt : c * (S.card : ℝ) / 2 < (W.card : ℝ) := hsize W hW
    have hcS2_pos : 0 < c * (S.card : ℝ) / 2 := by positivity
    have hU_gt : c ^ 2 / 16 * (S.card : ℝ) < (U.card : ℝ) := by
      have h1 : (c / 2) * (c * (S.card : ℝ) / 2) < δ * (W.card : ℝ) :=
        mul_lt_mul' hδ_ge hW_gt (le_of_lt hcS2_pos) (by positivity)
      have h2 : (c / 2) * (c * (S.card : ℝ) / 2) / 4 = c ^ 2 / 16 * (S.card : ℝ) := by ring
      linarith
    have hcut_gt : c ^ 3 / 32 * (S.card : ℝ) ^ 2 < (cutEdges G U (S \ U) : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hU_gt hcS2_pos
      have h2 : c ^ 2 / 16 * (S.card : ℝ) * (c * (S.card : ℝ) / 2) =
          c ^ 3 / 32 * (S.card : ℝ) ^ 2 := by ring
      linarith
    have htwo := two_mul_cutEdges_le_sum_partition G hpd' hunion' hU_mem
    have htwoR : 2 * (cutEdges G U (S \ U) : ℝ) ≤
        ((∑ B ∈ parts', cutEdges G B (S \ B) : ℕ) : ℝ) := by exact_mod_cast htwo
    have hcard'R : (parts'.card : ℝ) = (parts.card : ℝ) + 1 := by exact_mod_cast hcard'
    have hcut_ub : (cutEdges G U (S \ U) : ℝ) ≤ (parts.card : ℝ) * d * (S.card : ℝ) ^ 2 := by
      have hcross_eq : 2 * ((parts'.card : ℝ) - 1) * d * (S.card : ℝ) ^ 2 =
          2 * ((parts.card : ℝ) * d * (S.card : ℝ) ^ 2) := by
        rw [hcard'R]; ring
      linarith
    have hcut_ub2 : (parts.card : ℝ) * d * (S.card : ℝ) ^ 2 <
        c ^ 3 / 40 * (S.card : ℝ) ^ 2 := by
      have h1 : (parts.card : ℝ) * d < (2 / c) * (c ^ 4 / 80) := by
        have hparts_nn : (0 : ℝ) ≤ (parts.card : ℝ) := Nat.cast_nonneg _
        calc (parts.card : ℝ) * d
            ≤ (parts.card : ℝ) * (c ^ 4 / 80) := by gcongr
          _ < (2 / c) * (c ^ 4 / 80) := by gcongr
      have h2 : (2 / c) * (c ^ 4 / 80) = c ^ 3 / 40 := by field_simp; ring
      rw [h2] at h1
      have hS2 : 0 < (S.card : ℝ) ^ 2 := by positivity
      exact mul_lt_mul_of_pos_right h1 hS2
    have hdiff : c ^ 3 / 40 * (S.card : ℝ) ^ 2 < c ^ 3 / 32 * (S.card : ℝ) ^ 2 := by
      have hpos : 0 < c ^ 3 * (S.card : ℝ) ^ 2 := by positivity
      linarith
    linarith
  have hsize' : ∀ B ∈ parts', c * (S.card : ℝ) / 2 < (B.card : ℝ) := by
    intro B hB
    simp only [parts', Finset.mem_insert] at hB
    rcases hB with hB | hB | hB
    · rw [hB]; exact hsize_new U₁ (Finset.mem_insert_self _ _) hU₁_sz
    · rw [hB]; exact hsize_new U₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hU₂_sz
    · exact hsize B (Finset.mem_of_mem_erase hB)
  have hminDeg' : ∀ B ∈ parts', ∀ v ∈ B,
      c * (1 - x) ^ (parts'.card - 1) * (B.card : ℝ) ≤
        ((G.neighborFinset v ∩ B).card : ℝ) := by
    have hexp : parts'.card - 1 = (parts.card - 1) + 1 := by omega
    have hpow_step : c * (1 - x) ^ (parts'.card - 1) = δ * (1 - x) := by
      rw [hexp, pow_succ]
      dsimp only [δ]
      ring
    have hδ_step : δ * (1 - x) ≤ δ - 5 * d / δ := by
      have h1 : 5 * d / δ ≤ 10 * d / c := by
        rw [div_le_div_iff₀ hδ_pos hc]
        have hmul := mul_le_mul_of_nonneg_left hδ_ge (by positivity : (0 : ℝ) ≤ 10 * d)
        linarith
      have h2 : 10 * d / c ≤ δ * x := by
        have h3 : (c / 2) * (20 * d / c ^ 2) = 10 * d / c := by field_simp; ring
        rw [← h3]
        exact mul_le_mul_of_nonneg_right hδ_ge hx0
      linarith
    have hδ_mono : δ * (1 - x) ≤ δ := by
      have hδx : 0 ≤ δ * x := mul_nonneg (le_of_lt hδ_pos) hx0
      linarith
    intro B hB v hv
    rw [hpow_step]
    simp only [parts', Finset.mem_insert] at hB
    rcases hB with hB | hB | hB
    · rw [hB] at hv ⊢
      calc δ * (1 - x) * (U₁.card : ℝ)
          ≤ (δ - 5 * d / δ) * (U₁.card : ℝ) := by gcongr
        _ ≤ ((G.neighborFinset v ∩ U₁).card : ℝ) := hU₁_deg v hv
    · rw [hB] at hv ⊢
      calc δ * (1 - x) * (U₂.card : ℝ)
          ≤ (δ - 5 * d / δ) * (U₂.card : ℝ) := by gcongr
        _ ≤ ((G.neighborFinset v ∩ U₂).card : ℝ) := hU₂_deg v hv
    · calc δ * (1 - x) * (B.card : ℝ)
          ≤ δ * (B.card : ℝ) := by gcongr
        _ ≤ ((G.neighborFinset v ∩ B).card : ℝ) :=
            hminDeg B (Finset.mem_of_mem_erase hB) v hv
  exact ⟨parts', ⟨hne', hpd', hunion', hsize', hminDeg', hcross'⟩, hcard'⟩

open Classical in
/-- CFS14 partition into cut-dense pieces: If `G[S]` has minimum degree at least `c |S|`
(`0 < c ≤ 1`, `0 < d ≤ c⁴ / 80`, `S.Nonempty`), then `S` can be partitioned into fewer than
`2 / c` nonempty pieces, each of size `> c |S| / 2`, internal minimum degree `≥ (c / 2) |B|`,
and `d`-cut-dense in `G`. -/
theorem lempartcutdense {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : S.Nonempty)
    {c d : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 < d) (hdc : d ≤ c ^ 4 / 80)
    (hdeg : ∀ v ∈ S, c * (S.card : ℝ) ≤ ((G.neighborFinset v ∩ S).card : ℝ)) :
    ∃ parts : Finset (Finset V),
      (∀ B ∈ parts, B.Nonempty) ∧
      Set.PairwiseDisjoint (parts : Set (Finset V)) id ∧
      parts.biUnion id = S ∧
      (parts.card : ℝ) < 2 / c ∧
      (∀ B ∈ parts, c * (S.card : ℝ) / 2 < (B.card : ℝ)) ∧
      (∀ B ∈ parts, ∀ v ∈ B, (c / 2) * (B.card : ℝ) ≤ ((G.neighborFinset v ∩ B).card : ℝ)) ∧
      (∀ B ∈ parts, IsCutDense G B d) := by
  have hS_posR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  -- Induction on the remaining split budget `k ≥ S.card - parts.card`
  have hstep : ∀ k : ℕ, ∀ parts : Finset (Finset V),
      ValidCutPart G S c d parts → S.card - parts.card ≤ k →
      ∃ parts' : Finset (Finset V),
        ValidCutPart G S c d parts' ∧ ∀ B ∈ parts', IsCutDense G B d := by
    intro k
    induction k with
    | zero =>
      intro parts hv hle
      by_cases hall : ∀ B ∈ parts, IsCutDense G B d
      · exact ⟨parts, hv, hall⟩
      · exfalso
        push Not at hall
        rcases hall with ⟨W, hW, hW_not⟩
        obtain ⟨parts', hv', hcard'⟩ := validCutPart_split hS hc hc1 hd hdc hdeg hv hW hW_not
        obtain ⟨_, hcard'_le, _, _⟩ := validCutPart_bounds hS hc hc1 hd hdc hv'
        omega
    | succ k ih =>
      intro parts hv hle
      by_cases hall : ∀ B ∈ parts, IsCutDense G B d
      · exact ⟨parts, hv, hall⟩
      · push Not at hall
        rcases hall with ⟨W, hW, hW_not⟩
        obtain ⟨parts', hv', hcard'⟩ := validCutPart_split hS hc hc1 hd hdc hdeg hv hW hW_not
        obtain ⟨_, hcard'_le, _, _⟩ := validCutPart_bounds hS hc hc1 hd hdc hv'
        exact ih parts' hv' (by omega)
  have hv0 : ValidCutPart G S c d {S} := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB; rw [Finset.mem_singleton.mp hB]; exact hS
    · simp
    · simp
    · intro B hB
      rw [Finset.mem_singleton.mp hB]
      nlinarith
    · intro B hB v hv
      rw [Finset.mem_singleton.mp hB] at hv ⊢
      simp only [Finset.card_singleton, Nat.sub_self, pow_zero, mul_one]
      exact hdeg v hv
    · simp [cutEdges_empty_right]
  obtain ⟨parts, hv, hcd⟩ := hstep S.card {S} hv0 (by omega)
  obtain ⟨_, _, hcard_lt, hδ_ge⟩ := validCutPart_bounds hS hc hc1 hd hdc hv
  rcases hv with ⟨hne, hpd, hunion, hsize, hminDeg, _⟩
  refine ⟨parts, hne, hpd, hunion, hcard_lt, hsize, ?_, hcd⟩
  intro B hB v hv
  calc (c / 2) * (B.card : ℝ)
      ≤ c * (1 - 20 * d / c ^ 2) ^ (parts.card - 1) * (B.card : ℝ) := by gcongr
    _ ≤ ((G.neighborFinset v ∩ B).card : ℝ) := hminDeg B hB v hv

end LemPartCutDense

section ShortDiameter

/-- Appending a single vertex `b` adjacent to the last vertex of a chain yields a chain. -/
private lemma isChain_append_singleton {V : Type*} {R : V → V → Prop}
    {p : List V} {a b : V} (hp : p.IsChain R) (hlast : p.getLast? = some a) (hab : R a b) :
    (p ++ [b]).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hp, List.isChain_singleton b, ?_⟩
  intro x hx y hy
  rw [hlast, Option.mem_def, Option.some.injEq] at hx
  rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hx, ← hy]
  exact hab

/-- A prefix `p.take k` of a chain is a chain. -/
private lemma isChain_take {V : Type*} {R : V → V → Prop}
    {p : List V} (hp : p.IsChain R) (k : ℕ) : (p.take k).IsChain R := by
  have h : p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
  rw [h, List.isChain_append] at hp
  exact hp.1

/-- A suffix `p.drop k` of a chain is a chain. -/
private lemma isChain_drop {V : Type*} {R : V → V → Prop}
    {p : List V} (hp : p.IsChain R) (k : ℕ) : (p.drop k).IsChain R := by
  have h : p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
  rw [h, List.isChain_append] at hp
  exact hp.2.1

/-- `head?` of `p.drop k` for `k < p.length`. -/
private lemma head?_drop {V : Type*} {p : List V} {k : ℕ} (hk : k < p.length) :
    (p.drop k).head? = some p[k] := by
  rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hk]

/-- `getLast?` of `p.take (k + 1)` for `k < p.length`. -/
private lemma getLast?_take_succ {V : Type*} {p : List V} {k : ℕ} (hk : k < p.length) :
    (p.take (k + 1)).getLast? = some p[k] := by
  have hlen : (p.take (k + 1)).length = k + 1 := by simp [Nat.min_eq_left (by omega : k + 1 ≤ p.length)]
  have hne : p.take (k + 1) ≠ [] := by intro h; simp [h] at hlen
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  congr 1
  simp [List.getElem_take, hlen]

/-- `getLast?` of `p.drop k` equals `p.getLast?` when `k < p.length`. -/
private lemma getLast?_drop {V : Type*} {p : List V} {k : ℕ} (hk : k < p.length) :
    (p.drop k).getLast? = p.getLast? := by
  have hne : p.drop k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hp_ne : p ≠ [] := by intro h; simp [h] at hk
  rw [List.getLast?_eq_some_getLast hne, List.getLast?_eq_some_getLast hp_ne]
  congr 1
  rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
  congr 1
  simp only [List.length_drop]
  omega

/-- `head?` of `p.take k` equals `p.head?` when `0 < k`. -/
private lemma head?_take {V : Type*} {p : List V} {k : ℕ} (hk : 0 < k) :
    (p.take k).head? = p.head? := by
  cases p with
  | nil => simp
  | cons a t =>
    cases k with
    | zero => omega
    | succ k' => simp

/-- If a list is not `Nodup`, there exist indices `i < j < l.length` with `l[i] = l[j]`. -/
private lemma exists_lt_getElem_eq_of_not_nodup {V : Type*} {l : List V} (h : ¬ l.Nodup) :
    ∃ (i j : ℕ) (hij : i < j) (hj : j < l.length), l[i]'(by omega) = l[j]'hj := by
  rw [List.nodup_iff_injective_getElem] at h
  unfold Function.Injective at h
  push Not at h
  rcases h with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩
  have hne' : i ≠ j := fun hij => hne (Fin.ext hij)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact ⟨i, j, hlt, hj, heq⟩
  · exact ⟨j, i, hgt, hi, heq.symm⟩

open Classical in
/-- Short Diameter Lemma: If `G[B]` is `d`-cut-dense with minimum degree `≥ γ |B|`, and `G' ≤ G`
is obtained by deleting a small set of vertices `Z ⊆ B` and a small number of edges (with bounded
deleted degree on `B \ Z`), then any two vertices in `B \ Z` are joined by a simple path in
`G'[B \ Z]` of length at most `6 / γ + 1`. -/
theorem short_diameter_after_deletion {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} {B Z : Finset V} {d γ : ℝ}
    (hG' : G' ≤ G)
    (hd : 0 < d) (hγ : 0 < γ)
    (hcd : IsCutDense G B d)
    (hdeg : ∀ v ∈ B, γ * (B.card : ℝ) ≤ ((G.neighborFinset v ∩ B).card : ℝ))
    (hZ : Z ⊆ B)
    (hZ_card : (Z.card : ℝ) < d * γ / 32 * (B.card : ℝ))
    (hE_del : ((inducedSubgraph (G \ G') (B : Set V)).edgeFinset.card : ℝ) <
      d * γ ^ 2 / 64 * (B.card : ℝ) ^ 2)
    (hdeg_del : ∀ v ∈ B \ Z, (((G \ G').neighborFinset v ∩ B).card : ℝ) ≤
      γ / 4 * (B.card : ℝ)) :
    ∀ u ∈ B \ Z, ∀ v ∈ B \ Z,
      ∃ p : List V, p.Nodup ∧ p.IsChain G'.Adj ∧
        (∀ x ∈ p, x ∈ B \ Z) ∧
        p.head? = some u ∧ p.getLast? = some v ∧
        (p.length : ℝ) ≤ 6 / γ + 1 := by
  intro u hu v hv
  set B' : Finset V := B \ Z
  by_cases huv : u = v
  · subst huv
    refine ⟨[u], List.nodup_singleton u, List.isChain_singleton u, ?_, rfl, rfl, ?_⟩
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact hu
    · simp only [List.length_singleton, Nat.cast_one]
      have : (0 : ℝ) < 6 / γ := by positivity
      linarith
  -- Since u ≠ v and u, v ∈ B' ⊆ B, we have 2 ≤ B.card, hence d ≤ 1
  have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
  have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
  have hB_ge2 : 2 ≤ B.card := by
    have hsub : ({u, v} : Finset V) ⊆ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_pair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    have := Finset.card_le_card hsub
    omega
  have hB_posR : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_le1 : d ≤ 1 := hcd.d_le_one hB_ge2
  -- Step 1: Every w ∈ B' has > (γ / 2) |B| neighbors in B' under G'
  have hdeg_G' : ∀ w ∈ B', γ / 2 * (B.card : ℝ) < ((G'.neighborFinset w ∩ B').card : ℝ) := by
    intro w hw
    have hwB : w ∈ B := (Finset.mem_sdiff.mp hw).1
    have hsplit_G : (G.neighborFinset w ∩ B).card =
        (G'.neighborFinset w ∩ B).card + ((G \ G').neighborFinset w ∩ B).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, mem_neighborFinset, sdiff_adj]
        constructor
        · rintro ⟨hxG, hxB⟩
          by_cases hxG' : G'.Adj w x
          · exact Or.inl ⟨hxG', hxB⟩
          · exact Or.inr ⟨⟨hxG, hxG'⟩, hxB⟩
        · rintro (⟨hxG', hxB⟩ | ⟨⟨hxG, _⟩, hxB⟩)
          · exact ⟨hG' hxG', hxB⟩
          · exact ⟨hxG, hxB⟩
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_inter, mem_neighborFinset, sdiff_adj] at hx1 hx2
        exact hx2.1.2 hx1.1
    have hsplit_B : (G'.neighborFinset w ∩ B).card ≤
        (G'.neighborFinset w ∩ B').card + Z.card := by
      have hsub : G'.neighborFinset w ∩ B ⊆ (G'.neighborFinset w ∩ B') ∪ Z := by
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_union, B', Finset.mem_sdiff] at hx ⊢
        by_cases hxZ : x ∈ Z
        · exact Or.inr hxZ
        · exact Or.inl ⟨hx.1, hx.2, hxZ⟩
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hsplit_GR : ((G.neighborFinset w ∩ B).card : ℝ) =
        ((G'.neighborFinset w ∩ B).card : ℝ) + (((G \ G').neighborFinset w ∩ B).card : ℝ) := by
      exact_mod_cast hsplit_G
    have hsplit_BR : ((G'.neighborFinset w ∩ B).card : ℝ) ≤
        ((G'.neighborFinset w ∩ B').card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast hsplit_B
    have h1 := hdeg w hwB
    have h2 := hdeg_del w hw
    have h3 : (Z.card : ℝ) < γ / 32 * (B.card : ℝ) := by nlinarith
    linarith
  -- Step 2: Reachability in G'[B'] — prove there exists a path from u to v
  let ValidPath (p : List V) : Prop :=
    p.IsChain G'.Adj ∧ (∀ x ∈ p, x ∈ B') ∧ p.head? = some u ∧ p.getLast? = some v
  have hexists_path : ∃ p : List V, ValidPath p := by
    let Reach (x : V) : Prop :=
      ∃ p : List V, p.IsChain G'.Adj ∧ (∀ y ∈ p, y ∈ B') ∧
        p.head? = some u ∧ p.getLast? = some x
    set A : Finset V := B'.filter Reach
    have hA_sub_B' : A ⊆ B' := Finset.filter_subset _ _
    have hA_sub_B : A ⊆ B := Finset.Subset.trans hA_sub_B' Finset.sdiff_subset
    have huA : u ∈ A := by
      refine Finset.mem_filter.mpr ⟨hu, [u], List.isChain_singleton u, ?_, rfl, rfl⟩
      intro y hy
      rw [List.mem_singleton.mp hy]
      exact hu
    -- No G'-edge leaves A inside B'
    have hno_edge : ∀ a ∈ A, ∀ b ∈ B' \ A, ¬ G'.Adj a b := by
      intro a ha b hb hab
      obtain ⟨_, p, hp_chain, hp_mem, hp_head, hp_last⟩ := Finset.mem_filter.mp ha
      have hbB' : b ∈ B' := (Finset.mem_sdiff.mp hb).1
      have hbReach : Reach b := by
        refine ⟨p ++ [b], isChain_append_singleton hp_chain hp_last hab, ?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hp_mem y hy
          · rw [List.mem_singleton.mp hy]; exact hbB'
        · have hp_ne : p ≠ [] := by intro h; simp [h] at hp_head
          rw [List.head?_append_of_ne_nil p hp_ne, hp_head]
        · simp
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hbB', hbReach⟩)
    by_contra hno_path
    have hv_not_A : v ∉ A := by
      intro hvA
      exact hno_path (Finset.mem_filter.mp hvA).2
    have hv_sdiff : v ∈ B' \ A := Finset.mem_sdiff.mpr ⟨hv, hv_not_A⟩
    -- Lower bounds |A| > (γ / 2) |B| and |B' \ A| > (γ / 2) |B|
    have hA_gt : γ / 2 * (B.card : ℝ) < (A.card : ℝ) := by
      have hsub : G'.neighborFinset u ∩ B' ⊆ A := by
        intro w hw
        simp only [Finset.mem_inter, mem_neighborFinset] at hw
        by_contra hwA
        exact hno_edge u huA w (Finset.mem_sdiff.mpr ⟨hw.2, hwA⟩) hw.1
      have hle : ((G'.neighborFinset u ∩ B').card : ℝ) ≤ (A.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      linarith [hdeg_G' u hu]
    have hBsA_gt : γ / 2 * (B.card : ℝ) < ((B' \ A).card : ℝ) := by
      have hsub : G'.neighborFinset v ∩ B' ⊆ B' \ A := by
        intro w hw
        simp only [Finset.mem_inter, mem_neighborFinset] at hw
        refine Finset.mem_sdiff.mpr ⟨hw.2, ?_⟩
        intro hwA
        exact hno_edge w hwA v hv_sdiff hw.1.symm
      have hle : ((G'.neighborFinset v ∩ B').card : ℝ) ≤ ((B' \ A).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      linarith [hdeg_G' v hv]
    -- Compare cutEdges G A (B \ A) with cut-density lower bound
    have hBA_eq : B \ A = (B' \ A) ∪ Z := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, B']
      constructor
      · rintro ⟨hxB, hxA⟩
        by_cases hxZ : x ∈ Z
        · exact Or.inr hxZ
        · exact Or.inl ⟨⟨hxB, hxZ⟩, hxA⟩
      · rintro (⟨⟨hxB, _⟩, hxA⟩ | hxZ)
        · exact ⟨hxB, hxA⟩
        · exact ⟨hZ hxZ, fun hxA => (Finset.mem_sdiff.mp (hA_sub_B' hxA)).2 hxZ⟩
    have hdisj_BsA_Z : Disjoint (B' \ A) Z :=
      Finset.sdiff_disjoint.mono_left Finset.sdiff_subset
    have hBA_gt : γ / 2 * (B.card : ℝ) < ((B \ A).card : ℝ) := by
      have hle : (B' \ A).card ≤ (B \ A).card := by
        rw [hBA_eq]
        exact Finset.card_le_card Finset.subset_union_left
      have hleR : ((B' \ A).card : ℝ) ≤ ((B \ A).card : ℝ) := Nat.cast_le.mpr hle
      linarith
    have hcd_A := hcd A hA_sub_B
    have hA_posR : (0 : ℝ) < (A.card : ℝ) := by nlinarith
    have hdA_pos : 0 < d * (A.card : ℝ) := mul_pos hd hA_posR
    have hcut_lb : d * γ / 2 * (A.card : ℝ) * (B.card : ℝ) < (cutEdges G A (B \ A) : ℝ) := by
      have h1 : d * (A.card : ℝ) * (γ / 2 * (B.card : ℝ)) <
          d * (A.card : ℝ) * ((B \ A).card : ℝ) :=
        mul_lt_mul_of_pos_left hBA_gt hdA_pos
      linarith
    -- Upper bound cutEdges G A (B \ A) = cutEdges G A (B' \ A) + cutEdges G A Z
    have hcut_split : cutEdges G A (B \ A) = cutEdges G A (B' \ A) + cutEdges G A Z := by
      rw [hBA_eq, cutEdges_union_right G hdisj_BsA_Z]
    have hcut_AZ : (cutEdges G A Z : ℝ) < d * γ / 32 * (A.card : ℝ) * (B.card : ℝ) := by
      have h1 : (cutEdges G A Z : ℝ) ≤ (A.card : ℝ) * (Z.card : ℝ) := by
        exact_mod_cast cutEdges_le_mul G A Z
      have h2 : (A.card : ℝ) * (Z.card : ℝ) < (A.card : ℝ) * (d * γ / 32 * (B.card : ℝ)) := by
        nlinarith
      linarith
    have hcut_ABsA : (cutEdges G A (B' \ A) : ℝ) < d * γ / 32 * (A.card : ℝ) * (B.card : ℝ) := by
      have hcut_eq_del : cutEdges G A (B' \ A) = cutEdges (G \ G') A (B' \ A) := by
        unfold cutEdges
        refine Finset.sum_congr rfl fun a ha => ?_
        congr 1
        ext b
        simp only [Finset.mem_inter, mem_neighborFinset, sdiff_adj]
        exact ⟨fun ⟨hab, hb⟩ => ⟨⟨hab, hno_edge a ha b hb⟩, hb⟩, fun ⟨⟨hab, _⟩, hb⟩ => ⟨hab, hb⟩⟩
      set C : Finset V := B' \ A
      have hbip_eq : cutEdges (G \ G') A C =
          (bipSubgraph (G \ G') (A : Set V) (C : Set V)).edgeFinset.card :=
        cutEdges_eq_bipSubgraph_edgeFinset_card (G \ G')
          (Finset.disjoint_sdiff (s := A) (t := B'))
      have hbip_le_ind : bipSubgraph (G \ G') (A : Set V) (C : Set V) ≤
          inducedSubgraph (G \ G') (B : Set V) := by
        intro x y hxy
        rcases hxy with ⟨hadj, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
        · exact ⟨hA_sub_B hx, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1, hadj⟩
        · exact ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1, hA_sub_B hy, hadj⟩
      have hcard_le : (bipSubgraph (G \ G') (A : Set V) (C : Set V)).edgeFinset.card ≤
          (inducedSubgraph (G \ G') (B : Set V)).edgeFinset.card := by
        refine Finset.card_le_card fun e he => ?_
        rw [mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono hbip_le_ind he
      have hlt_del : (cutEdges G A C : ℝ) < d * γ ^ 2 / 64 * (B.card : ℝ) ^ 2 := by
        rw [hcut_eq_del, hbip_eq]
        exact lt_of_le_of_lt (Nat.cast_le.mpr hcard_le) hE_del
      have hcmp : d * γ ^ 2 / 64 * (B.card : ℝ) ^ 2 <
          d * γ / 32 * (A.card : ℝ) * (B.card : ℝ) := by
        have hpos : 0 < d * γ / 32 * (B.card : ℝ) := by positivity
        nlinarith
      linarith
    have hcut_splitR : (cutEdges G A (B \ A) : ℝ) =
        (cutEdges G A (B' \ A) : ℝ) + (cutEdges G A Z : ℝ) := by exact_mod_cast hcut_split
    have hpos_dγAB : 0 < d * γ * (A.card : ℝ) * (B.card : ℝ) := by positivity
    linarith
  -- Step 3: Choose a shortest valid path p from u to v
  have hexists_len : ∃ n : ℕ, ∃ p : List V, ValidPath p ∧ p.length = n := by
    rcases hexists_path with ⟨p, hp⟩
    exact ⟨p.length, p, hp, rfl⟩
  let n₀ := Nat.find hexists_len
  obtain ⟨p, hp, hp_len⟩ := Nat.find_spec hexists_len
  have hmin : ∀ q : List V, ValidPath q → p.length ≤ q.length := by
    intro q hq
    rw [hp_len]
    exact Nat.find_min' hexists_len ⟨q, hq, rfl⟩
  rcases hp with ⟨hp_chain, hp_mem, hp_head, hp_last⟩
  have hp_pos : 0 < p.length := by
    cases p with
    | nil => simp at hp_head
    | cons _ _ => simp
  -- Step 4a: Shortest path is Nodup
  have hp_nodup : p.Nodup := by
    by_contra hnot
    obtain ⟨i, j, hij, hj, heq⟩ := exists_lt_getElem_eq_of_not_nodup hnot
    let q := p.take i ++ p.drop j
    have hq_valid : ValidPath q := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases i with
        | zero =>
          simpa [q] using isChain_drop hp_chain j
        | succ i' =>
          rw [List.isChain_append]
          refine ⟨isChain_take hp_chain (i' + 1), isChain_drop hp_chain j, ?_⟩
          intro x hx y hy
          rw [getLast?_take_succ (by omega : i' < p.length), Option.mem_def, Option.some.injEq] at hx
          rw [head?_drop hj, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, ← hy, ← heq]
          exact (List.isChain_iff_getElem.mp hp_chain) i' (by omega)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hp_mem x (List.mem_of_mem_take hx)
        · exact hp_mem x (List.mem_of_mem_drop hx)
      · cases i with
        | zero =>
          simp only [q, List.take_zero, List.nil_append, head?_drop hj, ← heq]
          rw [← hp_head, List.head?_eq_getElem?, List.getElem?_eq_getElem hp_pos]
        | succ i' =>
          have hne_take : p.take (i' + 1) ≠ [] := by
            intro h
            have := congrArg List.length h
            simp [Nat.min_eq_left (by omega : i' + 1 ≤ p.length)] at this
          rw [List.head?_append_of_ne_nil _ hne_take, head?_take (by omega), hp_head]
      · have hne_drop : p.drop j ≠ [] := by
          intro h
          have := congrArg List.length h
          simp at this
          omega
        rw [List.getLast?_append_of_ne_nil _ hne_drop, getLast?_drop hj, hp_last]
    have hq_len : q.length < p.length := by
      simp only [q, List.length_append, List.length_take, List.length_drop]
      omega
    have := hmin q hq_valid
    omega
  -- Step 4b: 2-step shortcut lemma — if p[i] and p[j] share a neighbor w ∈ B', then j ≤ i + 2
  have hshortcut : ∀ (i j : ℕ) (hij : i < j) (hj : j < p.length),
      ∀ w ∈ B', G'.Adj (p[i]'(by omega)) w → G'.Adj w (p[j]'hj) → j ≤ i + 2 := by
    intro i j hij hj w hwB' hiw hwj
    let q := p.take (i + 1) ++ (w :: p.drop j)
    have hq_valid : ValidPath q := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.isChain_append]
        refine ⟨isChain_take hp_chain (i + 1), ?_, ?_⟩
        · rw [List.isChain_cons]
          refine ⟨?_, isChain_drop hp_chain j⟩
          intro y hy
          rw [head?_drop hj, Option.mem_def, Option.some.injEq] at hy
          rw [← hy]
          exact hwj
        · intro x hx y hy
          rw [getLast?_take_succ (by omega : i < p.length), Option.mem_def, Option.some.injEq] at hx
          rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, ← hy]
          exact hiw
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hp_mem x (List.mem_of_mem_take hx)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hwB'
          · exact hp_mem x (List.mem_of_mem_drop hx)
      · have hne_take : p.take (i + 1) ≠ [] := by
          intro h
          have := congrArg List.length h
          simp [Nat.min_eq_left (by omega : i + 1 ≤ p.length)] at this
        rw [List.head?_append_of_ne_nil _ hne_take, head?_take (by omega), hp_head]
      · have hne_drop : p.drop j ≠ [] := by
          intro h
          have := congrArg List.length h
          simp at this
          omega
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w _),
          List.getLast?_cons_of_ne_nil hne_drop, getLast?_drop hj, hp_last]
    have hq_len : q.length = i + 2 + (p.length - j) := by
      simp only [q, List.length_append, List.length_cons, List.length_take, List.length_drop]
      omega
    have := hmin q hq_valid
    omega
  -- Step 4c: Disjoint neighborhoods of p[0], p[3], ..., p[3*(t-1)] bound p.length
  let t : ℕ := (p.length + 2) / 3
  have ht_pos : 0 < t := by omega
  have hlen_le_3t : p.length ≤ 3 * t := by omega
  let N : ℕ → Finset V := fun k =>
    if hk : 3 * k < p.length then G'.neighborFinset (p[3 * k]'hk) ∩ B' else ∅
  have hpd_N : Set.PairwiseDisjoint ((Finset.range t : Finset ℕ) : Set ℕ) N := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hk₁' : 3 * k₁ < p.length := by omega
    have hk₂' : 3 * k₂ < p.length := by omega
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [N, dif_pos hk₁', dif_pos hk₂', Finset.mem_inter, mem_neighborFinset] at hw₁ hw₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hshortcut (3 * k₁) (3 * k₂) (by omega) hk₂' w hw₁.2 hw₁.1 hw₂.1.symm
      omega
    · have := hshortcut (3 * k₂) (3 * k₁) (by omega) hk₁' w hw₂.2 hw₂.1 hw₁.1.symm
      omega
  have hbiUnion_sub : (Finset.range t).biUnion N ⊆ B := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨k, _, hwk⟩
    dsimp only [N] at hwk
    split_ifs at hwk with hk
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwk).2).1
    · exact (Finset.notMem_empty w hwk).elim
  have hsum_le_B : ∑ k ∈ Finset.range t, (N k).card ≤ B.card := by
    rw [← Finset.card_biUnion hpd_N]
    exact Finset.card_le_card hbiUnion_sub
  have hsum_gt : (t : ℝ) * (γ / 2 * (B.card : ℝ)) < ∑ k ∈ Finset.range t, ((N k).card : ℝ) := by
    have h1 : ∑ _k ∈ Finset.range t, (γ / 2 * (B.card : ℝ)) <
        ∑ k ∈ Finset.range t, ((N k).card : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun k hk => ?_
      have hk' : 3 * k < p.length := by rw [Finset.mem_range] at hk; omega
      simp only [N, dif_pos hk']
      exact hdeg_G' (p[3 * k]'hk') (hp_mem _ (List.getElem_mem hk'))
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have hsum_le_BR : ∑ k ∈ Finset.range t, ((N k).card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast hsum_le_B
  have ht_lt : (t : ℝ) < 2 / γ := by
    rw [lt_div_iff₀ hγ]
    nlinarith
  have hp_len_bound : (p.length : ℝ) ≤ 6 / γ + 1 := by
    have h1 : (p.length : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast hlen_le_3t
    have h2 : 3 * (t : ℝ) < 3 * (2 / γ) := by linarith
    have h3 : 3 * (2 / γ) = 6 / γ := by ring
    linarith
  exact ⟨p, hp_nodup, hp_chain, hp_mem, hp_head, hp_last, hp_len_bound⟩

end ShortDiameter

end Erdos184
