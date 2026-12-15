import Submission.Razborov43

/-!
# Erdős Problem 128 — Regime III Graph Decomposition and `m`-Part Weights
-/

set_option linter.style.openClassical false

open scoped BigOperators Classical

namespace Erdos128

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-
## Part 1: General `m`-Part Weight Function (`finsetPartWeight`)
-/

omit [Fintype V] in
/-- General `m`-part weight function assigning weight `w i` to vertices in `X i`. -/
def finsetPartWeight {m : ℕ} (X : Fin m → Finset V) (w : Fin m → ℝ) (v : V) : ℝ :=
  ∑ i : Fin m, w i * (if v ∈ X i then 1 else 0)

omit [Fintype V] in
theorem finsetPartWeight_nonneg {m : ℕ} {X : Fin m → Finset V} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (v : V) :
    0 ≤ finsetPartWeight X w v := by
  unfold finsetPartWeight
  refine Finset.sum_nonneg fun i _ => ?_
  refine mul_nonneg (hw i) ?_
  split_ifs <;> norm_num

omit [Fintype V] in
theorem finsetPartWeight_le_one {m : ℕ} {X : Fin m → Finset V} {w : Fin m → ℝ}
    (hdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hw : ∀ i, w i ≤ 1) (v : V) :
    finsetPartWeight X w v ≤ 1 := by
  unfold finsetPartWeight
  by_cases hex : ∃ i : Fin m, v ∈ X i
  · obtain ⟨i₀, hi₀⟩ := hex
    have h_eq :
        (∑ i : Fin m, w i * (if v ∈ X i then (1 : ℝ) else 0)) =
          w i₀ * (if v ∈ X i₀ then 1 else 0) := by
      refine Finset.sum_eq_single i₀ (fun j _ hj => ?_) (fun h_abs => absurd (Finset.mem_univ i₀) h_abs)
      have hvj : v ∉ X j := Finset.disjoint_right.mp (hdisj hj) hi₀
      simp [hvj]
    rw [h_eq]
    simp only [hi₀, ↓reduceIte, mul_one]
    exact hw i₀
  · push Not at hex
    have h_zero : (∑ i : Fin m, w i * (if v ∈ X i then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hex i]
    rw [h_zero]
    norm_num

theorem sum_finsetPartWeight {m : ℕ} (X : Fin m → Finset V) (w : Fin m → ℝ) :
    (∑ v : V, finsetPartWeight X w v) = ∑ i : Fin m, w i * ((X i).card : ℝ) := by
  unfold finsetPartWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem twoQuadWeight_finsetPartWeight {m : ℕ} (X : Fin m → Finset V) (w : Fin m → ℝ) :
    twoQuadWeight G (finsetPartWeight X w) =
      ∑ i : Fin m, ∑ j : Fin m, w i * w j * (natCrossEdges G (X i) (X j) : ℝ) := by
  rw [twoQuadWeight]
  have hpt : ∀ u v : V,
      (if G.Adj u v then finsetPartWeight X w u * finsetPartWeight X w v else 0) =
      ∑ i : Fin m, ∑ j : Fin m,
        if G.Adj u v then (if u ∈ X i then w i else 0) * (if v ∈ X j then w j else 0) else 0 := by
    intro u v
    unfold finsetPartWeight
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    · simp [huv]
  have hswap1 : ∀ u : V,
      (∑ v : V, ∑ i : Fin m, ∑ j : Fin m,
        if G.Adj u v then (if u ∈ X i then w i else 0) * (if v ∈ X j then w j else 0) else 0) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ v : V,
        if G.Adj u v then (if u ∈ X i then w i else 0) * (if v ∈ X j then w j else 0) else 0 := by
    intro u
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp_rw [hpt, hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact sum_adj_ite_mul_ite G (X i) (X j) (w i) (w j)

theorem exists_sparse_half_of_finsetPartWeight {m : ℕ}
    (X : Fin m → Finset V) (w : Fin m → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hsum : (Fintype.card V : ℝ) ≤ 2 * ∑ i : Fin m, w i * ((X i).card : ℝ))
    (hQ : 25 * (∑ i : Fin m, ∑ j : Fin m, w i * w j * (natCrossEdges G (X i) (X j) : ℝ)) ≤
      (Fintype.card V : ℝ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  refine exists_sparse_half_of_twoQuadWeight G (finsetPartWeight X w)
    (finsetPartWeight_nonneg hw0) (finsetPartWeight_le_one hdisj hw1) ?_ ?_
  · rw [sum_finsetPartWeight]
    exact hsum
  · rw [twoQuadWeight_finsetPartWeight]
    exact hQ

/-
## Part 2: B-C-D Partition (`highDegSet` and `lowDegSet`)
-/

/-- For `B : Finset V`, the set of vertices outside `B` having at most `|B| / 2` neighbors in `B`. -/
def lowDegSet (B : Finset V) : Finset V :=
  Finset.univ \ (B ∪ highDegSet G B)

theorem disjoint_highDegSet (B : Finset V) :
    Disjoint B (highDegSet G B) := by
  rw [highDegSet, Finset.disjoint_right]
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact hu.1

theorem disjoint_lowDegSet_left (B : Finset V) :
    Disjoint B (lowDegSet G B) := by
  rw [lowDegSet]
  exact Finset.disjoint_sdiff.mono_left Finset.subset_union_left

theorem disjoint_lowDegSet_right (B : Finset V) :
    Disjoint (highDegSet G B) (lowDegSet G B) := by
  rw [lowDegSet]
  exact Finset.disjoint_sdiff.mono_left Finset.subset_union_right

theorem union_highDegSet_lowDegSet (B : Finset V) :
    B ∪ highDegSet G B ∪ lowDegSet G B = Finset.univ := by
  rw [lowDegSet]
  exact Finset.union_sdiff_of_subset (Finset.subset_univ _)

theorem card_add_card_highDegSet_add_card_lowDegSet (B : Finset V) :
    B.card + (highDegSet G B).card + (lowDegSet G B).card = Fintype.card V := by
  have hdisj1 : Disjoint B (highDegSet G B) := disjoint_highDegSet G B
  have hdisj2 : Disjoint (B ∪ highDegSet G B) (lowDegSet G B) := by
    rw [lowDegSet]
    exact Finset.disjoint_sdiff
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
    union_highDegSet_lowDegSet G B, Finset.card_univ]

theorem two_mul_deg_le_of_mem_lowDegSet {B : Finset V} {u : V} (hu : u ∈ lowDegSet G B) :
    2 * (G.neighborFinset u ∩ B).card ≤ B.card := by
  simp only [lowDegSet, highDegSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
    Finset.mem_filter, true_and, not_or, not_and, not_lt] at hu
  exact hu.2 hu.1

theorem two_mul_natCrossEdges_lowDegSet_le (B : Finset V) :
    2 * natCrossEdges G B (lowDegSet G B) ≤ B.card * (lowDegSet G B).card :=
  two_mul_natCrossEdges_le_of_deg_le G B (lowDegSet G B)
    (fun _ hu => two_mul_deg_le_of_mem_lowDegSet G hu)

theorem natCrossEdges_highDegSet_add_lowDegSet_le (hG : G.CliqueFree 3)
    {A B : Finset V} (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hB_indep : IsIndepFinset G B) :
    natCrossEdges G B (highDegSet G B) + natCrossEdges G B (lowDegSet G B) ≤
      B.card * A.card := by
  rw [← natCrossEdges_union_right G (disjoint_lowDegSet_right G B),
    natCrossEdges_eq_sum_card_neighborFinset]
  have h_nb_eq : ∀ b ∈ B,
      G.neighborFinset b ∩ (highDegSet G B ∪ lowDegSet G B) = G.neighborFinset b := by
    intro b hb
    rw [Finset.inter_eq_left]
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    have hv_not_B : v ∉ B := fun hvB => hB_indep b hb v hvB hv
    have hv_univ : v ∈ B ∪ highDegSet G B ∪ lowDegSet G B := by
      rw [union_highDegSet_lowDegSet G B]
      exact Finset.mem_univ v
    rw [Finset.union_assoc] at hv_univ
    rcases Finset.mem_union.mp hv_univ with hvB | hvCD
    · exact absurd hvB hv_not_B
    · exact hvCD
  calc
    (∑ b ∈ B, (G.neighborFinset b ∩ (highDegSet G B ∪ lowDegSet G B)).card)
      = ∑ b ∈ B, (G.neighborFinset b).card :=
        Finset.sum_congr rfl fun b hb => by rw [h_nb_eq b hb]
    _ ≤ ∑ _b ∈ B, A.card :=
        Finset.sum_le_sum fun b _ =>
          hA_max (G.neighborFinset b) (isIndepFinset_neighborFinset G hG b)
    _ = B.card * A.card := by simp

/-
## Part 3: Reusable Edge-Extraction Lemma (`exists_max_deg_sum_adj_or_indep`)
-/

theorem exists_max_deg_sum_adj_or_indep (S : Finset V) :
    IsIndepFinset G S ∨
    ∃ w₁ ∈ S, ∃ w₂ ∈ S, G.Adj w₁ w₂ ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
        (G.neighborFinset u ∩ S).card + (G.neighborFinset v ∩ S).card ≤
          (G.neighborFinset w₁ ∩ S).card + (G.neighborFinset w₂ ∩ S).card := by
  let P := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  rcases P.eq_empty_or_nonempty with hP_empty | hP_nonempty
  · refine Or.inl (fun u hu v hv huv => ?_)
    have hmem : (u, v) ∈ P := by
      simp [P, hu, hv, huv]
    rw [hP_empty] at hmem
    exact Finset.notMem_empty (u, v) hmem
  · obtain ⟨⟨w₁, w₂⟩, hw_mem, hw_max⟩ :=
      Finset.exists_max_image P
        (fun p => (G.neighborFinset p.1 ∩ S).card + (G.neighborFinset p.2 ∩ S).card) hP_nonempty
    simp only [P, Finset.mem_filter, Finset.mem_product] at hw_mem
    refine Or.inr ⟨w₁, hw_mem.1.1, w₂, hw_mem.1.2, hw_mem.2, fun u hu v hv huv => ?_⟩
    refine hw_max (u, v) ?_
    simp [P, hu, hv, huv]

theorem disjoint_neighborFinset_inter (hG : G.CliqueFree 3) {w₁ w₂ : V}
    (hw : G.Adj w₁ w₂) (X : Finset V) :
    Disjoint (G.neighborFinset w₁ ∩ X) (G.neighborFinset w₂ ∩ X) :=
  (adj_disjoint_neighborFinset G hG hw).mono Finset.inter_subset_left Finset.inter_subset_left

omit [Fintype V] [DecidableRel G.Adj] in
theorem disjoint_sdiff_left_of_union (S₁ S₂ S : Finset V) :
    Disjoint S₁ (S \ (S₁ ∪ S₂)) :=
  Finset.disjoint_sdiff.mono_left Finset.subset_union_left

omit [Fintype V] [DecidableRel G.Adj] in
theorem disjoint_sdiff_right_of_union (S₁ S₂ S : Finset V) :
    Disjoint S₂ (S \ (S₁ ∪ S₂)) :=
  Finset.disjoint_sdiff.mono_left Finset.subset_union_right

theorem union_neighborFinset_inter_sdiff (w₁ w₂ : V) (S : Finset V) :
    (G.neighborFinset w₂ ∩ S) ∪ (G.neighborFinset w₁ ∩ S) ∪
      (S \ ((G.neighborFinset w₂ ∩ S) ∪ (G.neighborFinset w₁ ∩ S))) = S := by
  refine Finset.union_sdiff_of_subset ?_
  exact Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right

theorem card_neighborFinset_inter_add_sdiff (hG : G.CliqueFree 3) {w₁ w₂ : V}
    (hw : G.Adj w₁ w₂) (S : Finset V) :
    (G.neighborFinset w₂ ∩ S).card + (G.neighborFinset w₁ ∩ S).card +
      (S \ ((G.neighborFinset w₂ ∩ S) ∪ (G.neighborFinset w₁ ∩ S))).card = S.card := by
  let S₁ := G.neighborFinset w₂ ∩ S
  let S₂ := G.neighborFinset w₁ ∩ S
  let S₀₀ := S \ (S₁ ∪ S₂)
  have h12 : Disjoint S₁ S₂ := disjoint_neighborFinset_inter G hG hw.symm S
  have h120 : Disjoint (S₁ ∪ S₂) S₀₀ := Finset.disjoint_sdiff
  rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h120,
    union_neighborFinset_inter_sdiff G w₁ w₂ S]

theorem isIndepFinset_neighborFinset_inter (hG : G.CliqueFree 3) (w : V) (X : Finset V) :
    IsIndepFinset G (G.neighborFinset w ∩ X) :=
  (isIndepFinset_neighborFinset G hG w).mono G Finset.inter_subset_left

theorem natTwoEdges_neighborFinset_inter_eq_zero (hG : G.CliqueFree 3) (w : V) (X : Finset V) :
    natTwoEdges G (G.neighborFinset w ∩ X) = 0 :=
  natTwoEdges_eq_zero_of_isIndepFinset G (isIndepFinset_neighborFinset_inter G hG w X)

theorem natCrossEdges_neighborFinset_inter_eq_zero (hG : G.CliqueFree 3) (w : V) (X Y : Finset V) :
    natCrossEdges G (G.neighborFinset w ∩ X) (G.neighborFinset w ∩ Y) = 0 :=
  natCrossEdges_eq_zero_of_isIndepFinset G
    (isIndepFinset_neighborFinset G hG w) Finset.inter_subset_left Finset.inter_subset_left

theorem card_neighborFinset_inter_add_two_le (hG : G.CliqueFree 3)
    {A X Y : Finset V} (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hXY : Disjoint X Y) (w : V) :
    (G.neighborFinset w ∩ X).card + (G.neighborFinset w ∩ Y).card ≤ A.card := by
  let Xw := G.neighborFinset w ∩ X
  let Yw := G.neighborFinset w ∩ Y
  have hdisj : Disjoint Xw Yw :=
    hXY.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hdisj]
  refine hA_max (Xw ∪ Yw) ?_
  refine (isIndepFinset_neighborFinset G hG w).mono G ?_
  exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left

theorem card_neighborFinset_inter_add_three_le (hG : G.CliqueFree 3)
    {A B C S : Finset V} (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hBC : Disjoint B C) (hBS : Disjoint B S) (hCS : Disjoint C S) (w : V) :
    (G.neighborFinset w ∩ B).card + (G.neighborFinset w ∩ C).card +
      (G.neighborFinset w ∩ S).card ≤ A.card := by
  let Bw := G.neighborFinset w ∩ B
  let Cw := G.neighborFinset w ∩ C
  let Sw := G.neighborFinset w ∩ S
  have hBCw : Disjoint Bw Cw := hBC.mono Finset.inter_subset_right Finset.inter_subset_right
  have hBSw : Disjoint Bw Sw := hBS.mono Finset.inter_subset_right Finset.inter_subset_right
  have hCSw : Disjoint Cw Sw := hCS.mono Finset.inter_subset_right Finset.inter_subset_right
  have hBC_Sw : Disjoint (Bw ∪ Cw) Sw := Finset.disjoint_union_left.mpr ⟨hBSw, hCSw⟩
  rw [← Finset.card_union_of_disjoint hBCw, ← Finset.card_union_of_disjoint hBC_Sw]
  refine hA_max (Bw ∪ Cw ∪ Sw) ?_
  refine (isIndepFinset_neighborFinset G hG w).mono G ?_
  refine Finset.union_subset ?_ Finset.inter_subset_left
  exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left

/-- Bundled neighborhood extraction properties for an edge `G.Adj w₁ w₂` and sets `B, C, S`. -/
theorem adj_neighborhood_extraction (hG : G.CliqueFree 3)
    {w₁ w₂ : V} (hw : G.Adj w₁ w₂) (B C S : Finset V) :
    let S₁ := G.neighborFinset w₂ ∩ S
    let S₂ := G.neighborFinset w₁ ∩ S
    let S₀₀ := S \ (S₁ ∪ S₂)
    let B₂₁ := G.neighborFinset w₁ ∩ B
    let B₂₂ := G.neighborFinset w₂ ∩ B
    let C₁ := G.neighborFinset w₁ ∩ C
    let C₂ := G.neighborFinset w₂ ∩ C
    Disjoint S₁ S₂ ∧
    Disjoint S₁ S₀₀ ∧
    Disjoint S₂ S₀₀ ∧
    S₁ ∪ S₂ ∪ S₀₀ = S ∧
    S₁.card + S₂.card + S₀₀.card = S.card ∧
    IsIndepFinset G S₁ ∧
    IsIndepFinset G S₂ ∧
    IsIndepFinset G B₂₁ ∧
    IsIndepFinset G B₂₂ ∧
    IsIndepFinset G C₁ ∧
    IsIndepFinset G C₂ ∧
    natCrossEdges G B₂₁ C₁ = 0 ∧
    natCrossEdges G B₂₁ S₂ = 0 ∧
    natCrossEdges G C₁ S₂ = 0 ∧
    natCrossEdges G B₂₂ C₂ = 0 ∧
    natCrossEdges G B₂₂ S₁ = 0 ∧
    natCrossEdges G C₂ S₁ = 0 := by
  dsimp only
  refine ⟨disjoint_neighborFinset_inter G hG hw.symm S,
    disjoint_sdiff_left_of_union _ _ _,
    disjoint_sdiff_right_of_union _ _ _,
    union_neighborFinset_inter_sdiff G w₁ w₂ S,
    card_neighborFinset_inter_add_sdiff G hG hw S,
    isIndepFinset_neighborFinset_inter G hG w₂ S,
    isIndepFinset_neighborFinset_inter G hG w₁ S,
    isIndepFinset_neighborFinset_inter G hG w₁ B,
    isIndepFinset_neighborFinset_inter G hG w₂ B,
    isIndepFinset_neighborFinset_inter G hG w₁ C,
    isIndepFinset_neighborFinset_inter G hG w₂ C,
    natCrossEdges_neighborFinset_inter_eq_zero G hG w₁ B C,
    natCrossEdges_neighborFinset_inter_eq_zero G hG w₁ B S,
    natCrossEdges_neighborFinset_inter_eq_zero G hG w₁ C S,
    natCrossEdges_neighborFinset_inter_eq_zero G hG w₂ B C,
    natCrossEdges_neighborFinset_inter_eq_zero G hG w₂ B S,
    natCrossEdges_neighborFinset_inter_eq_zero G hG w₂ C S⟩

/-
## Part 4: Disjoint Neighborhood Averaging Identity
-/

theorem card_filter_not_adj_pair (hG : G.CliqueFree 3) (B : Finset V)
    {u v : V} (huv : G.Adj u v) :
    (B.filter (fun v₀ => ¬ G.Adj v₀ u ∧ ¬ G.Adj v₀ v)).card +
      (G.neighborFinset u ∩ B).card + (G.neighborFinset v ∩ B).card = B.card := by
  let F := B.filter (fun v₀ => ¬ G.Adj v₀ u ∧ ¬ G.Adj v₀ v)
  let Nu := G.neighborFinset u ∩ B
  let Nv := G.neighborFinset v ∩ B
  have hNuNv : Disjoint Nu Nv := disjoint_neighborFinset_inter G hG huv B
  have hFNu : Disjoint F Nu := by
    rw [Finset.disjoint_left]
    intro v₀ hvF hvNu
    simp only [F, Nu, Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hvF hvNu
    exact hvF.2.1 hvNu.1.symm
  have hFNv : Disjoint F Nv := by
    rw [Finset.disjoint_left]
    intro v₀ hvF hvNv
    simp only [F, Nv, Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hvF hvNv
    exact hvF.2.2 hvNv.1.symm
  have hF_NuNv : Disjoint (F ∪ Nu) Nv := Finset.disjoint_union_left.mpr ⟨hFNv, hNuNv⟩
  have hunion : F ∪ Nu ∪ Nv = B := by
    ext v₀
    simp only [F, Nu, Nv, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ((⟨hvB, _⟩ | ⟨_, hvB⟩) | ⟨_, hvB⟩) <;> exact hvB
    · intro hvB
      by_cases hu : G.Adj u v₀
      · exact Or.inl (Or.inr ⟨hu, hvB⟩)
      · by_cases hv : G.Adj v v₀
        · exact Or.inr ⟨hv, hvB⟩
        · refine Or.inl (Or.inl ⟨hvB, ?_, ?_⟩)
          · exact fun h => hu h.symm
          · exact fun h => hv h.symm
  rw [← Finset.card_union_of_disjoint hFNu, ← Finset.card_union_of_disjoint hF_NuNv, hunion]

theorem sum_natTwoEdges_sdiff_neighborFinset (hG : G.CliqueFree 3) (B S : Finset V) :
    (∑ v₀ ∈ B, natTwoEdges G (S \ G.neighborFinset v₀)) +
      2 * ∑ u ∈ S, (G.neighborFinset u ∩ B).card * (G.neighborFinset u ∩ S).card =
    B.card * natTwoEdges G S := by
  have h_sdiff_edges : ∀ v₀ ∈ B,
      natTwoEdges G (S \ G.neighborFinset v₀) =
        ∑ u ∈ S, ∑ v ∈ S,
          if G.Adj u v then (if ¬ G.Adj v₀ u ∧ ¬ G.Adj v₀ v then 1 else 0) else 0 := by
    intro v₀ _
    rw [natTwoEdges]
    have h_eq : S \ G.neighborFinset v₀ = S.filter (fun x => ¬ G.Adj v₀ x) := by
      ext x
      simp [SimpleGraph.mem_neighborFinset]
    rw [h_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : G.Adj v₀ u
    · simp [hu]
    · simp only [hu, not_false_eq_true, ↓reduceIte, true_and]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : G.Adj v₀ v <;> simp [hv]
  have h_sum1 :
      (∑ v₀ ∈ B, natTwoEdges G (S \ G.neighborFinset v₀)) =
        ∑ u ∈ S, ∑ v ∈ S,
          if G.Adj u v then (B.filter (fun v₀ => ¬ G.Adj v₀ u ∧ ¬ G.Adj v₀ v)).card else 0 := by
    rw [Finset.sum_congr rfl h_sdiff_edges, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceIte, Finset.card_filter]
    · simp [huv]
  have h_deg_S : ∀ u ∈ S,
      (G.neighborFinset u ∩ B).card * (G.neighborFinset u ∩ S).card =
        ∑ v ∈ S, if G.Adj u v then (G.neighborFinset u ∩ B).card else 0 := by
    intro u _
    have h_card : (G.neighborFinset u ∩ S).card = ∑ v ∈ S, if G.Adj u v then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [h_card, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> omega
  have h_sum2_left :
      (∑ u ∈ S, (G.neighborFinset u ∩ B).card * (G.neighborFinset u ∩ S).card) =
        ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (G.neighborFinset u ∩ B).card else 0 :=
    Finset.sum_congr rfl h_deg_S
  have h_sum2_right :
      (∑ u ∈ S, (G.neighborFinset u ∩ B).card * (G.neighborFinset u ∩ S).card) =
        ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (G.neighborFinset v ∩ B).card else 0 := by
    rw [h_sum2_left, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj v u
    · simp [h, h.symm]
    · have h' : ¬ G.Adj u v := fun huv => h huv.symm
      simp [h, h']
  have h_lhs_eq :
      (∑ v₀ ∈ B, natTwoEdges G (S \ G.neighborFinset v₀)) +
        2 * ∑ u ∈ S, (G.neighborFinset u ∩ B).card * (G.neighborFinset u ∩ S).card =
      ((∑ u ∈ S, ∑ v ∈ S,
          if G.Adj u v then (B.filter (fun v₀ => ¬ G.Adj v₀ u ∧ ¬ G.Adj v₀ v)).card else 0) +
        (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (G.neighborFinset u ∩ B).card else 0)) +
        (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (G.neighborFinset v ∩ B).card else 0) := by
    omega
  rw [h_lhs_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have h_combine :
      (∑ u ∈ S, ∑ v ∈ S,
        ((if G.Adj u v then (B.filter (fun v₀ => ¬ G.Adj v₀ u ∧ ¬ G.Adj v₀ v)).card else 0) +
          (if G.Adj u v then (G.neighborFinset u ∩ B).card else 0) +
          (if G.Adj u v then (G.neighborFinset v ∩ B).card else 0))) =
      ∑ u ∈ S, ∑ v ∈ S, B.card * (if G.Adj u v then 1 else 0) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceIte, mul_one]
      exact card_filter_not_adj_pair G hG B huv
    · simp [huv]
  rw [h_combine]
  simp_rw [← Finset.mul_sum]
  rw [← natTwoEdges]

alias sum_compl_neighborFinset_inter_edges := sum_natTwoEdges_sdiff_neighborFinset

end Erdos128
