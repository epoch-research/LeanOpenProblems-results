import Submission.Prune
import Mathlib.Combinatorics.SimpleGraph.Density

/-!
# A vertex partition into expanding induced subgraphs

The cut size is the number of actual graph edges, with **no** degree weights.
We optimize over partitions, rather than deleting sparse cuts and then repairing
vertices of low degree. A part `C` contributes `e(C,C) - p |C|²`, where `e`
counts ordered adjacent pairs. Splitting a maximizing part shows that every
internal cut has density at least `p`; merging two maximizing parts shows that
the density between them is at most `p`.

At `p = d/(2N)` a part can thus lose at most `d/2` in *average* degree to
other parts. In particular its order is at least `1 + d/2`. Now the internal
cut inequalities give both edge expansion and minimum degree, with no dropped
vertices. The underlying partition is mathlib's `Finpartition W`.

* `exists_clusterPartition` gives the bounds for general `N` and `d` on a finset `W`.
* `exists_power_clusterPartition` takes the minimum degree of the whole graph as
  input and gives the exponents of the buffered ear lemma.
* `IsClusterPartition.induce_minDegree` gives the bound on `G.induce C` directly.
-/

open Finset SimpleGraph

namespace EG184

variable {V : Type*} [DecidableEq V]

/-- Edge expansion at least `s` in the induced graph on `C`. Each edge of
this cut occurs just once in `interedges X (C \ X)`, oriented out of `X`. -/
def CutExpands (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (s : ℝ) : Prop :=
  ∀ X ⊆ C, s * min (X.card : ℝ) ((C \ X).card : ℝ) ≤ (G.interedges X (C \ X)).card

/-- Every bipartition of `C` has at least density `p` across it. -/
def CutDense (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (p : ℝ) : Prop :=
  ∀ X ⊆ C, p * X.card * (C \ X).card ≤ (G.interedges X (C \ X)).card

/-- A partition of *all* of `W` into at most `k` nonempty clusters, with
unweighted cut expansion `s` and degree at least `r` into one's own cluster. -/
structure IsClusterPartition [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} (P : Finpartition W) (k s r : ℝ) : Prop where
  card_le : (P.parts.card : ℝ) ≤ k
  expands : ∀ C ∈ P.parts, CutExpands G C s
  degree : ∀ C ∈ P.parts, ∀ x ∈ C, r ≤ (degInto G C x : ℝ)

/-- Rewrite the vertexwise guarantee as a bound for mathlib's induced minimum degree. -/
theorem IsClusterPartition.induce_minDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W C : Finset V} {P : Finpartition W} {k s r : ℝ} (h : IsClusterPartition G P k s r)
    (hC : C ∈ P.parts) [DecidableRel (G.induce (C : Set V)).Adj] :
    r ≤ ((G.induce (C : Set V)).minDegree : ℝ) := by
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
  let : Nonempty (C : Set V) := ⟨⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (G.induce (C : Set V)).exists_minimal_degree_vertex
  rw [hv, degree_induce_eq_degInto]
  exact h.degree C hC v v.property

namespace ClusterProof

/-- In a maximizing partition, replacing any subfamily `R` by disjoint,
nonempty parts `T` with the same union cannot improve its contribution. -/
private theorem exchange {W : Finset V} {P : Finpartition W} {f : Finset V → ℝ}
    (best : ∀ Q : Finpartition W, ∑ C ∈ Q.parts, f C ≤ ∑ C ∈ P.parts, f C)
    {R T : Finset (Finset V)} (hR : R ⊆ P.parts) (hT : T.SupIndep id)
    (hne : ∅ ∉ T) (hcover : T.sup id = R.sup id) :
    ∑ C ∈ T, f C ≤ ∑ C ∈ R, f C := by
  let K := P.parts \ R
  have hK : K ⊆ P.parts := sdiff_subset
  have hKR : K ∪ R = P.parts := sdiff_union_of_subset hR
  have hsep : Disjoint (K.sup id) (T.sup id) := by
    rw [hcover]
    exact P.supIndep.disjoint_sup_sup hK hR sdiff_disjoint
  have hd : Disjoint K T := disjoint_left.mpr fun C hCK hCT =>
    P.ne_bot (hK hCK) (disjoint_self.mp
      (hsep.mono (Finset.le_sup (f := id) hCK) (Finset.le_sup (f := id) hCT)))
  let Q : Finpartition W := {
    parts := K ∪ T
    supIndep := (P.supIndep.subset hK).union hT hsep
    sup_parts := by rw [sup_union, hcover, ← sup_union, hKR, P.sup_parts]
    bot_notMem := fun h => (mem_union.mp h).elim (fun h => P.bot_notMem (hK h)) hne }
  have h := best Q
  change ∑ C ∈ K ∪ T, f C ≤ _ at h
  rw [sum_union hd, ← sum_sdiff (f := f) hR] at h
  exact le_of_add_le_add_left h

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma edges_comm (A B : Finset V) :
    (G.interedges A B).card = (G.interedges B A).card := by
  have := G.symm
  exact Rel.card_interedges_comm A B

private lemma edges_union_left {A B : Finset V} (hd : Disjoint A B) (C : Finset V) :
    (G.interedges (A ∪ B) C).card = (G.interedges A C).card + (G.interedges B C).card := by
  have he : G.interedges (A ∪ B) C = G.interedges A C ∪ G.interedges B C := by
    ext z
    simp only [mem_union, SimpleGraph.mem_interedges_iff]
    tauto
  rw [he, card_union_of_disjoint (G.interedges_disjoint_left hd C)]

private lemma edges_union_right {A B : Finset V} (hd : Disjoint A B) (C : Finset V) :
    (G.interedges C (A ∪ B)).card = (G.interedges C A).card + (G.interedges C B).card := by
  rw [edges_comm G C, edges_union_left G hd, edges_comm G A C, edges_comm G B C]

omit [DecidableEq V] in
private noncomputable def score (p : ℝ) (C : Finset V) : ℝ :=
  (G.interedges C C).card - p * (C.card : ℝ) ^ 2

private lemma score_union (p : ℝ) {A B : Finset V} (hd : Disjoint A B) :
    score G p (A ∪ B) = score G p A + score G p B +
      2 * ((G.interedges A B).card - p * A.card * B.card) := by
  simp only [score, edges_union_left G hd, edges_union_right G hd, card_union_of_disjoint hd,
    Nat.cast_add, edges_comm G B A]
  ring

end ClusterProof

open ClusterProof in
/-- Simultaneous split and merge inequalities, at any density parameter `p`.
This step does not require a minimum-degree hypothesis. -/
theorem exists_density_partition (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (p : ℝ) :
    ∃ P : Finpartition W, (∀ C ∈ P.parts, CutDense G C p) ∧
      ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B →
        ((G.interedges A B).card : ℝ) ≤ p * A.card * B.card := by
  let f := score G p
  let val (P : Finpartition W) := ∑ C ∈ P.parts, f C
  obtain ⟨P, -, hP⟩ := univ.exists_max_image val ⟨⊥, mem_univ _⟩
  have best (Q : Finpartition W) : ∑ C ∈ Q.parts, f C ≤ ∑ C ∈ P.parts, f C := hP Q (mem_univ Q)
  refine ⟨P, ?_, ?_⟩
  · intro C hC A hAC
    let B := C \ A
    change p * A.card * B.card ≤ (G.interedges A B).card
    have hd : Disjoint A B := disjoint_sdiff
    have hc : A ∪ B = C := union_sdiff_of_subset hAC
    rcases A.eq_empty_or_nonempty with ha | ha
    · simp [ha]
    rcases B.eq_empty_or_nonempty with hb | hb
    · simp [hb]
    have hab : A ≠ B := fun h => hb.ne_empty (disjoint_self.mp (h ▸ hd : Disjoint B B))
    have ex := exchange best (R := {C}) (T := {A, B}) (singleton_subset_iff.mpr hC)
      ((supIndep_pair hab).mpr hd) (by simp [Ne.symm ha.ne_empty, Ne.symm hb.ne_empty])
      (by simp [sup_eq_union, hc])
    rw [sum_pair hab, sum_singleton, ← hc] at ex
    change score G p A + score G p B ≤ score G p (A ∪ B) at ex
    rw [score_union G p hd] at ex
    linarith only [ex]
  · intro A hA B hB hab
    have hd : Disjoint A B := P.disjoint hA hB hab
    have hu : (A ∪ B).Nonempty := (P.nonempty_of_mem_parts hA).mono subset_union_left
    have ex := exchange best (R := {A, B}) (T := {A ∪ B})
      (insert_subset hA (singleton_subset_iff.mpr hB)) (supIndep_singleton _ _)
      (by simp [Ne.symm hu.ne_empty]) (by simp [sup_eq_union])
    rw [sum_singleton, sum_pair hab] at ex
    change score G p (A ∪ B) ≤ score G p A + score G p B at ex
    rw [score_union G p hd] at ex
    linarith only [ex]

/-- Count adjacent pairs by summing the degrees into the target set. Neither
set needs to contain, or be disjoint from, the other. -/
theorem card_interedges_eq_sum_degInto [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : (G.interedges A B).card = ∑ x ∈ A, degInto G B x := by
  change (Rel.interedges G.Adj A B).card = _
  rw [Rel.interedges_eq_biUnion, card_biUnion]
  · apply sum_congr rfl
    intro x _
    rw [card_map, degInto_eq_card_inter]
    congr 1
    ext y
    simp [and_comm]
  · intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨y, _, rfl⟩ := mem_map.mp hz
    obtain ⟨y', _, he⟩ := mem_map.mp hz'
    exact hvw (congrArg Prod.fst he).symm

theorem CutExpands.mono {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {s t : ℝ}
    (h : CutExpands G C s) (ht : t ≤ s) : CutExpands G C t :=
  fun X hX => (mul_le_mul_of_nonneg_right ht (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
    (h X hX)

/-- The larger side of a cut has at least half the order of the part. -/
theorem CutDense.cutExpands {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {p : ℝ}
    (h : CutDense G C p) (hp : 0 ≤ p) : CutExpands G C (p * C.card / 2) := by
  intro X hX
  let a : ℝ := X.card
  let b : ℝ := (C \ X).card
  have hadd : b + a = C.card := by
    dsimp only [a, b]
    exact_mod_cast card_sdiff_add_card_eq_card hX
  have hbig : (C.card : ℝ) / 2 ≤ max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmin : 0 ≤ min a b := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    p * C.card / 2 * min a b = (p * min a b) * (C.card / 2) := by ring
    _ ≤ (p * min a b) * max a b := mul_le_mul_of_nonneg_left hbig (mul_nonneg hp hmin)
    _ = p * a * b := by rw [mul_assoc, min_mul_max, mul_assoc]
    _ ≤ _ := h X hX

/-- Apply the density bound to a singleton. -/
theorem CutDense.degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    {p : ℝ} (h : CutDense G C p) {x : V} (hx : x ∈ C) :
    p * ((C.card : ℝ) - 1) ≤ (degInto G C x : ℝ) := by
  have hs : {x} ⊆ C := singleton_subset_iff.mpr hx
  have he := h {x} hs
  rw [cast_card_sdiff hs, card_singleton, Nat.cast_one, mul_one, card_interedges_eq_sum_degInto,
    sum_singleton] at he
  exact he.trans (by exact_mod_cast degInto_mono G (sdiff_subset : C \ {x} ⊆ C) x)

namespace ClusterProof

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma degree_upper {C : Finset V} {x : V} (hx : x ∈ C) :
    (degInto G C x : ℝ) ≤ C.card - 1 := by
  have hs : G.neighborFinset x ∩ C ⊆ C.erase x := fun y hy =>
    mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
  rw [degInto_eq_card_inter, le_sub_iff_add_le]
  exact_mod_cast (Nat.add_le_add_right (card_le_card hs) 1).trans_eq (card_erase_add_one hx)

/-- The total degree out of `C` into other parts is at most `p |C| N`.
Compare with the ambient degree sum on `C` and cancel its positive order. -/
private lemma part_order {W C : Finset V} {P : Finpartition W} {N d p : ℝ}
    (hW : (W.card : ℝ) ≤ N) (hdeg : ∀ x ∈ W, d ≤ (degInto G W x : ℝ)) (hp : 0 ≤ p)
    (hC : C ∈ P.parts) (hout : ∀ B ∈ P.parts, C ≠ B →
      ((G.interedges C B).card : ℝ) ≤ p * C.card * B.card) :
    1 + d - p * N ≤ C.card := by
  let e (B : Finset V) : ℝ := (G.interedges C B).card
  have row (B : Finset V) : e B = ∑ x ∈ C, (degInto G B x : ℝ) := by
    dsimp only [e]
    exact_mod_cast card_interedges_eq_sum_degInto G C B
  have htotal : (C.card : ℝ) * d ≤ e W := calc
    _ = ∑ _x ∈ C, d := by simp
    _ ≤ ∑ x ∈ C, (degInto G W x : ℝ) := sum_le_sum fun x hx => hdeg x (P.subset hC hx)
    _ = _ := (row W).symm
  have hinside : e C ≤ C.card * ((C.card : ℝ) - 1) := calc
    _ = _ := row C
    _ ≤ ∑ _x ∈ C, ((C.card : ℝ) - 1) := sum_le_sum fun _ hx => degree_upper G hx
    _ = _ := by simp [mul_sub]
  have hsum : ∑ B ∈ P.parts, (B.card : ℝ) = W.card := by exact_mod_cast P.sum_card_parts
  have hrest : ∑ B ∈ P.parts.erase C, e B ≤ p * C.card * N := calc
    _ ≤ ∑ B ∈ P.parts.erase C, p * C.card * B.card := sum_le_sum fun B hB =>
      hout B (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm
    _ ≤ ∑ B ∈ P.parts, p * C.card * B.card :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ = (p * C.card) * W.card := by rw [← mul_sum, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
  have hcomp : (C.card : ℝ) * d ≤ C.card * ((C.card : ℝ) - 1 + p * N) := calc
    _ ≤ e W := htotal
    _ = ∑ B ∈ P.parts, e B := by
      dsimp only [e]
      exact_mod_cast Rel.card_interedges_finpartition_right G.Adj C P
    _ = e C + ∑ B ∈ P.parts.erase C, e B := (P.parts.add_sum_erase e hC).symm
    _ ≤ _ := add_le_add hinside hrest
    _ = _ := by ring
  have hpos : 0 < (C.card : ℝ) := by exact_mod_cast (P.nonempty_of_mem_parts hC).card_pos
  linarith only [(mul_le_mul_iff_right₀ hpos).mp hcomp]

end ClusterProof

/-- Quantitative partition theorem on a vertex set `W` of an ambient graph.
Only degrees *into `W`* matter. For `|W| ≤ N` and minimum degree `d > 0`,
the bounds are `2N/d` parts, expansion `d²/(8N)` and induced degree `d²/(4N)`.
No large-order hypothesis or rounding is needed. -/
theorem exists_clusterPartition [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    {N d : ℝ} (hN : 0 < N) (hd : 0 < d) (hW : (W.card : ℝ) ≤ N)
    (hdeg : ∀ x ∈ W, d ≤ (degInto G W x : ℝ)) :
    ∃ P : Finpartition W, IsClusterPartition G P (2 * N / d) (d ^ 2 / (8 * N))
      (d ^ 2 / (4 * N)) := by
  let p := d / (2 * N)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hbudget : p * N = d / 2 := by dsimp [p]; field_simp
  obtain ⟨P, hsplit, hmerge⟩ := exists_density_partition G W p
  have hsize (C : Finset V) (hC : C ∈ P.parts) : 1 + d / 2 ≤ C.card := by
    have hh := ClusterProof.part_order G hW hdeg hp hC (hmerge C hC)
    linarith only [hh, hbudget]
  refine ⟨P, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hd).mpr
    have hcount : (P.parts.card : ℝ) * (d / 2) ≤ W.card := calc
      _ = ∑ _C ∈ P.parts, d / 2 := by simp
      _ ≤ ∑ C ∈ P.parts, (C.card : ℝ) := sum_le_sum fun C hC => by linarith only [hsize C hC]
      _ = _ := by exact_mod_cast P.sum_card_parts
    linarith only [hcount, hW]
  · intro C hC
    apply ((hsplit C hC).cutExpands hp).mono
    calc
      d ^ 2 / (8 * N) = p * (d / 2) / 2 := by dsimp [p]; field_simp; ring
      _ ≤ p * C.card / 2 := by gcongr; linarith only [hsize C hC]
  · intro C hC x hx
    calc
      d ^ 2 / (4 * N) = p * (d / 2) := by dsimp [p]; field_simp; ring
      _ ≤ p * ((C.card : ℝ) - 1) := mul_le_mul_of_nonneg_left (by linarith only [hsize C hC]) hp
      _ ≤ _ := (hsplit C hC).degree hx

/-- Power specialization on a subset of an ambient graph. The expansion bound
here has the *same exponent* as the degree bound. -/
theorem exists_power_clusterPartition_on [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) {N η : ℝ} (hN : 0 < N) (hW : (W.card : ℝ) ≤ N)
    (hdeg : ∀ x ∈ W, N ^ (1 - η) ≤ (degInto G W x : ℝ)) :
    ∃ P : Finpartition W, IsClusterPartition G P (2 * N ^ η) (N ^ (1 - 2 * η) / 8)
      (N ^ (1 - 2 * η) / 4) := by
  let d := N ^ (1 - η)
  have hd : 0 < d := Real.rpow_pos_of_pos hN _
  have hcount : 2 * N / d = 2 * N ^ η := by
    apply (div_eq_iff hd.ne').mpr
    dsimp only [d]
    rw [mul_assoc, ← Real.rpow_add hN, show η + (1 - η) = 1 by ring, Real.rpow_one]
  have hsquare : d ^ 2 = N ^ (1 - 2 * η) * N := calc
    _ = N ^ ((1 - η) + (1 - η)) := by rw [pow_two, Real.rpow_add hN]
    _ = N ^ ((1 - 2 * η) + 1) := by congr 1; ring
    _ = _ := by rw [Real.rpow_add hN, Real.rpow_one]
  have scale (c : ℝ) : d ^ 2 / (c * N) = N ^ (1 - 2 * η) / c := by
    rw [hsquare, mul_div_mul_right _ _ hN.ne']
  obtain ⟨P, hP⟩ := exists_clusterPartition G W hN hd hW hdeg
  rw [hcount, scale 8, scale 4] at hP
  exact ⟨P, hP⟩

/-- Cluster decomposition of a graph on a finite vertex type, in the exponents
of the buffered ear lemma. This holds for every `N ≥ 1` and `η ≥ 0` satisfying
the size and degree hypotheses. Use `h.induce_minDegree hC` for the induced
minimum degree of a part of the partition. -/
theorem exists_power_clusterPartition [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N η : ℝ} (hN : 1 ≤ N) (hη : 0 ≤ η) (hsize : (Fintype.card V : ℝ) ≤ N)
    (hδ : N ^ (1 - η) ≤ (G.minDegree : ℝ)) :
    ∃ P : Finpartition (univ : Finset V), IsClusterPartition G P (2 * N ^ η)
      (N ^ (1 - 4 * η) / 8) (N ^ (1 - 2 * η) / 4) := by
  have hdeg (x : V) (_ : x ∈ (univ : Finset V)) : N ^ (1 - η) ≤ (degInto G univ x : ℝ) := by
    rw [degInto_eq_card_inter, inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    exact hδ.trans (by exact_mod_cast G.minDegree_le_degree x)
  obtain ⟨P, hP⟩ := exists_power_clusterPartition_on G univ (zero_lt_one.trans_le hN)
    (by simpa using hsize) hdeg
  have hs : N ^ (1 - 4 * η) / 8 ≤ N ^ (1 - 2 * η) / 8 :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by norm_num)
  exact ⟨P, hP.card_le, fun C hC => (hP.expands C hC).mono hs, hP.degree⟩

end EG184
