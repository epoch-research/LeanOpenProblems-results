import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Tactic

/-! # Partitions into large cut-dense induced subgraphs

Maximizing the excess over density `d`, added up over the parts of a partition,
gives a partition that is cut-dense within its parts and sparse between its parts.
-/

open Finset SimpleGraph

namespace EGCluster

variable {V : Type*} [DecidableEq V]

private lemma partition_exchange {S : Finset V} (P : Finpartition S)
    (f : Finset V → ℝ) (hf : f ∅ = 0)
    (hmax : ∀ Q : Finpartition S, ∑ a ∈ Q.parts, f a ≤ ∑ a ∈ P.parts, f a)
    (T : Finset (Finset V)) (hT : T ⊆ P.parts) (Q : Finpartition (T.sup id)) :
    ∑ a ∈ Q.parts, f a ≤ ∑ a ∈ T, f a := by
  classical
  let R := P.parts \ T
  have hR : R ⊆ P.parts := sdiff_subset
  have hRT : Disjoint (R.sup id) (T.sup id) := by
    rw [Finset.disjoint_sup_left]
    intro a ha
    rw [Finset.disjoint_sup_right]
    exact fun b hb ↦ P.disjoint (hR ha) (hT hb) (fun hab ↦ (mem_sdiff.mp ha).2 (hab ▸ hb))
  have hdis (a : Finset V) (ha : a ∈ R) (b : Finset V) (hb : b ∈ Q.parts) : Disjoint a b :=
    hRT.mono (Finset.le_sup (f := id) ha) (Q.le hb)
  have hd : Disjoint R Q.parts := by
    refine Finset.disjoint_left.mpr (fun a ha hb ↦ Q.ne_bot hb ?_)
    exact disjoint_self.mp (hdis a ha a hb)
  have hp : ((R ∪ Q.parts : Finset _) : Set (Finset V)).PairwiseDisjoint id := by
    rw [Finset.coe_union]
    exact (P.disjoint.subset (by exact_mod_cast hR)).union Q.disjoint
      (fun _ ha _ hb _ ↦ hdis _ ha _ hb)
  have hsup : (R ∪ Q.parts).sup id = S := by
    rw [Finset.sup_union, Q.sup_parts, ← Finset.sup_union, Finset.sdiff_union_of_subset hT, P.sup_parts]
  let Q' := (Finpartition.ofPairwiseDisjoint (R ∪ Q.parts) hp).copy hsup
  have hh := hmax Q'
  change (∑ a ∈ (Finpartition.ofPairwiseDisjoint _ hp).parts, f a) ≤ _ at hh
  rw [Finpartition.sum_ofPairwiseDisjoint_eq_sum hp hf, Finset.sum_union hd] at hh
  rw [← Finset.sum_sdiff hT (f := f)] at hh
  exact le_of_add_le_add_left hh

/-- Number of ordered adjacent pairs from `A` to `B`, as a real. -/
noncomputable def cross (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℝ :=
  (G.interedges A B).card

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma cross_comm (A B : Finset V) : cross G A B = cross G B A := by
  let _ : Std.Symm G.Adj := G.symm
  unfold cross SimpleGraph.interedges
  exact_mod_cast (Rel.card_interedges_comm (r := G.Adj) A B)

lemma cross_union_left {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cross G (A ∪ B) C = cross G A C + cross G B C := by
  have hu : G.interedges (A ∪ B) C = G.interedges A C ∪ G.interedges B C := by
    ext e; simp only [G.mem_interedges_iff, mem_union]; tauto
  simp [cross, hu, Finset.card_union_of_disjoint (G.interedges_disjoint_left h C)]

lemma cross_union_right (A : Finset V) {B C : Finset V} (h : Disjoint B C) :
    cross G A (B ∪ C) = cross G A B + cross G A C := by
  rw [cross_comm G A, cross_union_left G h, cross_comm G B, cross_comm G C]

omit [DecidableEq V] in
@[simp] lemma cross_empty_left (A : Finset V) : cross G ∅ A = 0 := by simp [cross]
omit [DecidableEq V] in
@[simp] lemma cross_empty_right (A : Finset V) : cross G A ∅ = 0 := by rw [cross_comm]; simp

omit [DecidableEq V] in
lemma cross_card_le (A B : Finset V) : cross G A B ≤ A.card * (B.card : ℝ) := by
  unfold cross
  exact_mod_cast G.card_interedges_le_mul A B

/-- Every bipartition of this block cuts at least density `d` of its available pairs. -/
def CutDense (A : Finset V) (d : ℝ) : Prop :=
  ∀ X ⊆ A, d * X.card * (A \ X).card ≤ cross G X (A \ X)

/-- Correlation-clustering extremal partition. The same parameter bounds every cut
from below within parts and every pair density from above across parts. -/
theorem exists_dense_partition (S : Finset V) (d : ℝ) :
    ∃ P : Finpartition S, (∀ A ∈ P.parts, CutDense G A d) ∧
      ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → cross G A B ≤ d * A.card * B.card := by
  classical
  let f (A : Finset V) : ℝ := cross G A A - d * (A.card : ℝ)^2
  have hf : f ∅ = 0 := by simp [f]
  have join {A B : Finset V} (h : Disjoint A B) :
      f (A ∪ B) = f A + f B + 2*(cross G A B - d * A.card * B.card) := by
    simp only [f, cross_union_left G h, cross_union_right G _ h,
      card_union_of_disjoint h, Nat.cast_add]
    rw [cross_comm G B A]; ring
  obtain ⟨P, -, hm⟩ := Finset.univ.exists_max_image (fun P : Finpartition S ↦ ∑ a ∈ P.parts, f a) Finset.univ_nonempty
  have exch := partition_exchange P f hf (fun Q ↦ hm Q (mem_univ _))
  refine ⟨P, ?_, ?_⟩
  · intro A hA X hX
    let Y := A \ X
    have hxy : Disjoint X Y := Finset.disjoint_sdiff
    by_cases hx : X = ∅
    · simp [hx]
    by_cases hy : Y = ∅
    · change d * X.card * Y.card ≤ cross G X Y
      simp [hy]
    have hne : X ≠ Y := fun h ↦ hy (disjoint_self.mp (h ▸ hxy : Disjoint Y Y))
    have hu : X ∪ Y = A := Finset.union_sdiff_of_subset hX
    have hp : (({X,Y} : Finset _) : Set (Finset V)).PairwiseDisjoint id := by
      simp [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, hxy, hxy.symm]
    let Q := Finpartition.ofPairwiseDisjoint {X,Y} hp
    have hs : ({X,Y} : Finset _).sup id = ({A} : Finset _).sup id := by simp [hu]
    have hh := exch {A} (by simpa) (Q.copy hs)
    change ∑ a ∈ (Finpartition.ofPairwiseDisjoint _ hp).parts, f a ≤ _ at hh
    rw [Finpartition.sum_ofPairwiseDisjoint_eq_sum hp hf] at hh
    simp [hne] at hh
    have hj := join hxy
    rw [hu] at hj
    change d * X.card * Y.card ≤ cross G X Y
    linarith
  · intro A hA B hB hne
    have hdis : Disjoint A B := P.disjoint hA hB hne
    have hu : A ∪ B ≠ ∅ := (P.nonempty_of_mem_parts hA).mono Finset.subset_union_left |>.ne_empty
    have hs : A ∪ B = ({A,B} : Finset _).sup id := by simp
    have hh := exch {A,B} (by intro a ha; rcases Finset.mem_insert.mp ha with rfl | hb; exact hA; exact Finset.mem_singleton.mp hb ▸ hB) ((Finpartition.indiscrete hu).copy hs)
    simp [hne] at hh
    have hj := join hdis
    linarith

/-- The number of neighbors of `v` in `S`. -/
def degIn (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

omit [DecidableEq V] in
lemma cross_eq_sum_degrees (A B : Finset V) :
    cross G A B = ∑ x ∈ A, (degIn G B x : ℝ) := by
  simp only [cross, SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product,
    degIn, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma cross_partition_right (A : Finset V) {S : Finset V} (P : Finpartition S) :
    cross G A S = ∑ B ∈ P.parts, cross G A B := by
  unfold cross SimpleGraph.interedges
  exact_mod_cast Rel.card_interedges_finpartition_right G.Adj A P

/-- Properties of a cut-dense partition that are useful for routing. Sizes are
relative to the ambient set, not merely to the minimum degree in the part. -/
structure Clustered {S : Finset V} (P : Finpartition S) (d δ : ℝ) : Prop where
  dense : ∀ A ∈ P.parts, CutDense G A d
  outer : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → cross G A B ≤ d * A.card * B.card
  size : ∀ A ∈ P.parts, δ - d * S.card ≤ A.card
  count : P.parts.card * (δ - d * S.card) ≤ S.card
  extEdges : ∑ A ∈ P.parts, cross G A (S \ A) ≤ d * S.card^2

/-- A partition of any induced graph of minimum degree at least `δ` into blocks
of size at least `δ-d|S|`, each cut-dense at density `d`. -/
theorem exists_clustered (S : Finset V) (d δ : ℝ) (hd : 0 ≤ d)
    (hδ : ∀ v ∈ S, δ ≤ degIn G S v) : ∃ P : Finpartition S, Clustered G P d δ := by
  classical
  obtain ⟨P, hp, houter⟩ := exists_dense_partition G S d
  have hs : ∑ A ∈ P.parts, (A.card : ℝ) = S.card := by exact_mod_cast P.sum_card_parts
  have ext (A : Finset V) (hA : A ∈ P.parts) : cross G A (S \ A) ≤ d * A.card * S.card := by
    have h1 := cross_union_right G A (B := A) (C := S \ A) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset (P.le hA), cross_partition_right G A P] at h1
    have h2 := P.parts.sum_erase_add (cross G A) hA
    have h3 : ∑ B ∈ P.parts.erase A, cross G A B ≤ ∑ B ∈ P.parts.erase A, d * A.card * B.card := by
      exact Finset.sum_le_sum fun B hB ↦ houter A hA B (mem_erase.mp hB).2 (mem_erase.mp hB).1.symm
    have h4 := P.parts.sum_erase_add (fun B ↦ d * A.card * B.card) hA
    rw [← Finset.mul_sum P.parts (fun B : Finset V ↦ (B.card : ℝ)), hs] at h4
    have h0 : 0 ≤ d * A.card * A.card := by positivity
    linarith
  have size (A : Finset V) (hA : A ∈ P.parts) : δ - d * S.card ≤ A.card := by
    have hdeg : (A.card : ℝ)*δ ≤ cross G A S := by
      rw [cross_eq_sum_degrees]
      simpa using Finset.sum_le_sum (s := A) (fun x hx ↦ hδ x (P.le hA hx))
    have h1 := cross_union_right G A (B := A) (C := S \ A) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset (P.le hA)] at h1
    have hi := cross_card_le G A A
    have he := ext A hA
    have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hA).card_pos
    apply le_of_mul_le_mul_left (a := (A.card : ℝ)) _ hpos
    linarith
  refine ⟨P, hp, houter, size, ?_, ?_⟩
  · have hc := Finset.sum_le_sum (s := P.parts) (fun A hA ↦ size A hA)
    rw [Finset.sum_const, nsmul_eq_mul, hs] at hc
    exact hc
  · calc ∑ A ∈ P.parts, cross G A (S \ A) ≤ ∑ A ∈ P.parts, d * (A.card : ℝ) * S.card :=
          Finset.sum_le_sum ext
         _ = d * S.card^2 := by rw [← Finset.sum_mul, ← Finset.mul_sum, hs]; ring

/-- A graph of density at least `1/k` on `S` has a cut-dense subblock of size
at least `|S|/(2k)` and cut density at least `1/(2k)`. Integral formulation
matching the robust path router (`EGConnect.CutDense`). -/
theorem exists_dense_core (S : Finset V) (hS : S.Nonempty) (k : ℕ) (hk : 0 < k)
    (hm : S.card ^ 2 ≤ k * (Rel.interedges G.Adj S S).card) :
    ∃ A ⊆ S, S.card ≤ 2*k*A.card ∧
      ∀ X ⊆ A, X.card * (A \ X).card ≤ 2*k*(Rel.interedges G.Adj X (A \ X)).card := by
  classical
  let d : ℝ := 1/(2*(k : ℝ))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨P,hP⟩ := exists_clustered G S d 0 hd (by intro _ _; positivity)
  obtain ⟨A, hA, hmax⟩ := P.parts.exists_max_image Finset.card (P.parts_nonempty hS.ne_empty)
  have h1 : cross G S S = ∑ B ∈ P.parts, cross G B S := by
    unfold cross SimpleGraph.interedges
    exact_mod_cast Rel.card_interedges_finpartition_left G.Adj P S
  have h2 : ∑ B ∈ P.parts, cross G B S =
      (∑ B ∈ P.parts, cross G B B) + ∑ B ∈ P.parts, cross G B (S \ B) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hu := cross_union_right G B (B := B) (C := S \ B) Finset.disjoint_sdiff
    rwa [Finset.union_sdiff_of_subset (P.le hB)] at hu
  have h3 : ∑ B ∈ P.parts, cross G B B ≤ S.card*(A.card : ℝ) := by
    calc ∑ B ∈ P.parts, cross G B B ≤ ∑ B ∈ P.parts, B.card*(A.card : ℝ) := by
          apply Finset.sum_le_sum; intro B hB
          exact (cross_card_le G B B).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hmax B hB) (by positivity))
         _ = S.card*(A.card : ℝ) := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast P.sum_card_parts
  have h4 := hP.extEdges
  have hm' : (S.card : ℝ)^2 ≤ k * cross G S S := by unfold cross SimpleGraph.interedges; exact_mod_cast hm
  have hk' : 0 < (2*(k : ℝ)) := by positivity
  have hbig : cross G S S ≤ (S.card : ℝ)*A.card + d*S.card^2 := by linarith only [h1,h2,h3,h4]
  have hfac : (2*(k:ℝ))*d = 1 := by dsimp [d]; field_simp
  have hbig2 := mul_le_mul_of_nonneg_left hbig hk'.le
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hg : (S.card:ℝ) ≤ 2*k*A.card := by
    apply le_of_mul_le_mul_left (a := (S.card:ℝ)) _ hpos
    nlinarith only [hm',hbig2,congrArg (fun t : ℝ ↦ t*(S.card:ℝ)^2) hfac]
  refine ⟨A,P.le hA,by exact_mod_cast hg,?_⟩
  intro X hX
  have hh := hP.dense A hA X hX
  have hhl := mul_le_mul_of_nonneg_left hh hk'.le
  change _ ≤ _ * (G.interedges X (A \ X)).card
  have he : (X.card : ℝ) * (A \ X).card ≤ 2*k*((G.interedges X (A \ X)).card : ℝ) := by
    unfold cross at hhl
    nlinarith only [hhl, congrArg (fun t : ℝ ↦ t*X.card*(A \ X).card) hfac]
  exact_mod_cast he

end EGCluster
