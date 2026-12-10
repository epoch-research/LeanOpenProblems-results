import Submission.Core
import Submission.HierarchyParameters

/-! # Robust blocks for a dense marked kernel

`dense_hierarchy` is the natural-number form; `dense_hierarchy_of_log_degree`
uses exactly the density and marking inequalities of `EGSolve.DenseInput`.
Both return the *same* ranks for every kept block. No return sampling or
routing hypothesis is used. All block and separator vertices are Finsets of
the original vertex type.
-/

open Finset SimpleGraph Filter
open scoped Classical

namespace EGSolve.Hierarchy

universe u
variable {V : Type u} {G : SimpleGraph V} {U B : Finset V} {k d old big q : ℕ}

/-- Application with an explicit deleted Finset. `Z` may include vertices
outside the current block. -/
theorem Robust.after_delete (h : Robust G B k big) (Z A C : Finset V) (hz : Z.card ≤ k)
    (hparts : A ∪ C = B \ Z) (ha : A.Nonempty) (hc : C.Nonempty) (hj : Disjoint A C) :
    (∃ v ∈ A, big < degreeTo G C v) ∨ (∃ v ∈ C, big < degreeTo G A v) := by
  have hs : B \ (A ∪ C) ⊆ Z := by
    intro x hx
    obtain ⟨hb,hm⟩ := mem_sdiff.mp hx
    rw [hparts] at hm
    by_contra hn
    exact hm (mem_sdiff.mpr ⟨hb,hn⟩)
  exact h A C ⟨ha,hc,hj,hparts ▸ sdiff_subset,(card_le_card hs).trans hz⟩

/-- All physical edges between *distinct* members of `P`. -/
def crossGraph (G : SimpleGraph V) (P : Finset (Finset V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ x ∈ A ∧ y ∈ B
  symm := ⟨fun _ _ ⟨h,A,hA,B,hB,hn,hx,hy⟩ => ⟨h.symm,B,hB,A,hA,hn.symm,hy,hx⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem crossGraph_le (G : SimpleGraph V) (P : Finset (Finset V)) : crossGraph G P ≤ G :=
  fun _ _ h => h.1

variable [Fintype V] {P : Finset (Finset V)}

/-- Equivalent graph form of the certificate's aggregate crossing bound. -/
theorem Blocks.cross_maxDegree (h : Blocks G U q d k old big P) :
    (crossGraph G P).maxDegree ≤ (2*q)*old := by
  classical
  apply maxDegree_le_of_forall_degree_le
  intro v
  rw [← degreeTo_univ]
  by_cases hv : v ∈ cover P
  · obtain ⟨B,hB,hv⟩ := mem_cover.mp hv
    apply le_trans ?_ (h.cross B hB v hv)
    apply card_le_card
    intro x hx
    obtain ⟨hadj,A,hA,C,hC,hne,hvA,hxC⟩ := (mem_filter.mp hx).2
    have he := eq_of_common_vertex h.pairwise hB hA hv hvA
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_cover.mpr ⟨C,hC,hxC⟩,fun hxB =>
      hne (he.symm.trans (eq_of_common_vertex h.pairwise hB hC hxB hxC))⟩,hadj⟩
  · have hzero : univ.filter ((crossGraph G P).Adj v) = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro x _ ⟨_,A,hA,_,_,_,hvA,_⟩
      exact hv (mem_cover.mpr ⟨A,hA,hvA⟩)
    simp [degreeTo,hzero]

/-- Finset degree agrees with the internal degree on the induced graph. -/
theorem degreeTo_induce (G : SimpleGraph V) (B : Finset V) (v : B) :
    degreeTo G B v = (G.induce (B : Set V)).degree v := by
  classical
  have h := congrArg Finset.card (map_neighborFinset_induce (G := G) (s := (B : Set V)) v)
  rw [card_map,card_neighborFinset_eq_degree,toFinset_coe] at h
  have irrel {W : Type u} (H : SimpleGraph W) (w : W) (a b : Fintype (H.neighborSet w)) :
      @SimpleGraph.degree _ H w a = @SimpleGraph.degree _ H w b := by rw [Subsingleton.elim a b]
  refine Eq.trans ?_ (h.symm.trans (irrel _ _ _ _))
  unfold degreeTo
  congr 1
  ext x
  simp [and_comm]

/-- Apply the finite selection theorem at a physical order with verified scales. -/
theorem Scales.blocks {n : ℕ} (h : Scales n) (G : SimpleGraph V) (U : Finset V) (d : ℕ)
    (hcard : Fintype.card V = n) (hU : n ≤ 6*U.card) (hd : n ≤ Q n*d)
    (hdeg : ∀ v, d ≤ G.degree v) :
    ∃ old big P, RankBounds n old big ∧ Blocks G U (Q n) d (K n) old big P := by
  subst n
  let n := Fintype.card V
  have hn : 0 < n := h.n_pos
  have hq : 0 < Q n := (by decide : 0 < 2).trans_le (two_le_Q n)
  have hslack := Nat.le_of_mul_le_mul_left (h.split_slack.trans hd) hq
  have hloss := Nat.le_of_mul_le_mul_left (h.mark_slack.trans hU) (by decide : 0 < 6)
  obtain ⟨i,hi,P,hP⟩ := select_rank U hq hn (by omega) hd hdeg hslack hloss
  exact ⟨_,_,P,rankBounds_of_index hi,hP⟩

/-- Dense kernel with an integer lower bound on every degree. `n ≤ Q n*d`
is the unrounded rational density condition. -/
theorem dense_hierarchy : ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    (U : Finset V) (d : ℕ), Fintype.card V = n → n ≤ 6*U.card → n ≤ Q n*d →
    (∀ v, d ≤ G.degree v) →
    ∃ old big P, Scales n ∧ RankBounds n old big ∧ Blocks G U (Q n) d (K n) old big P := by
  filter_upwards [eventually_scales] with n h
  intro V _ G U d hcard hU hd hdeg
  obtain ⟨old,big,P,r,b⟩ := h.blocks G U d hcard hU hd hdeg
  exact ⟨old,big,P,h,r,b⟩

/-- Dense-input interface, using the actual minimum degree. The output also
records the rounded density inequality for that degree. -/
theorem dense_hierarchy_of_log_degree : ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    (U : Finset V), Fintype.card V = n → n ≤ 6*U.card →
    (∀ v, (n : ℝ) ≤ (G.degree v : ℝ)*(Real.log (n : ℝ))^4) →
    ∃ old big P, Scales n ∧ RankBounds n old big ∧ n ≤ Q n*G.minDegree ∧
      Blocks G U (Q n) G.minDegree (K n) old big P := by
  classical
  filter_upwards [eventually_scales] with n h
  intro V _ G U hcard hU hdeg
  have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ h.n_pos)
  obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
  have hd : n ≤ Q n*G.minDegree := by
    rw [hv]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,mul_comm]
    exact (hdeg v).trans (mul_le_mul_of_nonneg_left (log_pow_le_Q n) (Nat.cast_nonneg _))
  obtain ⟨old,big,P,r,b⟩ := h.blocks G U G.minDegree hcard hU hd G.minDegree_le_degree
  exact ⟨old,big,P,h,r,hd,b⟩

end EGSolve.Hierarchy
