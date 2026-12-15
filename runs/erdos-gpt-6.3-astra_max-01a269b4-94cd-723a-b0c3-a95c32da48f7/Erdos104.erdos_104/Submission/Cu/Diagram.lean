import Submission.Cu.Shapes
import Submission.Cu.DiagramSelect

/-! Extraction of a generic diagram from the disjoint-subset addition table. -/

noncomputable section
namespace Erdos104.Cu

variable {K : Type} [Field K] [CharZero K]

namespace Extract

/-- A variation of the vertex is determined by those of the first two centers.
By independence it can be reproduced while fixing the third axis. -/
theorem vertex_generic {k X Y Z U V W T : Subfield K} {a b c p : Pt K}
    (h : Cube k X Y Z U V W T) (cell : Cell p a b c)
    (ma : contained a X) (mb : contained b Y) (gp : generic k p) : generic Z p := by
  have lift (x : K) (hx : ¬ Alg k x) (dep : ∀ D, fixed D p → D x = 0) : ¬ Alg Z x := by
    intro alg
    apply hx
    apply (alg_iff_der _ _).mpr
    intro D hD
    obtain ⟨G,gx,gy,gz⟩ := h.ind D D 0 hD hD (fun _ _ ↦ rfl)
    have fa : fixed (D-G) a := ⟨sub_eq_zero.mpr (gx _ ma.1).symm, sub_eq_zero.mpr (gx _ ma.2).symm⟩
    have fb : fixed (D-G) b := ⟨sub_eq_zero.mpr (gy _ mb.1).symm, sub_eq_zero.mpr (gy _ mb.2).symm⟩
    have fp := common cell.ia cell.ib (different cell.ab) fa fb
    exact (sub_eq_zero.mp (dep (D-G) fp)).trans ((alg_iff_der Z x).mp alg G (fun z hz ↦ gz z hz))
  exact ⟨lift _ gp.1 (fun _ hp ↦ hp.1),lift _ gp.2 (fun _ hp ↦ hp.2)⟩

theorem realize [IsAlgClosed K] {ι : Type} [DecidableEq ι]
    {t : Table K ι} {m : Marks ι} {k : Subfield K} {d : ℕ} (b : Bounds t m k d) :
    ∃ q : Diagram K, ∃ s : Finset K, (∀ x ∈ s, x ∈ q.Z) ∧ ∀ x ∈ q.Z, Alg (Adj q.k s) x := by
  have : Countable k := b.small
  obtain ⟨L,hL,safe⟩ := safe_set t k
  obtain ⟨I,J,H,hi,hj,hd,hI,hJ,cube⟩ := select b hL
  let a := t.A (tag m I 0)
  let a' := t.B (tag m J 1)
  let c := t.C (tags m (I ∪ J) 0 1)
  let p := t.P (tag m I 0) (tag m J 1)
  have ne : (0 : Fin 3) ≠ 1 := by decide
  have cell : Cell p a a' c := tagged_cell t hi hj hd ne
  have ma : contained a (fieldOf k t m I) := contained_point k t m I (.inl 0)
  have mb : contained a' (fieldOf k t m J) := contained_point k t m J (.inr (.inl 1))
  have mc : contained c (fieldOf k t m (I ∪ J)) :=
    contained_point k t m (I ∪ J) (.inr (.inr ⟨(0,1),ne⟩))
  have ga : generic k a := by
    by_contra h
    exact hI fun _ hx ↦ safe.A _ h (Finset.mem_insert_of_mem hx)
  have gb : generic k a' := by
    by_contra h
    exact hJ fun _ hx ↦ safe.B _ h (Finset.mem_insert_of_mem hx)
  have gc : generic k c := by
    by_contra h
    exact hI fun _ hx ↦ safe.C _ h (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl hx))))
  have gp : generic k p := by
    by_contra h
    exact hI fun _ hx ↦ safe.P _ _ (tag_disjoint hi hj hd ne) h (Finset.mem_insert_of_mem hx)
  let q : Diagram K := {
    k := k
    X := fieldOf k t m I
    Y := fieldOf k t m J
    Z := fieldOf k t m H
    U := fieldOf k t m (I ∪ J)
    V := fieldOf k t m (I ∪ H)
    W := fieldOf k t m (J ∪ H)
    T := fieldOf k t m (I ∪ J ∪ H)
    cube := cube
    small := small_piece k (state t m H)
    closed := closed_ac (Adj k (Set.range (state t m H)))
    p := p
    a := a
    b := a'
    c := c
    cell := cell
    ga := ga
    gb := gb
    gc := gc
    gp := vertex_generic cube cell ma mb gp
    ma := ma
    mb := mb
    mc := mc
    st := t.st
    pr := preserves_piece t.invol b.pres (state_st t m H)
    sa := t.sa _
    sb := t.sb _
    sc := t.sc _ }
  exact ⟨q, finite_piece k (state t m H)⟩

end Extract

variable [IsAlgClosed K]

/-- The third axis can be taken algebraic over a finite state adjoined to the base. -/
theorem table_diagram_finite [Uncountable K] {ι : Type} [Uncountable ι] (t : Table K ι) :
    ∃ d : Diagram K, ∃ s : Finset K, (∀ x ∈ s, x ∈ d.Z) ∧ ∀ x ∈ d.Z, Alg (Adj d.k s) x := by
  classical
  let m : Extract.Marks ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  obtain ⟨k,d,b⟩ := Extract.bounds_exist t m
  exact Extract.realize b

theorem table_diagram [Uncountable K] {ι : Type} [Uncountable ι] (t : Table K ι) :
    Nonempty (Diagram K) := by
  obtain ⟨d,_⟩ := table_diagram_finite t
  exact ⟨d⟩

end Erdos104.Cu
