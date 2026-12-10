import Submission.ReplayDefs

/-! # Extension over the full history of layers -/

namespace Mask595

open Set Cardinal

section

variable {V : Type} {G : SimpleGraph V} {c : V → V → ℕ}
variable (d : (i : Stage) → Layer G c i)

/-- All vertices retained by at least one layer. -/
def totalKeep : Set V := ⋃ i, (d i).keep

/-- All packet vertices selected for label `a`, across all stages. -/
def totalChoice (a : Row) : Set V := ⋃ i, selected (d i).p ((d i).C a)

private theorem keep_sub_old {i j : Stage} (h : i < j) :
    (d i).keep ⊆ oldSet (fun s : Iio j ↦ d s.val) :=
  fun _ hv ↦ mem_iUnion.mpr ⟨⟨i, h⟩, hv⟩

variable (D : ∀ i, Fits (fun h : Iio i ↦ d h.val) (d i))
include D

private theorem later_layer_disjoint_keep {i j : Stage} (h : i < j) :
    Disjoint (layerSet (d j).p) (d i).keep := by
  apply disjoint_left.mpr
  rintro _ ⟨x, k, rfl⟩ hv
  exact (D j).fresh x k (keep_sub_old d h hv)

private theorem layer_indep (i : Stage) {u v : V} (hu : u ∈ layerSet (d i).p)
    (hv : v ∈ layerSet (d i).p) : ¬G.Adj u v := by
  obtain ⟨x, k, rfl⟩ := hu
  obtain ⟨y, l, rfl⟩ := hv
  exact (D i).indep x k y l

/-- Freshness separates different stages; injectivity recovers the row within a stage. -/
private theorem choices_disjoint {a b : Row} (hab : a ≠ b) :
    Disjoint (totalChoice d a) (totalChoice d b) := by
  apply disjoint_left.mpr
  intro v hva hvb
  obtain ⟨i, hi⟩ := mem_iUnion.mp hva
  obtain ⟨j, hj⟩ := mem_iUnion.mp hvb
  have hil := selected_sub _ _ hi
  have hjl := selected_sub _ _ hj
  rcases lt_trichotomy i j with h | h | h
  · exact disjoint_left.mp (later_layer_disjoint_keep d D h) hjl ((d i).keep_layer hil)
  · subst j
    obtain ⟨x, hx, k, rfl⟩ := hi
    obtain ⟨y, hy, l, he⟩ := hj
    have ep : (y, l) = (x, k) := (D i).inj he
    have er : y = x := congrArg Prod.fst ep
    exact disjoint_left.mp ((d i).disj a b hab) hx (er ▸ hy)
  · exact disjoint_left.mp (later_layer_disjoint_keep d D h) hil ((d j).keep_layer hjl)

/-- A choice for `a` in another label's mask cannot come from that mask's history. -/
private theorem layer_of_other_mask {a b : Row} (hba : b ≠ a) {i : Stage} {v : V}
    (hv : v ∈ totalChoice d a) (hm : v ∈ (d i).mask b) : v ∈ layerSet (d i).p := by
  rw [(D i).masks b] at hm
  rcases hm with hl | hh
  · exact hl
  · obtain ⟨s, hs⟩ := mem_iUnion.mp hh
    exact (disjoint_left.mp (choices_disjoint d D hba) (mem_iUnion.mpr ⟨s.val, hs⟩) hv).elim

/-- At a latest vertex of a purported triangle, the two neighbors would both
belong to the independent layer of a single source. -/
theorem totalChoice_triangleFree (a : Row) (ha : ∀ i (q : (d i).Q), (d i).source q ≠ a) :
    ∀ u ∈ totalChoice d a, ∀ v ∈ totalChoice d a, ∀ w ∈ totalChoice d a,
      G.Adj u v → G.Adj u w → G.Adj v w → False := by
  have latest {i j l : Stage} {u v w : V} (hji : j ≤ i) (hli : l ≤ i)
      (hu : u ∈ selected (d i).p ((d i).C a)) (hv : v ∈ selected (d j).p ((d j).C a))
      (hw : w ∈ selected (d l).p ((d l).C a))
      (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) : False := by
    have hul := selected_sub _ _ hu
    have old {s : Stage} (hs : s ≤ i) {y : V} (hy : y ∈ layerSet (d s).p) (huy : G.Adj u y) :
        y ∈ oldSet (fun h : Iio i ↦ d h.val) := by
      rcases lt_or_eq_of_le hs with h | h
      · exact keep_sub_old d h ((d s).keep_layer hy)
      · subst s
        exact (layer_indep d D i hul hy huy).elim
    have hvo := old hji (selected_sub _ _ hv) huv
    have hwo := old hli (selected_sub _ _ hw) huw
    obtain ⟨x, k, rfl⟩ := hul
    rcases (D i).trace x k with hnone | ⟨s, q, hq⟩
    · exact hnone v hvo huv
    · apply layer_indep d D s.val _ _ hvw
      · exact layer_of_other_mask d D (ha s.val q) (mem_iUnion.mpr ⟨j, hv⟩) (hq v hvo huv)
      · exact layer_of_other_mask d D (ha s.val q) (mem_iUnion.mpr ⟨l, hw⟩) (hq w hwo huw)
  intro u hu v hv w hw huv huw hvw
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu
  obtain ⟨j, hj⟩ := mem_iUnion.mp hv
  obtain ⟨k, hk⟩ := mem_iUnion.mp hw
  rcases le_total (max i j) k with h | h
  · exact latest ((le_max_left i j).trans h) ((le_max_right i j).trans h) hk hi hj
      huw.symm hvw.symm huv
  · rcases le_total i j with hij | hji
    · rw [max_eq_right hij] at h
      exact latest hij h hj hi hk huv.symm hvw huw
    · rw [max_eq_left hji] at h
      exact latest hji h hi hj hk huv huw hvw

/-- Inside a retained set, choices can only come from the current layer or its history. -/
private theorem choice_in_keep {i : Stage} {a : Row} {v : V} (hv : v ∈ (d i).keep)
    (hc : v ∈ totalChoice d a) : v ∈ (d i).mask a := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hc
  rw [(D i).masks a]
  rcases lt_trichotomy j i with h | h | h
  · exact Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)
  · subst j
    exact Or.inl (selected_sub _ _ hj)
  · exact (disjoint_left.mp (later_layer_disjoint_keep d D h) (selected_sub _ _ hj) hv).elim

end

/-- Extend once over the union, prescribing exactly the chosen packet vertices as neighbors. -/
theorem findTop {V : Type} {G : SimpleGraph V} {c : V → V → ℕ} (E : CanExtend G)
    (d : (i : Stage) → Layer G c i) (D : ∀ i, Fits (fun h : Set.Iio i ↦ d h.val) (d i))
    (a : Row) (ha : ∀ i (q : (d i).Q), (d i).source q ≠ a) :
    ∃ t, ∀ i, t ∉ (d i).keep ∧ (∀ v ∈ (d i).keep, G.Adj t v → v ∈ (d i).mask a) ∧
      (∀ x ∈ (d i).C a, ∀ k, G.Adj t ((d i).p x k)) := by
  have small : #(totalKeep d) ≤ budget :=
    small_union (fun i ↦ (d i).keep) stage_le_budget (fun i ↦ (d i).small)
  have sub : totalChoice d a ⊆ totalKeep d := by
    intro v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨i, (d i).keep_layer (selected_sub _ _ hi)⟩
  obtain ⟨t, ht, htrace⟩ := E _ _ small sub (totalChoice_triangleFree d D a ha)
  refine ⟨t, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · exact fun hi ↦ ht (mem_iUnion.mpr ⟨i, hi⟩)
  · intro v hv htv
    exact choice_in_keep d D hv ((htrace v (mem_iUnion.mpr ⟨i, hv⟩)).mp htv)
  · intro x hx k
    have hc : (d i).p x k ∈ totalChoice d a := mem_iUnion.mpr ⟨i, ⟨x, hx, k, rfl⟩⟩
    exact (htrace _ (sub hc)).mpr hc

end Mask595
