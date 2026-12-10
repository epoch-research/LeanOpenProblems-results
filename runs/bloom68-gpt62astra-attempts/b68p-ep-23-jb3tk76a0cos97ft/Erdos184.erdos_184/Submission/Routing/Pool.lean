import Submission.Routing.Families
import Submission.Routing.Degrees

/-! Aggregate the stores over unordered pairs (represented with smaller class
first). Defer all vertices of the selected bins and of high exceptional load. -/

noncomputable section
open Finset SimpleGraph
namespace EG.Routing
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ}

structure Pool (T : Classes G A m) where
  store : (i j : Fin T.r) → PairStore T i j

namespace Pool
variable {T : Classes G A m} (P : Pool T)

private def keys (r : ℕ) : Finset (Fin r × Fin r) := univ.filter fun ij => ij.1 < ij.2

private lemma mem_keys {r : ℕ} {i j : Fin r} (h : i < j) : (i,j) ∈ keys r :=
  mem_filter.mpr ⟨mem_univ _, h⟩

private lemma keys_card (r : ℕ) : (keys r).card ≤ r*r := by simpa using card_le_univ (keys r)

open Classical in
def H : ES V := (keys T.r).biUnion fun ij => (P.store ij.1 ij.2).cut

private def labels : Finset ℕ := (univ.image fun i : Fin T.r => T.ubin i) ∪
  (keys T.r).biUnion (fun ij => (P.store ij.1 ij.2).bins)

private def fiber (T : Classes G A m) (b : ℕ) : Finset V := univ.filter fun z => T.bin z = b

open Classical in
def S : Finset V := P.labels.biUnion (fiber T) ∪ heavy P.H (m^333333)

lemma smallH (hm : 1024 ≤ m) : P.H.card ≤ m^1215000 := by
  classical
  calc P.H.card ≤ (keys T.r).card * (2*m^1200000) := card_biUnion_le_card_mul _ _ _
         fun ij _ => (P.store ij.1 ij.2).cut_size
       _ ≤ (T.r*T.r)*(2*m^1200000) := Nat.mul_le_mul_right _ (keys_card _)
       _ ≤ _ := exception_budget hm T.rc

private lemma labels_card : P.labels.card ≤ T.r + (T.r*T.r)*3 := by
  classical
  apply (card_union_le ..).trans (Nat.add_le_add _ _)
  · exact card_image_le.trans (by simp)
  · exact (card_biUnion_le_card_mul _ _ 3 (fun ij _ => (P.store ij.1 ij.2).bin_count)).trans
      (Nat.mul_le_mul_right 3 (keys_card _))

lemma smallS (hm : 1024 ≤ m) : P.S.card ≤ m^985000 := by
  classical
  have hH := P.smallH hm
  have hh : (heavy P.H (m^333333)).card ≤ m^881668 := heavy_budget (f := 1215000) hm
    ((heavy_count ..).trans (Nat.mul_le_mul_left _ hH)) (by decide)
  apply (card_union_le ..).trans (le_trans (Nat.add_le_add _ hh) (vertex_budget hm T.rc))
  exact (card_biUnion_le_card_mul _ _ _ (fun j _ => T.small_bin j)).trans
    (Nat.mul_le_mul_right _ P.labels_card)

lemma lowH {x : V} (hx : x ∉ P.S) : load P.H x ≤ m^333333 := by
  classical
  by_contra! h
  exact hx (mem_union_right _ (mem_filter.mpr ⟨mem_univ x,h⟩))

private lemma in_bin {z : V} {l : ℕ} (hl : l ∈ P.labels) (hz : T.bin z = l) : z ∈ P.S := by
  classical
  exact mem_union_left _ (mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨mem_univ _,hz⟩⟩)

lemma incl_bin (i : ℕ) (hi : i < T.r) (z : V) (hz : T.bin z = T.ubin i) : z ∈ P.S :=
  P.in_bin (mem_union_left _ (mem_image_of_mem (fun i : Fin T.r => T.ubin i) (mem_univ ⟨i,hi⟩))) hz

lemma wit_sub : T.W ⊆ P.S := by
  classical
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  exact P.incl_bin i (mem_range.mp hi) z (T.wit_bin i (mem_range.mp hi) z hz)

private lemma stored_in_S {i j : Fin T.r} (hij : i < j) {t : Hop V} (ht : t ∈ (P.store i j).family) :
    t.verts ⊆ P.S := by
  classical
  intro z hz
  exact P.in_bin (mem_union_right _ (mem_biUnion.mpr
    ⟨(i,j),mem_keys hij,(P.store i j).binned t ht z hz⟩)) rfl

private def rising (i j : Fin T.r) := i < j ∧ m^1109000 ≤ (P.store i j).family.card

/-- The shadow graph on classes, with an edge exactly at a rich pair. -/
def Q : SimpleGraph (Fin T.r) where
  Adj i j := P.rising i j ∨ P.rising j i
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun i h => (lt_irrefl i) (h.elim And.left And.left)⟩

private lemma rising_of_miss {i j : Fin T.r} (hij : i < j) {t : Hop V} (hv : Valid T i j t)
    (hd : Disjoint t.edges P.H) : P.rising i j := by
  classical
  refine ⟨hij, (P.store i j).large_of_miss t hv (hd.mono_right ?_)⟩
  exact subset_biUnion_of_mem (fun ij : Fin T.r × Fin T.r => (P.store ij.1 ij.2).cut) (mem_keys hij)

lemma reachable_of_miss {i j : Fin T.r} {t : Hop V} (hv : Valid T i j t) (hd : Disjoint t.edges P.H) :
    P.Q.Reachable i j := by
  classical
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (show P.Q.Adj i j from .inl (P.rising_of_miss hij hv hd)).reachable
  · exact .rfl
  · exact (show P.Q.Adj i j from .inr (P.rising_of_miss hji (hv.rev T) (by simpa using hd))).reachable

lemma fresh {i j : Fin T.r} (hm : 1024 ≤ m) (hn : Fintype.card V ≤ m^1000001)
    (hadj : P.Q.Adj i j) (F : ES V) (hf : F.card ≤ m^1007200) :
    ∃ t, Valid T i j t ∧ t.verts ⊆ P.S ∧ Disjoint t.edges F ∧ ∀ z ∈ t.verts, load F z ≤ m^920000 := by
  classical
  have get {u v : Fin T.r} (h : P.rising u v) : ∃ t, Valid T u v t ∧ t.verts ⊆ P.S ∧
      Disjoint t.edges F ∧ ∀ z ∈ t.verts, load F z ≤ m^920000 := by
    obtain ⟨t,ht,hed,hl⟩ := fresh_member hm hn _ (P.store u v).sep h.2 F hf
    exact ⟨t,(P.store u v).valid t ht,P.stored_in_S h.1 ht,hed,hl⟩
  obtain hij | hji := hadj
  · exact get hij
  · obtain ⟨t,hv,hs,hd,hl⟩ := get hji
    exact ⟨t.rev,hv.rev T,by simpa using hs,by simpa using hd,by simpa using hl⟩

end Pool
end EG.Routing
