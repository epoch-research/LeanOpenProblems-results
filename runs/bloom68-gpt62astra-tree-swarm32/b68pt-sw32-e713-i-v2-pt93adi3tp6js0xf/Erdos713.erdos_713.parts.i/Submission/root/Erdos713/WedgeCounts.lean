import FormalConjecturesUtil

/-! # Dirty walks in a graph with bounded edge links

We work with an oriented base edge `a-u`. The interiors `b-v` of length-three
alternative paths are ordered so that `b` is adjacent to `u`. The local
assumption is a cover of this edge link. In particular endpoints of a maximal
collection of vertex-disjoint alternative paths supply a cover.
-/
namespace E713.Wedge

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

def common (G : SimpleGraph V) (a b : V) : Finset V := G.neighborFinset a ∩ G.neighborFinset b

@[simp] lemma mem_common {G : SimpleGraph V} {a b u : V} :
    u ∈ common G a b ↔ G.Adj a u ∧ G.Adj b u := by simp [common]

lemma common_comm (G : SimpleGraph V) (a b : V) : common G a b = common G b a := inter_comm ..

/-- The pair `b,v` is a nonbacktracking ear on the edge `a,u`. -/
def IsEar (G : SimpleGraph V) (a u b v : V) : Prop :=
  b ≠ a ∧ v ≠ u ∧ G.Adj u b ∧ G.Adj b v ∧ G.Adj v a

/-- Two-sided vertex cover of one oriented edge link. -/
def CoversAt (G : SimpleGraph V) (a u : V) (C S : Finset V) : Prop :=
  ∀ b v, IsEar G a u b v → b ∈ C ∨ v ∈ S

def HasBoundedCovers (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ a u, G.Adj a u → ∃ C S, C.card + S.card ≤ r ∧ CoversAt G a u C S

lemma common_subset (G : SimpleGraph V) {a u b : V} {C S : Finset V}
    (h : CoversAt G a u C S) (hb : G.Adj u b) (hne : b ≠ a) (hc : b ∉ C) :
    common G a b ⊆ insert u S := by
  intro v hv
  obtain ⟨hav,hbv⟩ := mem_common.mp hv
  by_cases eq : v = u
  · simp [eq]
  · have e := h b v ⟨hne, eq, hb, hbv, hav.symm⟩
    exact mem_insert.mpr (Or.inr <| e.resolve_left hc)

lemma heavy_mem (G : SimpleGraph V) {a u b : V} {C S : Finset V}
    (h : CoversAt G a u C S) (hb : G.Adj u b) (hne : b ≠ a)
    (hheavy : S.card + 1 < (common G a b).card) : b ∈ C := by
  by_contra hc
  exact (not_le_of_gt hheavy) ((card_le_card (common_subset G h hb hne hc)).trans (card_insert_le ..))

/-- A dirty wedge is backtracking, too heavy, or has a light alternative
    intermediate vertex across it. Thresholds for these two defects may
    differ. -/
def DirtyEnd (G : SimpleGraph V) (a u : V) (heavy light : ℕ) : Finset V :=
  (G.neighborFinset u).filter (fun b => b = a ∨ heavy < (common G a b).card ∨
    ∃ v ∈ common G a b, v ≠ u ∧ (common G u v).card ≤ light)

lemma dirty_subset (G : SimpleGraph V) {a u : V} {C S : Finset V}
    (h : CoversAt G a u C S) {heavy : ℕ} (hH : S.card + 1 ≤ heavy) (light : ℕ) :
    DirtyEnd G a u heavy light ⊆
      insert a (C ∪ (S.filter (fun v => (common G u v).card ≤ light)).biUnion (common G u)) := by
  intro b hbad
  obtain ⟨hu,hb⟩ := mem_filter.mp hbad
  have hub := (G.mem_neighborFinset u b).mp hu
  by_cases hba : b = a
  · simp [hba]
  by_cases hbC : b ∈ C
  · exact mem_insert_of_mem (mem_union_left _ hbC)
  have ha := common_subset G h hub hba hbC
  rcases hb with hbe | hheavy | ⟨v,hv,hne,hlight⟩
  · exact (hba hbe).elim
  · exact (hbC (heavy_mem G h hub hba (hH.trans_lt hheavy))).elim
  · refine mem_insert_of_mem <| mem_union_right _ <| mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨?_,hlight⟩,?_⟩
    · exact (mem_insert.mp (ha hv)).resolve_left hne
    · exact mem_common.mpr ⟨hub,(mem_common.mp hv).2.symm⟩

lemma dirty_card (G : SimpleGraph V) {a u : V} {C S : Finset V}
    (h : CoversAt G a u C S) {heavy : ℕ} (hH : S.card + 1 ≤ heavy) (light : ℕ) :
    (DirtyEnd G a u heavy light).card ≤ 1 + C.card + S.card * light := by
  let D := S.filter (fun v => (common G u v).card ≤ light)
  have ht : (D.biUnion (common G u)).card ≤ S.card * light := by
    calc
      _ ≤ ∑ v ∈ D, (common G u v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ D, light := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ _ := by simpa [D] using Nat.mul_le_mul_right light (card_filter_le S _)
  have hcard := card_le_card (dirty_subset G h hH light)
  have hc := card_insert_le a (C ∪ D.biUnion (common G u))
  have hu := card_union_le C (D.biUnion (common G u))
  change (DirtyEnd G a u heavy light).card ≤ (insert a (C ∪ D.biUnion (common G u))).card at hcard
  omega

lemma dirty_card_of_bounded (G : SimpleGraph V) {r heavy light : ℕ}
    (H : HasBoundedCovers G r) (hheavy : r + 1 ≤ heavy) {a u : V} (h : G.Adj a u) :
    (DirtyEnd G a u heavy light).card ≤ 1 + r + r * light := by
  obtain ⟨C,S,hCS,hC⟩ := H a u h
  refine (dirty_card G hC (by omega : S.card + 1 ≤ heavy) light).trans ?_
  gcongr <;> omega

lemma global_dirty (G : SimpleGraph V) {r heavy light : ℕ}
    (H : HasBoundedCovers G r) (hheavy : r + 1 ≤ heavy) :
    (∑ a, ∑ u ∈ G.neighborFinset a, (DirtyEnd G a u heavy light).card) ≤
       (2 * G.edgeFinset.card) * (1 + r + r * light) := by
  calc
    _ ≤ ∑ a, ∑ _u ∈ G.neighborFinset a, (1 + r + r * light) := by
      exact sum_le_sum fun a _ => sum_le_sum fun u hu => dirty_card_of_bounded G H hheavy
        ((G.mem_neighborFinset ..).mp hu)
    _ = _ := by simp [← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges]

/-- Too-heavy endpoint pairs through a fixed intermediate vertex.
    The upper bound is independent of the size of `N(u)`. -/
lemma heavy_with_backtrack (G : SimpleGraph V) {r heavy : ℕ}
    (H : HasBoundedCovers G r) (hheavy : r + 1 ≤ heavy) {a u : V} (hau : G.Adj a u) :
    ((G.neighborFinset u).filter fun b => b = a ∨ heavy < (common G a b).card).card ≤ r + 1 := by
  obtain ⟨C,S,hCS,hCov⟩ := H a u hau
  have hsub : ((G.neighborFinset u).filter fun b => b = a ∨ heavy < (common G a b).card) ⊆
      insert a C := by
    intro b hb
    obtain ⟨hu, h⟩ := mem_filter.mp hb
    by_cases eq : b = a
    · simp [eq]
    · exact mem_insert_of_mem <| heavy_mem G hCov ((G.mem_neighborFinset ..).mp hu) eq
        (by have := h.resolve_left eq; omega)
  exact (card_le_card hsub).trans ((card_insert_le ..).trans (by omega))

omit [Fintype V] in
lemma coversAt_mono {D G : SimpleGraph V} (h : D ≤ G) {a u : V} {C S : Finset V}
    (H : CoversAt G a u C S) : CoversAt D a u C S := by
  rintro b v ⟨hne₁,hne₂,h₁,h₂,h₃⟩
  exact H b v ⟨hne₁,hne₂,h h₁,h h₂,h h₃⟩

omit [Fintype V] in
lemma hasBoundedCovers_mono {D G : SimpleGraph V} (h : D ≤ G) {r : ℕ}
    (H : HasBoundedCovers G r) : HasBoundedCovers D r := by
  intro a u hau
  obtain ⟨C,S,hCS,hCov⟩ := H a u (h hau)
  exact ⟨C,S,hCS,coversAt_mono h hCov⟩

/-- The extra centers in a common neighborhood which are light to both
    logical endpoints. `T` is any additional set of vertices to avoid. -/
def Centers (G : SimpleGraph V) (a u b v : V) (heavy : ℕ) (T : Finset V) : Finset V :=
  (common G u v).filter fun x => x ∉ T ∧ x ≠ a ∧ x ≠ b ∧
    (common G a x).card ≤ heavy ∧ (common G b x).card ≤ heavy

lemma center_loss (G : SimpleGraph V) {r heavy : ℕ}
    (H : HasBoundedCovers G r) (hheavy : r + 1 ≤ heavy) {a u b v : V}
    (hau : G.Adj a u) (hbu : G.Adj b u) (T : Finset V) :
    (common G u v \ Centers G a u b v heavy T).card ≤ 2 * (r+1) + T.card := by
  let S (p : V) := (G.neighborFinset u).filter (fun x => x = p ∨ heavy < (common G p x).card)
  have hS (p) (hp : G.Adj p u) : (S p).card ≤ r+1 := heavy_with_backtrack G H hheavy hp
  have hsub : common G u v \ Centers G a u b v heavy T ⊆ T ∪ (S a ∪ S b) := by
    intro x h
    obtain ⟨hx, hn⟩ := mem_sdiff.mp h
    by_contra hf
    have ⟨hnT,hnA,hnB⟩ : x ∉ T ∧ x ∉ S a ∧ x ∉ S b := by simpa using hf
    have ha : x ≠ a ∧ (common G a x).card ≤ heavy := by simpa [S, (mem_common.mp hx).1] using hnA
    have hb : x ≠ b ∧ (common G b x).card ≤ heavy := by simpa [S, (mem_common.mp hx).1] using hnB
    exact hn (mem_filter.mpr ⟨hx,hnT,ha.1,hb.1,ha.2,hb.2⟩)
  have hs := card_le_card hsub
  have hA := hS a hau
  have hB := hS b hbu
  have hU := card_union_le (S a) (S b)
  have hV := card_union_le T (S a ∪ S b)
  omega

lemma center_card (G : SimpleGraph V) {r heavy : ℕ}
    (H : HasBoundedCovers G r) (hheavy : r + 1 ≤ heavy) {a u b v : V}
    (hau : G.Adj a u) (hbu : G.Adj b u) (T : Finset V) :
    (common G u v).card ≤ (Centers G a u b v heavy T).card + (2 * (r+1) + T.card) := by
  have := center_loss (v := v) G H hheavy hau hbu T
  have he := card_sdiff_add_card_eq_card (filter_subset _ _ : Centers G a u b v heavy T ⊆ common G u v)
  change (common G u v \ Centers G a u b v heavy T).card + (Centers G a u b v heavy T).card = _ at he
  omega

lemma exists_common_light (G : SimpleGraph V) {r heavy : ℕ}
    (H : HasBoundedCovers G r) (hheavy : r + 1 ≤ heavy) {a u b v : V}
    (hau : G.Adj a u) (hbu : G.Adj b u) (T : Finset V)
    (hsize : 2 * (r+1) + T.card < (common G u v).card) :
    ∃ x ∈ (common G u v), x ∉ T ∧ x ≠ a ∧ x ≠ b ∧
      (common G a x).card ≤ heavy ∧ (common G b x).card ≤ heavy := by
  have h := center_card (v := v) G H hheavy hau hbu T
  have hpos : 0 < (Centers G a u b v heavy T).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  exact ⟨x, mem_filter.mp hx⟩

end
end E713.Wedge
