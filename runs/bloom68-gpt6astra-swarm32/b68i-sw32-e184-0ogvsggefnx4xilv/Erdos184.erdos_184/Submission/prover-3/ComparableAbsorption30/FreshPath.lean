import FormalConjecturesUtil

/-!
# Actual-vertex length-three paths and fresh spoke lists

All paths in this file are functions into the original vertex type.  No global
separation between terminal and internal roles, degree hypothesis, or nonempty
vertex-type hypothesis is used.  A bank is an explicit finite set of unordered
edges with a fixed owner.  In particular, the counting lemmas charge only the
intersection of the used edges with that bank.
-/

namespace ComparableAbsorption30

variable {V : Type*}

/- ## Pure finite-indexed paths -/

/-- The unordered edge at position `i` of a vertex-indexed path. -/
def pathEdge {l : ℕ} (p : Fin (l + 1) → V) (i : Fin l) : Sym2 V :=
  s(p i.castSucc, p i.succ)

/-- Vertex injectivity implies injectivity of the consecutive unordered edges. -/
theorem pathEdge_injective {l : ℕ} {p : Fin (l + 1) → V}
    (hp : Function.Injective p) : Function.Injective (pathEdge p) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hv := congrArg Fin.val (hp h₁)
    exact Fin.ext hv
  · have hv₁ := congrArg Fin.val (hp h₁)
    have hv₂ := congrArg Fin.val (hp h₂)
    simp only [Fin.val_castSucc, Fin.val_succ] at hv₁ hv₂
    omega

/-- Reindex a path when its length parameter is propositionally, rather than
merely definitionally, equal to the desired length. -/
def castPath {l m : ℕ} (h : l = m) (p : Fin (l + 1) → V) : Fin (m + 1) → V :=
  fun i => p (Fin.cast (congrArg (fun n => n + 1) h.symm) i)

@[simp] theorem castPath_rfl {l : ℕ} (p : Fin (l + 1) → V) :
    castPath rfl p = p := rfl

@[simp] theorem castPath_zero {l m : ℕ} (h : l = m) (p : Fin (l + 1) → V) :
    castPath h p 0 = p 0 := by
  subst m
  rfl

@[simp] theorem castPath_last {l m : ℕ} (h : l = m) (p : Fin (l + 1) → V) :
    castPath h p (Fin.last m) = p (Fin.last l) := by
  subst m
  rfl

theorem castPath_injective {l m : ℕ} (h : l = m) {p : Fin (l + 1) → V}
    (hp : Function.Injective p) : Function.Injective (castPath h p) := by
  subst m
  exact hp

theorem castPath_adjacent {l m : ℕ} (h : l = m) (G : SimpleGraph V)
    {p : Fin (l + 1) → V} (hp : ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)) :
    ∀ i : Fin m, G.Adj (castPath h p i.castSucc) (castPath h p i.succ) := by
  subst m
  exact hp

/-- The actual original-vertex path `[a, u, v, b]`.  The type is definitionally
`Fin 4 → V`, and also directly fits interfaces using `Fin (l + 1) → V`. -/
def length3Path (a u v b : V) : Fin (3 + 1) → V := ![a, u, v, b]

@[simp] theorem length3Path_zero (a u v b : V) : length3Path a u v b 0 = a := rfl

@[simp] theorem length3Path_one (a u v b : V) : length3Path a u v b 1 = u := rfl

@[simp] theorem length3Path_two (a u v b : V) : length3Path a u v b 2 = v := rfl

@[simp] theorem length3Path_three (a u v b : V) : length3Path a u v b 3 = b := rfl

@[simp] theorem length3Path_last (a u v b : V) :
    length3Path a u v b (Fin.last 3) = b := rfl

/-- Only the six local inequalities are needed; no global role separation is
assumed. -/
theorem length3Path_injective {a u v b : V} (huv : u ≠ v) (hab : a ≠ b)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    Function.Injective (length3Path a u v b) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [length3Path]

theorem length3Path_adjacent (G : SimpleGraph V) {a u v b : V}
    (hau : G.Adj a u) (huv : G.Adj u v) (hvb : G.Adj v b) :
    ∀ i : Fin 3,
      G.Adj (length3Path a u v b i.castSucc) (length3Path a u v b i.succ) := by
  intro i
  fin_cases i <;> simp_all [length3Path]

/- ## Finite footprints, with no ambient finiteness assumption -/

section Finsets

variable [DecidableEq V]

/-- The edge footprint of any finite-indexed path. -/
def pathEdges {l : ℕ} (p : Fin (l + 1) → V) : Finset (Sym2 V) :=
  Finset.univ.image (pathEdge p)

/-- The internal vertices, excluding precisely the first and last indices. -/
def pathInternalVertices {l : ℕ} (p : Fin (l + 1) → V) : Finset V :=
  (Finset.univ.filter (fun i : Fin (l + 1) => i ≠ 0 ∧ i ≠ Fin.last l)).image p

@[simp] theorem mem_pathEdges {l : ℕ} {p : Fin (l + 1) → V} {e : Sym2 V} :
    e ∈ pathEdges p ↔ ∃ i : Fin l, pathEdge p i = e := by
  simp [pathEdges]

@[simp] theorem mem_pathInternalVertices {l : ℕ} {p : Fin (l + 1) → V} {x : V} :
    x ∈ pathInternalVertices p ↔
      ∃ i : Fin (l + 1), i ≠ 0 ∧ i ≠ Fin.last l ∧ p i = x := by
  simp [pathInternalVertices, and_assoc]

theorem card_pathEdges {l : ℕ} {p : Fin (l + 1) → V}
    (hp : Function.Injective p) : (pathEdges p).card = l := by
  rw [pathEdges, Finset.card_image_of_injective _ (pathEdge_injective hp)]
  simp

theorem pathEdges_subset_edgeSet {l : ℕ} (G : SimpleGraph V)
    {p : Fin (l + 1) → V} (hp : ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)) :
    (pathEdges p : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨i, rfl⟩ := mem_pathEdges.mp he
  exact hp i

@[simp] theorem pathEdges_castPath {l m : ℕ} (h : l = m) (p : Fin (l + 1) → V) :
    pathEdges (castPath h p) = pathEdges p := by
  subst m
  rfl

@[simp] theorem pathInternalVertices_castPath {l m : ℕ} (h : l = m)
    (p : Fin (l + 1) → V) :
    pathInternalVertices (castPath h p) = pathInternalVertices p := by
  subst m
  rfl

@[simp] theorem length3Path_internalVertices (a u v b : V) :
    pathInternalVertices (length3Path a u v b) = {u, v} := by
  ext x
  simp only [mem_pathInternalVertices, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hzero, hlast, hix⟩
    fin_cases i
    · exact (hzero rfl).elim
    · exact Or.inl hix.symm
    · exact Or.inr hix.symm
    · exact (hlast rfl).elim
  · rintro (rfl | rfl)
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨2, by decide, by decide, rfl⟩

/-- A set-valued version of the internal-vertex calculation. -/
theorem length3Path_internalSet (a u v b : V) :
    {x | ∃ i : Fin (3 + 1), i ≠ 0 ∧ i ≠ Fin.last 3 ∧ length3Path a u v b i = x} =
      ({u, v} : Set V) := by
  ext x
  simp only [Set.mem_ofPred_eq, ← mem_pathInternalVertices,
    length3Path_internalVertices, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]

@[simp] theorem length3Path_edges (a u v b : V) :
    pathEdges (length3Path a u v b) = {s(a, u), s(u, v), s(v, b)} := by
  ext e
  simp [pathEdges, pathEdge, length3Path, Fin.exists_fin_succ, eq_comm]

theorem length3Path_edges_card {a u v b : V} (huv : u ≠ v) (hab : a ≠ b)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    (pathEdges (length3Path a u v b)).card = 3 :=
  card_pathEdges (length3Path_injective huv hab hau hav hbu hbv)

/-- The graph-facing injectivity wrapper, with terminals outside the two
internal vertices.  No conditions on other tokens or vertex roles are needed. -/
theorem length3Path_injective_of_adj (G : SimpleGraph V) {a u v b : V}
    (huv : G.Adj u v) (hab : a ≠ b)
    (ha : a ∉ ({u, v} : Finset V)) (hb : b ∉ ({u, v} : Finset V)) :
    Function.Injective (length3Path a u v b) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  exact length3Path_injective huv.ne hab ha.1 ha.2 hb.1 hb.2

/-- All length-three path facts bundled for a metadata constructor. -/
theorem length3Path_spec (G : SimpleGraph V) {a u v b : V}
    (hau : G.Adj a u) (huv : G.Adj u v) (hvb : G.Adj v b) (hab : a ≠ b)
    (ha : a ∉ ({u, v} : Finset V)) (hb : b ∉ ({u, v} : Finset V)) :
    Function.Injective (length3Path a u v b) ∧
    (∀ i : Fin 3,
      G.Adj (length3Path a u v b i.castSucc) (length3Path a u v b i.succ)) ∧
    length3Path a u v b 0 = a ∧ length3Path a u v b (Fin.last 3) = b ∧
    pathInternalVertices (length3Path a u v b) = {u, v} ∧
    pathEdges (length3Path a u v b) = {s(a, u), s(u, v), s(v, b)} ∧
    (pathEdges (length3Path a u v b)).card = 3 := by
  have hinj := length3Path_injective_of_adj G huv hab ha hb
  exact ⟨hinj, length3Path_adjacent G hau huv hvb, rfl, rfl,
    length3Path_internalVertices a u v b, length3Path_edges a u v b,
    card_pathEdges hinj⟩

/-- An existential wrapper using only the generic finite-indexed path API. -/
theorem exists_length3Path (G : SimpleGraph V) {a u v b : V}
    (hau : G.Adj a u) (huv : G.Adj u v) (hvb : G.Adj v b) (hab : a ≠ b)
    (ha : a ∉ ({u, v} : Finset V)) (hb : b ∉ ({u, v} : Finset V)) :
    ∃ p : Fin (3 + 1) → V, Function.Injective p ∧
      (∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ)) ∧
      p 0 = a ∧ p (Fin.last 3) = b ∧
      pathInternalVertices p = {u, v} ∧
      pathEdges p = {s(a, u), s(u, v), s(v, b)} ∧ (pathEdges p).card = 3 :=
  ⟨length3Path a u v b, length3Path_spec G hau huv hvb hab ha hb⟩

/- ## Fixed-owner physical banks and fresh neighbors -/

/-- The finite physical edge bank with owner `u` and terminal list `N`. -/
def neighborBank (u : V) (N : Finset V) : Finset (Sym2 V) :=
  N.image (fun a => s(u, a))

/-- Exactly those listed vertices whose owned spoke is unused and which are
not forbidden.  This is a set of actual vertices, not copies of vertex roles. -/
def freshNeighbors (u : V) (N : Finset V) (used : Finset (Sym2 V))
    (forbidden : Finset V) : Finset V :=
  N.filter (fun a => s(u, a) ∉ used ∧ a ∉ forbidden)

omit [DecidableEq V] in
/-- Fixed-owner unordered pairs are injective, including in the presence of
loops in an arbitrary input list.  Graph-neighbor lists of course have none. -/
theorem fixedOwnerEdge_injective (u : V) :
    Function.Injective (fun a : V => s(u, a)) :=
  (Sym2.mkEmbedding u).injective

@[simp] theorem mem_neighborBank {u a : V} {N : Finset V} :
    s(u, a) ∈ neighborBank u N ↔ a ∈ N := by
  simp only [neighborBank, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hba⟩
    exact fixedOwnerEdge_injective u hba ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

@[simp] theorem card_neighborBank (u : V) (N : Finset V) :
    (neighborBank u N).card = N.card :=
  Finset.card_image_of_injective N (fixedOwnerEdge_injective u)

theorem neighborBank_mono {u : V} {A N : Finset V} (h : A ⊆ N) :
    neighborBank u A ⊆ neighborBank u N :=
  Finset.image_subset_image h

theorem neighborBank_subset_edgeSet (G : SimpleGraph V) {u : V} {N : Finset V}
    (hN : ∀ a ∈ N, G.Adj u a) : (neighborBank u N : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  exact hN a ha

@[simp] theorem mem_freshNeighbors {u a : V} {N : Finset V}
    {used : Finset (Sym2 V)} {forbidden : Finset V} :
    a ∈ freshNeighbors u N used forbidden ↔
      a ∈ N ∧ s(u, a) ∉ used ∧ a ∉ forbidden := by
  simp [freshNeighbors]

theorem freshNeighbors_subset (u : V) (N : Finset V) (used : Finset (Sym2 V))
    (forbidden : Finset V) : freshNeighbors u N used forbidden ⊆ N :=
  Finset.filter_subset _ _

theorem freshNeighbors_disjoint_forbidden (u : V) (N : Finset V)
    (used : Finset (Sym2 V)) (forbidden : Finset V) :
    Disjoint (freshNeighbors u N used forbidden) forbidden := by
  apply Finset.disjoint_left.mpr
  intro a ha
  exact (mem_freshNeighbors.mp ha).2.2

theorem neighborBank_freshNeighbors_disjoint_used (u : V) (N : Finset V)
    (used : Finset (Sym2 V)) (forbidden : Finset V) :
    Disjoint (neighborBank u (freshNeighbors u N used forbidden)) used := by
  apply Finset.disjoint_left.mpr
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  exact (mem_freshNeighbors.mp ha).2.1

/-- The exact number of listed vertices lost to already-used owned spokes.
No ambient graph degree, total used-edge bound, or global disjointness is used. -/
theorem card_usedNeighbors (u : V) (N : Finset V) (used : Finset (Sym2 V)) :
    (N.filter (fun a => s(u, a) ∈ used)).card = (used ∩ neighborBank u N).card := by
  have himage :
      (N.filter (fun a => s(u, a) ∈ used)).image (fun a => s(u, a)) =
        used ∩ neighborBank u N := by
    ext e
    constructor
    · rintro he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2,
        mem_neighborBank.mpr (Finset.mem_filter.mp ha).1⟩
    · intro he
      obtain ⟨hused, hbank⟩ := Finset.mem_inter.mp he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbank
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hused⟩, rfl⟩
  rw [← himage, Finset.card_image_of_injective _ (fixedOwnerEdge_injective u)]

/-- At most one terminal is lost per used bank edge, and at most one per
forbidden vertex.  The forbidden set need not have cardinality at most three. -/
theorem card_le_freshNeighbors_add (u : V) (N : Finset V)
    (used : Finset (Sym2 V)) (forbidden : Finset V) :
    N.card ≤ (freshNeighbors u N used forbidden).card +
      (used ∩ neighborBank u N).card + forbidden.card := by
  have hsub : N ⊆ (freshNeighbors u N used forbidden ∪
      N.filter (fun a => s(u, a) ∈ used)) ∪ forbidden := by
    intro a ha
    by_cases hu : s(u, a) ∈ used
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hu⟩))
    · by_cases hf : a ∈ forbidden
      · exact Finset.mem_union_right _ hf
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (mem_freshNeighbors.mpr ⟨ha, hu, hf⟩))
  calc
    N.card ≤ ((freshNeighbors u N used forbidden ∪
        N.filter (fun a => s(u, a) ∈ used)) ∪ forbidden).card := Finset.card_le_card hsub
    _ ≤ (freshNeighbors u N used forbidden ∪
        N.filter (fun a => s(u, a) ∈ used)).card + forbidden.card := Finset.card_union_le _ _
    _ ≤ ((freshNeighbors u N used forbidden).card +
        (N.filter (fun a => s(u, a) ∈ used)).card) + forbidden.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by rw [card_usedNeighbors]

theorem card_le_freshNeighbors_add_budget {u : V} {N : Finset V}
    {used : Finset (Sym2 V)} {forbidden : Finset V} {budget : ℕ}
    (hused : (used ∩ neighborBank u N).card ≤ budget) :
    N.card ≤ (freshNeighbors u N used forbidden).card + budget + forbidden.card := by
  have := card_le_freshNeighbors_add u N used forbidden
  omega

theorem card_freshNeighbors_lower_bound {u : V} {N : Finset V}
    {used : Finset (Sym2 V)} {forbidden : Finset V} {budget : ℕ}
    (hused : (used ∩ neighborBank u N).card ≤ budget) :
    N.card - budget - forbidden.card ≤ (freshNeighbors u N used forbidden).card := by
  have := card_le_freshNeighbors_add_budget (forbidden := forbidden) hused
  omega

theorem card_le_freshNeighbors_add_budget_add_three {u : V} {N : Finset V}
    {used : Finset (Sym2 V)} {forbidden : Finset V} {budget : ℕ}
    (hused : (used ∩ neighborBank u N).card ≤ budget) (hforbidden : forbidden.card ≤ 3) :
    N.card ≤ (freshNeighbors u N used forbidden).card + budget + 3 := by
  have := card_le_freshNeighbors_add_budget (forbidden := forbidden) hused
  omega

/-- Exact-size selection in its most direct form for a candidate-list API. -/
theorem exists_subset_freshNeighbors_card {u : V} {N : Finset V}
    {used : Finset (Sym2 V)} {forbidden : Finset V} {budget r : ℕ}
    (hused : (used ∩ neighborBank u N).card ≤ budget)
    (hsize : r + budget + forbidden.card ≤ N.card) :
    ∃ A ⊆ freshNeighbors u N used forbidden, A.card = r := by
  apply Finset.exists_subset_card_eq
  have := card_le_freshNeighbors_add_budget (forbidden := forbidden) hused
  omega

/-- Exact-size fresh terminal selection, expressed solely using finite vertex
sets and disjoint physical edge banks. -/
theorem exists_freshNeighbor_subset {u : V} {N : Finset V}
    {used : Finset (Sym2 V)} {forbidden : Finset V} {budget r : ℕ}
    (hused : (used ∩ neighborBank u N).card ≤ budget)
    (hsize : r + budget + forbidden.card ≤ N.card) :
    ∃ A ⊆ N, A.card = r ∧ Disjoint (neighborBank u A) used ∧ Disjoint A forbidden := by
  obtain ⟨A, hA, hcard⟩ := exists_subset_freshNeighbors_card hused hsize
  refine ⟨A, hA.trans (freshNeighbors_subset u N used forbidden), hcard, ?_, ?_⟩
  · exact (neighborBank_freshNeighbors_disjoint_used u N used forbidden).mono_left
      (neighborBank_mono hA)
  · exact (freshNeighbors_disjoint_forbidden u N used forbidden).mono_left hA

/-- The same selection when the forbidden set has at most three vertices. -/
theorem exists_freshNeighbor_subset_of_card_le_three {u : V} {N : Finset V}
    {used : Finset (Sym2 V)} {forbidden : Finset V} {budget r : ℕ}
    (hused : (used ∩ neighborBank u N).card ≤ budget)
    (hforbidden : forbidden.card ≤ 3) (hsize : r + budget + 3 ≤ N.card) :
    ∃ A ⊆ N, A.card = r ∧ Disjoint (neighborBank u A) used ∧ Disjoint A forbidden := by
  exact exists_freshNeighbor_subset hused (by omega)

/-- Graph-neighbor lists retain their adjacency property after fresh selection. -/
theorem exists_freshNeighbor_list (G : SimpleGraph V) {u : V} {N : Finset V}
    {used : Finset (Sym2 V)} {forbidden : Finset V} {budget r : ℕ}
    (hN : ∀ a ∈ N, G.Adj u a)
    (hused : (used ∩ neighborBank u N).card ≤ budget)
    (hsize : r + budget + forbidden.card ≤ N.card) :
    ∃ A ⊆ N, A.card = r ∧ (∀ a ∈ A, G.Adj u a) ∧
      Disjoint (neighborBank u A) used ∧ Disjoint A forbidden := by
  obtain ⟨A, hA, hcard, hbank, hforbidden⟩ := exists_freshNeighbor_subset hused hsize
  exact ⟨A, hA, hcard, fun a ha => hN a (hA ha), hbank, hforbidden⟩

omit [DecidableEq V] in
/-- Two candidate lists may overlap: a nonempty first list and two vertices
in the second still suffice to select distinct actual endpoints. -/
theorem exists_distinct_terminals {A B : Finset V} (hA : A.Nonempty) (hB : 2 ≤ B.card) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) a
  exact ⟨a, ha, b, hb, hba.symm⟩

/- ## Physical-edge accounting for a newly created path -/

/-- The new path uses exactly a spoke from each specified bank and the given
middle edge.  This conclusion does not assert that arbitrary banks are disjoint. -/
theorem length3Path_edges_subset_sources {a u v b : V} {Nu Nv : Finset V}
    {F : Finset (Sym2 V)} (ha : a ∈ Nu) (hb : b ∈ Nv) (hmid : s(u, v) ∈ F) :
    pathEdges (length3Path a u v b) ⊆ neighborBank u Nu ∪ F ∪ neighborBank v Nv := by
  rw [length3Path_edges]
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (by simpa only [Sym2.eq_swap] using (mem_neighborBank.mpr ha : s(u, a) ∈ neighborBank u Nu)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmid)
  · exact Finset.mem_union_right _ (mem_neighborBank.mpr hb)

/-- When the three physical sources are disjoint, the new footprint consumes
exactly one edge from each source.  Source disjointness is an explicit hypothesis;
there is no assertion that vertex roles or terminal lists are disjoint. -/
theorem length3Path_edges_inter_sources {a u v b : V} {Nu Nv : Finset V}
    {F : Finset (Sym2 V)} (ha : a ∈ Nu) (hb : b ∈ Nv) (hmid : s(u, v) ∈ F)
    (hbanks : Disjoint (neighborBank u Nu) (neighborBank v Nv))
    (hF : Disjoint F (neighborBank u Nu ∪ neighborBank v Nv)) :
    pathEdges (length3Path a u v b) ∩ neighborBank u Nu = {s(u, a)} ∧
    pathEdges (length3Path a u v b) ∩ F = {s(u, v)} ∧
    pathEdges (length3Path a u v b) ∩ neighborBank v Nv = {s(v, b)} := by
  have hua : s(u, a) ∈ neighborBank u Nu := mem_neighborBank.mpr ha
  have hvb : s(v, b) ∈ neighborBank v Nv := mem_neighborBank.mpr hb
  have hua_not_right : s(u, a) ∉ neighborBank v Nv :=
    Finset.disjoint_left.mp hbanks hua
  have hvb_not_left : s(v, b) ∉ neighborBank u Nu :=
    Finset.disjoint_left.mp hbanks.symm hvb
  have hmid_not_banks : s(u, v) ∉ neighborBank u Nu ∪ neighborBank v Nv :=
    Finset.disjoint_left.mp hF hmid
  have hmid_not_left : s(u, v) ∉ neighborBank u Nu :=
    fun h => hmid_not_banks (Finset.mem_union_left _ h)
  have hmid_not_right : s(u, v) ∉ neighborBank v Nv :=
    fun h => hmid_not_banks (Finset.mem_union_right _ h)
  have hua_not_F : s(u, a) ∉ F :=
    Finset.disjoint_left.mp hF.symm (Finset.mem_union_left _ hua)
  have hvb_not_F : s(v, b) ∉ F :=
    Finset.disjoint_left.mp hF.symm (Finset.mem_union_right _ hvb)
  rw [length3Path_edges, (Sym2.eq_swap : s(a, u) = s(u, a))]
  simp [hua, hvb, hmid,
    hua_not_right, hvb_not_left, hmid_not_left, hmid_not_right, hua_not_F, hvb_not_F]

/-- Freshness of the three actual unordered edges is sufficient for freshness
of the whole footprint. -/
theorem length3Path_edges_disjoint_used {a u v b : V} {used : Finset (Sym2 V)}
    (hau : s(u, a) ∉ used) (huv : s(u, v) ∉ used) (hvb : s(v, b) ∉ used) :
    Disjoint (pathEdges (length3Path a u v b)) used := by
  rw [length3Path_edges]
  apply Finset.disjoint_left.mpr
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · simpa only [Sym2.eq_swap] using hau
  · exact huv
  · exact hvb

/-- A convenient wrapper when the endpoints were taken from fresh lists. -/
theorem length3Path_fresh_edges {a u v b : V} {Nu Nv forbidden : Finset V}
    {used : Finset (Sym2 V)}
    (ha : a ∈ freshNeighbors u Nu used forbidden)
    (hb : b ∈ freshNeighbors v Nv used forbidden) (hmid : s(u, v) ∉ used) :
    Disjoint (pathEdges (length3Path a u v b)) used :=
  length3Path_edges_disjoint_used (mem_freshNeighbors.mp ha).2.1 hmid
    (mem_freshNeighbors.mp hb).2.1

end Finsets

end ComparableAbsorption30
