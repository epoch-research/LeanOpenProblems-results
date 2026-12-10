import Submission.AnchoredPaths18

/-!
# Root-aware anchored subdivisions

The vertex and original-edge types are exactly those of `AnchoredPaths`.
Only the anchor edges at original roots are deleted. The canonical edge
indices and nonroot vertex indices match `AnchoredBalance`.
-/

open Function Finset SimpleGraph

namespace Erdos571.RootedAnchored

open AnchoredPaths (Edge Vertex)

variable {A B : Type*}

/-- Original roots and both anchors are roots; path interiors are not. -/
def rootSet (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Set (Vertex F k)
  | .inl v => v ∈ R
  | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- The oriented edges, with anchor edges only at old nonroots. -/
def step (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Vertex F k → Vertex F k → Prop
  | .inl (.inl a), .inr (.inl false) => Sum.inl a ∉ R
  | .inl (.inr b), .inr (.inl true) => Sum.inr b ∉ R
  | .inl (.inl a), .inl (.inr b) => k = 0 ∧ F.Adj (.inl a) (.inr b)
  | .inl (.inl a), .inr (.inr (e, i)) => a = e.val.1 ∧ i.val = 0
  | .inr (.inr (e, i)), .inl (.inr b) => b = e.val.2 ∧ i.val + 1 = k
  | .inr (.inr (e, i)), .inr (.inr (d, j)) => e = d ∧ i.val + 1 = j.val
  | _, _ => False

/-- Replace every old edge by a path of length `k+1`, then anchor old nonroots. -/
def graph (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    SimpleGraph (Vertex F k) :=
  SimpleGraph.fromRel (step F R k)

abbrev OldNonroot (R : Set (A ⊕ B)) := {v : A ⊕ B // v ∉ R}

/-- One index per path segment, and one per anchor edge at an old nonroot. -/
abbrev Enew (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :=
  (Edge F × Fin (k + 1)) ⊕ OldNonroot R

/-- The nonroot vertex indices, matching `AnchoredBalance.Vertex`. -/
abbrev Vnew (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :=
  OldNonroot R ⊕ (Edge F × Fin k)

/-- The anchor on the side of an old vertex. -/
def anchor (F : SimpleGraph (A ⊕ B)) (k : ℕ) : A ⊕ B → Vertex F k
  | .inl _ => .inr (.inl false)
  | .inr _ => .inr (.inl true)

/-- The left endpoint of segment `i` of the subdivided edge `e`. -/
def pathLeft (F : SimpleGraph (A ⊕ B)) (k : ℕ) (e : Edge F) :
    Fin (k + 1) → Vertex F k :=
  Fin.cases (.inl (.inl e.val.1)) (fun j => .inr (.inr (e, j)))

/-- The right endpoint of segment `i` of the subdivided edge `e`. -/
def pathRight (F : SimpleGraph (A ⊕ B)) (k : ℕ) (e : Edge F) :
    Fin (k + 1) → Vertex F k :=
  Fin.lastCases (.inl (.inr e.val.2)) (fun j => .inr (.inr (e, j)))

/-- Full left endpoints, before suppressing roots. -/
def left (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Enew F R k → Vertex F k
  | .inl (e, i) => pathLeft F k e i
  | .inr v => .inl v.val

/-- Full right endpoints, before suppressing roots. -/
def right (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Enew F R k → Vertex F k
  | .inl (e, i) => pathRight F k e i
  | .inr v => anchor F k v.val

@[simp] theorem pathLeft_zero (F : SimpleGraph (A ⊕ B)) (k : ℕ) (e : Edge F) :
    pathLeft F k e 0 = .inl (.inl e.val.1) := rfl

@[simp] theorem pathLeft_succ (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    (e : Edge F) (i : Fin k) :
    pathLeft F k e i.succ = .inr (.inr (e, i)) := by
  simp [pathLeft]

@[simp] theorem pathRight_last (F : SimpleGraph (A ⊕ B)) (k : ℕ) (e : Edge F) :
    pathRight F k e (Fin.last k) = .inl (.inr e.val.2) := by
  simp [pathRight]

@[simp] theorem pathRight_castSucc (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    (e : Edge F) (i : Fin k) :
    pathRight F k e i.castSucc = .inr (.inr (e, i)) := by
  simp [pathRight]

@[simp] theorem pathRight_zero_zero (F : SimpleGraph (A ⊕ B)) (e : Edge F) :
    pathRight F 0 e 0 = .inl (.inr e.val.2) := by
  exact pathRight_last F 0 e

@[simp] theorem pathRight_zero_succ (F : SimpleGraph (A ⊕ B)) (k : ℕ) (e : Edge F) :
    pathRight F (k + 1) e 0 = .inr (.inr (e, 0)) := by
  exact pathRight_castSucc F (k + 1) e 0

/-- The canonical injection of abstract nonroot vertices into the full graph. -/
def nonrootEmbedding (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Vnew F R k ↪ Vertex F k where
  toFun
    | .inl v => .inl v.val
    | .inr z => .inr (.inr z)
  inj' := by
    rintro (v | z) (w | t) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))

@[simp] theorem nonrootEmbedding_not_mem (F : SimpleGraph (A ⊕ B))
    (R : Set (A ⊕ B)) (k : ℕ) (v : Vnew F R k) :
    nonrootEmbedding F R k v ∉ rootSet F R k := by
  cases v with
  | inl v => exact v.prop
  | inr z => exact not_false

theorem range_nonrootEmbedding (F : SimpleGraph (A ⊕ B))
    (R : Set (A ⊕ B)) (k : ℕ) :
    Set.range (nonrootEmbedding F R k) = (rootSet F R k)ᶜ := by
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    exact nonrootEmbedding_not_mem F R k a
  · intro hv
    rcases v with v | (b | z)
    · exact ⟨.inl ⟨v, hv⟩, rfl⟩
    · exact False.elim (hv trivial)
    · exact ⟨.inr z, rfl⟩

open scoped Classical in
/-- The exact finite nonroot-vertex enumeration. -/
theorem map_nonrootEmbedding [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Finset.univ.map (nonrootEmbedding F R k) =
      Finset.univ \ (rootSet F R k).toFinset := by
  ext v
  simpa only [Finset.mem_map, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Set.mem_toFinset, Set.mem_compl_iff, Set.mem_range] using
      Set.ext_iff.mp (range_nonrootEmbedding F R k) v

/-- Every indexed path segment is an oriented edge of the root-aware graph. -/
theorem path_step (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (e : Edge F) (i : Fin (k + 1)) :
    step F R k (pathLeft F k e i) (pathRight F k e i) := by
  induction i using Fin.lastCases with
  | last =>
    rw [pathRight_last]
    cases k with
    | zero => exact ⟨rfl, e.prop⟩
    | succ k =>
      change step F R (k + 1) (pathLeft F (k + 1) e (Fin.last k).succ) _
      rw [pathLeft_succ]
      simp [step]
  | cast i =>
    rw [pathRight_castSucc]
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      induction i using Fin.cases with
      | zero => simp [step]
      | succ i =>
        change step F R (k + 1) (pathLeft F (k + 1) e i.castSucc.succ) _
        simp [step]

/-- Every canonical edge index gives an oriented edge. -/
theorem endpoints_step (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (e : Enew F R k) : step F R k (left F R k e) (right F R k e) := by
  rcases e with ⟨e, i⟩ | ⟨v, hv⟩
  · exact path_step F R k e i
  · cases v <;> exact hv

/-- There are no oppositely oriented edges in `step`. -/
theorem step_asymm (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    {u v : Vertex F k} (h : step F R k u v) : ¬ step F R k v u := by
  intro h'
  rcases u with (a | b) | (r | ⟨e, i⟩) <;>
    rcases v with (c | d) | (s | ⟨f, j⟩)
  all_goals simp_all [step]
  omega

/-- The endpoints of each enumerated edge are distinct. -/
theorem left_ne_right (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (e : Enew F R k) : left F R k e ≠ right F R k e := by
  intro h
  have hs := endpoints_step F R k e
  rw [h] at hs
  exact step_asymm F R k hs hs

/-- Each endpoint pair is adjacent. -/
theorem endpoints_adj (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (e : Enew F R k) : (graph F R k).Adj (left F R k e) (right F R k e) :=
  ⟨left_ne_right F R k e, Or.inl (endpoints_step F R k e)⟩

/-- The ordered endpoints uniquely determine a path segment, including `k=0`. -/
theorem path_endpoints_injective (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    {e d : Edge F} {i j : Fin (k + 1)}
    (hl : pathLeft F k e i = pathLeft F k d j)
    (hr : pathRight F k e i = pathRight F k d j) : (e, i) = (d, j) := by
  cases k with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst i
    subst j
    simp only [pathLeft_zero, Sum.inl.injEq] at hl
    simp only [pathRight_zero_zero, Sum.inl.injEq, Sum.inr.injEq] at hr
    exact Prod.ext (Subtype.ext (Prod.ext hl hr)) rfl
  | succ k =>
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        have he : e = d := by
          simpa only [pathRight_zero_succ, Sum.inr.injEq, Prod.mk.injEq,
            and_true] using hr
        exact Prod.ext he rfl
      | succ j => simp only [pathLeft_zero, pathLeft_succ, Sum.inl_ne_inr] at hl
    | succ i =>
      induction j using Fin.cases with
      | zero => simp only [pathLeft_zero, pathLeft_succ, Sum.inr_ne_inl] at hl
      | succ j =>
        have hp : (e, i) = (d, j) := by
          simpa only [pathLeft_succ, Sum.inr.injEq] using hl
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rfl

/-- Path endpoints are never anchors. -/
theorem pathRight_ne_anchor (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    (e : Edge F) (i : Fin (k + 1)) (v : A ⊕ B) :
    pathRight F k e i ≠ anchor F k v := by
  induction i using Fin.lastCases with
  | last => cases v <;> simp [anchor]
  | cast i => cases v <;> simp [anchor]

/-- The ordered endpoints uniquely determine any enumerated edge. -/
theorem endpoints_injective (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    {e d : Enew F R k}
    (hl : left F R k e = left F R k d)
    (hr : right F R k e = right F R k d) : e = d := by
  rcases e with ⟨e, i⟩ | v <;> rcases d with ⟨d, j⟩ | w
  · exact congrArg Sum.inl (path_endpoints_injective F k hl hr)
  · exact False.elim (pathRight_ne_anchor F k e i w.val hr)
  · exact False.elim (pathRight_ne_anchor F k d j v.val hr.symm)
  · exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj hl))

/-- The underlying unordered pair of endpoints. -/
def edgePair (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (e : Enew F R k) : Sym2 (Vertex F k) :=
  s(left F R k e, right F R k e)

/-- No two edge indices give the same undirected edge. -/
theorem edgePair_injective (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Injective (edgePair F R k) := by
  intro e d h
  rcases Sym2.eq_iff.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact endpoints_injective F R k hl hr
  · have he := endpoints_step F R k e
    rw [hl, hr] at he
    exact False.elim (step_asymm F R k (endpoints_step F R k d) he)

/-- Canonical simple-edge encoding, suitable for `Allocation.graph_balanced`. -/
def edgeEmbedding (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Enew F R k ↪ Sym2 (Vertex F k) :=
  ⟨edgePair F R k, edgePair_injective F R k⟩

/-- Every oriented edge comes from an index with these ordered endpoints. -/
theorem step_exists (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    {u v : Vertex F k} (h : step F R k u v) :
    ∃ e : Enew F R k, left F R k e = u ∧ right F R k e = v := by
  rcases u with (a | b) | (r | ⟨e, i⟩) <;>
    rcases v with (c | d) | (s | ⟨f, j⟩)
  all_goals try { exact False.elim h }
  · obtain ⟨rfl, hadj⟩ := h
    refine ⟨.inl (⟨(a, d), hadj⟩, 0), ?_, ?_⟩ <;> simp [left, right]
  · cases s
    · exact ⟨.inr ⟨.inl a, h⟩, rfl, rfl⟩
    · exact False.elim h
  · obtain ⟨rfl, hj⟩ := h
    refine ⟨.inl (f, j.castSucc), ?_, ?_⟩
    · change pathLeft F k f j.castSucc = _
      have hi : j.castSucc = 0 := Fin.ext hj
      rw [hi, pathLeft_zero]
    · exact pathRight_castSucc F k f j
  · cases s
    · exact False.elim h
    · exact ⟨.inr ⟨.inr b, h⟩, rfl, rfl⟩
  · obtain ⟨rfl, hi⟩ := h
    refine ⟨.inl (e, i.succ), pathLeft_succ F k e i, ?_⟩
    change pathRight F k e i.succ = _
    have hp : i.succ = Fin.last k := Fin.ext hi
    rw [hp, pathRight_last]
  · obtain ⟨rfl, hij⟩ := h
    refine ⟨.inl (e, i.succ), pathLeft_succ F k e i, ?_⟩
    change pathRight F k e i.succ = _
    have hp : i.succ = j.castSucc := Fin.ext hij
    rw [hp, pathRight_castSucc]

@[simp] theorem edgePair_mem_edgeSet (F : SimpleGraph (A ⊕ B))
    (R : Set (A ⊕ B)) (k : ℕ) (e : Enew F R k) :
    edgePair F R k e ∈ (graph F R k).edgeSet :=
  (graph F R k).mem_edgeSet.mpr (endpoints_adj F R k e)

/-- There are no graph edges outside the canonical enumeration. -/
theorem exists_edgePair (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    {z : Sym2 (Vertex F k)} (hz : z ∈ (graph F R k).edgeSet) :
    ∃ e : Enew F R k, edgePair F R k e = z := by
  induction z using Sym2.inductionOn with
  | _ u v =>
    have huv := (graph F R k).mem_edgeSet.mp hz
    rcases huv.2 with h | h
    · obtain ⟨e, hl, hr⟩ := step_exists F R k h
      exact ⟨e, by simp only [edgePair, hl, hr]⟩
    · obtain ⟨e, hl, hr⟩ := step_exists F R k h
      exact ⟨e, by simpa only [edgePair, hl, hr] using (Sym2.eq_swap (a := v) (b := u))⟩

/-- Canonical edge encoding into the graph's edge subtype. -/
def edgeSetEmbedding (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Enew F R k ↪ (graph F R k).edgeSet where
  toFun e := ⟨edgePair F R k e, edgePair_mem_edgeSet F R k e⟩
  inj' := fun _ _ h => edgePair_injective F R k (congrArg Subtype.val h)

theorem edgeSetEmbedding_surjective (F : SimpleGraph (A ⊕ B))
    (R : Set (A ⊕ B)) (k : ℕ) : Surjective (edgeSetEmbedding F R k) := by
  rintro ⟨z, hz⟩
  obtain ⟨e, he⟩ := exists_edgePair F R k hz
  exact ⟨e, Subtype.ext he⟩

/-- Exact enumeration of every edge, valid for all `k`, including `k=0`. -/
noncomputable def edgeEquiv (F : SimpleGraph (A ⊕ B))
    (R : Set (A ⊕ B)) (k : ℕ) : Enew F R k ≃ (graph F R k).edgeSet :=
  Equiv.ofBijective (edgeSetEmbedding F R k)
    ⟨(edgeSetEmbedding F R k).injective, edgeSetEmbedding_surjective F R k⟩

@[simp] theorem edgeEquiv_val (F : SimpleGraph (A ⊕ B))
    (R : Set (A ⊕ B)) (k : ℕ) (e : Enew F R k) :
    (edgeEquiv F R k e).val = edgePair F R k e := rfl

open scoped Classical in
/-- The exact finite edge enumeration required by `Allocation.graph_balanced`. -/
theorem map_edgeEmbedding [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Finset.univ.map (edgeEmbedding F R k) = (graph F R k).edgeFinset := by
  ext z
  simp only [Finset.mem_map, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨e, rfl⟩
    exact edgePair_mem_edgeSet F R k e
  · exact exists_edgePair F R k

/-- The root-aware operation only deletes anchor edges from the full operation. -/
theorem step_to_anchored (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    {u v : Vertex F k} (h : step F R k u v) : AnchoredPaths.step F k u v := by
  rcases u with (a | b) | (r | ⟨e, i⟩) <;>
    rcases v with (c | d) | (s | ⟨f, j⟩)
  all_goals try { exact False.elim h }
  · exact h
  · cases s
    · trivial
    · exact False.elim h
  · exact h
  · cases s
    · exact False.elim h
    · trivial
  · exact h
  · exact h

/-- Inclusion in the full anchored subdivision on exactly the same vertex type. -/
theorem graph_le (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    graph F R k ≤ AnchoredPaths.graph F k := by
  intro u v h
  exact ⟨h.1, h.2.imp (step_to_anchored F R k) (step_to_anchored F R k)⟩

/-- Arbitrary-length root-aware anchored subdivisions are bipartite. -/
theorem isBipartite (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    (graph F R k).IsBipartite :=
  SimpleGraph.Colorable.mono_left (graph_le F R k) (AnchoredPaths.isBipartite F k)

/-- Independent old roots cannot be joined by an oriented edge of the new graph. -/
theorem not_step_of_roots (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (hR : F.IsIndepSet R) {u v : Vertex F k}
    (hu : u ∈ rootSet F R k) (hv : v ∈ rootSet F R k) : ¬ step F R k u v := by
  intro h
  rcases u with (a | b) | (r | ⟨e, i⟩) <;>
    rcases v with (c | d) | (s | ⟨f, j⟩)
  all_goals try { exact False.elim h }
  · exact hR hu hv Sum.inl_ne_inr h.2
  · cases s
    · exact h hu
    · exact h
  · exact hv
  · cases s
    · exact h
    · exact h hu
  · exact hu
  · exact hu

/-- The new roots form an independent set whenever the original roots do. -/
theorem rootSet_isIndepSet (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (hR : F.IsIndepSet R) : (graph F R k).IsIndepSet (rootSet F R k) := by
  intro u hu v hv _ hadj
  rcases hadj.2 with h | h
  · exact not_step_of_roots F R k hR hu hv h
  · exact not_step_of_roots F R k hR hv hu h

/-- Membership in the enumerated edge is exactly equality to one of its endpoints. -/
@[simp] theorem mem_edgeEmbedding_iff (F : SimpleGraph (A ⊕ B))
    (R : Set (A ⊕ B)) (k : ℕ) (v : Vertex F k) (e : Enew F R k) :
    v ∈ edgeEmbedding F R k e ↔ v = left F R k e ∨ v = right F R k e :=
  Sym2.mem_iff

/-- Incidence with a nonroot is tested directly on the two full endpoints. -/
theorem nonrootEmbedding_mem_iff (F : SimpleGraph (A ⊕ B))
    (R : Set (A ⊕ B)) (k : ℕ) (a : Vnew F R k) (e : Enew F R k) :
    nonrootEmbedding F R k a ∈ edgeEmbedding F R k e ↔
      left F R k e = nonrootEmbedding F R k a ∨
        right F R k e = nonrootEmbedding F R k a := by
  rw [mem_edgeEmbedding_iff]
  exact or_congr eq_comm eq_comm

open scoped Classical in
/-- Exact edge count in terms of the canonical old cross-edge type. -/
theorem card_edges [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    (graph F R k).edgeFinset.card =
      Fintype.card (Edge F) * (k + 1) + Fintype.card (OldNonroot R) := by
  rw [← map_edgeEmbedding, Finset.card_map]
  simp [Enew, Fintype.card_sum, Fintype.card_prod]

open scoped Classical in
/-- Exact nonroot count in terms of the original nonroots and cross-edges. -/
theorem card_nonroots [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    (Finset.univ \ (rootSet F R k).toFinset).card =
      Fintype.card (OldNonroot R) + Fintype.card (Edge F) * k := by
  rw [← map_nonrootEmbedding, Finset.card_map]
  simp [Vnew, Fintype.card_sum, Fintype.card_prod]

end Erdos571.RootedAnchored
