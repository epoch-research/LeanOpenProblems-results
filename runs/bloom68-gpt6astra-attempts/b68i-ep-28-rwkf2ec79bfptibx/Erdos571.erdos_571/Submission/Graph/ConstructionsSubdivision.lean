import Submission.Graph.ConstructionsEdges

/-! Private edge subdivisions. The parameter `m` is the number of internal vertices,
so every old edge is replaced by a path of length `m + 1`. -/
namespace Erdos571Proof
namespace Subdivision

open Function SimpleGraph
attribute [local instance] Classical.propDecidable

variable {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (m : ℕ)

abbrev Edge := ColoredEdge.Edge G c
abbrev Vertex := V ⊕ (Edge G c × Fin m)
abbrev Segment := Edge G c × Fin (m + 1)

/-- The initial endpoint of segment `i` of a replacement path. -/
def leftPoint (p : Segment G c m) : Vertex G c m :=
  if h : p.2.val = 0 then .inl p.1.1.1
  else .inr (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)

/-- The terminal endpoint of segment `i` of a replacement path. -/
def rightPoint (p : Segment G c m) : Vertex G c m :=
  if h : p.2.val = m then .inl p.1.1.2
  else .inr (p.1, ⟨p.2.val, by have := p.2.isLt; omega⟩)

@[simp] theorem leftPoint_zero (e : Edge G c) :
    leftPoint G c m (e, 0) = .inl e.1.1 := by simp [leftPoint]

@[simp] theorem rightPoint_last (e : Edge G c) :
    rightPoint G c m (e, Fin.last m) = .inl e.1.2 := by simp [rightPoint]

@[simp] theorem leftPoint_succ (e : Edge G c) (i : Fin m) :
    leftPoint G c m (e, i.succ) = .inr (e, i) := by
  simp [leftPoint, Fin.succ]

@[simp] theorem rightPoint_castSucc (e : Edge G c) (i : Fin m) :
    rightPoint G c m (e, i.castSucc) = .inr (e, i) := by
  simp [rightPoint, Nat.ne_of_lt i.isLt]

/-- A level function distinguishes successive points even when different edges meet. -/
def level : Vertex G c m → ℕ
  | .inl v => if c v = 0 then 0 else m + 1
  | .inr p => p.2.val + 1

@[simp] theorem level_leftPoint (p : Segment G c m) :
    level G c m (leftPoint G c m p) = p.2.val := by
  rcases p with ⟨e, i⟩
  dsimp [leftPoint]
  split_ifs with h
  · simp [level, e.2.2.1, h]
  · simp only [level]
    have := i.isLt
    omega

@[simp] theorem level_rightPoint (p : Segment G c m) :
    level G c m (rightPoint G c m p) = p.2.val + 1 := by
  rcases p with ⟨e, i⟩
  dsimp [rightPoint]
  split_ifs with h
  · simp [level, e.2.2.2, h]
  · rfl

 theorem point_ne (p : Segment G c m) : leftPoint G c m p ≠ rightPoint G c m p := by
  intro h
  have := congrArg (level G c m) h
  simp only [level_leftPoint, level_rightPoint] at this
  omega

 theorem segment_injective :
    Injective (fun p : Segment G c m => s(leftPoint G c m p, rightPoint G c m p)) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  rcases Sym2.eq_iff.mp h with h | h
  · have hij : i = j := by
      apply Fin.ext
      have := congrArg (level G c m) h.1
      simpa only [level_leftPoint] using this
    subst j
    have hef : e = f := by
      by_cases hi : i.val = 0
      · by_cases hm : m = 0
        · apply Subtype.ext
          apply Prod.ext
          · simpa [leftPoint, hi] using h.1
          · simpa [rightPoint, hi, hm] using h.2
        · have him : i.val ≠ m := by omega
          have hh := h.2
          simp only [rightPoint, him, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hh
          exact hh.1
      · have hh := h.1
        simp only [leftPoint, hi, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hh
        exact hh.1
    subst f
    rfl
  · have h1 := congrArg (level G c m) h.1
    have h2 := congrArg (level G c m) h.2
    simp only [level_leftPoint, level_rightPoint] at h1 h2
    omega

 def model : EdgeModel (Vertex G c m) (Segment G c m) :=
  ⟨leftPoint G c m, rightPoint G c m, point_ne G c m, segment_injective G c m⟩

 def graph : SimpleGraph (Vertex G c m) := (model G c m).graph

 def bit (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

 theorem bit_succ_ne (n : ℕ) : bit (n + 1) ≠ bit n := by
  intro h
  have := congrArg Fin.val h
  dsimp [bit] at this
  omega

 def coloring : (graph G c m).Coloring (Fin 2) :=
  (model G c m).coloring (fun v => bit (level G c m v)) (by
    intro p
    simpa only [model, level_leftPoint, level_rightPoint] using (bit_succ_ne p.2.val).symm)

@[simp] theorem coloring_old (v : V) :
    coloring G c m (.inl v) = bit (if c v = 0 then 0 else m + 1) := rfl

@[simp] theorem coloring_internal (e : Edge G c) (i : Fin m) :
    coloring G c m (.inr (e, i)) = bit (i.val + 1) := rfl

 theorem card_edges [Fintype V] :
    (graph G c m).edgeFinset.card = (m + 1) * G.edgeFinset.card := by
  classical
  rw [graph, EdgeModel.card_edges, Fintype.card_prod, Fintype.card_fin, ColoredEdge.card]
  exact Nat.mul_comm _ _

 theorem segment_adj (p : Segment G c m) :
    (graph G c m).Adj (leftPoint G c m p) (rightPoint G c m p) :=
  (model G c m).adj p

theorem leftPoint_eq_old {p : Segment G c m} {u : V}
    (h : leftPoint G c m p = .inl u) : p.1.1.1 = u := by
  unfold leftPoint at h
  split_ifs at h
  exact Sum.inl.inj h

theorem rightPoint_eq_old {p : Segment G c m} {u : V}
    (h : rightPoint G c m p = .inl u) : p.1.1.2 = u := by
  unfold rightPoint at h
  split_ifs at h
  exact Sum.inl.inj h

/-- A surviving edge between two old vertices was an old edge. -/
theorem old_adj {u v : V} (h : (graph G c m).Adj (.inl u) (.inl v)) : G.Adj u v := by
  obtain ⟨⟨e, i⟩, h | h⟩ := (model G c m).adj_iff _ _ |>.1 h
  · have hu := leftPoint_eq_old G c m h.1
    have hv := rightPoint_eq_old G c m h.2
    simpa only [← hu, ← hv] using e.2.1
  · have hv := leftPoint_eq_old G c m h.1
    have hu := rightPoint_eq_old G c m h.2
    simpa only [← hu, ← hv] using e.2.1.symm

/-- Every internal vertex can reach the color-zero endpoint of its own edge. -/
theorem internal_reachable (e : Edge G c) (i : Fin m) :
    (graph G c m).Reachable (.inl e.1.1) (.inr (e, i)) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.induction with
    | zero =>
      simpa [leftPoint, rightPoint] using (segment_adj G c (m + 1) (e, 0)).reachable
    | succ i ih =>
      apply ih.trans
      have h := (segment_adj G c (m + 1) (e, i.castSucc.succ)).reachable
      have heq : i.castSucc.succ = i.succ.castSucc := rfl
      rw [leftPoint_succ, heq, rightPoint_castSucc] at h
      exact h

/-- The endpoints of every old edge remain joined after subdivision. -/
theorem edge_reachable (e : Edge G c) :
    (graph G c m).Reachable (.inl e.1.1) (.inl e.1.2) := by
  cases m with
  | zero => simpa [leftPoint, rightPoint] using (segment_adj G c 0 (e, 0)).reachable
  | succ m =>
    exact (internal_reachable G c (m + 1) e (Fin.last m)).trans (by
      have h := (segment_adj G c (m + 1) (e, Fin.last (m + 1))).reachable
      rw [rightPoint_last] at h
      simpa [leftPoint, Fin.last] using h)

/-- Subdivision sends old walks to reachability, without choosing orientations of walks. -/
theorem old_reachable {x y : V} (h : G.Reachable x y) :
    (graph G c m).Reachable (.inl x) (.inl y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl a => exact .refl _
  | single h =>
    rcases ColoredEdge.colors_of_adj G c h with hc | hc
    · exact edge_reachable G c m ⟨(_, _), h, hc⟩
    · exact (edge_reachable G c m ⟨(_, _), h.symm, hc.2, hc.1⟩).symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

 theorem connected (hG : G.Connected) : (graph G c m).Connected := by
  obtain ⟨v⟩ := hG.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨.inl v, ?_⟩
  intro w
  cases w with
  | inl w => exact old_reachable G c m (hG v w)
  | inr p =>
    exact (old_reachable G c m (hG v p.1.1.1)).trans
      (internal_reachable G c m p.1 p.2)

end Subdivision
end Erdos571Proof
