import Submission.ShortTemplate

/-!
# Edges of the rooted short-pole construction

Orient each segment along its old edge, from the false end to the true end,
and orient each spoke away from its pole. A level function strictly increases
along every label, so passing to unordered pairs does not lose orientation.
-/

namespace Erdos571.ShortTemplate

open SimpleGraph

variable {r a : ℕ} (T : SimpleGraph (Vtx r a)) (L : ℕ) (side : Vtx r a → Bool)

private theorem oldPair (e : T.edgeSet) : s(rlLeft T side e, rlRight T side e) = e.val := by
  have h : s(e.val.out.1, e.val.out.2) = e.val := e.val.out_eq
  by_cases hb : side e.val.out.1 = true
  · simpa only [rlLeft, rlRight, if_pos hb] using Sym2.eq_swap.trans h
  · simpa only [rlLeft, rlRight, if_neg hb] using h

private theorem oldPair_adj (e : T.edgeSet) : T.Adj (rlLeft T side e) (rlRight T side e) := by
  change s(rlLeft T side e, rlRight T side e) ∈ T.edgeSet
  rw [oldPair T side e]
  exact e.property

private theorem oldPair_colors (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) (e : T.edgeSet) :
    side (rlLeft T side e) = false ∧ side (rlRight T side e) = true := by
  have h : T.Adj e.val.out.1 e.val.out.2 := by
    change s(e.val.out.1, e.val.out.2) ∈ T.edgeSet
    rw [show s(e.val.out.1, e.val.out.2) = e.val from e.val.out_eq]
    exact e.property
  have hn := hside h
  cases hl : side e.val.out.1 <;> cases hr : side e.val.out.2 <;> simp_all [rlLeft, rlRight]

/-- Poles have level zero; the levels along any chain run from `1` to `L+1`. -/
private def level : Raw T L → ℕ
  | .inl (.inl v) => (if side (.inl v) then L else 0) + 1
  | .inl (.inr _) => 0
  | .inr (.inl v) => (if side (.inr v) then L else 0) + 1
  | .inr (.inr (_, i)) => i.val + 2

private theorem level_old (v : Vtx r a) :
    level T L side (old v) = (if side v then L else 0) + 1 := by cases v <;> rfl

private theorem level_chain (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (e : T.edgeSet) (j : Fin (L+1)) : level T L side (chain T L side e j) = j.val + 1 := by
  obtain ⟨hl, hr⟩ := oldPair_colors T side hside e
  unfold chain
  split
  · rename_i hj
    simp only [level_old, hl, Bool.false_eq_true, if_false, hj]
  · split
    · rename_i hj
      simp only [level_old, hr, if_true, hj]
    · change j.val - 1 + 2 = j.val + 1
      omega

private theorem ends_increasing (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (k : Label T L) : level T L side (ends T L side k).1 < level T L side (ends T L side k).2 := by
  rcases k with ⟨e, i⟩ | v
  · simp only [ends, level_chain T L side hside, Fin.val_castSucc, Fin.val_succ]
    omega
  · change 0 < level T L side (old (.inr v))
    rw [level_old]
    exact Nat.zero_lt_succ _

/-- No label has equal endpoints. -/
theorem ends_ne (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) (k : Label T L) :
    (ends T L side k).1 ≠ (ends T L side k).2 :=
  fun h => (ends_increasing T L side hside k).ne (congrArg (level T L side) h)

/-- Equivalently, no unordered label edge lies on the diagonal. -/
theorem symEdge_not_isDiag (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) (k : Label T L) :
    ¬ (symEdge T L side k).IsDiag :=
  ends_ne T L side hside k

/-- Collapse wires to a chosen endpoint of their old edge, and forget the poles. -/
private def project (pick : T.edgeSet → Vtx r a) : Raw T L → Option (Vtx r a)
  | .inl (.inl v) => some (.inl v)
  | .inl (.inr _) => none
  | .inr (.inl v) => some (.inr v)
  | .inr (.inr (e, _)) => some (pick e)

private theorem project_old (pick : T.edgeSet → Vtx r a) (v : Vtx r a) :
    project T L pick (old v) = some v := by cases v <;> rfl

private theorem project_left (e : T.edgeSet) (i : Fin L) :
    project T L (rlLeft T side) (chain T L side e i.castSucc) = some (rlLeft T side e) := by
  unfold chain
  split
  · exact project_old ..
  · split
    · rename_i hi
      exact (i.isLt.ne hi).elim
    · rfl

private theorem project_right (e : T.edgeSet) (i : Fin L) :
    project T L (rlRight T side) (chain T L side e i.succ) = some (rlRight T side e) := by
  unfold chain
  split
  · rename_i hi
    exact (Nat.succ_ne_zero i.val hi).elim
  · split
    · exact project_old ..
    · rfl

private theorem ends_injective (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) :
    Function.Injective (ends T L side) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have hg := congrArg (level T L side) h₁
  rcases x with ⟨e, i⟩ | v <;> rcases y with ⟨f, j⟩ | w
  · have hl := congrArg (project T L (rlLeft T side)) h₁
    have hr := congrArg (project T L (rlRight T side)) h₂
    simp only [ends, project_left, Option.some.injEq] at hl
    simp only [ends, project_right, Option.some.injEq] at hr
    have hef : e = f := Subtype.ext <| calc
      e.val = s(rlLeft T side e, rlRight T side e) := (oldPair T side e).symm
      _ = s(rlLeft T side f, rlRight T side f) := by rw [hl, hr]
      _ = f.val := oldPair T side f
    simp only [ends, level_chain T L side hside, Fin.val_castSucc, Nat.add_right_cancel_iff] at hg
    rw [hef, Fin.ext hg]
  · change level T L side (chain T L side e i.castSucc) = 0 at hg
    rw [level_chain T L side hside] at hg
    omega
  · change 0 = level T L side (chain T L side f j.castSucc) at hg
    rw [level_chain T L side hside] at hg
    omega
  · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h₂))

/-- A label is determined even by its *unordered* pair of endpoints. -/
theorem symEdge_injective (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) :
    Function.Injective (symEdge T L side) := by
  intro i j heq
  rcases Sym2.mk_eq_mk_iff.mp heq with h | h
  · exact ends_injective T L side hside h
  · have hi := ends_increasing T L side hside i
    rw [h] at hi
    exact ((ends_increasing T L side hside j).not_gt hi).elim

/-- The adjacency certified by an individual label. -/
theorem ends_adj (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) (k : Label T L) :
    (graph T L side).Adj (ends T L side k).1 (ends T L side k).2 :=
  ⟨⟨k, rfl⟩, ends_ne T L side hside k⟩

/-- No label is removed by the loop filter in `fromEdgeSet`. -/
theorem graph_edgeSet (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) :
    (graph T L side).edgeSet = Set.range (symEdge T L side) := by
  ext e
  constructor
  · rw [graph, edgeSet_fromEdgeSet]
    exact fun h => h.1
  · rintro ⟨k, rfl⟩
    exact ends_adj T L side hside k

/-- The `L` segments per old edge and one spoke per old private vertex count exactly. -/
theorem graph_edgeCard (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) :
    Nat.card (graph T L side).edgeSet = L * Nat.card T.edgeSet + a := by
  rw [graph_edgeSet T L side hside, Nat.card_range_of_injective (symEdge_injective T L side hside)]
  simp [Label, Nat.card_sum, Nat.card_prod, Nat.mul_comm]

/-- The count is unchanged by normalizing the root and private vertex types. -/
theorem normGraph_edgeCard (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) :
    Nat.card (normGraph T L side).edgeSet = L * Nat.card T.edgeSet + a := by
  rw [normGraph, edgeSet_map, Nat.card_image_of_injective (normEq T L).toEmbedding.sym2Map.injective]
  exact graph_edgeCard T L side hside

private theorem oldRoot_of_project_root (pick : T.edgeSet → Vtx r a) (x : Root r) {v : Vtx r a}
    (h : project T L pick (.inl x) = some v) : ∃ u : Fin r, v = .inl u := by
  rcases x with u | b
  · exact ⟨u, (Option.some.inj h).symm⟩
  · cases h

/-- Projecting two hypothetical root endpoints of a segment produces an old
root-root edge. This argument also covers a chain with no interior (`L = 1`). -/
private theorem chain_step_not_roots (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y))
    {e : T.edgeSet} {i : Fin L} {x y : Root r}
    (hx : chain T L side e i.castSucc = .inl x) (hy : chain T L side e i.succ = .inl y) : False := by
  have hl := project_left T L side e i
  have hr := project_right T L side e i
  rw [hx] at hl
  rw [hy] at hr
  obtain ⟨u, hu⟩ := oldRoot_of_project_root T L _ _ hl
  obtain ⟨v, hv⟩ := oldRoot_of_project_root T L _ _ hr
  exact hroot u v (hu ▸ hv ▸ oldPair_adj T side e)

/-- The old roots together with the poles form an independent set. -/
theorem graph_noRootEdges (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y))
    (x y : Root r) : ¬ (graph T L side).Adj (.inl x) (.inl y) := by
  rintro ⟨⟨k, hk⟩, _⟩
  rcases k with ⟨e, i⟩ | v
  · rcases Sym2.eq_iff.mp hk with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      exact chain_step_not_roots T L side hroot hx hy
  · rcases Sym2.eq_iff.mp hk with ⟨_, hy⟩ | ⟨_, hy⟩ <;> cases hy

/-- Normalization preserves the independence of the full new root set. -/
theorem normGraph_noRootEdges (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y))
    (x y : Fin (r+2)) : ¬ (normGraph T L side).Adj (.inl x) (.inl y) := by
  obtain ⟨u, rfl⟩ := (rootEq r).surjective x
  obtain ⟨v, rfl⟩ := (rootEq r).surjective y
  change ¬ ((graph T L side).map (normEq T L).toEmbedding).Adj
    ((normEq T L).toEmbedding (.inl u)) ((normEq T L).toEmbedding (.inl v))
  rw [SimpleGraph.map_adj_apply]
  exact graph_noRootEdges T L side hroot u v

/-- Successive positions on the same chain are adjacent. -/
theorem chain_step_adj (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (e : T.edgeSet) (i : Fin L) :
    (graph T L side).Adj (chain T L side e i.castSucc) (chain T L side e i.succ) :=
  ends_adj T L side hside (.inl (e, i))

private theorem old_has_neighbor (hL : 0 < L) (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    {u v : Vtx r a} (huv : T.Adj u v) : ∃ y, (graph T L side).Adj (old u) y := by
  let e : T.edgeSet := ⟨s(u, v), huv⟩
  have he : s(rlLeft T side e, rlRight T side e) = s(u, v) := oldPair T side e
  rcases Sym2.eq_iff.mp he with ⟨hl, _⟩ | ⟨_, hr⟩
  · let i : Fin L := ⟨0, hL⟩
    have h := chain_step_adj T L side hside e i
    change (graph T L side).Adj (chain T L side e 0) _ at h
    exact ⟨_, by simpa only [chain_zero, hl] using h⟩
  · let i : Fin L := ⟨L-1, by omega⟩
    have hi : i.succ = Fin.last L := Fin.ext (by change L-1+1 = L; omega)
    have h := (chain_step_adj T L side hside e i).symm
    exact ⟨_, by simpa only [hi, chain_last T L side hL, hr] using h⟩

/-- Old roots retain incident segments, poles use the private color witnesses,
old private vertices have spokes, and wires have incident segments. -/
theorem graph_noIsolates (hL : 0 < L) (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (hold : ∀ u, ∃ v, T.Adj u v) (hpriv : ∀ b : Bool, ∃ v : Fin a, side (.inr v) = b)
    (x : Raw T L) : ∃ y, (graph T L side).Adj x y := by
  rcases x with (u | b) | (v | ⟨e, i⟩)
  · obtain ⟨v, hv⟩ := hold (.inl u)
    exact old_has_neighbor T L side hL hside hv
  · obtain ⟨v, rfl⟩ := hpriv b
    exact ⟨_, ends_adj T L side hside (.inr v)⟩
  · exact ⟨_, (ends_adj T L side hside (.inr v)).symm⟩
  · let j : Fin L := ⟨i.val, by have := i.isLt; omega⟩
    have hj : chain T L side e j.succ = wire e i := chain_middle T L side e i
    have h := (chain_step_adj T L side hside e j).symm
    rw [hj] at h
    exact ⟨_, h⟩

/-- Every normalized vertex is incident to an edge. -/
theorem normGraph_noIsolates (hL : 0 < L) (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (hold : ∀ u, ∃ v, T.Adj u v) (hpriv : ∀ b : Bool, ∃ v : Fin a, side (.inr v) = b)
    (x : Vtx (r+2) (newA T L)) : ∃ y, (normGraph T L side).Adj x y := by
  obtain ⟨u, rfl⟩ := (normEq T L).surjective x
  obtain ⟨v, hv⟩ := graph_noIsolates T L side hL hside hold hpriv u
  exact ⟨normEq T L v, SimpleGraph.map_adj_apply.mpr hv⟩

end Erdos571.ShortTemplate
