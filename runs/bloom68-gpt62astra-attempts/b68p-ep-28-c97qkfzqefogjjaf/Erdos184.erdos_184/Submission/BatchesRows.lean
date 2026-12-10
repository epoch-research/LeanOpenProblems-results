import Submission.BatchesPaths

/-! # Aligning batches on disjoint vertex sets

A layout is an edge-exact list of rows of pairwise vertex-disjoint paths.
Here there is no width constraint. Alignment uses the maximum, not the sum,
of the two row counts, and permutes the multiset of paths.
-/

namespace EG.Batches

variable {α V : Type*}

/-- Zip rows by append; preserve the unpaired suffix when lengths differ. -/
def alignRows : List (List α) → List (List α) → List (List α)
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x ++ y) :: alignRows xs ys

theorem length_alignRows (xs ys : List (List α)) :
    (alignRows xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [alignRows]
  | cons x xs ih =>
    cases ys with
    | nil => simp [alignRows]
    | cons y ys => simp only [alignRows, List.length_cons, ih]; omega

theorem flatten_alignRows (xs ys : List (List α)) :
    (alignRows xs ys).flatten.Perm (xs.flatten ++ ys.flatten) := by
  induction xs generalizing ys with
  | nil => simp [alignRows]
  | cons x xs ih =>
    cases ys with
    | nil => simp [alignRows]
    | cons y ys =>
      simp only [alignRows, List.flatten_cons, List.append_assoc]
      exact (((ih ys).append_left y).append_left x).trans
        ((List.perm_append_comm_assoc y xs.flatten ys.flatten).append_left x)

theorem flatten_singleton_rows (l : List α) : (l.map fun a => [a]).flatten = l := by
  induction l <;> simp [*]

/-- `r` is a row of nonempty simple paths with pairwise disjoint vertex lists. -/
structure RowOn (U : Finset V) (r : List (List V)) : Prop where
  paths : ∀ p ∈ r, PathOn U p
  disjoint : r.Pairwise List.Disjoint

theorem RowOn.mono {A U : Finset V} {r : List (List V)} (hr : RowOn A r) (h : A ⊆ U) :
    RowOn U r := ⟨fun p hp => (hr.paths p hp).mono h, hr.disjoint⟩

theorem RowOn.sublist {U : Finset V} {r s : List (List V)} (hr : RowOn U r) (h : s.Sublist r) :
    RowOn U s := ⟨fun p hp => hr.paths p (h.subset hp), hr.disjoint.sublist h⟩

private theorem append_row {A B U : Finset V} {r s : List (List V)}
    (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A B) (hr : RowOn A r) (hs : RowOn B s) :
    RowOn U (r ++ s) := by
  constructor
  · intro p hp
    exact (List.mem_append.mp hp).elim (fun h => (hr.paths p h).mono hA)
      (fun h => (hs.paths p h).mono hB)
  · exact List.pairwise_append.mpr ⟨hr.disjoint, hs.disjoint, fun p hp q hq x hx hy =>
      Finset.disjoint_left.mp hd ((hr.paths p hp).supported x hx) ((hs.paths q hq).supported x hy)⟩

private theorem align_on {A B U : Finset V} (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A B)
    (rs ss : List (List (List V))) (hr : ∀ r ∈ rs, RowOn A r) (hs : ∀ s ∈ ss, RowOn B s) :
    ∀ b ∈ alignRows rs ss, RowOn U b := by
  induction rs generalizing ss with
  | nil => exact fun s h => (hs s h).mono hB
  | cons r rs ih =>
    cases ss with
    | nil => exact fun s h => (hr s h).mono hA
    | cons s ss =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | ht
      · exact append_row hA hB hd (hr _ (.head _)) (hs _ (.head _))
      · exact ih ss (fun t h => hr t (.tail _ h)) (fun t h => hs t (.tail _ h)) b ht

/-- Edge-exact layout, before any size estimates. -/
structure Layout (U : Finset V) (E : ES V) (rs : List (List (List V))) : Prop where
  rows : ∀ r ∈ rs, RowOn U r
  edges : (rs.flatten.flatMap links).Perm E.toList

theorem singleton_layout {U : Finset V} {E : ES V} {ps : List (List V)}
    (hp : ∀ p ∈ ps, PathOn U p) (he : (ps.flatMap links).Perm E.toList) :
    Layout U E (ps.map fun p => [p]) := by
  refine ⟨?_, by rwa [flatten_singleton_rows]⟩
  intro r hr
  obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hr
  exact ⟨by simpa using hp p hm, by simp⟩

variable [DecidableEq V]

/-- Superimpose layouts on disjoint supports, preserving the edge partition. -/
theorem Layout.align {A B U : Finset V} {E F : ES V} {rs ss : List (List (List V))}
    (hr : Layout A E rs) (hs : Layout B F ss) (hA : A ⊆ U) (hB : B ⊆ U)
    (hd : Disjoint A B) (he : Disjoint E F) : Layout U (E ∪ F) (alignRows rs ss) := by
  refine ⟨align_on hA hB hd rs ss hr.rows hs.rows, ?_⟩
  have h := List.Perm.flatMap_right links (flatten_alignRows rs ss)
  rw [List.flatMap_append] at h
  exact h.trans ((hr.edges.append hs.edges).trans (append_toList_perm he))

/-- Concatenate schedules for disjoint edge sets; supports may overlap. -/
theorem Layout.append {U : Finset V} {E F : ES V} {rs ss : List (List (List V))}
    (hr : Layout U E rs) (hs : Layout U F ss) (he : Disjoint E F) : Layout U (E ∪ F) (rs ++ ss) := by
  refine ⟨fun r h => (List.mem_append.mp h).elim (hr.rows r) (hs.rows r), ?_⟩
  rw [List.flatten_append, List.flatMap_append]
  exact (hr.edges.append hs.edges).trans (append_toList_perm he)

end EG.Batches
