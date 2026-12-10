import Submission.Blueprint
import Submission.RealizeFrame
import Submission.RouteFrames

/-! # Assembling and solving blueprints

A routing returns paths in frame order. We regroup the fixed and routed edge tiles
by occurrence in that order, so a frame with no holes still gives one piece.
-/

namespace E184.Blueprint

/-- Keep the frames, weakening the admissibility predicate and all upper bounds. -/
def mono {e : Edges} {ok ok' : Hole → Prop} {p m L b g p' m' L' b' g' : ℕ}
    (P : Blueprint e ok p m L b g) (hok : ∀ j, ok j → ok' j)
    (hp : p ≤ p') (hm : m ≤ m') (hL : L ≤ L') (hb : b ≤ b') (hg : g ≤ g') :
    Blueprint e ok' p' m' L' b' g' where
  fs := P.fs
  valid := P.valid
  tiles := P.tiles
  good f hf j hj := hok j (P.good f hf j hj)
  price := P.price.trans hp
  mass := P.mass.trans hm
  load z := (P.load z).trans hL
  anchors f hf j hj := (P.anchors f hf j hj).trans hb
  block f hf := (P.block f hf).trans hg

/-- Concatenate frames on disjoint fixed edge sets. Only the three global budgets add. -/
def append {e e' : Edges} {ok : Hole → Prop} {p m L b g p' m' L' b' g' : ℕ}
    (P : Blueprint e ok p m L b g) (Q : Blueprint e' ok p' m' L' b' g')
    (hd : Disjoint e e') :
    Blueprint (e ∪ e') ok (p + p') (m + m') (L + L') (max b b') (max g g') where
  fs := P.fs ++ Q.fs
  valid f hf := (List.mem_append.mp hf).elim (P.valid f) (Q.valid f)
  tiles := by rw [List.map_append]; exact tiles_append P.tiles Q.tiles hd
  good f hf := (List.mem_append.mp hf).elim (P.good f) (Q.good f)
  price := by simpa only [List.length_append] using Nat.add_le_add P.price Q.price
  mass := by simpa only [List.flatMap_append, List.length_append] using Nat.add_le_add P.mass Q.mass
  load z := by
    simpa only [FramesLoad, List.flatMap_append, List.count_append] using Nat.add_le_add (P.load z) (Q.load z)
  anchors f hf j hj := (List.mem_append.mp hf).elim
    (fun h => (P.anchors f h j hj).trans (le_max_left ..))
    (fun h => (Q.anchors f h j hj).trans (le_max_right ..))
  block f hf := (List.mem_append.mp hf).elim
    (fun h => (P.block f h).trans (le_max_left ..))
    (fun h => (Q.block f h).trans (le_max_right ..))

/-- The empty frame list, with zero cost in every budget. -/
def empty (ok : Hole → Prop) : Blueprint ∅ ok 0 0 0 0 0 where
  fs := []
  valid := by simp
  tiles := tiles_nil
  good := by simp
  price := le_rfl
  mass := le_rfl
  load _ := le_rfl
  anchors := by simp
  block := by simp

/-- Coarsen a tiling by taking the union in each block, preserving empty blocks. -/
private theorem regroup {α : Type*} {s : List α} {block : α → List Edges} {e : Edges}
    (h : Tiles (s.flatMap block) e) : Tiles (s.map (fun a => Union (block a))) e := by
  have cross {l k : List Edges} (hk : ∀ x ∈ l, ∀ y ∈ k, Disjoint x y) : Disjoint (Union l) (Union k) :=
    (disjoint_union_iff.mpr (fun x hx => (disjoint_union_iff.mpr (hk x hx)).symm)).symm
  refine ⟨List.pairwise_map.mpr ((List.pairwise_flatMap.mp h.1).2.imp (fun hk => cross hk)), ?_⟩
  rw [← h.2]
  clear h
  induction s with
  | nil => rfl
  | cons a s ih => simp [union_append, ih]

private def occurrenceTiles (r : Frame × List (List ℕ)) : List Edges :=
  r.1.fixed :: r.2.map pedges

/-- Each occurrence contributes its fixed tile followed by exactly its own path tiles.
This is a permutation of the original two lists, even for repeated frames or empty `ps`. -/
private theorem occurrences_perm {fs : List Frame} {pss : List (List (List ℕ))}
    (h : List.Forall₂ Frame.Filled fs pss) :
    ((fs.zip pss).flatMap occurrenceTiles).Perm (fs.map Frame.fixed ++ pss.flatMap (List.map pedges)) := by
  induction h with
  | nil => exact .refl _
  | cons _ _ ih =>
    exact ((ih.append_left _).trans (List.perm_append_comm_assoc ..)).cons _

/-- Route all holes from the bank at the sharp incidence and degree budgets, then
realize one piece for each frame. The degree bound concerns only the spent edges. -/
theorem solve {e bank : Edges} {ok : Hole → Prop} {p m L b g : ℕ} {V : Nodes} {t d cap : ℕ}
    (P : Blueprint e ok p m L b g) (hd : Disjoint e bank)
    (hrooms : ∀ j, ok j → j.dom ⊆ V ∧ Routes j.dom bank j.allow t d)
    (hcap : 1 ≤ cap) (hb : b + g * (d + 1) ≤ t)
    (hinc : 2 * m * d ≤ cap * (t - (b + g * (d + 1)))) (hdeg : cap + 1 + L ≤ t) :
    ∃ used ⊆ bank, (∀ z ∈ V, (nbrs V used z).card ≤ cap + 1 + L) ∧ HasParts (e ∪ used) p := by
  have room (f) (hf : f ∈ P.fs) (j) (hj : j ∈ f.holes) := hrooms j (P.good f hf j hj)
  obtain ⟨used, hsub, _, hdegree, pss, hroutes, htiles⟩ := routeFrames_sharp P.valid
    (fun f hf j hj => (room f hf j hj).1) (fun f hf j hj => (room f hf j hj).2)
    (fun f hf j hj => Nat.add_le_add (P.anchors f hf j hj) (Nat.mul_le_mul_right _ (P.block f hf)))
    P.load hcap hb ((Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 P.mass)).trans hinc) hdeg
  have filled : List.Forall₂ Frame.Filled P.fs pss := hroutes.imp (fun _ _ h => h.1)
  have both := tiles_append P.tiles htiles (hd.mono_right hsub)
  have pieces := regroup (both.perm (occurrences_perm filled).symm)
  refine ⟨used, hsub, fun z hz => (hdegree z hz).trans (Nat.add_le_add_left (P.load z) _),
    _, pieces, ?_, ?_⟩
  · intro edges he
    obtain ⟨⟨f, ps⟩, hmem, rfl⟩ := List.mem_map.mp he
    exact Frame.piece_of_filled (P.valid f (List.of_mem_zip hmem).1) (List.forall₂_zip filled hmem)
  · simpa only [List.length_map, List.length_zip, ← filled.length_eq, min_self] using P.price

end E184.Blueprint
