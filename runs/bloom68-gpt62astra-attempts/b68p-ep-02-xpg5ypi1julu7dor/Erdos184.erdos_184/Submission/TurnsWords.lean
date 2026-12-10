import Submission.TurnsDirections
import Submission.TurnsOrbits

/-! Cyclic vertex words for edge-permutation orbits and their two-step comparisons. -/
namespace EG.Turns
open Finset

/-- A word does not repeat its initial vertex at the end. Add the closure here. -/
def closedEdges (l : List ℕ) := links (l ++ [l.headD 0])

/-- Compare each vertex to the vertex two steps ahead, including both seam comparisons. -/
def descents (l : List ℕ) := (List.zipWith jump l (l.rotate 2)).sum

private theorem links_close (x : ℕ) (l : List ℕ) (endpt : ℕ) :
    links ((x::l) ++ [endpt]) = List.zipWith (fun a b => s(a,b)) (x::l) (l ++ [endpt]) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    simp only [List.cons_append, links, List.zipWith_cons_cons, List.cons.injEq, true_and]
    exact ih y

theorem closedEdges_eq_zip (l : List ℕ) :
    closedEdges l = List.zipWith (fun a b => s(a,b)) l (l.rotate 1) := by
  cases l with
  | nil => rfl
  | cons x t => rw [List.rotate_cons_succ, List.rotate_zero]; exact links_close x t x

@[simp] theorem length_closedEdges (l : List ℕ) : (closedEdges l).length = l.length := by
  simp [closedEdges_eq_zip]

private theorem rotate_comm (l : List ℕ) (n k : ℕ) :
    (l.rotate n).rotate k = (l.rotate k).rotate n := by simp only [List.rotate_rotate, Nat.add_comm n k]

theorem closedEdges_rotate (l : List ℕ) (n : ℕ) :
    closedEdges (l.rotate n) = (closedEdges l).rotate n := by
  rw [closedEdges_eq_zip, closedEdges_eq_zip, rotate_comm l n 1]
  exact (List.zipWith_rotate_distrib _ _ _ _ (by simp)).symm

theorem descents_rotate (l : List ℕ) (n : ℕ) : descents (l.rotate n) = descents l := by
  rw [descents, rotate_comm l n 2, ← List.zipWith_rotate_distrib _ _ _ _ (by simp)]
  exact (List.rotate_perm _ _).sum_eq

/-- Indexed form for downstream proofs using cyclic positions in a word. -/
theorem descents_eq_sum_getElem (l : List ℕ) :
    descents l = ∑ i : Fin l.length, jump (l[i.val]) (l[(i.val + 2) % l.length]'(Nat.mod_lt _ i.pos)) := by
  rw [descents, ← List.sum_ofFn]; congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj; simp only [List.getElem_zipWith, List.getElem_rotate, List.getElem_ofFn]

private theorem next_map {X : Type*} {l : List X} {p : X → X} (h : l.rotate 1 = l.map p)
    (f : X → ℕ) : (l.map f).rotate 1 = l.map (fun e => f (p e)) := by
  rw [← List.map_rotate, h, List.map_map]; rfl

namespace Directions
variable {V : Finset ℕ} {A : Edges} (d : Directions A)

/-- The cyclic links of an orbit's source word recover its undirected edges in order. -/
theorem orbit_edges {l : List A} (h : l.rotate 1 = l.map d.next) :
    closedEdges (l.map d.src) = l.map Subtype.val := by
  rw [closedEdges_eq_zip, next_map h, List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun e _ => by simp only [d.follows, d.edge_eq]

/-- Two-step descents on an orbit are precisely the charges on its oriented transitions. -/
theorem orbit_descents {l : List A} (h : l.rotate 1 = l.map d.next) :
    descents (l.map d.src) = (l.map d.edgeJump).sum := by
  rw [descents, show 2 = 1 + 1 by rfl, ← List.rotate_rotate, next_map h, next_map h,
    List.zipWith_map, List.zipWith_self]
  congr 1
  exact List.map_congr_left fun e _ => by simp only [edgeJump, d.follows]

/-- The total for the extracted vertex words is exactly the sum of local direction
jumps, with neither a lost nor a duplicated seam comparison. -/
theorem descents_eq_sum_localJumps (ho : On A V) {W : List (List A)} (hn : W.flatten.Nodup)
    (hall : ∀ e, e ∈ W.flatten) (hcy : ∀ w ∈ W, w.rotate 1 = w.map d.next) :
    (((W.map (List.map d.src)).map descents).sum) = ∑ v ∈ V, d.localJumps v := by
  classical
  have hu : W.flatten.toFinset = univ := by ext; simp [hall]
  calc
    _ = (W.map (fun w => (w.map d.edgeJump).sum)).sum := by
      rw [List.map_map]; congr 1
      exact List.map_congr_left fun w hw => d.orbit_descents (hcy w hw)
    _ = (W.flatten.map d.edgeJump).sum := by rw [List.map_flatten, List.sum_flatten, List.map_map]; rfl
    _ = ∑ e : A, d.edgeJump e := by rw [← List.sum_toFinset _ hn, hu]
    _ = _ := d.sum_edgeJump_eq_sum_localJumps ho

/-- Extract a family of closed trails, with exact global edge accounting. -/
theorem words (ho : On A V) : ∃ L : List (List ℕ),
    (∀ l ∈ L, l ≠ [] ∧ ∀ x ∈ l, x ∈ V) ∧
    (L.flatMap closedEdges).Nodup ∧ (L.flatMap closedEdges).toFinset = A ∧
    (L.map descents).sum = ∑ v ∈ V, d.localJumps v := by
  obtain ⟨W,hn,hall,hcy⟩ := orbit_lists d.next (d.moves ho)
  let L := W.map (List.map d.src)
  have eq : L.flatMap closedEdges = W.flatten.map Subtype.val := by
    rw [List.map_flatten, ← List.flatMap_def, List.flatMap_map]; exact List.flatMap_congr
      (fun w hw => d.orbit_edges (hcy w hw).2)
  refine ⟨L, ?_, eq ▸ hn.map Subtype.coe_injective, ?_,
    d.descents_eq_sum_localJumps ho hn hall (fun w hw => (hcy w hw).2)⟩
  · intro l hl
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hl
    refine ⟨fun h => (hcy w hw).1 (List.map_eq_nil_iff.mp h), ?_⟩
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact (d.on_edge ho e).1
  · rw [eq]; ext e; simp only [List.mem_toFinset, List.mem_map]
    exact ⟨by rintro ⟨j,_,rfl⟩; exact j.property, fun he => ⟨⟨e,he⟩,hall _,rfl⟩⟩

end Directions
end EG.Turns
