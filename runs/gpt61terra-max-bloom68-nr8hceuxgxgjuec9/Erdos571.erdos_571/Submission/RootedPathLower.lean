import Submission.RootedEmbedding
import Submission.WengerLower

/-!
# Exact lower witnesses for the balanced rooted three-edge path

The root set is the pair of endpoints. The two interior vertices are unrooted.
The girth-eight graph has at most one rooted embedding, including when two
candidate embeddings would share an internal vertex.
-/

open Finset
open scoped Classical

namespace E571RootedPathLower

abbrev Path4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
def Interior : Finset (Fin 4) := {1, 2}

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Turn a rooted injective embedding of the three-edge path into its walk. -/
noncomputable def rootedPathWalk (G : SimpleGraph V) (root f : Fin 4 → V)
    (hf : f ∈ E571Rooted.rootedCopies Path4 G Interior root) :
    G.Walk (root 0) (root 3) := by
  have hprops := (E571Rooted.mem_rootedCopies Path4 G Interior root f).mp hf
  have h0 : f 0 = root 0 := hprops.2.2 0 (by simp [Interior])
  have h3 : f 3 = root 3 := hprops.2.2 3 (by simp [Interior])
  have h01 : G.Adj (root 0) (f 1) := by
    rw [← h0]
    exact hprops.2.1 0 1 (by simp [Path4, SimpleGraph.pathGraph_adj])
  have h12 : G.Adj (f 1) (f 2) := hprops.2.1 1 2 (by simp [Path4, SimpleGraph.pathGraph_adj])
  have h23 : G.Adj (f 2) (root 3) := by
    rw [← h3]
    exact hprops.2.1 2 3 (by simp [Path4, SimpleGraph.pathGraph_adj])
  exact .cons h01 (.cons h12 (.cons h23 .nil))

lemma rootedPathWalk_length (G : SimpleGraph V) (root f : Fin 4 → V)
    (hf : f ∈ E571Rooted.rootedCopies Path4 G Interior root) :
    (rootedPathWalk G root f hf).length = 3 := by rfl

lemma rootedPathWalk_isPath (G : SimpleGraph V) (root f : Fin 4 → V)
    (hf : f ∈ E571Rooted.rootedCopies Path4 G Interior root) :
    (rootedPathWalk G root f hf).IsPath := by
  have hprops := (E571Rooted.mem_rootedCopies Path4 G Interior root f).mp hf
  have h0 : f 0 = root 0 := hprops.2.2 0 (by simp [Interior])
  have h3 : f 3 = root 3 := hprops.2.2 3 (by simp [Interior])
  apply SimpleGraph.Walk.IsPath.mk'
  change [root 0, f 1, f 2, root 3].Nodup
  rw [← h0, ← h3]
  simp [hprops.1.eq_iff]

lemma rootedPathWalk_get_one (G : SimpleGraph V) (root f : Fin 4 → V)
    (hf : f ∈ E571Rooted.rootedCopies Path4 G Interior root) :
    (rootedPathWalk G root f hf).getVert 1 = f 1 := by rfl

lemma rootedPathWalk_get_two (G : SimpleGraph V) (root f : Fin 4 → V)
    (hf : f ∈ E571Rooted.rootedCopies Path4 G Interior root) :
    (rootedPathWalk G root f hf).getVert 2 = f 2 := by rfl

/-- A bipartite C₄,C₆-free graph has at most one injective rooted
    three-edge-path embedding for any prescribed endpoints. -/
theorem card_rootedPathCopies_le_one (G : SimpleGraph V) (hb : G.IsBipartite)
    (h4 : (SimpleGraph.cycleGraph 4).Free G) (h6 : (SimpleGraph.cycleGraph 6).Free G)
    (root : Fin 4 → V) : (E571Rooted.rootedCopies Path4 G Interior root).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro f hf g hg
  let p := rootedPathWalk G root f hf
  let q := rootedPathWalk G root g hg
  have hp : p.IsPath := rootedPathWalk_isPath G root f hf
  have hq : q.IsPath := rootedPathWalk_isPath G root g hg
  have heq : p = q := E571Wenger.short_path_unique hb h4 h6 p q hp hq
    (by simpa [p, rootedPathWalk_length]) (by simpa [q, rootedPathWalk_length])
  have hf1 : f 1 = g 1 := by
    have hh := congrArg (fun w : G.Walk (root 0) (root 3) => w.getVert 1) heq
    simpa only [p, q, rootedPathWalk_get_one] using hh
  have hf2 : f 2 = g 2 := by
    have hh := congrArg (fun w : G.Walk (root 0) (root 3) => w.getVert 2) heq
    simpa only [p, q, rootedPathWalk_get_two] using hh
  have hfp := (E571Rooted.mem_rootedCopies Path4 G Interior root f).mp hf
  have hgp := (E571Rooted.mem_rootedCopies Path4 G Interior root g).mp hg
  funext i
  fin_cases i
  · exact (hfp.2.2 0 (by simp [Interior])).trans (hgp.2.2 0 (by simp [Interior])).symm
  · exact hf1
  · exact hf2
  · exact (hfp.2.2 3 (by simp [Interior])).trans (hgp.2.2 3 (by simp [Interior])).symm

/-- For every n ≥ 16, an Ω(n^(4/3))-edge graph avoids the two-copy power of
    the rooted three-edge path, without imposing disjointness of copies. -/
theorem exists_dense_avoiding_rooted_path_power (n : ℕ) (hn : 16 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧
      ¬ E571Rooted.HasRootedPower Path4 G Interior 2 ∧
      n^4 ≤ 65536 * (#G.edgeFinset)^3 := by
  obtain ⟨G, hb, h4, h6, hedges⟩ := E571WengerLower.exists_dense_girth_eight_graph n hn
  have hbound : ∀ root, (E571Rooted.rootedCopies Path4 G Interior root).card ≤ 1 :=
    card_rootedPathCopies_le_one G hb h4 h6
  exact ⟨G, hb, E571Rooted.no_rootedPower_of_card_bound Path4 G Interior 1 hbound, hedges⟩

end E571RootedPathLower
