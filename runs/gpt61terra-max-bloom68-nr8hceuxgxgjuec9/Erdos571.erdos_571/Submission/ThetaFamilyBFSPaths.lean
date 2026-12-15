import Submission.ThetaFamilyLayerBound
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Canonical shortest-path layers and their rooted path systems

Choose one shortest-path predecessor for every reachable positive-distance
vertex.  Iterating this predecessor supplies consistent root paths with
the prefix property required by the rooted-layer sparsity theorem.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamilyBFS

open E571ThetaFamily

variable {V : Type*} (G : SimpleGraph V) (root : V)

/-- Every reachable positive-distance vertex has a neighbor one level
closer to the root. -/
theorem exists_predecessor {v : V} (hr : G.Reachable root v)
    (hpos : 0 < G.dist root v) :
    ∃ u, G.Adj u v ∧ G.Reachable root u ∧ G.dist root u + 1 = G.dist root v := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hnil : ¬w.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hadj := w.adj_penultimate hnil
  have hreach := w.dropLast.reachable
  have hdist := G.dist_le w.dropLast
  rw [w.length_dropLast, hw] at hdist
  have htriangle := hadj.reachable.dist_triangle_right root
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htriangle
  exact ⟨w.penultimate, hadj, hreach, by omega⟩

/-- Choose a consistent predecessor at positive distance; outside the
root component and at distance zero, choose the root. -/
noncomputable def parent (v : V) : V :=
  if h : G.Reachable root v ∧ 0 < G.dist root v then
    Classical.choose (exists_predecessor G root h.1 h.2)
  else root

theorem parent_spec {v : V} (hr : G.Reachable root v) (hpos : 0 < G.dist root v) :
    G.Adj (parent G root v) v ∧ G.Reachable root (parent G root v) ∧
      G.dist root (parent G root v) + 1 = G.dist root v := by
  have hcond : G.Reachable root v ∧ 0 < G.dist root v := ⟨hr, hpos⟩
  rw [parent, dif_pos hcond]
  exact Classical.choose_spec (exists_predecessor G root hr hpos)

/-- Walk backward along the fixed predecessor map `n` times. -/
noncomputable def ancestor (v : V) (n : ℕ) : V := (parent G root)^[n] v

@[simp] theorem ancestor_zero (v : V) : ancestor G root v 0 = v := rfl

@[simp] theorem ancestor_succ (v : V) (n : ℕ) :
    ancestor G root v (n+1) = parent G root (ancestor G root v n) := by
  exact Function.iterate_succ_apply' _ _ _

theorem ancestor_add (v : V) (m n : ℕ) :
    ancestor G root v (m+n) = ancestor G root (ancestor G root v n) m := by
  exact Function.iterate_add_apply _ _ _ _

/-- Up to the original distance, predecessors stay reachable and their
distance falls by exactly one per step. -/
theorem ancestor_spec {v : V} (hr : G.Reachable root v) (n : ℕ)
    (hn : n ≤ G.dist root v) :
    G.Reachable root (ancestor G root v n) ∧
      G.dist root (ancestor G root v n) + n = G.dist root v := by
  induction n with
  | zero => simpa using hr
  | succ n ih =>
    have hprev := ih (by omega)
    have hpos : 0 < G.dist root (ancestor G root v n) := by omega
    have hparent := parent_spec G root hprev.1 hpos
    rw [ancestor_succ]
    exact ⟨hparent.2.1, by omega⟩

section Finite
variable [Fintype V] [DecidableEq V]

/-- The exact distance layer in the component of the root. -/
noncomputable def level (i : ℕ) : Finset V :=
  univ.filter fun v => G.Reachable root v ∧ G.dist root v = i

@[simp] theorem mem_level {v : V} {i : ℕ} :
    v ∈ level G root i ↔ G.Reachable root v ∧ G.dist root v = i := by
  simp [level]

theorem level_zero : level G root 0 = {root} := by
  ext v
  rw [mem_level]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hr, hd⟩
    exact ((hr.dist_eq_zero_iff).mp hd).symm
  · rintro rfl
    exact ⟨SimpleGraph.Reachable.refl _, G.dist_self⟩

theorem level_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (level G root i) (level G root j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  have h₁ := (mem_level G root).mp hi
  have h₂ := (mem_level G root).mp hj
  exact hij (h₁.2.symm.trans h₂.2)

theorem level_card_le (i : ℕ) : (level G root i).card ≤ Fintype.card V := by
  exact Finset.card_le_univ _

/-- Consistent root-to-layer paths obtained by iterating predecessors from
the terminal vertex. -/
noncomputable def path (t : ℕ) (v : V) (u : Fin (t+1)) : V :=
  ancestor G root v (t-u.val)

theorem path_spec {t : ℕ} {v : V} (hv : v ∈ level G root t) (u : Fin (t+1)) :
    G.Reachable root (path G root t v u) ∧ G.dist root (path G root t v u) = u.val := by
  obtain ⟨hr, hd⟩ := (mem_level G root).mp hv
  have h := ancestor_spec G root hr (t-u.val) (by omega)
  refine ⟨h.1, ?_⟩
  change G.dist root (ancestor G root v (t-u.val)) = u.val
  have := u.isLt
  omega

theorem path_start {t : ℕ} {v : V} (hv : v ∈ level G root t) :
    path G root t v ⟨0, by omega⟩ = root := by
  have h := path_spec G root hv ⟨0, by omega⟩
  have heq := h.1.dist_eq_zero_iff.mp h.2
  exact heq.symm

@[simp] theorem path_end (t : ℕ) (v : V) : path G root t v ⟨t, by omega⟩ = v := by
  simp [path]

theorem path_adj_forward {t : ℕ} {v : V} (hv : v ∈ level G root t)
    (u w : Fin (t+1)) (huw : u.val+1 = w.val) :
    G.Adj (path G root t v u) (path G root t v w) := by
  have hspec := path_spec G root hv w
  have hpos : 0 < G.dist root (path G root t v w) := by rw [hspec.2]; omega
  have hparent := parent_spec G root hspec.1 hpos
  have heq : path G root t v u = parent G root (path G root t v w) := by
    change ancestor G root v (t-u.val) = parent G root (ancestor G root v (t-w.val))
    have hstep : t-u.val = (t-w.val)+1 := by have := w.isLt; omega
    rw [hstep, ancestor_succ]
  rw [heq]
  exact hparent.1

theorem path_adj {t : ℕ} {v : V} (hv : v ∈ level G root t)
    (u w : Fin (t+1)) (huw : (pathGraph (t+1)).Adj u w) :
    G.Adj (path G root t v u) (path G root t v w) := by
  rcases pathGraph_adj.mp huw with h | h
  · exact path_adj_forward G root hv u w h
  · exact (path_adj_forward G root hv w u h).symm

theorem path_prefix (t : ℕ) (v : V) (u w : Fin (t+1)) (huw : u.val ≤ w.val) :
    path G root t v u = ancestor G root (path G root t v w) (w.val-u.val) := by
  change ancestor G root v (t-u.val) =
    ancestor G root (ancestor G root v (t-w.val)) (w.val-u.val)
  rw [← ancestor_add]
  congr 1
  have := w.isLt
  omega

/-- The shortest-path predecessor system gives exactly the rooted-layer
data needed to bound edges between any two consecutive levels. -/
noncomputable def layerPaths (t : ℕ) :
    LayerPaths G t (level G root t) (level G root (t+1)) where
  root := root
  path := path G root t
  root_eq := by
    intro v hv
    exact path_start G root hv
  tip_eq := by
    intro v hv
    exact path_end G root t v
  adj := by
    intro v hv u w huw
    exact path_adj G root hv u w huw
  level_eq := by
    intro v hv v' hv' u w heq
    have hu := (path_spec G root hv u).2
    have hw := (path_spec G root hv' w).2
    have hd := congrArg (G.dist root) heq
    apply Fin.ext
    omega
  prefix_eq := by
    intro v hv v' hv' u w huw heq
    rw [path_prefix G root t v u w huw, path_prefix G root t v' u w huw, heq]
  interior := by
    intro v hv u hu
    have hd := (path_spec G root hv u).2
    constructor
    · intro hA
      have hh := ((mem_level G root).mp hA).2
      omega
    · intro hB
      have hh := ((mem_level G root).mp hB).2
      omega

end Finite
end E571ThetaFamilyBFS
