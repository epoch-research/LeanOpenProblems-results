import Submission.BallUnion
import Submission.Layers
import Submission.Regions

/-! # A multiscale obstruction to infinite chromatic number -/

open SimpleGraph Filter
namespace Erdos74

/-- Number of steps for which the graph after the `i`th deletion must have even loops. -/
def lengthBound (i : ℕ) : ℕ := (4*(i+2)^2+1) * (2*(i+1)+1)

/-- It is enough that for every `i` there exist at most `i` edges meeting all
odd closed walks of length at most `lengthBound i`. The sets of edges are not
assumed to be nested. -/
theorem colorable_of_multiscale {V : Type*} (G : SimpleGraph V)
    (h : ∀ i, ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ (x : V)
      (p : (G.deleteEdges E).Walk x x), p.length ≤ lengthBound i → Even p.length) :
    G.Colorable 4 := by
  classical
  choose E hE hwalk using h
  obtain ⟨S, hzero, hmono, hend, hcard⟩ := exists_edgeCenters E hE
  let U (i : ℕ) := vertexRegion G (S i) i
  apply layerColorable G U
  · simp [U, hzero]
  · intro i x y hx e
    exact vertexRegion_adj G (hmono i) hx e
  · intro i
    apply vertexRegion_layer_bipartite G (S i) (S (i+1)) i (E i) (hend i) (hmono i)
    apply color_balls_poly
    intro x p hp
    apply hwalk i x p
    refine hp.trans (Nat.mul_le_mul_right _ ?_)
    have : (S (i+1)).card ≤ 2*(i+2)^2 := hcard (i+1)
    omega
  · refine outsideColorable G U E lengthBound (fun i {_ _} h ↦ vertexRegion_mem G (hend i h) i) ?_ hwalk
    intro m
    refine ⟨m, ?_⟩
    unfold lengthBound
    nlinarith

/-- Choose a divergent function which stays below each deletion budget up to
the corresponding finite witness threshold. -/
theorem exists_slowly_diverging (N : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ N i → f n ≤ i := by
  classical
  have hex (n : ℕ) : ∃ i, n ≤ i + N i := ⟨n, Nat.le_add_right _ _⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro b
    refine ⟨(Finset.range b).sup (fun i => i + N i) + 1, ?_⟩
    intro n hn
    by_contra! h
    have hmem : f n ∈ Finset.range b := Finset.mem_range.mpr h
    have hs := Finset.le_sup (f := fun i => i + N i) hmem
    have hle : n ≤ f n + N (f n) := Nat.find_spec (hex n)
    omega
  · intro i n hn
    exact Nat.find_min' (hex n) (le_trans hn (Nat.le_add_left _ _))

end Erdos74
