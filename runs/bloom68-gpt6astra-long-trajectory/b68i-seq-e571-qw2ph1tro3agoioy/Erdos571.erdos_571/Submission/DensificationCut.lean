import Submission.DensificationBasic
import Submission.Regularization

/-!
# A maximum cut retains half the degree at every vertex

The chosen graph is a literal spanning subgraph, not a double cover. The
local flip argument gives `deg_G(v) ≤ 2 deg_J(v)` for every vertex. Thus a
K-almost-regular host has a bipartite 2K-almost-regular spanning subgraph with
at least half its minimum degree. This lets the existing unrestricted
regularization wrapper use a bipartite minimum-degree theorem.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Erdos571.Densification
open SimpleGraph Finset TreeCut StationaryTree
variable {V : Type*} [Fintype V]

/-- The literal spanning graph of crossing edges. -/
def cutGraph (G : SimpleGraph V) (side : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ side x ≠ side y
  symm.symm := by intro x y h; exact ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl := by intro x h; exact G.irrefl h.1

omit [Fintype V] in
lemma cutGraph_le (G : SimpleGraph V) (side : V → Bool) : cutGraph G side ≤ G :=
  fun _ _ h => h.1

omit [Fintype V] in
lemma cutGraph_proper (G : SimpleGraph V) (side : V → Bool) :
    ProperColor (cutGraph G side) side := fun _ _ h => h.2

private def indicator (G : SimpleGraph V) (side : V → Bool) (v w : V) : ℝ :=
  if G.Adj v w ∧ side v ≠ side w then 1 else 0

omit [Fintype V] in
private lemma indicator_symm (G : SimpleGraph V) (side : V → Bool) (v w : V) :
    indicator G side v w = indicator G side w v := by
  simp only [indicator,G.adj_comm,ne_comm]

private lemma indicator_degree (G : SimpleGraph V) (side : V → Bool) (v : V) :
    ∑ w, indicator G side v w = ((cutGraph G side).degree v : ℝ) := by
  rw [degree_eq_sum]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_congr rfl
  intro w _
  by_cases h : G.Adj v w ∧ side v ≠ side w <;> simp [indicator,cutGraph,h]

/-- Separate the row and column at v in a symmetric loopless matrix. -/
private lemma sum_split_vertex (f : V → V → ℝ) (hs : ∀ x y, f x y = f y x)
    (hd : ∀ x, f x x = 0) (v : V) :
    (∑ x, ∑ y, f x y) = 2 * (∑ y, f v y) +
      ∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, f x y := by
  have hr (x : V) := sum_erase_add (s := univ) (f := f x) (mem_univ v)
  have hc : (∑ x ∈ univ.erase v, f x v) = ∑ y, f v y := by
    simpa only [hs,hd,add_zero] using hr v
  have ht := sum_erase_add (s := univ) (f := fun x => ∑ y, f x y) (mem_univ v)
  have hh : (∑ x ∈ univ.erase v, ∑ y, f x y) =
      (∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, f x y) + ∑ x ∈ univ.erase v, f x v := by
    simp_rw [← hr]
    rw [sum_add_distrib]
  rw [hh,hc] at ht
  linarith

/-- A literal bipartite subgraph retaining at least half every vertex degree. -/
theorem exists_cut_degree_half (G : SimpleGraph V) :
    ∃ side : V → Bool, ∀ v, G.degree v ≤ 2 * (cutGraph G side).degree v := by
  let score (side : V → Bool) : ℝ := ∑ x, ∑ y, indicator G side x y
  obtain ⟨side,_,hmax⟩ := exists_max_image (univ : Finset (V → Bool)) score univ_nonempty
  refine ⟨side,?_⟩
  intro v
  let flip : V → Bool := Function.update side v (!(side v))
  have hoff (x y : V) (hx : x ∈ univ.erase v) (hy : y ∈ univ.erase v) :
      indicator G flip x y = indicator G side x y := by
    have hxv := (mem_erase.mp hx).1
    have hyv := (mem_erase.mp hy).1
    simp only [indicator,flip,Function.update_of_ne hxv,Function.update_of_ne hyv]
  have hrow (w : V) : indicator G flip v w + indicator G side v w =
      if G.Adj v w then (1 : ℝ) else 0 := by
    by_cases hwv : w = v
    · subst w
      simp [indicator]
    · cases hv : side v <;> cases hw : side w <;>
        by_cases h : G.Adj v w <;> simp [indicator,flip,hwv,h,hv,hw]
  have hrows : (∑ w, indicator G flip v w) + (∑ w, indicator G side v w) = (G.degree v : ℝ) := by
    rw [← sum_add_distrib]
    simp_rw [hrow]
    rw [degree_eq_sum]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have hflip := sum_split_vertex (indicator G flip) (indicator_symm G flip)
    (fun x => by simp [indicator]) v
  have hside := sum_split_vertex (indicator G side) (indicator_symm G side)
    (fun x => by simp [indicator]) v
  have he : (∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, indicator G flip x y) =
      ∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, indicator G side x y := by
    apply sum_congr rfl
    intro x hx
    exact sum_congr rfl (fun y hy => hoff x y hx hy)
  have hmax' : score flip ≤ score side := hmax flip (mem_univ _)
  dsimp only [score] at hmax'
  rw [hflip,hside,he] at hmax'
  have hh : (G.degree v : ℝ) ≤ 2 * ((cutGraph G side).degree v : ℝ) := by
    rw [← indicator_degree]
    linarith
  exact_mod_cast hh

/-- The same cut keeps almost-regularity, with its constant doubled. -/
theorem exists_balanced_cut (G : SimpleGraph V) {K : ℝ} (hK : 0 ≤ K) (hG : G.IsBalanced K) :
    ∃ side : V → Bool, (cutGraph G side).IsBalanced (2 * K) ∧
      (G.minDegree : ℝ) ≤ 2 * ((cutGraph G side).minDegree : ℝ) := by
  obtain ⟨side,hs⟩ := exists_cut_degree_half G
  have hmin : G.minDegree ≤ 2 * (cutGraph G side).minDegree := by
    cases isEmpty_or_nonempty V
    · simp
    · obtain ⟨v,hv⟩ := (cutGraph G side).exists_minimal_degree_vertex
      rw [hv]
      exact (G.minDegree_le_degree v).trans (hs v)
  have hmax : (cutGraph G side).maxDegree ≤ G.maxDegree := by
    apply maxDegree_le_of_forall_degree_le
    intro v
    exact ((cutGraph G side).degree_le_of_le (cutGraph_le G side)).trans (G.degree_le_maxDegree v)
  have hminR : (G.minDegree : ℝ) ≤ 2 * ((cutGraph G side).minDegree : ℝ) := by exact_mod_cast hmin
  refine ⟨side,?_,hminR⟩
  unfold SimpleGraph.IsBalanced at hG ⊢
  have hmaxR : ((cutGraph G side).maxDegree : ℝ) ≤ G.maxDegree := by exact_mod_cast hmax
  nlinarith [mul_le_mul_of_nonneg_left hminR hK]

omit [Fintype V] in
/-- Freeness survives this actual spanning-subgraph reduction. -/
theorem cutGraph_free {W : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (side : V → Bool) (hf : H.Free G) : H.Free (cutGraph G side) := by
  intro hcopy
  exact hf (hcopy.trans (IsContained.of_le (cutGraph_le G side)))

end Erdos571.Densification
