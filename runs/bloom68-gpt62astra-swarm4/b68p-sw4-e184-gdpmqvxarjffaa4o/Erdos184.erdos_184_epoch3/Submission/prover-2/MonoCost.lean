import Submission.Cost
import Submission.PathPacking
import Submission.ReservoirDef

/-! # Packing and paying for the monochromatic edges of a six-cell coloring -/

namespace Erdos184

open SimpleGraph Finset

universe u
variable {V : Type u}

/-- Colors constant across the edges of a graph are constant along its walks. -/
private theorem color_on_walk {K : Type*} {H : SimpleGraph V} (col : V → K)
    (hc : ∀ {x y}, H.Adj x y → col x = col y) {a b : V} (w : H.Walk a b) :
    ∀ x ∈ w.support, col x = col a := by
  induction w with
  | nil =>
    intro x hx
    exact congrArg col (Walk.mem_support_nil_iff.mp hx)
  | cons h t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact (ih x hx).trans (hc h).symm

variable [Fintype V]

/-- Pack all monochromatic edges, without increasing the path count or the endpoint
load: both are measured on the same vertex type before and after lifting the walks. -/
theorem mono_packing (G : SimpleGraph V) (col : V → Cell) :
    ∃ (n : ℕ) (F : MonoFamily G col n), n ≤ 2 * Fintype.card V ∧
      (∀ v, EndLoad G F.p v ≤ 6) ∧
      ∀ x y, G.Adj x y → col x = col y → ∃ i, s(x, y) ∈ (F.p i).walk.edgeSet := by
  classical
  let M : SimpleGraph V := {
    Adj := fun x y ↦ G.Adj x y ∧ col x = col y
    symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ }
  have hMG : M ≤ G := fun {_ _} h ↦ h.1
  obtain ⟨n, p, hn, ⟨hdisj, hpart⟩, hload⟩ := path_packing M
  let q (i : Fin n) : Piece G := {
    src := (p i).src
    dst := (p i).dst
    walk := (p i).walk.mapLe hMG
    path := (p i).path.mapLe hMG
    pos := by rw [Walk.length_mapLe]; exact (p i).pos }
  have edges (i : Fin n) : (q i).walk.edgeSet = (p i).walk.edgeSet :=
    Walk.edgeSet_mapLe_eq_edgeSet hMG _
  let F : MonoFamily G col n := {
    p := q
    mono := by
      intro i x hx
      change x ∈ ((p i).walk.mapLe hMG).support at hx
      rw [Walk.support_mapLe_eq_support] at hx
      exact color_on_walk (H := M) col (fun {_ _} h ↦ h.2) (p i).walk x hx
    disj := by
      intro i j hij
      rw [edges, edges]
      exact hdisj hij }
  refine ⟨n, F, hn, hload, ?_⟩
  intro x y hxy hc
  have he : s(x, y) ∈ M.edgeSet := ⟨hxy, hc⟩
  rw [← hpart, Set.mem_iUnion] at he
  obtain ⟨i, hi⟩ := he
  exact ⟨i, (edges i).symm ▸ hi⟩

open scoped Classical in
/-- Pay once for each disjoint covering cycle. Every residual edge crosses cells,
so the cost of the residual is bounded by three bipartite layers. -/
theorem cost_le_of_mono_coverage {b : ℕ} (hb : BipartiteBound.{u} b)
    (G : SimpleGraph V) (col : V → Cell) {n : ℕ} (C : Fin n → G.Subgraph)
    (hgood : ∀ i, (C i).coe.Connected ∧ (C i).coe.IsRegularOfDegree 2)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i).edgeSet (C j).edgeSet)
    (hcover : ∀ x y, G.Adj x y → col x = col y → ∃ i, s(x, y) ∈ (C i).edgeSet) :
    cost G ≤ n + 3 * b * Fintype.card V := by
  classical
  let B (i : Fin n) := (C i).spanningCoe
  let A := univ.sup B
  have hA : A ≤ G := Finset.sup_le fun i _ ↦ (C i).spanningCoe_le
  have hB (i : Fin n) : B i ≤ A := Finset.le_sup (mem_univ i)
  have hcost : cost A ≤ n := by
    calc
      cost A ≤ ∑ i, cost (B i) := cost_finsetSup_le univ B (by
        intro i _ j _ hij
        apply disjoint_edgeSet.mp
        simpa only [B, Subgraph.edgeSet_spanningCoe] using hdisj hij)
      _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ ↦
        cost_spanningCoe_le_one_of_atomic ((atomic_iff _).mpr (.inl (hgood i)))
      _ = n := by simp
  apply (cost_le_add_sdiff hA).trans
  apply Nat.add_le_add hcost
  apply cost_le_of_six_bins hb col (by simp [Cell])
  intro x y hxy hc
  obtain ⟨i, hi⟩ := hcover x y hxy.1 hc
  exact hxy.2 ((hB i) (Subgraph.mem_edgeSet.mp hi))

end Erdos184
