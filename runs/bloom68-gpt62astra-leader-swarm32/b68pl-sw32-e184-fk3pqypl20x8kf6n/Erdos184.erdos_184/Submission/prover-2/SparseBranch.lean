import Submission.SparseAssembly
import Submission.PeelLong
import Submission.DFSClusters
import Submission.BagGlue
import Submission.SparseScale
import Submission.Assembly

/-! # The sparse branch of the global size induction -/

open SimpleGraph
open scoped Classical

namespace Erdos184.SparseAssembly
open Erdos184.Partition
universe u v

/-- Each graph below the sparse threshold gives a family of realized costs
on graphs of at most half the order, with logarithmically small excess cost
and excess order. -/
theorem sparse_case
    (P : ℕ → ℝ → Prop)
    (hP : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W), P (Fintype.card W) (best H))
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {c : ℝ}
    (hc : 144 ≤ c) (hn : 32 ≤ Fintype.card V)
    (hedges : G.edgeFinset.card * (Nat.log 2 (Fintype.card V) + 1)^4 ≤ (Fintype.card V)^2) :
    SparseCase P c (Fintype.card V) (best G) := by
  classical
  let n := Fintype.card V
  let m := G.edgeFinset.card
  let t := SparseScale.t n
  let L := SparseScale.L n
  apply sparse_case_of_tools (fun {_} _ H ↦ best H) P (fun {_} _ H ↦ hP H) G t L c
  · obtain ⟨H,hHG,hcirc,D,hcycle,hdec,hcard⟩ := Peel.peelLong G t
    refine ⟨H,hcirc,?_⟩
    have hcst : CostLE (G \ H) (m/(t+1)) := by
      refine ⟨D,fun S hS ↦ Or.inl ⟨(hcycle S hS).1,?_⟩,hdec,?_⟩
      · convert! (hcycle S hS).2 using 1
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr hcard
    simpa only [Nat.add_comm] using best_le_iff.mpr (CostLE.sdiff hHG (costLE_best H) hcst)
  · intro H hshort
    obtain ⟨B,hB,hcov,hmass⟩ := DFSClusters.exists_cluster_cover (G:=H)
      (SparseScale.L_pos hn) hshort Finset.univ
    exact ⟨B,fun U hU ↦ (hB U hU).2, fun {_ _} h ↦ hcov _ (by simp) _ (by simp) h,
      by simpa [L,t,n] using hmass Finset.univ⟩
  · intro H B hcov
    let b (i : Fin B.length) := B.get i
    have hfit : ∀ x y, H.Adj x y → ∃ i, x ∈ b i ∧ y ∈ b i := by
      intro x y h
      obtain ⟨U,hU,hx,hy⟩ := hcov h
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hU
      exact ⟨i,by simpa only [b,hi] using hx,by simpa only [b,hi] using hy⟩
    obtain ⟨R,hverts,hd,hcover⟩ := Bags.bag_partition H b hfit
    refine ⟨R,hverts,best_le_iff.mpr ?_⟩
    apply CostLE.assembleParts Finset.univ R (fun i ↦ best (R i).coe)
    · intro i _ j _ hij
      exact hd hij
    · intro e he
      obtain ⟨i,hi⟩ := hcover e he
      exact ⟨i,Finset.mem_univ _,hi⟩
    · intro i _
      exact costLE_best _
  · exact SparseScale.cap_half hn
  · intro z hz
    exact (SparseScale.sparse_budgets_real (m:=m) (p:=0) c hc hn hedges (by simp) hz).2
  · exact (SparseScale.sparse_budgets_real (m:=m) (S:=0) c hc hn hedges le_rfl (by simp)).1

/-- Equivalent statement indexed by arbitrary graph-states. Instantiate
`X=SizeRecursion.GraphState, size=GraphState.order, cost=(fun x ↦ best x.graph)`
and `realized=fun G ↦ ⟨state G, rfl, rfl⟩`. The result is definitionally
the right disjunct of `SizeRecursion.Step`. -/
theorem sparse_children {X : Type v} (size : X → ℕ) (cost : X → ℝ)
    (realized : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      ∃ x : X, size x = Fintype.card W ∧ cost x = best H)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {c : ℝ}
    (hc : 144 ≤ c) (hn : 32 ≤ Fintype.card V)
    (hedges : G.edgeFinset.card * (Nat.log 2 (Fintype.card V) + 1)^16 ≤ (Fintype.card V)^2) :
    ∃ (s : ℕ) (ys : Fin s → X),
      (∀ i, 2 * size (ys i) ≤ Fintype.card V) ∧
      (∑ i, (size (ys i):ℝ)) ≤ Fintype.card V * (1 + c/((Nat.log 2 (Fintype.card V):ℝ) + 1)^2) ∧
      (best G : ℝ) ≤ c * Fintype.card V / ((Nat.log 2 (Fintype.card V):ℝ) + 1)^2 + ∑ i, cost (ys i) := by
  classical
  have hpow : (Nat.log 2 (Fintype.card V) + 1)^4 ≤ (Nat.log 2 (Fintype.card V) + 1)^16 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  let P := fun (n : ℕ) (d : ℝ) ↦ ∃ x, size x = n ∧ cost x = d
  obtain ⟨s,m,w,hstate,horder,hcost⟩ := sparse_case P (fun {_} _ ↦ realized) G hc hn
    ((Nat.mul_le_mul_left _ hpow).trans hedges)
  choose ys hm hw using fun i ↦ (hstate i).2
  exact ⟨s,ys,fun i ↦ by simpa only [hm] using (hstate i).1,
    by simpa only [hm] using horder, by simpa only [hw] using hcost⟩

end Erdos184.SparseAssembly
