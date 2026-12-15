import Submission.EightCoreIntervals

/-!
# A local obstruction in theta-free bipartite graphs

For an edge `uv`, at most two other neighbors `w` of `v` can have large
codegree with `u`. Indeed, three such `w` allow three distinct common
neighbors to be chosen greedily, giving three internally disjoint
three-edge paths from `u` to `v`. This is a kernel-checked local lemma;
no global theta extremal bound is assumed.
-/
open SimpleGraph
namespace Erdos713EightCoreTheta
open Erdos713EightCore

/-- Three internally disjoint three-edge paths provide an ordinary copy of
    the labeled theta pattern. The extra edge `uv` is allowed in the host. -/
theorem theta_contained_of_three_paths {V : Type*} (G : SimpleGraph V)
    (u v : V) (w x : Fin 3 → V) (hw : Function.Injective w) (hx : Function.Injective x)
    (huv : u ≠ v) (hwv : ∀ i, G.Adj (w i) v)
    (hux : ∀ i, G.Adj u (x i)) (hwx : ∀ i, G.Adj (w i) (x i))
    (hwu : ∀ i, w i ≠ u) (hxv : ∀ i, x i ≠ v)
    (hxw : ∀ i j, x i ≠ w j) : Theta333 ⊑ G := by
  classical
  have hw01 := hw.ne (by decide : (0 : Fin 3) ≠ 1)
  have hw02 := hw.ne (by decide : (0 : Fin 3) ≠ 2)
  have hw12 := hw.ne (by decide : (1 : Fin 3) ≠ 2)
  have hx01 := hx.ne (by decide : (0 : Fin 3) ≠ 1)
  have hx02 := hx.ne (by decide : (0 : Fin 3) ≠ 2)
  have hx12 := hx.ne (by decide : (1 : Fin 3) ≠ 2)
  have hwU0 := hwu 0
  have hwU1 := hwu 1
  have hwU2 := hwu 2
  have hxV0 := hxv 0
  have hxV1 := hxv 1
  have hxV2 := hxv 2
  have hwu0 := (hwv 0).ne
  have hwu1 := (hwv 1).ne
  have hwu2 := (hwv 2).ne
  have hux0 := (hux 0).ne
  have hux1 := (hux 1).ne
  have hux2 := (hux 2).ne
  have hxw00 := hxw 0 0
  have hxw01 := hxw 0 1
  have hxw02 := hxw 0 2
  have hxw10 := hxw 1 0
  have hxw11 := hxw 1 1
  have hxw12 := hxw 1 2
  have hxw20 := hxw 2 0
  have hxw21 := hxw 2 1
  have hxw22 := hxw 2 2
  have huvne := huv
  let f : Fin 4 ⊕ Fin 4 → V :=
    Sum.elim ![w 0, w 1, w 2, u] ![v, x 0, x 1, x 2]
  have hf : Function.Injective f := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all [f] <;>
          first | exact hwu 0 rfl | exact hwu 1 rfl | exact hwu 2 rfl
      | inr j => fin_cases i <;> fin_cases j <;> simp_all [f] <;>
          first
          | exact (hxw 0 0) h.symm | exact (hxw 0 1) h.symm | exact (hxw 0 2) h.symm
          | exact (hxw 1 0) h.symm | exact (hxw 1 1) h.symm | exact (hxw 1 2) h.symm
          | exact (hxw 2 0) h.symm | exact (hxw 2 1) h.symm | exact (hxw 2 2) h.symm
    | inr i =>
      cases b with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all [f]
      | inr j => fin_cases i <;> fin_cases j <;> simp_all [f] <;>
          first | exact hxv 0 rfl | exact hxv 1 rfl | exact hxv 2 rfl
  have hcross (i j : Fin 4) (h : Theta333.Adj (Sum.inl i) (Sum.inr j)) :
      G.Adj (f (.inl i)) (f (.inr j)) := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact False.elim ((by decide : ¬ Theta333.Adj _ _) h)
      | simpa [f] using hwv 0
      | simpa [f] using hwv 1
      | simpa [f] using hwv 2
      | simpa [f] using hux 0
      | simpa [f] using hux 1
      | simpa [f] using hux 2
      | simpa [f] using hwx 0
      | simpa [f] using hwx 1
      | simpa [f] using hwx 2
  let hom : Theta333 →g G := {
    toFun := f
    map_rel' := by
      intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl j => exact False.elim h
        | inr j => exact hcross i j h
      | inr j =>
        cases b with
        | inl i => exact (hcross i j h.symm).symm
        | inr i => exact False.elim h
  }
  exact ⟨⟨hom, hf⟩⟩

open scoped Classical in
/-- Neighbors of `v` which have codegree at least eight with `u`. -/
noncomputable def heavyNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) :
    Finset V :=
  (G.neighborFinset v).filter (fun w => (Erdos713ThreeSide.heavyGraph G 0).Adj u w)

open scoped Classical in
/-- In a bipartite `Theta333`-free host, each heavy-codegree graph induced
    on a vertex neighborhood has maximum degree at most two. -/
theorem heavyNeighbors_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G) {u v : V} (huv : G.Adj u v) :
    (heavyNeighbors G v u).card ≤ 2 := by
  classical
  by_contra hn
  have hcard : 3 ≤ (heavyNeighbors G v u).card := by omega
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin 3 ≃ (T : Type _) :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hTcard)).symm
  let w : Fin 3 → V := fun i => (e i).val
  have hw : Function.Injective w := by
    intro i j he
    apply e.injective
    exact Subtype.ext he
  have hwmem (i : Fin 3) : w i ∈ heavyNeighbors G v u := hT (e i).property
  have hwv (i : Fin 3) : G.Adj (w i) v := by
    have hi := (Finset.mem_filter.mp (hwmem i)).1
    exact (G.mem_neighborFinset v (w i) |>.mp hi).symm
  have hheavy (i : Fin 3) : (Erdos713ThreeSide.heavyGraph G 0).Adj u (w i) :=
    (Finset.mem_filter.mp (hwmem i)).2
  have hwu (i : Fin 3) : w i ≠ u :=
    ((Erdos713ThreeSide.heavyGraph_adj G 0).mp (hheavy i)).1.symm
  let C : Fin 3 → Finset V := fun i =>
    (Erdos713ThreeSide.commonNeighbors G u (w i)).erase v
  have hC (i : Fin 3) : 3 ≤ (C i).card := by
    have hv : v ∈ Erdos713ThreeSide.commonNeighbors G u (w i) :=
      (Erdos713ThreeSide.mem_commonNeighbors G).mpr ⟨huv, hwv i⟩
    have hh := ((Erdos713ThreeSide.heavyGraph_adj G 0).mp (hheavy i)).2
    dsimp [Erdos713ThreeSide.threshold] at hh
    dsimp [C]
    rw [Finset.card_erase_of_mem hv]
    omega
  obtain ⟨x, hx, hxC⟩ := Erdos713ThreeSide.greedy_fin_selection 3 C hC
  have hxv (i : Fin 3) : x i ≠ v := (Finset.mem_erase.mp (hxC i)).1
  have hxcommon (i : Fin 3) :
      x i ∈ Erdos713ThreeSide.commonNeighbors G u (w i) := (Finset.mem_erase.mp (hxC i)).2
  have hux (i : Fin 3) : G.Adj u (x i) :=
    ((Erdos713ThreeSide.mem_commonNeighbors G).mp (hxcommon i)).1
  have hwx (i : Fin 3) : G.Adj (w i) (x i) :=
    ((Erdos713ThreeSide.mem_commonNeighbors G).mp (hxcommon i)).2
  have hxw (i j : Fin 3) : x i ≠ w j := by
    intro he
    have hnot := Erdos713SixVertex.bipartite_not_adj_of_common_neighbor G hbip huv (hwv j)
    apply hnot
    simpa only [he] using hux i
  exact hfree (theta_contained_of_three_paths G u v w x hw hx huv.ne hwv hux hwx hwu hxv hxw)

#print axioms theta_contained_of_three_paths
#print axioms heavyNeighbors_card_le_two
end Erdos713EightCoreTheta
