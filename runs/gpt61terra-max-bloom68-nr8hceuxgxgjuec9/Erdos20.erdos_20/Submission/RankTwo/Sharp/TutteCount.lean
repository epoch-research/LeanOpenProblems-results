import Submission.RankTwo.Sharp.Components

/-!
# Counting edges through a Tutte barrier

All adjoined universal vertices are in the violating set.  The remaining
vertices split into components of the original graph.  Tutte's inequality
and the component-order identity bound the matching budget of these
components and of the original vertices in the barrier.  The abstract
component count then bounds the edges.
-/

namespace Erdos20SharpRankTwo

open Finset Set Erdos20FiniteLemma Erdos20RankTwoAll
open scoped BigOperators

/-- A suitable barrier in the universal extension implies the sharp edge
    bound for an arbitrary maximum degree `d` and matching budget `ν`. -/
theorem graph_card_le_from_extension_barrier {α : Type} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (d ν m : ℕ) (hd : 1 ≤ d)
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ d)
    (U : Set (α ⊕ Fin m))
    (hU : (universalExtension F m).IsTutteViolator U)
    (hDummy : ∀ j : Fin m, Sum.inr j ∈ U)
    (hsize : Fintype.card α = m + (2 * ν + 2)) :
    F.card ≤ d * ν + (d / 2) * (ν / ((d + 1) / 2)) := by
  classical
  let H := universalExtension F m
  let D : H.Subgraph := (⊤ : H.Subgraph).deleteVerts U
  let W := D.verts
  let Q : SimpleGraph W := D.coe
  let : Fintype W := Fintype.ofFinite W
  let : Fintype Q.ConnectedComponent := Fintype.ofFinite _
  let S : Finset α := Finset.univ.filter (fun a => Sum.inl a ∈ U)
  have hU' : U.ncard < Q.oddComponents.ncard := hU
  have hUeq : U = Sum.inl '' (S : Set α) ∪ Set.range (Sum.inr : Fin m → α ⊕ Fin m) := by
    ext x
    cases x with
    | inl a => simp [S]
    | inr j => simp [hDummy j]
  have hdisj : Disjoint (Sum.inl '' (S : Set α))
      (Set.range (Sum.inr : Fin m → α ⊕ Fin m)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨j, hj⟩
    exact Sum.inr_ne_inl hj
  have hUcard : U.ncard = S.card + m := by
    rw [hUeq, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective]
    simp [Nat.card_eq_fintype_card]
  have hWcard : Fintype.card W + U.ncard = Fintype.card α + m := by
    have heq : Fintype.card W = Uᶜ.ncard := by
      calc
        Fintype.card W = Nat.card W := Nat.card_eq_fintype_card.symm
        _ = ((⊤ : H.Subgraph).deleteVerts U).verts.ncard := Nat.card_coe_set_eq _
        _ = Uᶜ.ncard := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          rw [Set.compl_eq_univ_sdiff]
    have hh := Set.ncard_compl_add_ncard U
    rw [← heq] at hh
    simpa [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] using hh
  have hleft (w : W) : ∃ a : α, Sum.inl a = (w : α ⊕ Fin m) := by
    cases hw : (w : α ⊕ Fin m) with
    | inl a => exact ⟨a, rfl⟩
    | inr j =>
      exfalso
      have hnU : (w : α ⊕ Fin m) ∉ U := w.property.2
      exact hnU (hw.symm ▸ hDummy j)
  let g : W → α := fun w => (hleft w).choose
  have hg (w : W) : Sum.inl (g w) = (w : α ⊕ Fin m) := (hleft w).choose_spec
  have hginj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    calc
      (x : α ⊕ Fin m) = Sum.inl (g x) := (hg x).symm
      _ = Sum.inl (g y) := by rw [hxy]
      _ = (y : α ⊕ Fin m) := hg y
  let C : Q.ConnectedComponent → Finset α := fun c => c.supp.toFinset.image g
  have hCcard (c : Q.ConnectedComponent) : (C c).card = c.supp.ncard := by
    dsimp [C]
    rw [Finset.card_image_iff.mpr hginj.injOn]
    exact (Set.ncard_eq_toFinset_card' _).symm
  have hcover : ∀ A ∈ F, (A ∩ S).Nonempty ∨
      ∃ c ∈ (Finset.univ : Finset Q.ConnectedComponent), A ⊆ C c := by
    intro A hAF
    by_cases hAS : (A ∩ S).Nonempty
    · exact Or.inl hAS
    · right
      obtain ⟨a, b, hab, hAeq⟩ := Finset.card_eq_two.mp (hF A hAF)
      have haA : a ∈ A := by rw [hAeq]; simp
      have hbA : b ∈ A := by rw [hAeq]; simp
      have haU : Sum.inl a ∉ U := by
        intro ha
        have haS : a ∈ S := by simp [S, ha]
        exact hAS ⟨a, Finset.mem_inter.mpr ⟨haA, haS⟩⟩
      have hbU : Sum.inl b ∉ U := by
        intro hb
        have hbS : b ∈ S := by simp [S, hb]
        exact hAS ⟨b, Finset.mem_inter.mpr ⟨hbA, hbS⟩⟩
      let wa : W := ⟨Sum.inl a, ⟨by trivial, haU⟩⟩
      let wb : W := ⟨Sum.inl b, ⟨by trivial, hbU⟩⟩
      have haG : g wa = a := Sum.inl.inj (hg wa)
      have hbG : g wb = b := Sum.inl.inj (hg wb)
      have habQ : Q.Adj wa wb := by
        change D.Adj (Sum.inl a) (Sum.inl b)
        apply SimpleGraph.Subgraph.deleteVerts_adj.mpr
        refine ⟨by simp, haU, by simp, hbU, ?_⟩
        apply (extension_inl_adj F m a b).mpr
        refine ⟨hab, ?_⟩
        rw [← hAeq]
        exact hAF
      let c := Q.connectedComponentMk wa
      have hwa : wa ∈ c.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      have hwb : wb ∈ c.supp := by
        apply (SimpleGraph.ConnectedComponent.mem_supp_iff c wb).mpr
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj habQ).symm
      refine ⟨c, Finset.mem_univ _, ?_⟩
      rw [hAeq]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_image.mpr ⟨wa, Set.mem_toFinset.mpr hwa, haG⟩
      · exact Finset.mem_image.mpr ⟨wb, Set.mem_toFinset.mpr hwb, hbG⟩
  have hbudget : S.card + ∑ c : Q.ConnectedComponent, (C c).card / 2 ≤ ν := by
    have hc := component_budget_identity Q
    have hsum : (∑ c : Q.ConnectedComponent, (C c).card / 2) =
        ∑ c : Q.ConnectedComponent, c.supp.ncard / 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [hCcard]
    rw [← hsum] at hc
    omega
  exact graph_card_le_of_partition_certificate F S Finset.univ C d ν hd hF hdegree hcover hbudget

/-- For a sufficiently large finite vertex set, Tutte's theorem gives the
    general Chvátal–Hanson upper bound. -/
theorem graph_card_le_sharp_of_many_vertices {α : Type} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (d ν : ℕ) (hd : 1 ≤ d)
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ d)
    (hmatching : ∀ P ⊆ F, DisjointPacking P → P.card ≤ ν)
    (hn : 2 * ν + 2 ≤ Fintype.card α) :
    F.card ≤ d * ν + (d / 2) * (ν / ((d + 1) / 2)) := by
  let m := Fintype.card α - (2 * ν + 2)
  obtain ⟨U, hU, hDummy⟩ := extension_has_barrier F ν hmatching hn
  have hm : Fintype.card α = m + (2 * ν + 2) := by dsimp [m]; omega
  exact graph_card_le_from_extension_barrier F d ν m hd hF hdegree U hU hDummy hm

end Erdos20SharpRankTwo
