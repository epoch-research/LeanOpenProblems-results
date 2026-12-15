import Submission.Erdos548StarForestWithIsolates
import Submission.Erdos548RadiusTwoClassification

/-! A rooted radius-two embedding criterion. This is a restricted theorem,
not a proof of the unrestricted Erdős--Sós conjecture. -/
open Finset SimpleGraph Erdos548StarForestWithIsolates
open Erdos548StarMajorization Erdos548StarIncidence Erdos548StarTargetTree
open Erdos548RadiusTwoClassification Erdos548StarLeafHall
open scoped Classical
namespace Erdos548RadiusTwoRichRoot
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

def withoutRoot {W : Type} (G : SimpleGraph W) (x : W) : SimpleGraph W where
  Adj a b := G.Adj a b ∧ a ≠ x ∧ b ≠ x
  symm.symm := by
    intro a b h
    exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless.irrefl := by
    intro a h
    exact G.irrefl h.1

/-- Removing the root lowers the degree of each of its neighbors by one. -/
theorem withoutRoot_degree_neighbor {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (x y : W) (hxy : G.Adj x y) :
    (withoutRoot G x).degree y + 1 = G.degree y := by
  classical
  let H := withoutRoot G x
  have hy : y ≠ x := hxy.ne'
  have hN : H.neighborFinset y = (G.neighborFinset y).erase x := by
    ext z
    rw [H.mem_neighborFinset,Finset.mem_erase,G.mem_neighborFinset]
    change (G.Adj y z ∧ y ≠ x ∧ z ≠ x) ↔ z ≠ x ∧ G.Adj y z
    simp [hy, and_comm]
  have hx : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
  have hc := Finset.card_erase_add_one hx
  rw [← hN,H.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hc
  exact hc


/-- A root with enough neighbors rich in degree contains any prescribed
star-of-stars with the indicated numbers of stems and leaf slots. -/
theorem rich_root_star_of_stars {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) (r : ℕ → ℕ)
    (x : W) (R : Finset W)
    (hR : p + branchPrefix r p ≤ R.card)
    (hAdj : ∀ y ∈ R, G.Adj x y)
    (hdeg : ∀ y ∈ R, branchPrefix r p + 1 ≤ G.degree y) :
    ∃ F : (target p r).Copy G, F (center p r) = x := by
  classical
  have hL : Fintype.card (Leaf p r) = branchPrefix r p := by
    simp [Leaf,Fintype.card_sigma,Fin.sum_univ_eq_sum_range,branchPrefix]
  let H := withoutRoot G x
  have hR' : Fintype.card (Leaf p r) + Fintype.card (Fin p) ≤ R.card := by
    simp only [hL,Fintype.card_fin]
    omega
  have hHdeg : ∀ y ∈ R, Fintype.card (Leaf p r) ≤ H.degree y := by
    intro y hy
    have hd := withoutRoot_degree_neighbor G x y (hAdj y hy)
    have hb := hdeg y hy
    rw [hL]
    change H.degree y + 1 = G.degree y at hd
    omega
  obtain ⟨f,g,hfinj,hginj,hfR,hfg,hgedge⟩ :=
    star_forest_with_isolates H (fun z : Leaf p r => z.1) R hR' hHdeg
  have hstem : ∀ i, G.Adj x (f i) := fun i => hAdj (f i) (hfR i)
  have hleaf : ∀ z, G.Adj (f z.1) (g z) := by
    intro z
    exact (hgedge z).1
  have hrootg : ∀ z, x ≠ g z := by
    intro z
    exact (hgedge z).2.2.symm
  have hsum : Function.Injective (Sum.elim f g) := hfinj.sumElim hginj hfg
  have hxsum : ∀ z : Fin p ⊕ Leaf p r, x ≠ Sum.elim f g z := by
    intro z
    cases z with
    | inl i => exact (hstem i).ne
    | inr z => exact hrootg z
  let F : Vertices p r → W := hostMap p r x f g
  have hF : Function.Injective F := by
    intro a b he
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have hh : x = Sum.elim f g b := he
        exact (hxsum b hh).elim
    | some a =>
      cases b with
      | none =>
        have hh : Sum.elim f g a = x := he
        exact (hxsum a hh.symm).elim
      | some b =>
        have hh : Sum.elim f g a = Sum.elim f g b := he
        exact congrArg some (hsum hh)
  have hpres : ∀ a b, (target p r).Adj a b → G.Adj (F a) (F b) := by
    intro a b hab
    change a ≠ b ∧ ((_ ∨ _) ∨ (_ ∨ _)) at hab
    rcases hab.2 with h | h
    · rcases h with ⟨rfl,i,rfl⟩ | ⟨z,rfl,rfl⟩
      · exact hstem i
      · exact hleaf z
    · rcases h with ⟨rfl,i,rfl⟩ | ⟨z,rfl,rfl⟩
      · exact (hstem i).symm
      · exact (hleaf z).symm
  let copy : (target p r).Copy G := ⟨⟨F,fun {a b} hab => hpres a b hab⟩,hF⟩
  exact ⟨copy,rfl⟩


/-- A root with `p` neighbors of degree at least the target edge count
contains the prescribed star-of-stars, with its center at the root. -/
theorem high_stems_star_of_stars {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) (r : ℕ → ℕ)
    (x : W) (R : Finset W) (hR : p ≤ R.card)
    (hAdj : ∀ y ∈ R, G.Adj x y)
    (hdeg : ∀ y ∈ R, p + branchPrefix r p ≤ G.degree y) :
    ∃ F : (target p r).Copy G, F (center p r) = x := by
  classical
  obtain ⟨C,hCR,hCp⟩ := Finset.exists_subset_card_eq hR
  let e : Fin p ≃ ↥C := (Fintype.equivFinOfCardEq (show Fintype.card ↥C = p by
    simpa using hCp)).symm
  let f : Fin p → W := fun i => (e i).val
  have hfinj : Function.Injective f := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hfC : ∀ i, f i ∈ C := fun i => (e i).property
  have hstem : ∀ i, G.Adj x (f i) := fun i => hAdj (f i) (hCR (hfC i))
  have hxC : x ∉ C := by
    intro hx
    exact G.irrefl (hAdj x (hCR hx))
  let B : Finset W := Finset.univ \ C
  have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,hxC⟩
  have hrich : ∀ i : Fin p, branchTail r p i.val < (B.filter (G.Adj (f i))).card := by
    intro i
    let N := G.neighborFinset (f i)
    have hi : N ∩ C ⊆ C.erase (f i) := by
      intro v hv
      have hvN := (Finset.mem_inter.mp hv).1
      have hvC := (Finset.mem_inter.mp hv).2
      apply Finset.mem_erase.mpr
      refine ⟨?_,hvC⟩
      intro he
      subst v
      exact G.irrefl ((G.mem_neighborFinset (f i) (f i)).mp hvN)
    have hcap := Finset.card_le_card hi
    have herase := Finset.card_erase_add_one (hfC i)
    have hparts := Finset.card_sdiff_add_card_inter N C
    have hNcard : N.card = G.degree (f i) := G.card_neighborFinset_eq_degree (f i)
    have hB : B.filter (G.Adj (f i)) = N \ C := by
      ext v
      simp [B,N,SimpleGraph.mem_neighborFinset,and_comm]
    rw [hB]
    have htail := prefix_add_tail r p i.val (by omega)
    have hd := hdeg (f i) (hCR (hfC i))
    omega
  obtain ⟨g,hginj,hg⟩ := allocate_star_leaves G B x hxB p r f hstem hrich
  have hfg : ∀ i z, f i ≠ g z := by
    intro i z he
    have hgn : g z ∉ C := (Finset.mem_sdiff.mp (hg z).1).2
    apply hgn
    simpa [he] using hfC i
  have hsum : Function.Injective (Sum.elim f g) := hfinj.sumElim hginj hfg
  have hxsum : ∀ z : Fin p ⊕ Leaf p r, x ≠ Sum.elim f g z := by
    intro z
    cases z with
    | inl i => exact (hstem i).ne
    | inr z => exact (hg z).2.1.symm
  let F : Vertices p r → W := hostMap p r x f g
  have hF : Function.Injective F := by
    intro a b he
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have hh : x = Sum.elim f g b := he
        exact (hxsum b hh).elim
    | some a =>
      cases b with
      | none =>
        have hh : Sum.elim f g a = x := he
        exact (hxsum a hh.symm).elim
      | some b =>
        have hh : Sum.elim f g a = Sum.elim f g b := he
        exact congrArg some (hsum hh)
  have hpres : ∀ a b, (target p r).Adj a b → G.Adj (F a) (F b) := by
    intro a b hab
    change a ≠ b ∧ ((_ ∨ _) ∨ (_ ∨ _)) at hab
    rcases hab.2 with h | h
    · rcases h with ⟨rfl,i,rfl⟩ | ⟨z,rfl,rfl⟩
      · exact hstem i
      · exact (hg z).2.2
    · rcases h with ⟨rfl,i,rfl⟩ | ⟨z,rfl,rfl⟩
      · exact (hstem i).symm
      · exact (hg z).2.2.symm
  let copy : (target p r).Copy G := ⟨⟨F,fun {a b} hab => hpres a b hab⟩,hF⟩
  exact ⟨copy,rfl⟩

#print axioms withoutRoot_degree_neighbor
#print axioms rich_root_star_of_stars
#print axioms high_stems_star_of_stars
end Erdos548RadiusTwoRichRoot
