import Submission.HNTop.Triangle

/-! # The cyclic link left after triangle exclusion

This is a structural conclusion only; no assertion is made about the subsequent
geometric exclusion of this type. All four links between the opposite pairs are
present, both within-pair links are absent, and the fifth color is inactive.
-/
namespace HNTop
open Set Triangle

/-- Oriented naming for the remaining configuration: `0,2` and `1,3` are the
opposite pairs, and `e` is absent from the central palette. -/
structure FourLink (O : Fin 5 → Set ℂ) (z : ℂ) (v : Fin 4 → Fin 5) (e : Fin 5) : Prop where
  injective : Function.Injective v
  active : ∀ k, v k ∈ pal O z
  inactive : e ∉ pal O z
  exhaust : ∀ i, i = e ∨ ∃ k, i = v k
  edges : ∀ k, (planeLink O z).Adj (v k) (v (k+1))
  nonedges : ∀ k, ¬(planeLink O z).Adj (v k) (v (k+2))

/-- Every cyclic triangle-free link with a missing center color has exactly the
four-cycle structure, not just a non-triangular closed walk. -/
theorem fourLink_of_cyclic {O : Fin 5 → Set ℂ} {z : ℂ}
    (hnq : pal O z ≠ univ) (hcy : ¬(planeLink O z).IsAcyclic)
    (hfree : (planeLink O z).CliqueFree 3) : ∃ v e, FourLink O z v e := by
  classical
  let G := planeLink O z
  have left {i j : Fin 5} (h : G.Adj i j) : i ∈ pal O z :=
    (isClosed_closure.closure_subset_iff.mpr
      (show {x | planePair O i j x} ⊆ closure (O i) from fun _ h ↦ h.1)) h.2
  obtain ⟨e,he⟩ : ∃ i, i ∉ pal O z := by simpa [Set.eq_univ_iff_forall] using hnq
  obtain ⟨u,p,hp⟩ : ∃ u, ∃ p : G.Walk u u, p.IsCycle := by simpa [SimpleGraph.IsAcyclic,G] using hcy
  have hl := hp.three_le_length
  have hact {n : ℕ} (hn : n < p.length) : p.getVert n ∈ pal O z := left (p.adj_getVert_succ hn)
  have hinj : Function.Injective (fun n : Fin p.length ↦ p.getVert n.val) := by
    intro n m h; exact Fin.ext (hp.getVert_injOn' (Nat.le_sub_one_of_lt n.isLt) (Nat.le_sub_one_of_lt m.isLt) h)
  let g (n : Fin p.length) : {i : Fin 5 // i ≠ e} := ⟨p.getVert n, fun h ↦ he (h ▸ hact n.isLt)⟩
  have hg : Function.Injective g := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  have bound := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at bound
  have endPt : p.getVert p.length = p.getVert 0 := by simp
  have h3 : p.length ≠ 3 := by
    intro h
    have e2 := p.adj_getVert_succ (i := 2) (by omega)
    have he' : p.getVert 3 = p.getVert 0 := h ▸ endPt
    change G.Adj (p.getVert 2) (p.getVert 3) at e2
    rw [he'] at e2
    exact hfree _ (G.is3Clique_triple_iff.mpr ⟨p.adj_getVert_succ (i := 0) (by omega),
      e2.symm,p.adj_getVert_succ (i := 1) (by omega)⟩)
  have h4 : p.length=4 := by omega
  let v (k : Fin 4) := p.getVert k.val
  have hv : Function.Injective v := by
    intro a b h; apply Fin.ext
    exact hp.getVert_injOn' (by simpa only [Set.mem_ofPred_eq,h4] using Nat.le_sub_one_of_lt a.isLt)
      (by simpa only [Set.mem_ofPred_eq,h4] using Nat.le_sub_one_of_lt b.isLt) h
  have act (k : Fin 4) : v k ∈ pal O z := hact (h4.symm ▸ k.isLt)
  have ca : Fintype.card (Fin p.length) = Fintype.card {i : Fin 5 // i ≠ e} := by simp [h4, Fintype.card_subtype_compl]
  have sur := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,ca⟩
  have edges (k : Fin 4) : G.Adj (v k) (v (k+1)) := by
    have ez : p.getVert 4 = p.getVert 0 := h4 ▸ endPt
    fin_cases k
    · exact p.adj_getVert_succ (i := 0) (by omega)
    · exact p.adj_getVert_succ (i := 1) (by omega)
    · exact p.adj_getVert_succ (i := 2) (by omega)
    · change G.Adj (p.getVert 3) (p.getVert 0)
      rw [← ez]; exact p.adj_getVert_succ (i := 3) (by omega)
  refine ⟨v,e,hv,act,he,?_,edges,?_⟩
  · intro i; by_cases h : i=e
    · exact .inl h
    · obtain ⟨n,hn⟩ := sur.2 ⟨i,h⟩
      exact .inr ⟨⟨n.val,h4 ▸ n.isLt⟩,(congrArg Subtype.val hn).symm⟩
  · intro k hk
    have e' : G.Adj (v (k+1)) (v (k+2)) := by simpa [add_assoc] using edges (k+1)
    exact hfree _ (G.is3Clique_triple_iff.mpr ⟨edges k,hk,e'⟩)

/-- The cyclic link supplied by `HNTop.Link` must be a four-cycle. -/
theorem exists_fourLink (O : Fin 5 → Set ℂ) (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) (hnq : ∀ x, pal O x ≠ univ) :
    ∃ z v e, FourLink O z v e := by
  obtain ⟨z, hz⟩ := exists_cyclic_planeLink O ho hd hp
  exact ⟨z,fourLink_of_cyclic (hnq z) hz (planeLink_cliqueFree_three O ho hd hp hnq z)⟩

#print axioms exists_fourLink
end HNTop
