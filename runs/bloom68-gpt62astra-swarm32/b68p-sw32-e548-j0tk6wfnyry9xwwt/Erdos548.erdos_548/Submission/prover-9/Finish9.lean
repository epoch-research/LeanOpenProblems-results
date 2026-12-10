import FormalConjecturesUtil

/-! # Reduction to a bound for rooted tree masks -/

open SimpleGraph Finset

namespace Erdos548.Finish9

section Leaf
variable {V W : Type*} {T : SimpleGraph V} {G : SimpleGraph W}

/-- Extend a partial copy to the omitted leaf with a fresh prescribed host vertex. -/
theorem completeLeaf [DecidableEq V] {l r : V} {u v : W} (huv : G.Adj u v)
    (hl : ∀ a, T.Adj l a → a = r) (f : V → W) (hr : f r = u)
    (hi : Set.InjOn f ({l}ᶜ : Set V))
    (hm : ∀ a, a ≠ l → ∀ b, b ≠ l → T.Adj a b → G.Adj (f a) (f b))
    (hfresh : ∀ a, a ≠ l → f a ≠ v) : T.IsContained G := by
  let g : V → W := fun a ↦ if a = l then v else f a
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro a b hab
    by_cases ha : a = l
    · subst a
      have hb : b ≠ l := hab.ne.symm
      dsimp only [g]
      rw [if_pos rfl, if_neg hb, hl b hab, hr]
      exact huv.symm
    · by_cases hb : b = l
      · subst b
        dsimp only [g]
        rw [if_neg ha, if_pos rfl, hl a hab.symm, hr]
        exact huv
      · simpa only [g, if_neg ha, if_neg hb] using hm a ha b hb hab
  · intro a b hab
    by_cases ha : a = l
    · by_contra hne
      have hb : b ≠ l := by aesop
      exact hfresh b hb ((by simpa [g, ha,hb] using hab : v = f b).symm)
    · by_cases hb : b = l
      · exact False.elim (hfresh a ha (by simpa [g,ha,hb] using hab))
      · exact hi (by simpa) (by simpa) (by simpa [g,ha,hb] using hab)

/-- If no copy exists, one connected rooted mask of codimension one fails at every host dart. -/
theorem exists_obstructed_mask [Fintype V] [DecidableEq V] [Nontrivial V]
    (hT : T.IsTree) (h : ¬T.IsContained G) :
    ∃ (U : Finset V) (r : V), r ∈ U ∧ U.card + 1 = Fintype.card V ∧
      (T.induce (U : Set V)).IsTree ∧ ∀ (u v : W), G.Adj u v →
        ∀ f : V → W, f r = u → Set.InjOn f (U : Set V) →
          (∀ a ∈ U, ∀ b ∈ U, T.Adj a b → G.Adj (f a) (f b)) →
          ∃ a ∈ U, f a = v := by
  classical
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨r, hlr, hr⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  let U : Finset V := univ.erase l
  have hrl : r ≠ l := hlr.ne.symm
  have hU : (U : Set V) = {l}ᶜ := by ext; simp [U]
  refine ⟨U, r, by simp [U, hrl], ?_, ?_, ?_⟩
  · simpa only [U, Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ l)
  · rw [hU]
    exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩
  · intro u v huv f hfr hi hm
    by_contra hbad
    apply h
    exact completeLeaf huv hr f hfr (by rwa [← hU])
      (fun a ha b hb ↦ hm a (by simpa [U] using ha) b (by simpa [U] using hb))
      (fun a ha hfv ↦ hbad ⟨a, by simpa [U] using ha, hfv⟩)

end Leaf

/-- It suffices to bound the edge count when a connected rooted partial tree mask fails on every dart. -/
theorem of_mask_bound (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hbound : ∀ (U : Finset (Fin (k+1))) (r : Fin (k+1)), r ∈ U →
      (T.induce (U : Set (Fin (k+1)))).IsTree →
      (∀ u v, G.Adj u v → ∀ f : Fin (k+1) → Fin n, f r = u → Set.InjOn f (U : Set _) →
        (∀ a ∈ U, ∀ b ∈ U, T.Adj a b → G.Adj (f a) (f b)) → ∃ a ∈ U, f a = v) →
      2 * (G.edgeSet.ncard : ℚ) ≤ (U.card-1 : ℚ) * n) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let _ : Subsingleton (Fin (0+1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    let e : Fin (0+1) ↪ Fin n := Fin.castLEEmb hk
    exact ⟨⟨⟨e, fun {a b} hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩, e.injective⟩⟩
  | succ k =>
    by_contra h
    obtain ⟨U,r,hr,hc,ht,hbad⟩ := exists_obstructed_mask hT h
    have he := hbound U r hr ht hbad
    have hc' : U.card = k+1 := by simpa using hc
    rw [hc'] at he
    push_cast at he H
    linarith

end Erdos548.Finish9
