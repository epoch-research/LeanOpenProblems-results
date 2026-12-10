import FormalConjecturesUtil
/-! The leaf reduction and edge count for a missing rooted subtree. -/
namespace Erdos548.Final26
open Finset SimpleGraph
variable {V W : Type*}

def Anchored (T : SimpleGraph V) (G : SimpleGraph W) (A : Finset V) (r : V) (u v : W) : Prop :=
  ∃ f : V → W, f r = u ∧ Set.InjOn f (↑A : Set V) ∧
    (∀ a ∈ A, ∀ b ∈ A, T.Adj a b → G.Adj (f a) (f b)) ∧ ∀ a ∈ A, f a ≠ v

theorem exists_rooted_free_darts [Fintype V] [Nontrivial V] (T : SimpleGraph V)
    (hT : T.IsTree) (G : SimpleGraph W) (hf : ¬T.IsContained G) :
    ∃ (A : Finset V) (r : V), r ∈ A ∧ A.card + 1 = Fintype.card V ∧
      (T.induce (↑A : Set V)).IsTree ∧ ∀ u v, G.Adj u v → ¬Anchored T G A r u v := by
  classical
  obtain ⟨ℓ, hℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hp, hup⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓ
  let A : Finset V := univ.erase ℓ
  have hA (x : V) : x ∈ A ↔ x ≠ ℓ := by simp [A]
  have ht : (↑A : Set V) = {ℓ}ᶜ := by ext; simp [A]
  refine ⟨A, p, (hA _).2 hp.ne.symm, ?_, ?_, ?_⟩
  · simpa [A] using (Finset.card_erase_add_one (s := (univ : Finset V)) (mem_univ ℓ))
  · rw [ht]; exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hℓ, hT.isAcyclic.induce _⟩
  · intro u v huv
    rintro ⟨f, hfu, hi, he, ho⟩
    let F (a : V) : W := if a = ℓ then v else f a
    apply hf
    refine ⟨⟨⟨F, ?_⟩, ?_⟩⟩
    · intro a b hab
      by_cases ha : a = ℓ
      · subst a; have hb := hup b hab; subst b
        simpa [F, hp.ne.symm, hfu] using huv.symm
      by_cases hb : b = ℓ
      · subst b; have ha' := hup a hab.symm; subst a
        simpa [F, hp.ne.symm, hfu] using huv
      simpa [F, ha, hb] using he a ((hA _).2 ha) b ((hA _).2 hb) hab
    · intro a b h
      by_cases ha : a = ℓ <;> by_cases hb : b = ℓ
      · exact ha.trans hb.symm
      · exact (ho b ((hA _).2 hb) (by simpa [F, ha, hb] using h.symm)).elim
      · exact (ho a ((hA _).2 ha) (by simpa [F, ha, hb] using h)).elim
      · exact hi ((hA _).2 ha) ((hA _).2 hb) (by simpa [F, ha, hb] using h)

theorem complete_by_masks (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree)
    (hroot : ∀ (A : Finset (Fin (k+1))) (r : Fin (k+1)), r ∈ A →
      (T.induce (↑A : Set _)).IsTree →
      (∀ u v, G.Adj u v → ¬Anchored T G A r u v) →
        2 * G.edgeSet.ncard ≤ (A.card - 1) * n) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let y : Fin n := ⟨0, by omega⟩
    haveI : Subsingleton (Fin (0 + 1)) := (inferInstance : Subsingleton (Fin 1))
    exact ⟨⟨⟨fun _ ↦ y, fun {u v} huv ↦ (huv.ne (Subsingleton.elim ..)).elim⟩,
      fun _ _ _ ↦ Subsingleton.elim ..⟩⟩
  | succ k =>
    by_contra h
    obtain ⟨A, r, hr, hcard, ht, hf⟩ := exists_rooted_free_darts T hT G h
    simp only [Fintype.card_fin] at hcard
    have hc : A.card - 1 = k := by omega
    have hh := hroot A r hr ht hf
    rw [hc] at hh
    have hh' : (2 : ℚ) * (G.edgeSet.ncard : ℚ) ≤ (k : ℚ) * n := by exact_mod_cast hh
    push_cast at H
    nlinarith
end Erdos548.Final26
