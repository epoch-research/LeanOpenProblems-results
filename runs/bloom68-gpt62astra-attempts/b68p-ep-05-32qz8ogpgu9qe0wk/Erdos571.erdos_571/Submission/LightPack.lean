import Submission.LightFiber

/-! Packing objects under a bounded symmetric conflict relation. -/
namespace Ex571.Light
open Finset

open Classical in
/-- A maximal conflict-free subfamily covers the original family by its closed
conflict neighborhoods. In particular it loses at most the neighborhood-size factor. -/
theorem pack_bounded {α : Type} (P : Finset α) (bad : α → α → Prop) (d : ℕ)
    (self : ∀ a ∈ P, bad a a) (sym : ∀ {a b}, bad a b → bad b a)
    (hsize : ∀ a ∈ P, (P.filter (bad a)).card ≤ d) :
    ∃ D ⊆ P, P.card ≤ d*D.card ∧ ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ¬bad a b := by
  classical
  let good (D : Finset α) := ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ¬bad a b
  let choices := P.powerset.filter good
  have hne : choices.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [good]⟩⟩
  obtain ⟨D, hD, hmax⟩ := choices.exists_max_image card hne
  obtain ⟨hDP', hgood⟩ := mem_filter.mp hD
  have hDP := mem_powerset.mp hDP'
  have covers : P ⊆ D.biUnion (fun b => P.filter (bad b)) := by
    intro a ha
    apply mem_biUnion.mpr
    suffices ∃ b ∈ D, bad b a by
      obtain ⟨b,hb,h⟩ := this
      exact ⟨b,hb,mem_filter.mpr ⟨ha,h⟩⟩
    by_contra! hn
    have hnot : a ∉ D := fun haD => hn a haD (self a ha)
    have hok : good (insert a D) := by
      intro b hb c hc hbc
      rcases mem_insert.mp hb with rfl | hbD
      · exact fun h => hn c ((mem_insert.mp hc).resolve_left hbc.symm) (sym h)
      · rcases mem_insert.mp hc with rfl | hcD
        · exact hn b hbD
        · exact hgood b hbD c hcD hbc
    have hh := hmax (insert a D) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hDP), hok⟩)
    rw [card_insert_of_notMem hnot] at hh
    omega
  refine ⟨D, hDP, ?_, hgood⟩
  exact (card_le_card covers).trans ((card_biUnion_le_card_mul _ _ _ fun b hb => hsize b (hDP hb)).trans_eq
    (Nat.mul_comm ..))

/-- Thin to one link per ordered branch pair and mutually disjoint middle lists. -/
theorem pack_links {V : Type} {G : SimpleGraph V} {A : Finset (List V)} {k B : ℕ} {s t : V}
    (hk : 1 ≤ k) (paths : Paths G (k+2) A) (bound : SegBound A (k+2) k B)
    (P : Finset (Link V)) (memA : ∀ q ∈ P, q.path s t ∈ A) :
    ∃ D ⊆ P, P.card ≤ (B+(k-1)^2*B^2)*D.card ∧ Set.InjOn Link.edge (↑D : Set (Link V)) ∧
      ∀ q ∈ D, ∀ r ∈ D, q ≠ r → q.mid.Disjoint r.mid := by
  classical
  have sym {q r : Link V} : Conflict q r → Conflict r q := by
    rintro (he | hnd)
    · exact Or.inl he.symm
    · exact Or.inr fun h => hnd h.symm
  obtain ⟨D, hDP, hcard, hsep⟩ := pack_bounded P Conflict _ (fun _ _ => Or.inl rfl) sym
    (conflict_bound hk paths bound memA)
  refine ⟨D,hDP,hcard,?_,?_⟩
  · intro q hq r hr e
    by_contra h
    exact hsep q hq r hr h (Or.inl e)
  · intro q hq r hr hqr
    by_contra h
    exact hsep q hq r hr hqr (Or.inr h)

end Ex571.Light
