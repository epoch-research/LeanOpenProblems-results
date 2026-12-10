import FormalConjecturesUtil

/-! Symmetric labelings and the precise cover used in Erdős Problem 595. -/

namespace E595Conclude
open SimpleGraph Set

def Cover {V : Type*} (G : SimpleGraph V) :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i

/-- A countable union is witnessed by a total symmetric map on vertex pairs.
Nonedges may receive any color. -/
theorem labeling_of_cover {V : Type*} {G : SimpleGraph V} (hc : Cover G) :
    ∃ c : V → V → ℕ, (∀ x y, c x y = c y x) ∧ ∀ x y z,
      G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z) := by
  classical
  rcases hc with ⟨H,hfree,rfl⟩
  let c (x y : V) := if h : ∃ i, (H i).Adj x y then Nat.find h else 0
  have hc' {x y : V} (he : (⨆ i, H i).Adj x y) : (H (c x y)).Adj x y := by
    have he' := iSup_adj.mp he
    simpa only [c, dif_pos he'] using Nat.find_spec he'
  refine ⟨c, ?_, ?_⟩
  · intro x y
    by_cases h : ∃ i, (H i).Adj x y
    · have h' : ∃ i, (H i).Adj y x := ⟨h.choose,h.choose_spec.symm⟩
      dsimp only [c]; rw [dif_pos h, dif_pos h']
      exact le_antisymm (Nat.find_min' h (Nat.find_spec h').symm) (Nat.find_min' h' (Nat.find_spec h).symm)
    · have h' : ¬ ∃ i, (H i).Adj y x := fun hh => h ⟨hh.choose,hh.choose_spec.symm⟩
      simp only [c, dif_neg h, dif_neg h']
  · intro x y z hxy hxz hyz e
    exact hfree _ _ <| is3Clique_triple_iff.mpr
      ⟨hc' hxy, e.1 ▸ hc' hxz, e.2 ▸ hc' hyz⟩

/-- Number vertices injectively and let the `i`-th subgraph consist of all edges at `i`. -/
theorem countable_cover {V : Type*} [Countable V] (G : SimpleGraph V) : Cover G := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat V
  let H (i : ℕ) : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (f x = i ∨ f y = i)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro i s hs
    obtain ⟨a,b,c,hab,hac,hbc,-⟩ := is3Clique_iff.mp hs
    have e (x y) (h : (H i).Adj x y) : x ≠ y ∧ (f x = i ∨ f y = i) := ⟨h.1.ne,h.2⟩
    obtain ⟨ab,hab⟩ := e a b hab
    obtain ⟨ac,hac⟩ := e a c hac
    obtain ⟨bc,hbc⟩ := e b c hbc
    grind [Function.Injective]
  · ext x y
    exact ⟨fun h => iSup_adj.mpr ⟨f x, h, Or.inl rfl⟩,
      fun h => ((iSup_adj.mp h).choose_spec).1⟩

theorem infinite_of_not_cover {V : Type*} {G : SimpleGraph V} (hy : ¬ Cover G) : Infinite V := by
  apply not_finite_iff_infinite.mp
  intro _
  exact hy (countable_cover G)

end E595Conclude
