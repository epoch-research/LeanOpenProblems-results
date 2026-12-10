import Submission.Interfaces

/-! The powers of a single edge rooted at its source are stars. -/

open SimpleGraph

namespace Erdos571.Work

private def edgeSeed : Rooted where
  V := Bool
  E := Unit
  src _ := false
  dst _ := true
  side := id
  src_side _ := rfl
  dst_side _ := rfl
  simple := fun _ _ _ => Subsingleton.elim _ _
  root := Bool.not
  independent _ := Or.inr rfl

private theorem edgeSeed_a : a edgeSeed = 1 := by decide
private theorem edgeSeed_b : b edgeSeed = 1 := by decide

private def seedHub {t : ℕ} : PowV edgeSeed t := .inl ⟨false, rfl⟩
private def seedLeaf {t : ℕ} (i : Fin t) : PowV edgeSeed t := .inr (⟨true, rfl⟩, i)

private theorem seedCases {t : ℕ} (v : PowV edgeSeed t) :
    v = seedHub ∨ ∃ i : Fin t, v = seedLeaf i := by
  rcases v with ⟨b, hb⟩ | ⟨⟨b, hb⟩, i⟩
  · cases b
    · exact Or.inl rfl
    · contradiction
  · cases b
    · contradiction
    · exact Or.inr ⟨i, rfl⟩

private theorem seedRigid : GoodPowers edgeSeed := by
  intro t _ c hc
  have hleaf (i : Fin t) : c (seedLeaf i) = !(c seedHub) :=
    Bool.eq_not_of_ne (Ne.symm (hc ((), i)))
  cases h : c seedHub
  · left
    intro v
    rcases seedCases v with rfl | ⟨i, rfl⟩
    · exact h
    · exact (hleaf i).trans (congrArg Bool.not h)
  · right
    intro v
    rcases seedCases v with rfl | ⟨i, rfl⟩
    · exact h
    · exact (hleaf i).trans (congrArg Bool.not h)

/-- Send the hub to `v` and the leaves to distinct neighbors of `v`. -/
private theorem seedContained {t : ℕ} {W : Type} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v : W) (hv : t ≤ G.degree v) :
    (powScheme edgeSeed t).graph ⊑ G := by
  obtain ⟨g⟩ : Nonempty (Fin t ↪ G.neighborSet v) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using hv)
  have hg (i : Fin t) : G.Adj v (g i) := (g i).property
  let f : PowV edgeSeed t → W := Sum.elim (fun _ => v) (fun p => (g p.2).val)
  have hf : Function.Injective f := by
    intro x y hxy
    rcases seedCases x with rfl | ⟨i, rfl⟩ <;> rcases seedCases y with rfl | ⟨j, rfl⟩
    · rfl
    · exact ((G.ne_of_adj (hg j)) hxy).elim
    · exact ((G.ne_of_adj (hg i)) hxy.symm).elim
    · exact congrArg seedLeaf (g.injective (Subtype.ext hxy))
  refine ⟨{ toHom := ⟨f, ?_⟩, injective' := hf }⟩
  rintro u w ⟨⟨_, i⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hg i
  · exact (hg i).symm

private theorem seedUpper (t : ℕ) (ht : 0 < t) : Upper (powScheme edgeSeed t).graph 0 := by
  refine ⟨(t : ℝ), by exact_mod_cast ht, fun n => ?_⟩
  have bound : extremalNumber n (powScheme edgeSeed t).graph ≤ n * t := by
    rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree
    have hd (v : Fin n) : G.degree v < t :=
      lt_of_not_ge fun hv => hfree (seedContained G v hv)
    calc
      G.edgeFinset.card ≤ 2 * G.edgeFinset.card := by omega
      _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _ : Fin n, t := Finset.sum_le_sum fun v _ => (hd v).le
      _ = _ := by simp
  rw [add_zero, Real.rpow_one, mul_comm (t : ℝ)]
  exact_mod_cast bound

/-- A rooted edge gives the seed with linear extremal number bounds. -/
theorem seed : SeedLaw :=
  ⟨edgeSeed, edgeSeed_a, edgeSeed_b, seedRigid, seedUpper⟩

end Erdos571.Work
