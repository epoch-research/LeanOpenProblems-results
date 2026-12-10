import Submission.Construction.Defs
import Submission.Lower.LowerBound

/-! # The disjoint-power lower bound for flowers of a rooted template -/

namespace TuranLift
open SimpleGraph Filter Asymptotics RootPow571

section Relabel
variable {R A E : Type} {r a b : ℕ}
variable (ρ : R ≃ Fin r) (α : A ≃ Fin a) (ε : Fin b ≃ E)

/-- Use the same vertex and edge labels for both endpoint functions. -/
private def finEndpoint (p : E → R ⊕ A) : Fin b → Old r a :=
  fun i => (ρ.sumCongr α) (p (ε i))

private theorem valid_finEndpoints [Fintype A] [Fintype E] {T : Template R A E} (f : Fit T) :
    Valid (finEndpoint ρ α ε T.lo) (finEndpoint ρ α ε T.hi) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h
    exact f.proper (ε i) (congrArg T.side ((ρ.sumCongr α).injective h))
  · intro i j h
    exact ε.injective (f.simple (Sym2.map.injective (ρ.sumCongr α).injective h))
  · intro i
    rcases f.live (ε i) with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl ⟨α x, congrArg (ρ.sumCongr α) hx⟩
    · exact Or.inr ⟨α x, congrArg (ρ.sumCongr α) hx⟩

/-- Relabel the vertices within each petal, keeping the petal index fixed. -/
private def flowerPowerIso (T : Template R A E) (L : ℕ) :
    (flower T L).graph ≃g power (finEndpoint ρ α ε T.lo) (finEndpoint ρ α ε T.hi) L := by
  let v : (R ⊕ (Fin L × A)) ≃ PowV r a L := ρ.sumCongr ((Equiv.refl _).prodCongr α)
  have onCopy (j : Fin L) (w : R ⊕ A) :
      v (onPetal j w) = petal j ((ρ.sumCongr α) w) := by
    cases w <;> rfl
  refine ⟨v, ?_⟩
  intro x y
  simp only [power, Pattern.graph, fromEdgeSet_adj, Set.mem_range]
  refine and_congr ?_ (not_congr v.injective.eq_iff)
  constructor
  · rintro ⟨⟨j, i⟩, h⟩
    refine ⟨(j, ε i), Sym2.map.injective v.injective ?_⟩
    simpa only [flower, Sym2.map_mk, onCopy, finEndpoint] using h
  · rintro ⟨⟨j, e⟩, h⟩
    refine ⟨(j, ε.symm e), ?_⟩
    simpa only [flower, Sym2.map_mk, onCopy, finEndpoint, Equiv.apply_symm_apply] using
      congrArg (Sym2.map v) h

end Relabel

/-- All sufficiently large flowers of a fit template attain the disjoint-power lower bound. -/
theorem template_lower {R A E : Type} [Fintype R] [Fintype A] [Fintype E]
    (T : Template R A E) (f : Fit T) : ∃ L₀ : ℕ, ∀ L ≥ L₀,
      (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card A : ℝ) / (Fintype.card E : ℝ))) =O[atTop]
        (fun n : ℕ => (extremalNumber n (flower T L).graph : ℝ)) := by
  let r := Fintype.card R
  let a := Fintype.card A
  let s := Fintype.card E - a
  have hb : s + a = Fintype.card E := Nat.sub_add_cancel f.counts
  have ha : 0 < a := Fintype.card_pos_iff.mpr f.free
  let ρ : R ≃ Fin r := Fintype.equivFinOfCardEq rfl
  let α : A ≃ Fin a := Fintype.equivFinOfCardEq rfl
  let ε : Fin (s + a) ≃ E := (Fintype.equivFinOfCardEq hb.symm).symm
  let l := finEndpoint ρ α ε T.lo
  let u := finEndpoint ρ α ε T.hi
  obtain ⟨L₀, lower⟩ := power_lower_bound (s := s) ha l u (valid_finEndpoints ρ α ε f)
  refine ⟨L₀, fun L hL => ?_⟩
  have hext (n : ℕ) : extremalNumber n (power l u L) = extremalNumber n (flower T L).graph :=
    extremalNumber_congr_right (flowerPowerIso ρ α ε T L).symm
  simpa only [Lower, hext, hb] using lower L hL

end TuranLift

export TuranLift (template_lower)
