import Submission.LateScope
import Submission.ElimScope

/-! # Completing a packing from the two main stages -/

namespace EG.High

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Type v}
variable {G : SimpleGraph V} {lab : V → K} {L : Finset K} {r : ℕ}
variable {d : Pools.Data G lab L (r^400) (r^416)} {S A R₀ R₁ : Finset V}
variable {St : ℕ → Finset (Sym2 V) → Prop} {lo star : Finset (Finset (Sym2 V))}

open scoped Classical in
/-- Assemble the four residual packings and fill the missing reserved edges with singletons.
The palette assumptions are only needed to construct the main stages, not to use them. -/
theorem finishStages (e : EarlySpend G lab S R₀ R₁ r St lo star)
    (f : FirstStage d A e) (g : SecondStage d A e f)
    (hLo : IsPacking G lo) (hStar : IsPacking (G.deleteEdges (packed lo)) star)
    (hcLo : lo.card ≤ 15 * Fintype.card V) (hcSt : star.card ≤ 4 * Fintype.card V)
    (hL : Elim.LowCovered G S lab L lo) (hStarCov : Elim.StarCovered d S lo star)
    (hS : ∀ x ∈ S, lab x ∈ L) (hColors : ∀ y, lab y ∈ L → y ∈ A ∨ y ∈ R₁) :
    ∃ P, IsPacking G P ∧ Elim.incEdges G S ⊆ packed P ∧ P.card ≤ 26 * Fintype.card V := by
  have inScope {B : Finset V} {prev : Elim.Family V} {q : Sym2 V}
      (hq : q ∈ Elim.phaseEdges G S B prev e.ports.reserved) (hm : Elim.InMain d q) :
      q ∈ (mainScope d S B prev e.ports.reserved).edgeSet := by
    obtain ⟨hacross, hprev, hmark⟩ := Elim.mem_phaseEdges.mp hq
    obtain ⟨hG, hends⟩ := Elim.mem_across.mp hacross
    exact mem_mainScope.mpr ⟨hG, hends, hprev, hmark, hm.1, hm.2.elim Or.inl (fun h ↦ Or.inr h.2)⟩
  have hmiss : Elim.incEdges G S \ packed (lo ∪ star ∪ f.P ∪ g.P) ⊆ e.ports.reserved :=
    Elim.missing_subset_of_tagged_phases d hS hL hStarCov hColors
      (fun q hq hm ↦ f.covers q (inScope hq hm))
      (fun q hq hm ↦ g.covers q (inScope hq hm))
  obtain ⟨P, hP, hcov, hcard⟩ := Elim.exists_all_cover_of_phases
    hLo hStar f.packing g.packing hmiss e.ports.card_reserved_le_ambient
  refine ⟨P, hP, hcov, ?_⟩
  have hfirst := f.count
  have hsecond := g.count
  omega

end EG.High
