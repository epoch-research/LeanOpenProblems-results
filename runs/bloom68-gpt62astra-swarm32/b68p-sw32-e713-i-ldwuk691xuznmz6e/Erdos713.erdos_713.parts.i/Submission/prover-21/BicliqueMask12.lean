import Submission.BicliqueSeed12
import Submission.RootSeed32

/-! # From dense pool support to a reservoir seed with occupied anchor pools -/

namespace Erdos713.Biclique12
open scoped Classical

variable {P T V : Type*}

/-- Block conflicts only for references in the pool: the load hypothesis says nothing outside it. -/
noncomputable def maskBlock (U : V → Finset V) (M : V → V → Finset V) (_p : P) (a x : V) : Finset V :=
  if x ∈ U a then ReservoirLift.conflicts U M a x else ∅

/-- Restrict a mask-clean full biclique to the requested incidence flags. -/
def Seed.toReservoir {inc : P → T → Prop} {G : SimpleGraph V} {U : V → Finset V}
    {M : V → V → Finset V} (s : Seed P T U (maskBlock U M))
    (hAdj : ∀ a x, x ∈ U a → G.Adj a x) : ReservoirLift.Seed inc G U M :=
  ReservoirLift.Seed.ofBiclique s.root s.port s.apart
    (fun p t _ => s.left (p,t)) (fun p t _ => s.right (p,t))
    (fun t => hAdj (s.root (.inr t))) (by
      intro p t u _ _ htu
      by_contra hc
      apply s.clean (p := p) htu
      rw [maskBlock, if_pos (s.left (p,u))]
      exact Finset.mem_filter.mpr ⟨s.left (p,t), hc⟩)

/-- Apply the finite dense seed theorem with transpose list `G.neighborFinset`. Even an anchor
with no incident flags has a port in its pool, since the original biclique is full and `T` nonempty. -/
theorem of_dense_support [Fintype P] [Fintype T] [Nonempty T] [Fintype V] [Nonempty V] [DecidableEq V]
    (inc : P → T → Prop) (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : V → Finset V) (M : V → V → Finset V) {D μ : ℕ}
    (hU : ∀ a, U a ⊆ G.neighborFinset a) (hd : ∀ a, G.degree a ≤ D)
    (hconf : ∀ a x, x ∈ U a → (ReservoirLift.conflicts U M a x).card ≤ μ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hR : δ * (Fintype.card V : ℝ)^2 ≤ edges (fun a b => (U a ∩ U b).Nonempty))
    (hsmall : (seedCost (Fintype.card P) (Fintype.card T) D μ : ℝ) <
      δ^(Fintype.card P * Fintype.card T) * Fintype.card V) :
    ∃ s : ReservoirLift.Seed inc G U M, ∀ p, (U (s.anchor p)).Nonempty := by
  have hAdj (a x : V) (hx : x ∈ U a) : G.Adj a x := (G.mem_neighborFinset a x).mp (hU a hx)
  have hb (p : P) (a x : V) : (maskBlock U M p a x).card ≤ μ := by
    by_cases hx : x ∈ U a
    · simpa only [maskBlock, if_pos hx] using hconf a x hx
    · simp [maskBlock, hx]
  obtain ⟨s⟩ := dense_seed (T := T) U (fun x => G.neighborFinset x) (maskBlock U M)
    (fun a x hx => (G.mem_neighborFinset x a).mpr (hAdj a x hx).symm) hd
    (fun a ha => G.irrefl (hAdj a a ha)) hb hδ
    (by simpa only [Finset.Nonempty, Finset.mem_inter] using hR) hsmall
  exact ⟨s.toReservoir hAdj, fun p => ⟨_, s.left (p, Classical.ofNonempty)⟩⟩

end Erdos713.Biclique12
