import Submission.Erdos571GraphLift
import Submission.Erdos571AnchorPower
import Submission.HeavyBranch
import Submission.AnchorConclude
import Submission.Erdos571AnchorTransfer

/-! Upper bound for a subdivided rooted graph with two new apex roots. -/

open SimpleGraph
namespace Erdos571.AnchoredEstimate
open AnchorGraph AnchorPower

/-- Direct use in the light branch of `Anchor.Step`: a layout of the old power's
oriented edges would give a forbidden copy of the new power. -/
theorem routed_oldPower {R A X P : Type*} [Fintype X]
    (T : SimpleGraph (R ⊕ A)) (c : R ⊕ A → Bool) (t p : ℕ)
    (hc : Proper T c) (hR : ∀ x y : R, ¬T.Adj (.inl x) (.inl y))
    (hH : (RootPower.graph T p).Connected) (G : SimpleGraph X) [DecidableRel G.Adj]
    (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    {S : Finset P} {w : P → Fin (t+4) → X} (Q : LightProjection.Routed (t+1) S w)
    (walk : ∀ a ∈ S, ∀ i : Fin (t+3), G.Adj (w a i.castSucc) (w a i.succ))
    (free : (RootPower.graph (AnchorGraph.graph T c t) p).Free G) :
    ∃ m ≤ 2*D, Q.paths.card ≤ extremalNumber m (RootPower.graph T p) := by
  let H := RootPower.graph T p
  let col := powColor c p
  have hcol : Proper H col := proper_powColor hc p
  exact GraphLift.routed_bound G H col (fun e : OE H col => e.val.1) (fun e => e.val.2)
    hcol hH.preconnected (fun e => e.property.2) (oe_target_color H col hcol)
    (fun e => e.property.1) (fun _ _ h => Subtype.ext h) t D hD Q walk
    (fun ⟨L⟩ => free ⟨copy_of_layout hR L⟩)

open PathCount

/-- The light disjunct of `PathCount.dichotomy` at `k := t+1` gives the link
bound required by `AnchorTransfer.isBigO_of_link_bound`, with no fiber assumptions. -/
theorem light_oldPower {R A X : Type*} [Fintype X] [Nonempty X]
    (T : SimpleGraph (R ⊕ A)) (c : R ⊕ A → Bool) (t p : ℕ)
    (hc : Proper T c) (hR : ∀ x y : R, ¬T.Adj (.inl x) (.inl y))
    (hH : (RootPower.graph T p).Connected) (G : SimpleGraph X) [DecidableRel G.Adj]
    (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (M : ℕ → ℕ) (C : ℕ)
    (many : Fintype.card X * D^(t+3) ≤ C * (cleanChains G M (t+1) (t+3)).card)
    (free : (RootPower.graph (AnchorGraph.graph T c t) p).Free G) :
    ∃ m ≤ 2*D, D^(t+3) ≤ (C * LightProjection.factor (t+1) (bnd M (t+1))) *
      Fintype.card X * extremalNumber m (RootPower.graph T p) := by
  classical
  let k := t+1
  let S := cleanChains G M k (k+2)
  have hk : 1 ≤ k := Nat.succ_pos _
  have hL : ∀ j ≤ k, ∀ x y : X, (endpoints (cleanChains G M j j) x y).card ≤ bnd M k :=
    fun j hj x y => (clean_endpoints_le G M j x y).trans (bnd_mono M hj)
  obtain ⟨Q, hQ⟩ := LightProjection.extract (k := k) S (fun a i => a i) (fun a _ => a.injective)
    (sandwich_pair_le G M hk hL) (sandwich_split_le G M hk hL)
  obtain ⟨m, hm, hr⟩ := routed_oldPower T c t p hc hR hH G D hD Q
    (fun _ ha => (mem_cleanChains.mp ha).1) free
  refine ⟨m, hm, Nat.le_of_mul_le_mul_left ?_ (show 0 < Fintype.card X from Fintype.card_pos)⟩
  calc
    Fintype.card X * D^(t+3) ≤ C * S.card := many
    _ ≤ C * (Fintype.card X ^ 2 * LightProjection.factor k (bnd M k) *
        extremalNumber m (RootPower.graph T p)) :=
      Nat.mul_le_mul_left _ (hQ.trans (Nat.mul_le_mul_left _ hr))
    _ = _ := by simp only [pow_two, k]; ac_rfl

/-- The light-sandwich alternative bounds the density of the host via a link
of the old power. The heavy-path alternative already embeds the new power. -/
theorem step : Anchor.Step := by
  classical
  intro R A hRf hAf T c t p hc hR hp hH β hβ hβ' hold
  let H := RootPower.graph T p
  let U := RootPower.graph (AnchorGraph.graph T c t) p
  let k := t+1
  have hk : 1 ≤ k := Nat.succ_pos _
  have heq : (k:ℝ) + 1 - β = (t:ℝ) + 2 - β := by dsimp [k]; push_cast; ring
  change Anchor.Upper U _
  rw [← heq]
  apply AnchorTransfer.isBigO_of_link_bound H U k hk β hβ hβ' hold
  intro K hK
  let h := Fintype.card (R ⊕ Fin p × A)
  obtain ⟨M,D₀,choice⟩ := HeavyBranch.clean_or_layout.{0} h k K hk hK
  refine ⟨loss k K * LightProjection.factor k (bnd M k),D₀,?_⟩
  intro X _ _ G _ D hD hbip hmax hmin free
  rcases choice G D hD hbip hmax hmin with hclean|hkk
  · exact light_oldPower T c t p hc hR hH G D hmax M _ hclean free
  · obtain ⟨layout⟩ := hkk
    exact (free ⟨copy_of_layout hR (layout_of_complete (proper_powColor hc p) le_rfl layout)⟩).elim

end Erdos571.AnchoredEstimate
