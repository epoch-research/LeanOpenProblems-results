import Submission.Erdos571GraphLift
import Submission.Erdos571AnchorPower
import Submission.HeavyBranch

/-! # A consumer of the clean-path projection

`t` counts interior vertices of a branch-to-branch route; hence `k = t+1` and the
whole sandwich has `k+2` edges. The only loss from selecting routed sandwiches
is `LightProjection.factor k (PathCount.bnd M k)` times the two-anchor count.
-/

namespace Erdos571.LightBranch

open SimpleGraph PathCount AnchorGraph

/-- Combine clean sandwich fibers, routing, and the graph lift. The host need not
be bipartite and the clean-path constant `B` need not be positive. -/
theorem clean_bound {V X : Type*} [Fintype X] [Nonempty X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (H : SimpleGraph V) (col : V → Bool)
    (hc : Proper H col) (hH : H.Preconnected)
    (t : ℕ) (M : ℕ → ℕ) (B D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (hmany : Fintype.card X * D^((t+1)+2) ≤ B * (cleanChains G M (t+1) ((t+1)+2)).card)
    (hn : ¬ Nonempty (Route.Layout G col (fun e : OE H col ↦ e.val.1) (fun e ↦ e.val.2) t)) :
    ∃ m ≤ 2*D, D^((t+1)+2) ≤ (B * LightProjection.factor (t+1) (bnd M (t+1))) *
      Fintype.card X * extremalNumber m H := by
  classical
  let k := t + 1
  let L := bnd M k
  let S := cleanChains G M k (k+2)
  have hk : 1 ≤ k := Nat.succ_pos _
  have hL : ∀ j ≤ k, ∀ x y : X, (endpoints (cleanChains G M j j) x y).card ≤ L :=
    fun j hj x y ↦ (clean_endpoints_le G M j x y).trans (bnd_mono M hj)
  obtain ⟨r, hr⟩ := LightProjection.extract (k := k) (L := L) S
    (fun p i ↦ p i) (fun p _ ↦ p.injective)
    (sandwich_pair_le G M hk hL) (sandwich_split_le G M hk hL)
  obtain ⟨m, hm, he⟩ := GraphLift.routed_bound G H col (fun e : OE H col ↦ e.val.1)
    (fun e ↦ e.val.2) hc hH (fun e ↦ e.property.2) (oe_target_color H col hc)
    (fun e ↦ e.property.1) (fun _ _ he ↦ Subtype.ext he) t D hD r
    (fun _ hp ↦ (mem_cleanChains.mp hp).1) hn
  refine ⟨m, hm, Nat.le_of_mul_le_mul_left (c := Fintype.card X) ?_ Fintype.card_pos⟩
  calc Fintype.card X * D^((t+1)+2) ≤ B * S.card := hmany
    _ ≤ B * (Fintype.card X^2 * LightProjection.factor k L * r.paths.card) := Nat.mul_le_mul_left _ hr
    _ ≤ B * (Fintype.card X^2 * LightProjection.factor k L * extremalNumber m H) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
    _ = _ := by dsimp only [L, k]; rw [pow_two]; ac_rfl

/-- The light branch on the actual old and new powers, without any abstract
no-layout hypothesis. The scale and the power index may be zero. -/
theorem power_clean_bound {R A X : Type*} [Fintype X] [Nonempty X]
    (T : SimpleGraph (R ⊕ A)) (c : R ⊕ A → Bool) (t p : ℕ) (hc : Proper T c)
    (hR : ∀ r s : R, ¬ T.Adj (.inl r) (.inl s)) (hConn : (RootPower.graph T p).Connected)
    (G : SimpleGraph X) [DecidableRel G.Adj] (M : ℕ → ℕ) (B D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (hmany : Fintype.card X * D^((t+1)+2) ≤ B * (cleanChains G M (t+1) ((t+1)+2)).card)
    (hfree : (RootPower.graph (AnchorGraph.graph T c t) p).Free G) :
    ∃ m ≤ 2*D, D^((t+1)+2) ≤ (B * LightProjection.factor (t+1) (bnd M (t+1))) *
      Fintype.card X * extremalNumber m (RootPower.graph T p) := by
  apply clean_bound G (RootPower.graph T p) (AnchorPower.powColor c p)
    (AnchorPower.proper_powColor hc p) hConn.preconnected t M B D hD hmany
  rintro ⟨L⟩
  exact hfree ⟨AnchorPower.copy_of_layout hR L⟩

universe u

/-- Combining the trial consumer with `HeavyBranch.clean_or_layout` discharges
the entire uniform `hlink` hypothesis of `AnchorTransfer.isBigO_of_link_bound`. -/
theorem power_link_bound {R A : Type*} [Fintype R] [Fintype A]
    (T : SimpleGraph (R ⊕ A)) (c : R ⊕ A → Bool) (t p : ℕ) (hc : Proper T c)
    (hR : ∀ r s : R, ¬ T.Adj (.inl r) (.inl s)) (hConn : (RootPower.graph T p).Connected) :
    ∀ K : ℕ, 1 ≤ K → ∃ C D₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
        D₀ ≤ D → G.IsBipartite → (∀ v, G.degree v ≤ D) → (∀ v, D ≤ K * G.degree v) →
        (RootPower.graph (AnchorGraph.graph T c t) p).Free G →
        ∃ m ≤ 2*D, D^((t+1)+2) ≤ C * Fintype.card V * extremalNumber m (RootPower.graph T p) := by
  intro K hK
  let h := Fintype.card (R ⊕ Fin p × A)
  obtain ⟨M, D₀, hbranch⟩ := HeavyBranch.clean_or_layout.{u} h (t+1) K (Nat.succ_pos _) hK
  let B := PathCount.loss (t+1) K
  refine ⟨B * LightProjection.factor (t+1) (bnd M (t+1)), D₀, ?_⟩
  intro V _ _ G _ D hD₀ hbi hmax hmin hfree
  rcases hbranch G D hD₀ hbi hmax hmin with hclean | hkk
  · exact power_clean_bound T c t p hc hR hConn G M B D hmax hclean hfree
  · obtain ⟨L⟩ := hkk
    exact (hfree ⟨AnchorPower.copy_of_layout hR
      (AnchorPower.layout_of_complete (AnchorPower.proper_powColor hc p) le_rfl L)⟩).elim

end Erdos571.LightBranch
