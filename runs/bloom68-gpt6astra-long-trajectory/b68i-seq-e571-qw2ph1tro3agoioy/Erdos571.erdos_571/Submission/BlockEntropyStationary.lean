import Submission.BlockEntropyChain
import Submission.TreeCutOrientation

/-!
# Exact interfaces with the existing stationary tree laws

Both ordinary and prescribed-orientation tree weights are normalized as finite
`Law`s; connected-subtree marginals and color-preserving source automorphisms
are connected to that interface. No law is conditioned on injectivity.

`source_chain_lower` has one explicit remaining geometric certificate: the
pushforward of the actual source under its piece-restriction map equals the
constructed `referenceChain`. This is an equality of every finite atom, NOT an
assumed correlation or upper bound. This module does not automatically build
that certificate for an arbitrary literal tree assembled with even paths.
-/

noncomputable section
open scoped Classical

namespace Erdos571.BlockEntropy
open Finset SimpleGraph StationaryTree TreeCut

variable {A W V : Type*} [Fintype V] [Nonempty V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The existing ordinary (unconditioned) stationary tree law. -/
def treeLaw (hG : ∀ v, 0 < G.degree v) [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) :
    Law (W → V) where
  mass := weight G T
  nonneg := weight_nonneg G T
  total := sum_weight G hG hT

/-- The existing law of exactly the recorded bipartition orientation. -/
def orientedLaw (hG : ∀ v, 0 < G.degree v) [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ) : Law (W → V) where
  mass := orientedWeight G T side σ
  nonneg := orientedWeight_nonneg G T side σ
  total := sum_orientedWeight G hG hT side σ hside hσ

/-- The normalized stationary law on one host part, including its zero atoms. -/
def partLaw (hG : ∀ v, 0 < G.degree v) (side : V → Bool) (hside : ProperColor G side)
    (b : Bool) : Law V where
  mass x := if side x = b then 2 * pi G x else 0
  nonneg x := by split_ifs; exact mul_nonneg (by norm_num) (pi_nonneg G x); rfl
  total := by simpa [eventMass] using sum_two_pi_color G hG side hside b

theorem treeLaw_subtree (hG : ∀ v, 0 < G.degree v) [Fintype A] [Fintype W]
    {S : SimpleGraph A} {T : SimpleGraph W} (hS : S.IsTree) (hT : T.IsTree) (e : Copy S T) :
    (treeLaw G hG hT).map (fun φ => φ ∘ e) = treeLaw G hG hS := by
  ext ψ
  exact prob_subtree_assignment G hG hS.connected hT e ψ

/-- Actual connected subtrees retain their inherited orientation, also for
arbitrary bounded profiles by `Law.expect_map`. -/
theorem orientedLaw_subtree (hG : ∀ v, 0 < G.degree v) [Fintype A] [Fintype W]
    {S : SimpleGraph A} {T : SimpleGraph W} (hS : S.IsTree) (hT : T.IsTree) (e : Copy S T)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor T σ) :
    (orientedLaw G hG hT side σ hside hσ).map (fun φ => φ ∘ e) =
      orientedLaw G hG hS side (σ ∘ e) hside (fun _ _ h => hσ (e.toHom.map_rel h)) := by
  classical
  ext ψ
  have h := orientedProb_subtree G hG hT hS.connected e side σ hside hσ (fun η => η = ψ)
  have heq : orientedProb G S side (σ ∘ e) (fun η => η = ψ) = orientedWeight G S side (σ ∘ e) ψ := by
    unfold orientedProb eventMass
    exact (@Finset.sum_ite_eq' (A → V) ℝ _ (Classical.decEq _) univ ψ
      (orientedWeight G S side (σ ∘ e))).trans (if_pos (mem_univ ψ))
  exact h.trans heq

/-- The endpoint marginal on a fixed source color is precisely degree bias on
that part; it is not a uniform law on host vertices. -/
theorem orientedLaw_vertex (hG : ∀ v, 0 < G.degree v) [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ) (r : W) :
    (orientedLaw G hG hT side σ hside hσ).map (fun φ => φ r) = partLaw G hG side hside (σ r) := by
  ext x
  change (∑ φ : W → V, if φ r = x then orientedWeight G T side σ φ else 0) =
    if side x = σ r then 2 * pi G x else 0
  simp_rw [orientedWeight_eq_anchor G hT.connected side σ hside hσ r]
  by_cases hx : side x = σ r
  · rw [if_pos hx]
    calc
      _ = 2 * ∑ φ : W → V, if φ r = x then weight G T φ else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro φ _
        by_cases he : φ r = x <;> simp [he, anchorWeight, hx]
      _ = _ := by rw [vertex_marginal G hG hT r x]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro φ _
    by_cases he : φ r = x <;> simp [he, anchorWeight, hx]

variable {G}

/-- Precomposition with a source permutation is a permutation of assignments. -/
def assignmentEquiv (e : W ≃ W) : (W → V) ≃ (W → V) where
  toFun φ := φ ∘ e
  invFun φ := φ ∘ e.symm
  left_inv φ := by funext x; simp
  right_inv φ := by funext x; simp

/-- A bijective invariant pushforward is also pointwise invariant. -/
theorem Law.mass_invariant {Z : Type*} [Fintype Z] (p : Law Z) (e : Z ≃ Z)
    (h : p.map e = p) (x : Z) : p (e x) = p x := by
  have he : p.map e (e x) = p x := by
    simp only [Law.map_apply, e.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h] at he
  exact he

variable (G)

/-- Automorphisms preserve the ordinary block law. -/
theorem treeLaw_reversal (hG : ∀ v, 0 < G.degree v) [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (e : T ≃g T) (φ : W → V) :
    treeLaw G hG hT (assignmentEquiv e.toEquiv φ) = treeLaw G hG hT φ := by
  apply Law.mass_invariant _ (assignmentEquiv e.toEquiv)
  exact treeLaw_subtree G hG hT hT e.toCopy

/-- Color-preserving automorphisms preserve the *chosen* orientation law. -/
theorem orientedLaw_reversal (hG : ∀ v, 0 < G.degree v) [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (e : T ≃g T) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ) (hc : ∀ w, σ (e w) = σ w)
    (φ : W → V) :
    orientedLaw G hG hT side σ hside hσ (assignmentEquiv e.toEquiv φ) =
      orientedLaw G hG hT side σ hside hσ φ := by
  apply Law.mass_invariant _ (assignmentEquiv e.toEquiv)
  have h := orientedLaw_subtree G hG hT hT e.toCopy side σ hside hσ
  exact h.trans (by
    ext ψ
    simp [orientedLaw, orientedWeight, Function.comp_def, hc])

section Transfer
universe u v
variable {B : Type u} {H : ℕ → Type u} {Y : ℕ → Type v} {X : Type*}
  [Fintype B] [∀ n, Fintype (H n)] [∀ n, Fintype (Y n)] [Fintype X]
  [Fintype W]

/-- Exact source-law transfer. The certificate is a full pushforward identity,
so it cannot hide an upper bound, injectivity conditioning, or a source reset. -/
theorem source_chain_lower (hG : ∀ v, 0 < G.degree v) {T : SimpleGraph W}
    (hT : T.IsTree) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ)
    (p : Law B) (left right : B → X) (rev : B ≃ B)
    (hp : ∀ x, p (rev x) = p x) (he : ∀ x, right (rev x) = left x)
    (f : B → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hr : ∀ x, f (rev x) = f x)
    (half : ∀ n, Law (H n)) (endpt : ∀ n, H n → X) (mid : ∀ n, H n → Y n)
    (hπ : ∀ n, (half n).map (endpt n) = p.map left) (n : ℕ)
    (restrict : (W → V) → ChainSpace B H n)
    (hsource : (orientedLaw G hG hT side σ hside hσ).map restrict =
      referenceChain p left right (p.map_eq_of_reversal left right rev hp he) half endpt mid hπ n) :
    (p.expect f)^(n+1) ≤ ∑ φ, orientedWeight G T side σ φ * chainValue f n (restrict φ) := by
  have h := same_profile_referenceChain p left right rev hp he f hf hf1 hr half endpt mid hπ n
  rw [← hsource, Law.expect_map] at h
  exact h

end Transfer

/-- Full-source injectivity costs one collision allowance, after the profile
correlation step. No conditioning or normalization on injective assignments. -/
theorem injective_profile_loss (hG : ∀ v, 0 < G.degree v) [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (f : (W → V) → ℝ) (hf : ∀ φ, 0 ≤ f φ) (hf1 : ∀ φ, f φ ≤ 1) :
    (∑ φ, orientedWeight G T side σ φ * f φ) -
      (Nat.choose (Fintype.card W) 2 : ℝ) / d ≤
      ∑ φ, orientedWeight G T side σ φ * if Function.Injective φ then f φ else 0 := by
  classical
  have hpoint (φ : W → V) : orientedWeight G T side σ φ * f φ ≤
      orientedWeight G T side σ φ * (if Function.Injective φ then f φ else 0) +
        (if ¬Function.Injective φ then orientedWeight G T side σ φ else 0) := by
    by_cases hi : Function.Injective φ
    · simp [hi]
    · simpa [hi] using mul_le_mul_of_nonneg_left (hf1 φ) (orientedWeight_nonneg G T side σ φ)
  have hsum := Finset.sum_le_sum (s := (univ : Finset (W → V))) (fun φ _ => hpoint φ)
  rw [Finset.sum_add_distrib] at hsum
  have hc := oriented_collision_le_choose G hG hd hmin hT side σ hside hσ
  have hc' : (∑ φ : W → V, if ¬Function.Injective φ then orientedWeight G T side σ φ else 0) ≤
      (Nat.choose (Fintype.card W) 2 : ℝ) / d := by
    convert hc using 1
    unfold orientedProb eventMass
    apply Finset.sum_congr rfl
    intro φ _
    by_cases hi : Function.Injective φ <;> simp [hi]
  apply sub_le_iff_le_add.mpr
  exact hsum.trans (add_le_add_right hc' _)

end Erdos571.BlockEntropy
