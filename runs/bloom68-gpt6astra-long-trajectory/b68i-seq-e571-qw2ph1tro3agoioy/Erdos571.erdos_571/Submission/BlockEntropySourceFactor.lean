import Submission.BlockEntropySourceJoin

/-!
# Full joint-law factorization at a vertex separator

The pushforward retains complete assignments on both pieces, including the two
copies of the common coordinate.  Incompatible atoms have mass zero.  Both the
ordinary and the prescribed-bipartition laws are identified with `Law.glue`.
-/

noncomputable section
open scoped Classical
local instance (priority := 2000) Erdos571.BlockEntropy.Source.assignmentFintype
    {W V : Type*} [Fintype W] [Fintype V] : Fintype (W → V) :=
  @Pi.instFintype W (fun _ => V) (Classical.decEq W) ‹Fintype W› (fun _ => ‹Fintype V›)
attribute [local instance 2000] Erdos571.BlockEntropy.Source.withoutFintype
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.BlockEntropy
open Finset SimpleGraph StationaryTree TreeCut

namespace Law
variable {A B C D X : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype X]

/-- Conditional gluing commutes with maps which retain their overlap values. -/
theorem map_glue (p : Law A) (q : Law B) (f : A → C) (g : B → D)
    (l : C → X) (r : D → X) (h : p.map (l ∘ f) = q.map (r ∘ g)) :
    (p.glue q (l ∘ f) (r ∘ g) h).map (fun z => (f z.1, g z.2)) =
      (p.map f).glue (q.map g) l r (by simpa only [map_map] using h) := by
  ext z
  rcases z with ⟨c,d⟩
  rw [map_apply, Fintype.sum_prod_type, glue_apply, map_map]
  by_cases he : l c = r d
  · rw [if_pos he, map_apply, map_apply]
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hf : f a = c <;> by_cases hg : g b = d <;>
      simp [glue_apply, hf, hg, he, Function.comp_def]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hf : f a = c <;> by_cases hg : g b = d <;>
      simp [glue_apply, hf, hg, he, Function.comp_def]

end Law

namespace Source
variable {A B V : Type*} [Fintype A] [Fintype B] [Fintype V]

/-- An exact fibre computation, independent of any graph or probability law. -/
theorem map_restrictJoin_apply (a : A) (b : B) (P : Law (JoinVertex A b → V))
    (x : A → V) (y : B → V) :
    P.map (restrictJoin a b) (x,y) = if x a = y b then P (assemble b x y) else 0 := by
  rw [Law.map_apply]
  by_cases h : x a = y b
  · simp only [restrictJoin_eq_iff a b _ x y h, Finset.sum_ite_eq', mem_univ, if_true, if_pos h]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro φ _
    apply if_neg
    intro he
    have hc := restrictJoin_compatible a b φ
    rw [he] at hc
    exact h hc

variable [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ordinary single-vertex marginal, used only for the glue denominator. -/
theorem treeLaw_vertex (hG : ∀ v, 0 < G.degree v) {S : SimpleGraph A}
    (hS : S.IsTree) (a : A) :
    (treeLaw G hG hS).map (fun φ => φ a) = vertexLaw G hG := by
  ext x
  exact vertex_marginal G hG hS a x

/-- The full ordinary joint law on two trees joined at a single vertex. -/
theorem treeLaw_join (hG : ∀ v, 0 < G.degree v) {S : SimpleGraph A} {T : SimpleGraph B}
    (hS : S.IsTree) (hT : T.IsTree) (a : A) (b : B) :
    (treeLaw G hG (join_isTree hS hT a b)).map (restrictJoin a b) =
      (treeLaw G hG hS).glue (treeLaw G hG hT) (fun φ => φ a) (fun ψ => ψ b)
        ((treeLaw_vertex G hG hS a).trans (treeLaw_vertex G hG hT b).symm) := by
  ext z
  rcases z with ⟨x,y⟩
  rw [map_restrictJoin_apply, Law.glue_apply, treeLaw_vertex]
  by_cases h : x a = y b
  · rw [if_pos h, if_pos h]
    change weight G (joinGraph S T a b) (assemble b x y) =
      weight G S x * weight G T y / StationaryTree.pi G (x a)
    rw [weight_join G hG, assemble_left, assemble_right a b x y h]
    rfl
  · simp only [if_neg h]

end Source

namespace Source
variable {A B V : Type*}

/-- Glue specified colors, deleting just the duplicated attachment coordinate. -/
def joinColor (b : B) (σ : A → Bool) (τ : B → Bool) : JoinVertex A b → Bool := assemble b σ τ

@[simp] theorem joinColor_left (a : A) (b : B) (σ : A → Bool) (τ : B → Bool) :
    joinColor b σ τ ∘ inLeft a b = σ := rfl

theorem joinColor_right (a : A) (b : B) (σ : A → Bool) (τ : B → Bool) (h : σ a = τ b) :
    joinColor b σ τ ∘ inRight a b = τ := assemble_right a b σ τ h

/-- Color agreement is a geometric condition at the one shared vertex. -/
theorem properColor_join {S : SimpleGraph A} {T : SimpleGraph B} (a : A) (b : B)
    (σ : A → Bool) (τ : B → Bool) (hσ : ProperColor S σ) (hτ : ProperColor T τ)
    (h : σ a = τ b) : ProperColor (joinGraph S T a b) (joinColor b σ τ) := by
  intro x y he
  cases x with
  | inl x =>
    cases y with
    | inl y => exact hσ he
    | inr y =>
      rcases he with ⟨hx, hy⟩
      change σ x ≠ τ y.val
      rw [hx, h]
      exact hτ hy
  | inr x =>
    cases y with
    | inl y =>
      rcases he with ⟨hy, hx⟩
      change τ x.val ≠ σ y
      rw [hy, h]
      exact hτ hx
    | inr y => exact hτ he

variable [Fintype A] [Fintype B] [Fintype V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact oriented atom factorization, including zero mass on the wrong part. -/
theorem orientedWeight_join (hG : ∀ v, 0 < G.degree v)
    {S : SimpleGraph A} {T : SimpleGraph B} (hS : S.IsTree) (hT : T.IsTree) (a : A) (b : B)
    (side : V → Bool) (σ : A → Bool) (τ : B → Bool)
    (hside : ProperColor G side) (hσ : ProperColor S σ) (hτ : ProperColor T τ)
    (hc : σ a = τ b) (φ : JoinVertex A b → V) :
    orientedWeight G (joinGraph S T a b) side (joinColor b σ τ) φ =
      orientedWeight G S side σ (φ ∘ inLeft a b) *
        orientedWeight G T side τ (φ ∘ inRight a b) /
          (if side (φ (Sum.inl a)) = σ a then 2 * StationaryTree.pi G (φ (Sum.inl a)) else 0) := by
  rw [orientedWeight_eq_anchor G (join_isTree hS hT a b).connected side _ hside
      (properColor_join a b σ τ hσ hτ hc) (Sum.inl a),
    orientedWeight_eq_anchor G hS.connected side σ hside hσ a,
    orientedWeight_eq_anchor G hT.connected side τ hside hτ b]
  simp only [anchorWeight, Function.comp_apply, inRight_root, ← hc]
  dsimp only [joinColor, assemble, Sum.elim_inl, inLeft]
  by_cases he : side (φ (Sum.inl a)) = σ a
  · simp only [if_pos he]
    rw [weight_join G hG]
    ring
  · simp only [if_neg he, zero_mul, zero_div]

/-- The full oriented joint law.  Its normalization is by the inherited host
part, not by all vertices and not by the event of injectivity. -/
theorem orientedLaw_join (hG : ∀ v, 0 < G.degree v)
    {S : SimpleGraph A} {T : SimpleGraph B} (hS : S.IsTree) (hT : T.IsTree) (a : A) (b : B)
    (side : V → Bool) (σ : A → Bool) (τ : B → Bool)
    (hside : ProperColor G side) (hσ : ProperColor S σ) (hτ : ProperColor T τ)
    (hc : σ a = τ b) :
    (orientedLaw G hG (join_isTree hS hT a b) side (joinColor b σ τ) hside
      (properColor_join a b σ τ hσ hτ hc)).map (restrictJoin a b) =
      (orientedLaw G hG hS side σ hside hσ).glue (orientedLaw G hG hT side τ hside hτ)
        (fun φ => φ a) (fun ψ => ψ b) (by
          rw [orientedLaw_vertex, orientedLaw_vertex, hc]) := by
  ext z
  rcases z with ⟨x,y⟩
  rw [map_restrictJoin_apply, Law.glue_apply, orientedLaw_vertex]
  by_cases h : x a = y b
  · rw [if_pos h, if_pos h]
    dsimp only [orientedLaw, partLaw]
    rw [orientedWeight_join G hG hS hT a b side σ τ hside hσ hτ hc,
      assemble_left, assemble_right a b x y h]
    by_cases he : side (x a) = σ a <;> simp [assemble, he]
  · simp only [if_neg h]

end Source
end Erdos571.BlockEntropy
