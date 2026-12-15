import Submission.DensificationUpper

/-!
# Iteration and simultaneous `t`-by-`t` densification

Adjoining one new universal vertex on each side after `t` earlier pairs is
isomorphic to the simultaneous construction with `t+1` pairs.  This makes
iteration of the one-step Erdős–Simonovits estimate exact, including `t=0`.
-/

open SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571Densification

variable {W : Type*}

/-- No new vertices when `t=0`. -/
noncomputable def zeroVertexEquiv : Vertex W 0 ≃ W := by
  letI : IsEmpty (Bool × Fin 0) := ⟨fun ⟨_, i⟩ => Fin.elim0 i⟩
  exact Equiv.sumEmpty W (Bool × Fin 0)

/-- The zero-step construction is isomorphic to the original graph. -/
noncomputable def zeroIso (F : SimpleGraph W) (c : W → Bool) : graph F c 0 ≃g F where
  toEquiv := zeroVertexEquiv
  map_rel_iff' := by
    intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y => rfl
      | inr y => exact Fin.elim0 y.2
    | inr x => exact Fin.elim0 x.2

/-- Canonical relabeling of two successive pairs into the simultaneous
`(t+1)`-pair vertex type. -/
def stepVertexEquiv (t : ℕ) : Vertex (Vertex W t) 1 ≃ Vertex W (t+1) :=
  (Equiv.sumAssoc W (Bool × Fin t) (Bool × Fin 1)).trans <|
    Equiv.sumCongr (Equiv.refl W)
      ((Equiv.prodSumDistrib Bool (Fin t) (Fin 1)).symm.trans
        (Equiv.prodCongr (Equiv.refl Bool) finSumFinEquiv))

@[simp] theorem stepVertexEquiv_old (t : ℕ) (w : W) :
    stepVertexEquiv (W := W) t (.inl (.inl w)) = .inl w := rfl

@[simp] theorem stepVertexEquiv_prev (t : ℕ) (b : Bool) (i : Fin t) :
    stepVertexEquiv (W := W) t (.inl (.inr (b,i))) = .inr (b, Fin.castSucc i) := by
  simp [stepVertexEquiv, finSumFinEquiv_apply_left]
  apply Fin.ext
  rfl

@[simp] theorem stepVertexEquiv_new (t : ℕ) (b : Bool) (i : Fin 1) :
    stepVertexEquiv (W := W) t (.inr (b,i)) = .inr (b, Fin.natAdd t i) := by
  simp [stepVertexEquiv, finSumFinEquiv_apply_right]

/-- The simultaneous and iterated universal-vertex constructions are
exactly isomorphic.  No bipartiteness assumption is needed for this identity. -/
def stepIso (F : SimpleGraph W) (c : W → Bool) (t : ℕ) :
    graph (graph F c t) (side c) 1 ≃g graph F c (t+1) where
  toEquiv := stepVertexEquiv t
  map_rel_iff' := by
    intro x y
    cases x with
    | inl x =>
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          cases y with
          | inl y => simp
          | inr y => rcases y with ⟨b,i⟩; simp
        | inr y => rcases y with ⟨b,i⟩; simp
      | inr x =>
        rcases x with ⟨b,i⟩
        cases y with
        | inl y =>
          cases y with
          | inl y => simp
          | inr y => rcases y with ⟨d,j⟩; simp
        | inr y => rcases y with ⟨d,j⟩; simp
    | inr x =>
      rcases x with ⟨b,i⟩
      cases y with
      | inl y =>
        cases y with
        | inl y => simp
        | inr y => rcases y with ⟨d,j⟩; simp
      | inr y => rcases y with ⟨d,j⟩; simp

/-- If `F` is connected, so is `F(t)` for all `t`, including zero. -/
theorem graph_connected (F : SimpleGraph W) (c : W → Bool) (t : ℕ)
    (hconn : F.Connected) : (graph F c t).Connected := by
  cases t with
  | zero => exact (zeroIso F c).connected_iff.mpr hconn
  | succ t => exact graph_connected_pos F c (t+1) (by omega)

end E571Densification

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Erdős–Simonovits transfer for `t` universal vertices on each side.**
For `0 ≤ α ≤ 1`, the new exponent parameter is `α/(1+tα)`.  This is a
statement about the single exact graph `F(t)`, not a graph family. -/
theorem extremalNumber_isBigO_t
    (F : SimpleGraph W) (c : W → Bool) (hconn : F.Connected)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) (α : ℝ)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hO : (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-α))) :
    ∀ t : ℕ, (fun n : ℕ => (SimpleGraph.extremalNumber n (graph F c t) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-α/(1+t*α))) := by
  intro t
  induction t with
  | zero =>
    have heq (n : ℕ) : SimpleGraph.extremalNumber n (graph F c 0) =
        SimpleGraph.extremalNumber n F := SimpleGraph.extremalNumber_congr_right (zeroIso F c)
    simpa only [heq, Nat.cast_zero, zero_mul, add_zero, div_one] using hO
  | succ t ih =>
    let β : ℝ := α/(1+(t : ℝ)*α)
    have hden : 0 < 1+(t : ℝ)*α := by positivity
    have hβ : 0 ≤ β := by dsimp [β]; positivity
    have hβ₁ : β ≤ 1 := by
      dsimp [β]
      apply (div_le_one hden).mpr
      have htα : 0 ≤ (t : ℝ)*α := by positivity
      linarith
    have hstep := extremalNumber_isBigO (graph F c t) (side c)
      (graph_connected F c t hconn)
      (fun ⦃x y⦄ hxy => side_ne_of_adj F c t hc hxy)
      β hβ hβ₁ (by simpa only [β] using ih)
    have heq (n : ℕ) :
        SimpleGraph.extremalNumber n (graph (graph F c t) (side c) 1) =
          SimpleGraph.extremalNumber n (graph F c (t+1)) :=
      SimpleGraph.extremalNumber_congr_right (stepIso F c t)
    have hden' : 0 < 1+((t+1 : ℕ) : ℝ)*α := by positivity
    have hβden : 0 < 1+β := by positivity
    have hexp : β/(1+β) = α/(1+((t+1 : ℕ) : ℝ)*α) := by
      dsimp [β]
      have h₁ : 1+(t : ℝ)*α ≠ 0 := ne_of_gt hden
      have h₂ : 1+((t+1 : ℕ) : ℝ)*α ≠ 0 := ne_of_gt hden'
      field_simp
      push_cast
      ring
    simpa only [heq, hexp, Nat.succ_eq_add_one] using hstep

/-- The rational formulation from the question: after `t` steps the
exponent is `2-a/(b+t*a)`. -/
theorem extremalNumber_isBigO_t_rational
    (F : SimpleGraph W) (c : W → Bool) (hconn : F.Connected)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hO : (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/b))) (t : ℕ) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (graph F c t) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/(b+t*a))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hα : 0 ≤ (a : ℝ)/b := div_nonneg haR (le_of_lt hbR)
  have hα₁ : (a : ℝ)/b ≤ 1 := (div_le_one hbR).mpr habR
  have h := extremalNumber_isBigO_t F c hconn hc ((a : ℝ)/b) hα hα₁ hO t
  have heq : ((a : ℝ)/b)/(1+(t : ℝ)*((a : ℝ)/b)) =
      (a : ℝ)/(b+t*a) := by
    have hden : (0 : ℝ) < b+(t : ℝ)*a := by positivity
    field_simp
  simpa only [heq] using h

end E571Densification

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A formulation directly from Mathlib bipartiteness: one proper colouring
works simultaneously for all `t`, and each constructed graph is bipartite. -/
theorem exists_bipartite_densification_upper_t
    (F : SimpleGraph W) (hconn : F.Connected) (hbip : F.IsBipartite)
    (α : ℝ) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hO : (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-α))) :
    ∃ c : W → Bool, (∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) ∧ ∀ t : ℕ,
      (graph F c t).IsBipartite ∧
      (fun n : ℕ => (SimpleGraph.extremalNumber n (graph F c t) : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ)^(2-α/(1+t*α))) := by
  obtain ⟨c, hc⟩ := exists_bool_coloring F hbip
  refine ⟨c, hc, ?_⟩
  intro t
  exact ⟨graph_bipartite F c t hc, extremalNumber_isBigO_t F c hconn hc α hα hα₁ hO t⟩

/-- The corresponding rational statement, including the exact exponent
`2 - a/(b+t*a)` from the Erdős–Simonovits reduction. -/
theorem exists_bipartite_densification_upper_t_rational
    (F : SimpleGraph W) (hconn : F.Connected) (hbip : F.IsBipartite)
    (a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hO : (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/b))) :
    ∃ c : W → Bool, (∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) ∧ ∀ t : ℕ,
      (graph F c t).IsBipartite ∧
      (fun n : ℕ => (SimpleGraph.extremalNumber n (graph F c t) : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/(b+t*a))) := by
  obtain ⟨c, hc⟩ := exists_bool_coloring F hbip
  refine ⟨c, hc, ?_⟩
  intro t
  exact ⟨graph_bipartite F c t hc,
    extremalNumber_isBigO_t_rational F c hconn hc a b ha hab hO t⟩

end E571Densification

