import Mathlib

/-!
  Algebraic and finite-dimensional lemmas used in the projected-quadratic
  obstruction in `/workspace/E571_algebraic_universal_new.md`.

  These theorems verify the polar identity, rank-nullity kernel bound and
  finite avoidance step. They do NOT formalize a graph embedding, an extremal
  bound, or `erdos_571`; no conjecture is assumed.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace E571ProjectedQuadratic
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A quadratic finite difference changes along a line by its polar form. -/
theorem quad_shift (Q : QuadraticMap F V W) (x y h : V) (c : F) :
    (Q (x + c • y) - Q ((x + c • y) - h)) -
      (Q x - Q (x - h)) = c • QuadraticMap.polar Q y h := by
  have hh : QuadraticMap.polar Q ((x - h) + c • y) h =
      QuadraticMap.polar Q (x - h) h + c • QuadraticMap.polar Q y h := by
    rw [Q.polar_add_left, Q.polar_smul_left]
  have hx2 : x - h + h = x := by abel
  have hx3 : x - h + c • y = x + c • y - h := by abel
  calc
    (Q (x + c • y) - Q ((x + c • y) - h)) - (Q x - Q (x - h)) =
        QuadraticMap.polar Q ((x - h) + c • y) h - QuadraticMap.polar Q (x - h) h := by
      simp only [QuadraticMap.polar, hx2, hx3]
      abel
    _ = c • QuadraticMap.polar Q y h := by rw [hh]; abel

/-- A polar-kernel direction makes every affine-quadratic difference constant. -/
theorem quad_affine_shift (Q : QuadraticMap F V W) (L : V →ₗ[F] W) (k : W)
    (x y h : V) (c : F) (hh : QuadraticMap.polar Q y h = 0) :
    (Q (x + c • y) + L (x + c • y) + k -
      (Q ((x + c • y) - h) + L ((x + c • y) - h) + k)) =
    (Q x + L x + k - (Q (x - h) + L (x - h) + k)) := by
  have hq := quad_shift Q x y h c
  rw [hh, smul_zero] at hq
  have hq' : Q (x + c • y) - Q ((x + c • y) - h) = Q x - Q (x - h) :=
    sub_eq_zero.mp hq
  calc
    (Q (x + c • y) + L (x + c • y) + k -
      (Q ((x + c • y) - h) + L ((x + c • y) - h) + k)) =
        Q (x + c • y) - Q ((x + c • y) - h) + L h := by
          simp only [map_add, map_sub]; abel
    _ = Q x - Q (x - h) + L h := by rw [hq']
    _ = Q x + L x + k - (Q (x - h) + L (x - h) + k) := by
          simp only [map_sub]; abel

/-- Rank-nullity gives the quantitative lower bound for the polar kernel. -/
theorem quad_kernel_dim [FiniteDimensional F V] [FiniteDimensional F W]
    (Q : QuadraticMap F V W) (y : V) :
    Module.finrank F V - Module.finrank F W ≤
      Module.finrank F (LinearMap.ker (Q.polarBilin y)) := by
  have h₁ := (Q.polarBilin y).finrank_range_add_finrank_ker
  have h₂ : Module.finrank F (LinearMap.range (Q.polarBilin y)) ≤ Module.finrank F W :=
    Submodule.finrank_le _
  omega

/-- When the output dimension is smaller, there is a nonzero polar-kernel vector. -/
theorem quad_kernel_nonzero [FiniteDimensional F V] [FiniteDimensional F W]
    (Q : QuadraticMap F V W) (y : V) (hd : Module.finrank F W < Module.finrank F V) :
    ∃ h : V, h ≠ 0 ∧ QuadraticMap.polar Q y h = 0 := by
  have hker : LinearMap.ker (Q.polarBilin y) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hd
  obtain ⟨h, hh, hne⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨h, hne, ?_⟩
  simpa only [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply] using hh

/-- Finite-field cardinality form of the kernel bound. -/
theorem quad_kernel_card [Finite F] [FiniteDimensional F V] [FiniteDimensional F W]
    (Q : QuadraticMap F V W) (y : V) :
    (Nat.card F) ^ (Module.finrank F V - Module.finrank F W) ≤
      Nat.card (LinearMap.ker (Q.polarBilin y)) := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker (Q.polarBilin y))]
  apply Nat.pow_le_pow_right (Nat.card_pos (α := F))
  exact quad_kernel_dim Q y

/-- A forbidden set smaller than the kernel misses some kernel vector. -/
theorem quad_kernel_avoids [Fintype F] [Fintype V]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (Q : QuadraticMap F V W) (y : V) (S : Finset V)
    (hS : S.card < (Fintype.card F) ^ (Module.finrank F V - Module.finrank F W)) :
    ∃ h : V, h ∉ S ∧ QuadraticMap.polar Q y h = 0 := by
  classical
  have hcard := quad_kernel_card Q y
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  by_contra hnone
  have hin : ∀ z : V, QuadraticMap.polar Q y z = 0 → z ∈ S := by
    intro z hz
    by_contra hnot
    exact hnone ⟨z, hnot, hz⟩
  let f : LinearMap.ker (Q.polarBilin y) → {z // z ∈ S} := fun z =>
    ⟨z.1, hin z.1 (by simpa only [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply] using z.2)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : {z // z ∈ S} => x.1) hab
  have hsmall : Fintype.card (LinearMap.ker (Q.polarBilin y)) ≤ S.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  omega

/-- The avoidance and line-invariance facts combined; graph injectivity is separate. -/
theorem quad_shift_avoiding [Fintype F] [Fintype V]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (Q : QuadraticMap F V W) (L : V →ₗ[F] W) (k : W) (y : V) (S : Finset V)
    (hS : S.card < (Fintype.card F) ^ (Module.finrank F V - Module.finrank F W)) :
    ∃ h : V, h ∉ S ∧ ∀ (x : V) (c : F),
      (Q (x + c • y) + L (x + c • y) + k -
        (Q ((x + c • y) - h) + L ((x + c • y) - h) + k)) =
      (Q x + L x + k - (Q (x - h) + L (x - h) + k)) := by
  obtain ⟨h, hout, hh⟩ := quad_kernel_avoids Q y S hS
  exact ⟨h, hout, fun x c => quad_affine_shift Q L k x y h c hh⟩

#print axioms quad_shift
#print axioms quad_affine_shift
#print axioms quad_kernel_dim
#print axioms quad_kernel_nonzero
#print axioms quad_kernel_card
#print axioms quad_kernel_avoids
#print axioms quad_shift_avoiding
end E571ProjectedQuadratic
