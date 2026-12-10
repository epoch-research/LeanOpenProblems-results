import Submission.Lower.Incidence
import Submission.Lower.Interpolation

/-! Finite-pattern theorem with no algebraic hypotheses left for the graph application.
    A pattern only specifies which placement scalar goes into each entry of each edge
    point, and which `s` scalars the chart should report. -/
namespace BCResearch
open MvPolynomial Matrix Function
open scoped Matrix
noncomputable section

structure Pattern (σ : Type) (s : ℕ) where
  /-- Number of placement scalar variables (not counting the level). -/
  v : ℕ
  /-- Number of distinct edge points. -/
  h : ℕ
  point : Fin h → σ → Fin v
  data : Fin s → Fin v

/-- `E^L`-valued coloring on the edge points `E^σ`. -/
def color {L σ E : Type} [Field E] [Fintype σ] {d : ℕ}
    (c : L × Monomials σ d → E) (x : σ → E) (l : L) : E :=
  ∑ m : Monomials σ d, (∏ j, x j ^ m.1 j) * c (l,m)

/-- Every edge point has the same color; the points are distinct. Placements need
    not be injective on all coordinate slots. -/
def Pattern.Realizes {L σ E : Type} [Field E] [Fintype σ] {d s : ℕ}
    (p : Pattern σ s) (c : L × Monomials σ d → E) (z : Fin s → E) : Prop :=
  ∃ (v : Fin p.v → E) (w : L → E), Injective (fun i ↦ v ∘ p.point i) ∧
    (∀ i, color c (v ∘ p.point i) = w) ∧ z = v ∘ p.data

theorem pattern_relation (K : Type) [Field K] {L σ : Type} [Fintype L] [Fintype σ]
    {d s : ℕ} (p : Pattern σ s) (deg : p.h-1 ≤ d)
    (dim : p.v + Fintype.card L + 1 < Fintype.card L * p.h + s) :
    ∃ Q : MvPolynomial (Fin s ⊕ (L × Monomials σ d)) K, Q ≠ 0 ∧
      ∀ (E : Type) [Field E] [Algebra K E] (c : L × Monomials σ d → E) (z : Fin s → E),
        p.Realizes c z → aeval (Sum.elim z c) Q = 0 := by
  classical
  let V := Fin p.v ⊕ L
  let B : Matrix (Fin p.h) (Monomials σ d) (MvPolynomial V K) := fun i m ↦
    ∏ j, X (Sum.inl (p.point i j)) ^ m.1 j
  let W (l : L) (_ : Fin p.h) : MvPolynomial V K := X (Sum.inr l)
  let Z (j : Fin s) : MvPolynomial V K := X (Sum.inl (p.data j))
  obtain ⟨Q, hQ, hr⟩ := full_rank_relation B W Z (by simpa [V] using dim)
  refine ⟨Q, hQ, ?_⟩
  intro E _ _ c z hp
  obtain ⟨v, w, hi, hw, rfl⟩ := hp
  let inp : V → E := Sum.elim v w
  have mat : B.map (aeval inp) = (fun i (m : Monomials σ d) ↦ ∏ j, (v ∘ p.point i) j ^ m.1 j :
      Matrix (Fin p.h) (Monomials σ d) E) := by
    ext i m; change aeval inp (B i m) = _; simp [B, inp]
  have hz : (fun j ↦ aeval inp (Z j)) = v ∘ p.data := by ext; simp [Z, inp]
  rw [← hz]; apply hr E inp c
  · rw [mat]; exact monomial_matrix_surjective _ hi deg
  · intro l; ext i; rw [mat]; simpa [W, inp, color, Matrix.mulVec, dotProduct] using congrFun (hw i) l

/-- A uniformly bounded scalar grid for *any* finite list of patterns with the numerical
    input/output gap. There is no rank, minor or nonvanishing assumption in the interface.
    `D, q₀` come before the choice of finite field. The same coefficients work for all grids,
    including grids that come from different levels and root placements. -/
theorem finite_pattern_certificate (K : Type) [Field K] {I L σ : Type}
    [Fintype I] [Fintype L] [Fintype σ] {d s : ℕ}
    (p : I → Pattern σ s) (deg : ∀ i, (p i).h-1 ≤ d)
    (dim : ∀ i, (p i).v + Fintype.card L + 1 < Fintype.card L * (p i).h + s) :
    ∃ D q₀ : ℕ, ∀ (E : Type) [Field E] [Algebra K E] [Fintype E],
      q₀ < Fintype.card E → ∃ c : L × Monomials σ d → E, ∀ A : Finset E,
        (∀ z : Fin s → E, (∀ j, z j ∈ A) → ∃ i, (p i).Realizes c z) → A.card ≤ D := by
  classical
  choose q hq hrel using fun i ↦ pattern_relation K (p i) (deg i) (dim i)
  let Q := ∏ i, q i
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hq i)
  obtain ⟨H, D, hH, hb⟩ := relation_grid_certificate hQ
  obtain ⟨q₀, hq₀⟩ := eventually_good_parameters hH
  refine ⟨D, q₀, ?_⟩
  intro E _ _ _ hE
  obtain ⟨c, hc⟩ := hq₀ E hE
  refine ⟨c, fun A hz ↦ hb E c hc A (fun z h ↦ ?_)⟩
  obtain ⟨i, hi⟩ := hz z h
  rw [show Q = ∏ j, q j from rfl, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hrel i E c z hi)

#print axioms finite_pattern_certificate
end
end BCResearch
