import Submission.ThetaFamilyLower
import Submission.CompleteBipartiteUpper

/-!
# An unconditional coarse upper bound at all path lengths

The general sharp theta upper bound is not used here.  Any finite bipartite
graph on `m` vertices embeds in `K_{m,m}`.  Kővári–Sós–Turán therefore
gives the weaker exponent `2-1/m` for a theta graph on `m` vertices.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical
open E571CompleteBipartiteUpper

namespace E571ThetaFamily

/-- A finite bipartite graph on `m` vertices is a subgraph of `K_{m,m}`.
The vertex enumeration is independent of the coloring and is kept injective
on both sides. -/
theorem bipartite_contained_balanced_K {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hG : G.IsBipartite) :
    G.IsContained (K (Fintype.card W) (Fintype.card W)) := by
  classical
  obtain ⟨c⟩ := hG
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let f : W → Fin (Fintype.card W) ⊕ Fin (Fintype.card W) := fun w =>
    if c w = 0 then Sum.inl (e w) else Sum.inr (e w)
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : c x = 0 <;> by_cases hy : c y = 0
    · have he : e x = e y := by simpa [f, hx, hy] using hxy
      exact e.injective he
    · simp [f, hx, hy] at hxy
    · simp [f, hx, hy] at hxy
    · have he : e x = e y := by simpa [f, hx, hy] using hxy
      exact e.injective he
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro x y hxy
  have hc : c x ≠ c y := c.valid hxy
  have htwo : ∀ a b : Fin 2, a ≠ b → (a = 0 ↔ b ≠ 0) := by decide
  have hh := htwo (c x) (c y) hc
  by_cases hx : c x = 0
  · have hy : c y ≠ 0 := hh.mp hx
    simp [K, f, hx, hy]
  · have hy : c y = 0 := by
      by_contra hy
      exact hx (hh.mpr hy)
    simp [K, f, hx, hy]

/-- A correct but generally non-sharp exponent for every fixed theta graph.
In particular this is not a substitute for `1+1/k` when `k ≥ 4`. -/
theorem theta_coarse_upper (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-1/((2+p*(k-1) : ℕ) : ℝ))) := by
  let m := 2+p*(k-1)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hcontained : (thetaFin k hk p).IsContained (K m m) := by
    have h := bipartite_contained_balanced_K (thetaFin k hk p) (thetaFin_bipartite k hk p)
    change (thetaFin k hk p).IsContained
      (K (Fintype.card (Fin (2+p*(k-1)))) (Fintype.card (Fin (2+p*(k-1))))) at h
    rw [Fintype.card_fin] at h
    exact h
  have hdom :
      (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ)) =O[atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n (K m m) : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with n
    have hm' : (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ) ≤
        (SimpleGraph.extremalNumber n (K m m) : ℝ) := by
      exact_mod_cast hcontained.extremalNumber_le
    have h₁ : (0 : ℝ) ≤ SimpleGraph.extremalNumber n (thetaFin k hk p) := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ SimpleGraph.extremalNumber n (K m m) := Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂, one_mul] using hm'
  exact hdom.trans (E571CompleteBipartiteUpper.extremalNumber_isBigO m m hm)

end E571ThetaFamily
