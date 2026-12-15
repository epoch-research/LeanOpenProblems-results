import Submission.ThetaFamilyPath
import Submission.LowerDensityCanonical

/-!
# The lower bound for single theta graphs

For each `k ≥ 2` the balanced endpoint-rooted path supplies one fixed
copy count.  Monotonicity of the disjoint power then gives the same dense
bipartite witnesses for every larger fixed copy count.  The displayed
integral and real-power results are lower bounds only.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571RootedPower

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Increasing the copy count embeds the old disjoint power vertex type in
the new one; the root vertices are unchanged. -/
noncomputable def increaseVertices (U : Finset W) {p q : ℕ} (hpq : p ≤ q) :
    Vertex U p ↪ Vertex U q :=
  (Function.Embedding.refl (Root U)).sumMap
    ((⟨Fin.castLE hpq, Fin.castLE_injective hpq⟩ : Fin p ↪ Fin q).prodMap
      (Function.Embedding.refl ↥U))

@[simp] theorem increaseVertices_vertexCopy (U : Finset W) {p q : ℕ} (hpq : p ≤ q)
    (i : Fin p) (w : W) :
    increaseVertices U hpq (vertexCopy U p i w) =
      vertexCopy U q (Fin.castLE hpq i) w := by
  by_cases hw : w ∈ U
  · rw [vertexCopy_nonroot U p i w hw, vertexCopy_nonroot U q _ w hw]
    rfl
  · rw [vertexCopy_root U p i w hw, vertexCopy_root U q _ w hw]
    rfl

/-- The disjoint `p`th power is a genuine non-induced subgraph of the
`q`th power whenever `p ≤ q`, for any finite rooted pattern. -/
noncomputable def increaseCopy (T : SimpleGraph W) (U : Finset W) {p q : ℕ} (hpq : p ≤ q) :
    (graph T U p).Copy (graph T U q) where
  toHom := ⟨increaseVertices U hpq, by
    rintro x y ⟨i, a, b, hab, rfl, rfl⟩
    exact ⟨Fin.castLE hpq i, a, b, hab,
      (increaseVertices_vertexCopy U hpq i a).symm,
      (increaseVertices_vertexCopy U hpq i b).symm⟩⟩
  injective' := (increaseVertices U hpq).injective

theorem power_contained (T : SimpleGraph W) (U : Finset W) {p q : ℕ} (hpq : p ≤ q) :
    (graph T U p).IsContained (graph T U q) := ⟨increaseCopy T U hpq⟩

end E571RootedPower

namespace E571ThetaFamily

/-- Increasing the number of parallel paths preserves non-induced containment. -/
theorem theta_contained (k : ℕ) (hk : 2 ≤ k) {p q : ℕ} (hpq : p ≤ q) :
    (theta k hk p).IsContained (theta k hk q) :=
  E571RootedPower.power_contained (path k hk) (interior k) hpq

/-- The relabelled and original theta graphs have identical extremal numbers. -/
theorem extremalNumber_thetaFin (k : ℕ) (hk : 2 ≤ k) (p n : ℕ) :
    SimpleGraph.extremalNumber n (thetaFin k hk p) =
      SimpleGraph.extremalNumber n (theta k hk p) :=
  (SimpleGraph.extremalNumber_congr_right (thetaFinIso k hk p)).symm

/-- Explicit constant in the all-orders integral lower estimate. -/
def lowerConstant (k : ℕ) : ℕ := 2^k * (2^(k+1))^(k+1)

@[simp] theorem lowerConstant_pos (k : ℕ) : 0 < lowerConstant k := by
  unfold lowerConstant
  positivity

/-- For every sufficiently large fixed `p`, the *same* family of dense
bipartite graphs witnesses the integral theta-free lower bound for every
sufficiently large host order.  The two thresholds are chosen before `p`
and `n`; in particular the forbidden theta graph does not vary with `n`. -/
theorem dense_theta_free_all_large_p (k : ℕ) (hk : 2 ≤ k) :
    ∃ P N : ℕ, 2 ≤ P ∧ ∀ p ≥ P, ∀ n ≥ N, ∃ H : SimpleGraph (Fin n),
      H.IsBipartite ∧ (theta k hk p).Free H ∧
        n^(k+1) ≤ lowerConstant k * H.edgeFinset.card^k := by
  classical
  have hkpos : 0 < k := by omega
  have hsize : (interior k).card < 2*k := by simp; omega
  have hU : (interior k).Nonempty := by
    apply Finset.card_pos.mp
    rw [interior_card]
    omega
  let d := (k * (E571LowerTrdeg.rootIndices (interior k)).card + 1) * k
  have hd : 1 ≤ d := Nat.mul_pos (by omega) hkpos
  have hdegree : (k * (E571LowerTrdeg.rootIndices (interior k)).card + 1) * k ≤ d+1 := by
    dsimp [d]
    omega
  obtain ⟨P₀, N, hP₀, _, hN⟩ := E571RootedPower.balanced_dense_family_and_power_all_n
    (path k hk) (interior k) k d (path_balanced k hk) (path_edge_count k hk) hkpos
    hd hdegree hsize hU (path_no_isolated k hk) (path_bipartite k hk)
  refine ⟨max P₀ 2, N, le_max_right _ _, ?_⟩
  intro p hp n hn
  obtain ⟨H, hbip, _, hfree, hedges⟩ := hN n hn
  have hPp : P₀ ≤ p := (le_max_left _ _).trans hp
  have hfree' : (theta k hk p).Free H := by
    intro hcopy
    exact hfree ((theta_contained k hk hPp).trans hcopy)
  have he : 2*k - (k-1) = k+1 := by omega
  refine ⟨H, hbip, hfree', ?_⟩
  simpa only [interior_card, he, lowerConstant] using hedges

/-- The same all-large-`p` estimate for the ordinary extremal number of a
single, exactly `Fin (2+p(k-1))`-labelled graph. -/
theorem integral_lower_all_large_p (k : ℕ) (hk : 2 ≤ k) :
    ∃ P N : ℕ, 2 ≤ P ∧ ∀ p ≥ P, ∀ n ≥ N,
      n^(k+1) ≤ lowerConstant k * (SimpleGraph.extremalNumber n (thetaFin k hk p))^k := by
  obtain ⟨P, N, hP, hN⟩ := dense_theta_free_all_large_p k hk
  refine ⟨P, N, hP, ?_⟩
  intro p hp n hn
  obtain ⟨H, _, hfree, hedges⟩ := hN p hp n hn
  have hH : H.edgeFinset.card ≤ SimpleGraph.extremalNumber n (theta k hk p) := by
    simpa only [Fintype.card_fin] using SimpleGraph.card_edgeFinset_le_extremalNumber hfree
  rw [extremalNumber_thetaFin]
  exact hedges.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH k))

/-- The quotient in the polynomial estimate is the desired exponent. -/
theorem integral_exponent (k : ℕ) (hk : 2 ≤ k) :
    (((k+1 : ℕ) : ℝ) / k) = 1 + 1/(k : ℝ) := by
  have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  push_cast
  field_simp

/-- For all sufficiently large fixed `p`, the single theta graph has
`Ω(n^(1+1/k))` extremal number.  No matching upper bound is assumed. -/
theorem rpow_lower_all_large_p (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P,
      (thetaFin k hk p).IsBipartite ∧
      (fun n : ℕ => (n : ℝ)^(1 + 1/(k : ℝ))) =O[atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ)) := by
  obtain ⟨P, N, hP, hN⟩ := integral_lower_all_large_p k hk
  refine ⟨P, hP, ?_⟩
  intro p hp
  refine ⟨thetaFin_bipartite k hk p, Asymptotics.IsBigO.of_bound (lowerConstant k) ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hreal := E571LowerDensity.rpow_le_of_integral_power_bound n
    (SimpleGraph.extremalNumber n (thetaFin k hk p)) k (k+1) (lowerConstant k)
    (by omega) (lowerConstant_pos k) (hN p hp n hn)
  rw [integral_exponent k hk] at hreal
  have hn0 : (0 : ℝ) ≤ (n : ℝ)^(1 + 1/(k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he0 : (0 : ℝ) ≤ (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn0, abs_of_nonneg he0] using hreal

end E571ThetaFamily
