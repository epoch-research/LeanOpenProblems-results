import Submission.ThetaFamilyBFSGrowth
import Submission.FamilyThetaCut

/-!
# The all-length theta extremal upper bound

The rooted-layer blow-up lemma and BFS growth bound imply that a bipartite
`theta_{k,p}`-free graph has a low-degree vertex in every nonempty subgraph.
Peeling and the half-edge bipartite cut then yield an explicit polynomial
bound for every graph.  Taking kth roots gives the classical
Faudree–Simonovits exponent `1 + 1/k`; constants here are not optimized.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaFamilySharpUpper

open E571ThetaFamily E571ThetaFamilyBFS

/-- BFS degree-growth coefficient. -/
def growthConstant (k p : ℕ) : ℕ := 4 * layerConstant k p k

@[simp] theorem growthConstant_pos (k p : ℕ) (hp : 0 < p) : 0 < growthConstant k p := by
  unfold growthConstant
  exact Nat.mul_pos (by decide) (layerConstant_pos k p hp k)

/-- Threshold for low-degree peeling on an `n`-vertex bipartite graph. -/
def degreeThreshold (k p n : ℕ) : ℕ := growthConstant k p * (Nat.nthRoot k n + 1)

/-- Explicit constant in the final integral edge estimate. -/
def edgePowerConstant (k p : ℕ) : ℕ := (4*growthConstant k p)^k

section FiniteGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 2000000 in
/-- A nonempty bipartite theta-free graph has a support vertex below the
nth-root threshold. -/
theorem exists_low_degree_in_support (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) (S : Set V)
    (hcut : ∀ ⦃x y⦄, G.Adj x y → (x ∈ S ↔ y ∉ S))
    (hs : G.support.Nonempty) :
    ∃ v ∈ G.support, G.degree v ≤ degreeThreshold k p (Fintype.card V) := by
  classical
  obtain ⟨v, hv⟩ := hs
  by_contra hnone
  let H := G.induce G.support
  let S' : Set G.support := {w | w.val ∈ S}
  let d := degreeThreshold k p (Fintype.card V) + 1
  have hmin : ∀ w : G.support, d ≤ H.degree w := by
    intro w
    have hn : ¬G.degree w.val ≤ degreeThreshold k p (Fintype.card V) :=
      fun h => hnone ⟨w.val, w.property, h⟩
    change d ≤ (G.induce G.support).degree w
    rw [G.degree_induce_support]
    dsimp [d]
    omega
  have hcut' : ∀ ⦃x y : G.support⦄, H.Adj x y → (x ∈ S' ↔ y ∉ S') := by
    intro x y hxy
    change (x.val ∈ S ↔ y.val ∉ S)
    exact hcut hxy
  have hfree' : (theta k hk p).Free H := by
    intro hcopy
    exact hfree (hcopy.trans ⟨SimpleGraph.Copy.induce G G.support⟩)
  have hA : 0 < growthConstant k p := growthConstant_pos k p hp
  have hd : 4*layerConstant k p k ≤ d := by
    dsimp [d, degreeThreshold, growthConstant]
    have hm := Nat.le_mul_of_pos_right (4 * layerConstant k p k)
      (show 0 < Nat.nthRoot k (Fintype.card V) + 1 by omega)
    omega
  have hpow := min_degree_power_le H ⟨v,hv⟩ S' hcut' k hk p hp hfree' d hmin hd
  have hcard : Fintype.card G.support ≤ Fintype.card V := Fintype.card_subtype_le _
  have hpow' : d^k ≤ (growthConstant k p)^k * Fintype.card V := by
    exact hpow.trans (Nat.mul_le_mul_left _ hcard)
  have hdlower : growthConstant k p * (Nat.nthRoot k (Fintype.card V)+1) ≤ d := by
    dsimp [d, degreeThreshold]
    omega
  have hlower := Nat.pow_le_pow_left hdlower k
  rw [Nat.mul_pow] at hlower
  have hcontra : (Nat.nthRoot k (Fintype.card V)+1)^k ≤ Fintype.card V := by
    apply Nat.le_of_mul_le_mul_left (hlower.trans hpow')
    exact pow_pos hA _
  have hstrict := Nat.lt_pow_nthRoot_add_one (show k ≠ 0 by omega) (Fintype.card V)
  exact (not_lt_of_ge hcontra) hstrict

/-- Peeling a bipartite theta-free graph gives an all-orders edge bound. -/
theorem bipartite_edges_le_threshold (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) (S : Set V)
    (hcut : ∀ ⦃x y⦄, G.Adj x y → (x ∈ S ↔ y ∉ S)) :
    G.edgeFinset.card ≤ degreeThreshold k p (Fintype.card V) * Fintype.card V := by
  have hlow : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G → H.support.Nonempty →
      ∃ v ∈ H.support, H.degree v ≤ degreeThreshold k p (Fintype.card V) := by
    intro H inst hHG hs
    have hfreeH : (theta k hk p).Free H := fun h =>
      hfree (h.trans (SimpleGraph.IsContained.of_le hHG))
    have hcutH : ∀ ⦃x y⦄, H.Adj x y → (x ∈ S ↔ y ∉ S) := by
      intro x y hxy
      exact hcut (hHG hxy)
    exact exists_low_degree_in_support H k hk p hp hfreeH S hcutH hs
  have h := E571ThetaFamilyPeeling.edges_le_support_of_hereditary_low_degree
    G (degreeThreshold k p (Fintype.card V)) hlow
  exact h.trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))

/-- Every theta-free graph has a bipartite half-edge subgraph, giving this
threshold without any bipartiteness assumption on the host. -/
theorem edges_le_threshold (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) :
    G.edgeFinset.card ≤ 2 * (degreeThreshold k p (Fintype.card V) * Fintype.card V) := by
  classical
  obtain ⟨c, hc⟩ := E571FamilyTheta.exists_cutGraph_half G
  let H := E571FamilyTheta.cutGraph G c
  let S : Set V := {v | c v = true}
  have hcut : ∀ ⦃x y⦄, H.Adj x y → (x ∈ S ↔ y ∉ S) := by
    intro x y hxy
    change (c x = true ↔ c y ≠ true)
    have hne : c x ≠ c y := hxy.2
    cases hx : c x <;> cases hy : c y <;> simp_all
  have hfreeH : (theta k hk p).Free H := fun h =>
    hfree (h.trans (SimpleGraph.IsContained.of_le (E571FamilyTheta.cutGraph_le G c)))
  have hbound := bipartite_edges_le_threshold H k hk p hp hfreeH S hcut
  have hh := hc.trans (Nat.mul_le_mul_left 2 hbound)
  convert hh using 1 <;> try rfl
  apply congrArg Finset.card
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

/-- Integral all-orders Faudree–Simonovits bound, for every positive fixed
thread count. -/
theorem edges_power_le (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) :
    G.edgeFinset.card^k ≤ edgePowerConstant k p * (Fintype.card V)^(k+1) := by
  let n := Fintype.card V
  let r := Nat.nthRoot k n
  let A := growthConstant k p
  have hbound : G.edgeFinset.card ≤ 2*(A*(r+1)*n) := by
    simpa only [degreeThreshold, n, r, A, mul_assoc] using edges_le_threshold G k hk p hp hfree
  by_cases hn : n = 0
  · have he : G.edgeFinset.card = 0 := by simpa [hn] using hbound
    simp [he, hn, show k ≠ 0 by omega]
  · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hr : 1 ≤ r := by
      apply (Nat.le_nthRoot_iff (show k ≠ 0 by omega)).mpr
      simpa [r] using hnpos
    have he : G.edgeFinset.card ≤ (4*A)*r*n := by
      calc
        _ ≤ 2*(A*(r+1)*n) := hbound
        _ ≤ 2*(A*(2*r)*n) := by
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n
            (Nat.mul_le_mul_left A (by omega)))
        _ = (4*A)*r*n := by ring
    have hroot : r^k ≤ n := Nat.pow_nthRoot_le (.inl (by omega))
    calc
      G.edgeFinset.card^k ≤ ((4*A)*r*n)^k := Nat.pow_le_pow_left he k
      _ = (4*A)^k*n^k*r^k := by simp only [Nat.mul_pow]; ring
      _ ≤ (4*A)^k*n^k*n := Nat.mul_le_mul_left _ hroot
      _ = edgePowerConstant k p*n^(k+1) := by
        dsimp [edgePowerConstant, A]
        rw [pow_succ]
        ring

/-- The real-power form of the sharp bound for all finite theta-free graphs. -/
theorem edges_le_rpow (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) :
    (G.edgeFinset.card : ℝ) ≤ (edgePowerConstant k p : ℝ) *
      (Fintype.card V : ℝ)^(1 + 1/(k : ℝ)) := by
  have h := E571CompleteBipartiteUpper.le_rpow_of_integral_power_bound
    G.edgeFinset.card (Fintype.card V) k (k+1) (edgePowerConstant k p)
    (by omega) (edges_power_le G k hk p hp hfree)
  simpa only [E571ThetaFamily.integral_exponent k hk] using h

end FiniteGraph

/-- Pointwise extremal-number form of the all-length upper estimate. -/
theorem extremalNumber_le_rpow (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) (n : ℕ) :
    (SimpleGraph.extremalNumber n (theta k hk p) : ℝ) ≤
      (edgePowerConstant k p : ℝ) * (n : ℝ)^(1 + 1/(k : ℝ)) := by
  classical
  have hnonneg : (0 : ℝ) ≤ (edgePowerConstant k p : ℝ) * (n : ℝ)^(1 + 1/(k : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h := (SimpleGraph.extremalNumber_le_iff_of_nonneg
    (V := Fin n) (theta k hk p) hnonneg).mpr (by
      intro G _ hfree
      simpa only [Fintype.card_fin] using edges_le_rpow G k hk p hp hfree)
  simpa only [Fintype.card_fin] using h

/-- Sharp `O(n^(1+1/k))` for every positive thread count and every length
`k ≥ 2`, stated for the explicit `Fin`-labelled theta graph. -/
theorem theta_upper (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1 + 1/(k : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (edgePowerConstant k p)
  filter_upwards [] with n
  have he : (0 : ℝ) ≤ SimpleGraph.extremalNumber n (theta k hk p) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ)^(1 + 1/(k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := extremalNumber_le_rpow k hk p hp n
  rw [extremalNumber_thetaFin]
  simpa only [Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hn] using h

/-- The upper bound also includes the zero-copy edge case, by monotonicity
of rooted powers under increasing copy count. -/
theorem theta_upper_all_p (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1 + 1/(k : ℝ))) := by
  cases p with
  | succ p => exact theta_upper k hk (p+1) (by omega)
  | zero =>
    have hmono (n : ℕ) : SimpleGraph.extremalNumber n (thetaFin k hk 0) ≤
        SimpleGraph.extremalNumber n (thetaFin k hk 1) := by
      rw [extremalNumber_thetaFin, extremalNumber_thetaFin]
      exact (theta_contained k hk (show 0 ≤ 1 by omega)).extremalNumber_le
    have hbig :
        (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk 0) : ℝ)) =O[atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk 1) : ℝ)) := by
      apply Asymptotics.isBigO_of_le
      intro n
      have h : (SimpleGraph.extremalNumber n (thetaFin k hk 0) : ℝ) ≤
          (SimpleGraph.extremalNumber n (thetaFin k hk 1) : ℝ) := by exact_mod_cast hmono n
      simpa [Real.norm_eq_abs] using h
    exact hbig.trans (theta_upper k hk 1 (by omega))

end E571ThetaFamilySharpUpper
