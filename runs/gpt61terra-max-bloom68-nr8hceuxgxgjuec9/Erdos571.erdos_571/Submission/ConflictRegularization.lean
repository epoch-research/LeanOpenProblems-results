import Submission.ConflictRegularizationRetain

/-!
# Deterministic density-preserving almost-regularization

Every finite graph with an edge has a nonempty subgraph whose support is
`8 * (4^k * 2^(k+1))`-almost-regular, and whose normalized `e^k/m^(k+1)`
density is within the factor `4^k` of the original graph.  The proof
maximizes normalized density, discards extreme degrees using the bounded
patch cover, and then peels low-degree vertices.  It involves no coloring
or conflict relation.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictRegularization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Support size is monotone under passing to a graph subgraph. -/
theorem supportCount_mono {G H : SimpleGraph V} (h : G ≤ H) :
    supportCount G ≤ supportCount H := by
  classical
  have hs := Set.card_le_card (SimpleGraph.support_mono h)
  simpa only [supportCount_eq_card] using hs

/-- Degrees are monotone under passing to a graph subgraph. -/
theorem vertexDegree_mono {G H : SimpleGraph V} (h : G ≤ H) (v : V) :
    vertexDegree G v ≤ vertexDegree H v := by
  classical
  simpa only [vertexDegree_eq_degree] using (SimpleGraph.degree_le_of_le (v := v) h)

/-- The explicit almost-regularity ratio. -/
def almostRegularFactor (k : ℕ) : ℕ := 8 * regularizationFactor k

/-- Every finite graph with an edge has an almost-regular subgraph, whose
normalized `k`-density is at least `4^(-k)` times that of the original.
All degrees refer to the support of the extracted graph. -/
theorem exists_almost_regular_subgraph (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (heG : 0 < edgeCount G) :
    ∃ (J : SimpleGraph V) (d : ℕ), J ≤ G ∧ 0 < edgeCount J ∧ 0 < d ∧
      (∀ v ∈ J.support, d ≤ vertexDegree J v) ∧
      (∀ v ∈ J.support, vertexDegree J v ≤ almostRegularFactor k*d) ∧
      edgeCount G^k * supportCount J^(k+1) ≤
        (4*edgeCount J)^k * supportCount G^(k+1) := by
  classical
  obtain ⟨H,hHG,heH,hmax⟩ := exists_max_normalized_density G k hk heG
  let K := regularizationFactor k
  let A := highVertices H K
  let S := H.support.toFinset
  let B := restrictGraph H (S \ A)
  let m := supportCount H
  let e := edgeCount H
  let t := e / (4*m)
  let d := t+1
  have hm : 0 < m := supportCount_pos H heH
  have hBleH : B ≤ H := restrictGraph_le H (S \ A)
  have hBret : e ≤ 2*edgeCount B :=
    half_edges_after_high_deletion H k hk heH (fun J hJ => hmax J (hJ.trans hHG))
  have hBm : supportCount B ≤ m := supportCount_mono hBleH
  obtain ⟨J,hJB,hmin0,hretain0⟩ := exists_high_degree_core B t
  have hJle : J ≤ G := (hJB.trans hBleH).trans hHG
  have hretain : edgeCount B ≤ edgeCount J + t*supportCount B := by
    simpa only [edgeCount_eq_card, supportCount_eq_card] using hretain0
  have hmin : ∀ v ∈ J.support, d ≤ vertexDegree J v := by
    intro v hv
    have h := hmin0 v hv
    rw [vertexDegree_eq_degree]
    dsimp [d]
    omega
  have hfloor : 4*m*t ≤ e := by
    have h := Nat.mul_div_le e (4*m)
    simpa only [t, mul_assoc] using h
  have hret : e ≤ 4*edgeCount J := by
    have hmull := Nat.mul_le_mul_left t hBm
    nlinarith
  have heJ : 0 < edgeCount J := by dsimp [e] at hret; omega
  have hnext : e < 4*m*d := by
    have hh : e / (4*m) < d := by dsimp [t,d]; omega
    have h := Nat.lt_mul_of_div_lt hh (by positivity : 0 < 4*m)
    nlinarith
  have hmaxdeg : ∀ v ∈ J.support, vertexDegree J v ≤ almostRegularFactor k*d := by
    intro v hv
    have hvB : v ∈ B.support := SimpleGraph.support_mono hJB hv
    have hvBA : v ∈ S \ A := restrictGraph_support_subset H (S \ A) hvB
    obtain ⟨hvS,hvA⟩ := Finset.mem_sdiff.mp hvBA
    have hdegreeH : m*vertexDegree H v ≤ 2*K*e :=
      not_high_degree_bound H K hvS hvA
    have hdegreeJ : vertexDegree J v ≤ vertexDegree H v := vertexDegree_mono (hJB.trans hBleH) v
    apply Nat.le_of_mul_le_mul_left (c := m) ?_ hm
    calc
      m*vertexDegree J v ≤ m*vertexDegree H v := Nat.mul_le_mul_left _ hdegreeJ
      _ ≤ 2*K*e := hdegreeH
      _ ≤ 2*K*(4*m*d) := Nat.mul_le_mul_left _ hnext.le
      _ = m*(almostRegularFactor k*d) := by dsimp [almostRegularFactor, K]; ring
  have hJm : supportCount J ≤ m := supportCount_mono (hJB.trans hBleH)
  have hmaxG := hmax G le_rfl
  have hcompare : edgeCount G^k * supportCount J^(k+1) ≤
      (4*edgeCount J)^k * supportCount G^(k+1) := by
    calc
      _ ≤ edgeCount G^k * m^(k+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hJm _)
      _ ≤ e^k * supportCount G^(k+1) := hmaxG
      _ ≤ (4*edgeCount J)^k * supportCount G^(k+1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hret _)
  refine ⟨J,d,hJle,heJ,?_,hmin,hmaxdeg,hcompare⟩
  change 0 < t+1
  exact Nat.zero_lt_succ t

end E571ConflictRegularization
