import Submission.ExceptCost
import Submission.ActiveClusters
import Submission.CapGraph
import Submission.DenseNumbers

/-! # From a bound for clustered instances to a bound under polynomial minimum degree

The main induced instance retains exactly the active blocks. Saturated endpoints and tiny link
supplies are paid for separately, without changing any intracluster graph. -/

namespace Erdos184
noncomputable section
open scoped Classical
universe u

/-- The quantitative bound to be supplied by six-color path closure on prepared instances. -/
def PreparedBound.{w} (C : ℕ) : Prop :=
  ∀ {W K : Type w} [Fintype W] [Fintype K] (A : SimpleGraph W) (cl : W → K)
    (supply : K → K → Finset (W × W)) (n q : ℕ),
    10^8 ≤ q → q^100 ≤ n → n ≤ 2*q^100 → Fintype.card W ≤ n → Fintype.card K ≤ 2*q^4 →
    ClusterApprox A cl (q^96) (q^30) (200*n) (q^50) supply → cost A ≤ C*n

/-- Handle active-cluster preprocessing, saturated links, all exception costs, and bounded
orders, leaving only the edge-decomposition cost of a prepared instance to be proved. -/
theorem dense_bound_of_clustered {b C : ℕ} (hb : BipartiteBound.{u} b) (hC : PreparedBound.{u} C) :
    ∃ D : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∀ v, (Fintype.card V)^99 ≤ (G.degree v)^100) → cost G ≤ D * Fintype.card V := by
  obtain ⟨N, hN⟩ := dense_q_boundary (10^8)
  refine ⟨max (b*(Nat.log 2 N+1)) (C+4*b+1), ?_⟩
  intro V _ G hdeg
  let n := Fintype.card V
  by_cases hlarge : N ≤ n
  · obtain ⟨q, hq, h1, h2, hlog⟩ := hN n hlarge
    have hd (x : V) : q^99 ≤ G.degree x := hqdegree (hdeg x) h1
    obtain ⟨W, P, cl, hk, hZ₀, hr, hs⟩ := active_partition G (q^96) (q^99) hd
    let H := G.induce (W : Set V)
    have hT : q^50 ≤ 200*n := calc
      _ ≤ q^100 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ n := h1
      _ ≤ _ := by omega
    obtain ⟨A, supply, Z, E, hA, hAp, hZ₁, hE, hdel⟩ :=
      cluster_approximation H cl (q^96) (q^30) (200*n) (q^50) hT hr hs
    have hP : Fintype.card P = P.card := Fintype.card_coe _
    obtain ⟨hk', h₀, h₁, h₂⟩ := dense_error_numbers (by omega) h1 h2 hlog le_rfl
      (hk : q^96 * P.card ≤ n) hZ₀ (by simpa only [hP] using hZ₁)
      (by simpa only [hP] using hE)
    have hW : Fintype.card W ≤ n := (Fintype.card_coe W).le.trans (Finset.card_le_univ W)
    have hprep : cost A ≤ C*n := hC A cl supply n q hq h1 h2 hW (hP.le.trans hk') hAp
    have charge {z : ℕ} (hz : z ≤ n) (uz : z*(n.log2+1) ≤ n) :
        b*z*(Nat.log 2 z+1) ≤ b*n := by
      have hf : Nat.log 2 z + 1 ≤ n.log2 + 1 := by
        rw [Nat.log2_eq_log_two]; exact Nat.add_le_add_right (Nat.log_mono_right hz) _
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hf).trans uz)
    have c₀ := charge (Finset.card_le_univ ((Finset.univ : Finset V) \ W)) h₀
    have c₁ := charge ((Finset.card_le_univ Z).trans hW) h₁
    have ce := cost_exc_edges hb hA Z E hdel
    have cr := cost_remove_vertices hb G W
    change cost G ≤ cost H + b*n + _ at cr
    have hv' := Nat.mul_le_mul_left b hW
    have cc : cost G ≤ (C+4*b+1)*n := by
      rw [show (C+4*b+1)*n = C*n + 4*(b*n) + n by ring]
      change b * Fintype.card (W : Set V) ≤ b * n at hv'
      omega
    exact cc.trans (Nat.mul_le_mul_right n (le_max_right _ _))
  · have hc := cost_le_log_of_bipartiteBound hb G
    have hl : Nat.log 2 n + 1 ≤ Nat.log 2 N + 1 := Nat.add_le_add_right
      (Nat.log_mono_right (Nat.le_of_not_ge hlarge)) _
    calc
      cost G ≤ b*n*(Nat.log 2 n+1) := hc
      _ ≤ b*n*(Nat.log 2 N+1) := Nat.mul_le_mul_left _ hl
      _ = (b*(Nat.log 2 N+1))*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left _ _)

end
end Erdos184
