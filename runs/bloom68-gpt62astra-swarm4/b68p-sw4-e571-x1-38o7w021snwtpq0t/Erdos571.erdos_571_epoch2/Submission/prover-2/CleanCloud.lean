import Submission.CloudCert
import Submission.CloudColor
import Submission.CloudPacking

namespace Erdos571.Lift
open Finset CloudCounting

/-- Many light short paths in an almost-regular host force two apices supporting a
dense cloud of internally disjoint connectors. The precision `S` is chosen before the
pointwise light multiplicity `M` is known. -/
theorem clean_cloud (k K : ℕ) (hk : 0 < k) (hK : 0 < K) :
    ∃ S : ℕ, ∀ M : ℕ, ∃ C d₀ : ℕ,
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
      d₀ ≤ D → (∀ v, D ≤ G.degree v) → (∀ v, G.degree v ≤ K*D) →
      (∀ j, 1 ≤ j → j ≤ k → LightAt G j M S D) →
      ∃ z : Cloud G k, D^(k+2) ≤ C * Fintype.card V * z.edges.card := by
  classical
  let n := k+2
  let F := (n+1)^(n+1)
  refine ⟨precision n K, fun M => ⟨loss n * F * charge k M, 2*n, ?_⟩⟩
  intro V _ _ G _ D hD hmin hmax hlight
  obtain ⟨g,P,hM,hP,hsize⟩ := clean_families G n k K M D hK hD hmin hmax hlight
  obtain ⟨c,hcol⟩ := layered_rows P (fun p hp => (hP p hp).1.2)
  let W := P.filter fun p => ∀ i, c (p i) = i
  have hW : P.card ≤ F * W.card := hcol
  obtain ⟨u,v,hend⟩ := endpoint_rows W
  let Q := W.filter fun p => p.first = u ∧ p.last = v
  let N := Fintype.card V
  have hQ : W.card ≤ (N*N)*Q.card := hend
  have rowdata (p : Row V n) (hp : p ∈ Q) :
      Row.isPath G p ∧ Clean g k p ∧ p.first = u ∧ p.last = v ∧ ∀ i, c (p i) = i := by
    obtain ⟨hw,hu,hv⟩ := mem_filter.mp hp
    obtain ⟨hp,hi⟩ := mem_filter.mp hw
    exact ⟨(hP p hp).1,(hP p hp).2,hu,hv,hi⟩
  obtain ⟨T,hT,hcomp,hpack⟩ := pack_rows hk g M hM Q u v (fun p hp => by
    obtain ⟨_,hclean,hu,hv,_⟩ := rowdata p hp
    exact ⟨hclean,hu,hv⟩)
  have hcount : N * D^n ≤ (loss n * F * charge k M) * (N*N) * T.card := calc
    _ ≤ loss n * P.card := hsize
    _ ≤ loss n * (F * W.card) := Nat.mul_le_mul_left _ hW
    _ ≤ loss n * (F * ((N*N)*Q.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ)
    _ ≤ loss n * (F * ((N*N)*(charge k M*T.card))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpack))
    _ = _ := by ac_rfl
  have hN : 0 < N := Fintype.card_pos
  have hDpos : 0 < D := by dsimp [n] at hD; omega
  have hpos := Nat.mul_pos hN (Nat.pow_pos (n := n) hDpos)
  have hn : T.Nonempty := card_pos.mp (by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hcount
    omega)
  obtain ⟨z,hz⟩ := certify_cloud G k hk u v c T hn (fun p hp => by
    obtain ⟨hw,_,hu,hv,hi⟩ := rowdata p (hT hp)
    exact ⟨hw,hu,hv,hi⟩) (fun _ hp _ hq hne => hcomp hp hq hne)
  refine ⟨z, Nat.le_of_mul_le_mul_left (c := N) ?_ hN⟩
  rw [hz]
  exact hcount.trans_eq (by dsimp only [N,n]; ac_rfl)

end Erdos571.Lift
