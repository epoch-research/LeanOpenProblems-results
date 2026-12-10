import FormalConjecturesUtil

/-! Truncating walks into a finite union of balls: deleting only edges with both
endpoints among the centers cannot shrink the neighborhood. -/

open SimpleGraph

namespace Erdos74.Disproof

universe u
variable {V : Type u}

def walkBall (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {x | ∃ z ∈ S, ∃ p : G.Walk z x, p.length ≤ r}

lemma subset_walkBall (G : SimpleGraph V) (S : Set V) (r : ℕ) : S ⊆ walkBall G S r :=
  fun x hx => ⟨x, hx, Walk.nil, Nat.zero_le r⟩

lemma walkBall_mono (G : SimpleGraph V) {S T : Set V} {r q : ℕ}
    (hS : S ⊆ T) (hr : r ≤ q) : walkBall G S r ⊆ walkBall G T q := by
  rintro x ⟨z, hz, p, hp⟩
  exact ⟨z, hS hz, p, hp.trans hr⟩

lemma walkBall_step (G : SimpleGraph V) {S T : Set V} {r : ℕ} (hS : S ⊆ T) {x y : V}
    (hx : x ∈ walkBall G S r) (hxy : G.Adj x y) : y ∈ walkBall G T (r+1) := by
  obtain ⟨z, hz, p, hp⟩ := hx
  exact ⟨z, hS hz, p.concat hxy, by simpa using Nat.add_le_add_right hp 1⟩

private lemma truncate_from (G : SimpleGraph V) {S : Set V} (E : Set (Sym2 V))
    (he : ∀ {a b : V}, s(a,b) ∈ E → a ∈ S) {x z : V}
    (p : G.Walk x z) (hz : z ∈ S) :
    ∃ a ∈ S, ∃ q : (G.deleteEdges E).Walk x a, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, hz, Walk.nil, le_rfl⟩
  | @cons x y z h p ih =>
    by_cases hE : s(x,y) ∈ E
    · exact ⟨x, he hE, Walk.nil, Nat.zero_le _⟩
    · obtain ⟨a, ha, q, hq⟩ := ih hz
      exact ⟨a, ha, Walk.cons (deleteEdges_adj.mpr ⟨h, hE⟩) q, by simpa using hq⟩

lemma walkBall_transfer (G : SimpleGraph V) {S : Set V} {r : ℕ} (E : Set (Sym2 V))
    (he : ∀ {a b : V}, s(a,b) ∈ E → a ∈ S) : walkBall G S r ⊆ walkBall (G.deleteEdges E) S r := by
  rintro x ⟨z, hz, p, hp⟩
  obtain ⟨a, ha, q, hq⟩ := truncate_from G E he p.reverse hz
  exact ⟨a, ha, q.reverse, by simpa using hq.trans (p.length_reverse.le.trans hp)⟩

end Erdos74.Disproof

namespace E74Work
export Erdos74.Disproof (walkBall subset_walkBall walkBall_mono walkBall_step walkBall_transfer)
end E74Work
