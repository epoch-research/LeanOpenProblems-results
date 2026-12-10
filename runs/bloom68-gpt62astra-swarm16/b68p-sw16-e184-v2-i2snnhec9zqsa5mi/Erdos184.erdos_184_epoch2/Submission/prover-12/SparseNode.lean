import Submission.SmallSeparator

/-! Long cycles and sparse-node shrinking: a small step in the decomposition tree. -/
namespace EGSparseNode
open SimpleGraph EGSeparator
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

/-- Properties needed of a cycle-decomposition cost predicate. -/
structure Costs (P : SimpleGraph V → ℕ → Prop) : Prop where
  bot : P ⊥ 0
  one {G : SimpleGraph V} {v} {p : G.Walk v v} : p.IsCycle → P p.toSubgraph.spanningCoe 1
  join {G H : SimpleGraph V} {a b : ℕ} : Disjoint G H → P G a → P H b → P (G ⊔ H) (a+b)

/-- Remove all cycles beyond a given length; cost is bounded by the removed edge count
 divided by that length. Works on the ambient vertex type without moving edges. -/
lemma peel (G : SimpleGraph V) (t : ℕ) {P : SimpleGraph V → ℕ → Prop} (hP : Costs P) :
    ∃ R ≤ G, ∃ F, Disjoint F R ∧ G = F ⊔ R ∧ ∃ b : ℕ,
      P F b ∧ CircLE R t ∧ b*t + R.edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  by_cases hC : CircLE G t
  · exact ⟨G,le_rfl,⊥,disjoint_bot_left,(bot_sup_eq _).symm,0,hP.bot,hC,by simp⟩
  · obtain ⟨v,p,hp,hL⟩ : ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ t < p.length := by
      simpa [CircLE,not_forall] using hC
    let K := p.toSubgraph.spanningCoe
    let T := G \ K
    have hK : K ≤ G := p.toSubgraph.spanningCoe_le
    have hKT : Disjoint K T := disjoint_sdiff_self_right
    have hKer : K.edgeFinset = p.edges.toFinset := by
      ext e
      rw [mem_edgeFinset, Subgraph.edgeSet_spanningCoe, p.mem_edges_toSubgraph, List.mem_toFinset]
    have hlen : K.edgeFinset.card = p.length := by
      rw [hKer, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
    have hcard : T.edgeFinset.card + p.length = G.edgeFinset.card := by
      dsimp [T]
      rw [edgeFinset_sdiff, Finset.card_sdiff_of_subset (edgeFinset_mono hK), ←hlen]
      exact Nat.sub_add_cancel (Finset.card_le_card (edgeFinset_mono hK))
    have ltG : T.edgeFinset.card < G.edgeFinset.card := by omega
    obtain ⟨R,hR,F,hF,hT,b,hb,hCt,hnum⟩ := peel T t hP
    have hFle : F ≤ T := hT ▸ le_sup_left
    have hKF := hKT.mono_right hFle
    have hG : K ⊔ T = G := by dsimp [T]; rw [sup_sdiff_self, sup_of_le_right hK]
    refine ⟨R,hR.trans sdiff_le,K ⊔ F,disjoint_sup_left.mpr ⟨hKT.mono_right hR,hF⟩,
      ?_,1+b,hP.join hKF (hP.one hp) hb,hCt,?_⟩
    · rw [sup_assoc, ←hT, hG]
    · have hnum' : b*t + R.edgeFinset.card ≤ T.edgeFinset.card := by
        convert! hnum using 4
      rw [Nat.add_mul, Nat.one_mul]
      omega
termination_by G.edgeFinset.card
decreasing_by convert! ltG using 4

/-- Quantitative sparse split on a finite scope. Isolated vertices of `G` need not
belong to the scope. For a graph supported on `s`, `R` minus `z` has no edges between
different returned pieces, and `F` is a graph of total decomposition cost ≤|s|/L².
The input cost constraints use no real powers, floors, inverse logs, or divisions. -/
lemma sparse_split (G : SimpleGraph V) (s : Finset V) (L : ℕ) {P : SimpleGraph V → ℕ → Prop}
    (hP : Costs P) (hL : 1 ≤ L) (hn : 128*L^2 ≤ s.card)
    (hm : 128*G.edgeFinset.card*L^4 ≤ s.card^2) :
    ∃ R ≤ G, ∃ F, Disjoint F R ∧ G = F ⊔ R ∧ ∃ b : ℕ,
       P F b ∧ b*L^2 ≤ s.card ∧ ∃ z ⊆ s,
       z.card*L^2 ≤ s.card ∧ ∃ k, Nonempty (Split R s z k) ∧ 4*k ≤ s.card := by
  classical
  let d := 32*L^2
  let t := s.card/d
  let k := s.card/4
  have hd : 0 < d := by dsimp [d]; positivity
  have htlower : s.card ≤ 2*d*t := by
    have h1 := Nat.lt_mul_div_succ s.card hd
    have h2 : 1 ≤ t := Nat.div_pos (by dsimp [d]; omega) hd
    have h3 := Nat.mul_le_mul_left d h2
    dsimp only [t] at *
    rw [Nat.mul_succ] at h1
    nlinarith only [h1,h3]
  have htupper : d*t ≤ s.card := Nat.mul_div_le _ _
  have hkupper : 4*k ≤ s.card := Nat.mul_div_le _ _
  have hk : 0 < k := Nat.div_pos (by nlinarith only [hn,hL,sq_nonneg (L-1 : ℤ)]) (by decide)
  have hklower : s.card ≤ 8*k := by
    have := Nat.lt_mul_div_succ s.card (by decide : 0<4)
    dsimp only [k] at *; omega
  obtain ⟨R,hR,F,hF,hG,b,hb,hCt,hnum⟩ := peel G t hP
  have hc : b*t ≤ G.edgeFinset.card := by omega
  have hcost : b*L^2 ≤ s.card := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < s.card)).mp
    calc
      b*L^2*s.card ≤ b*L^2*(2*d*t) := Nat.mul_le_mul_left _ htlower
      _ = 64*(b*t)*L^4 := by dsimp [d]; ring
      _ ≤ 128*G.edgeFinset.card*L^4 := by gcongr; omega
      _ ≤ s.card*s.card := by simpa [pow_two] using hm
  obtain ⟨z,hz,hzk,D⟩ := exists_split s hCt hk
  refine ⟨R,hR,F,hF,hG,b,hb,hcost,z,hz,?_,k,D,hkupper⟩
  apply (Nat.mul_le_mul_right_iff hk).mp
  calc
    z.card*L^2*k = z.card*k*L^2 := by ring
    _ ≤ s.card*(t+2)*L^2 := Nat.mul_le_mul_right _ hzk
    _ ≤ s.card*k := by
      rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left s.card
      dsimp only [d] at htupper
      nlinarith only [htupper, hn, hklower]

private lemma large_pow (j : ℕ) (hj : 32 ≤ j) : 128*(j+1)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ (n:=j)]
    nlinarith [Nat.mul_le_mul hj hj]

/-- Specialization to a reciprocal-square logarithmic local budget. -/
lemma sparse_split_log (G : SimpleGraph V) (s : Finset V) {P : SimpleGraph V → ℕ → Prop}
    (hP : Costs P) (hn : 2^32 ≤ s.card)
    (hm : G.edgeFinset.card*(s.card.log2+1)^8 ≤ s.card^2) :
    ∃ R ≤ G, ∃ F, Disjoint F R ∧ G = F ⊔ R ∧ ∃ b : ℕ,
       P F b ∧ b*(s.card.log2+1)^2 ≤ s.card ∧ ∃ z ⊆ s,
       z.card*(s.card.log2+1)^2 ≤ s.card ∧ ∃ k, Nonempty (Split R s z k) ∧ 4*k ≤ s.card := by
  have hs : 0 < s.card := lt_of_lt_of_le (by decide : 0 < 2^32) hn
  have hj : 32 ≤ s.card.log2 := (Nat.le_log2 hs.ne').mpr hn
  have h := (large_pow _ hj).trans (Nat.log2_self_le hs.ne')
  refine sparse_split G s _ hP (by omega) h ((?_ : _ ≤ G.edgeFinset.card*(s.card.log2+1)^8).trans hm)
  have h4 : 128 ≤ (s.card.log2+1)^4 := le_trans (by decide : 128 ≤ 33^4)
    (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (s.card.log2+1)^4*G.edgeFinset.card*(s.card.log2+1)^4 := by gcongr
    _ = _ := by ring

end EGSparseNode
