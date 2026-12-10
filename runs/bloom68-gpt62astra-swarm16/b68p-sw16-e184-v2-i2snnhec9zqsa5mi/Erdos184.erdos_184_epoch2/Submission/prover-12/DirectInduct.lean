import Submission.SparseNode
import Submission.OverlapChunk
import Submission.Greedy
import Submission.Transport
import Submission.Overlap

/-! # Local dense contraction is sufficient for the full decomposition conjecture
The complementary (sparse) step is implemented by deleting long cycles and then
partitioning into smaller edge-disjoint graphs whose vertex scopes can overlap a bit. -/

namespace EGDirect
open SimpleGraph EGCyclePacking EGOverlap
open scoped Classical
universe u

private lemma logroom' (j : ℕ) (hj : 64 ≤ j) : 4096*(j+1)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide +kernel
  | succ j hj ih =>
    rw [pow_succ (a:=2) (n:=j)]
    nlinarith only [ih,Nat.mul_le_mul hj hj, Nat.mul_le_mul hj (show (64:ℕ) ≤ j from hj)]

lemma logroom {n : ℕ} (hn : 2^64 ≤ n) : 4096*(n.log2+1)^2 ≤ n ∧ 65 ≤ n.log2+1 := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2^64) hn).ne'
  have hj : 64 ≤ n.log2 := (Nat.le_log2 hn0).mpr hn
  exact ⟨(logroom' _ hj).trans (Nat.log2_self_le hn0),by omega⟩

/-- Sizes and costs of a sparse partition with threshold `n/(256L²)` and chunk size `n/8`. -/
private theorem chunk_numbers {n L m b : ℕ} (hL : 65 ≤ L) (hroom : 4096*L^2 ≤ n)
    (hm : m*L^8 ≤ n^2) (hb : b*(n/(256*L^2)) ≤ m) :
    0 < n/8 ∧ 2*(2*(n/8)+(n/(256*L^2)+2)) ≤ n ∧
    (2*((n/(n/8))*(n/(256*L^2)+2))+b)*L^2 ≤ n := by
  let d := 256*L^2
  let c := n/d
  let k := n/8
  have hd : 0 < d := by dsimp [d]; positivity
  have hl : 1 ≤ L^2 := Nat.one_le_pow _ _ (by omega)
  have hn0 : 4096 ≤ n := by omega
  have hk : 0<k := Nat.div_pos (by omega) (by decide)
  have hk8 : 8*k ≤ n := Nat.mul_div_le _ _
  have hnk : n/(n/8) ≤ 16 := by
    change n / k ≤ 16
    apply (Nat.div_le_iff_le_mul_add_pred hk).mpr
    dsimp only [k]; omega
  have hc : 0 < c := Nat.div_pos (by dsimp [d]; omega) hd
  have hdc : d*c ≤ n := Nat.mul_div_le _ _
  have hcs : n ≤ 2*d*c := by
    have hh := Nat.lt_mul_div_succ n hd
    have hh' := Nat.mul_le_mul_left d hc
    dsimp only [c]; dsimp only [c] at hh'; rw [Nat.mul_succ] at hh
    rw [show 2*d*(n/d)=d*(n/d)+d*(n/d) by ring]
    omega
  have hc8 : 8*c ≤ n := (Nat.mul_le_mul_right c (by dsimp [d]; omega : 8 ≤ d)).trans hdc
  have hL4 : 2048 ≤ L^4 := le_trans (by decide : 2048≤(65:ℕ)^4) (Nat.pow_le_pow_left hL 4)
  have aux : 4*b*L^2 ≤ n := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0<n)).mp
    calc
      _ ≤ 4*b*L^2*(2*d*c) := Nat.mul_le_mul_left _ hcs
      _ = 2048*(b*c)*L^4 := by dsimp [d]; ring
      _ ≤ L^4*m*L^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hL4 hb)
      _ = m*L^8 := by ring
      _ ≤ n*n := by simpa [sq] using hm
  change d*c ≤ n at hdc
  have hz : 4*(2*(n/(n/8))*(c+2))*L^2 ≤ 3*n := calc
    _ ≤ 4*(2*16*(c+2))*L^2 := by gcongr
    _ = 128*L^2*c + 256*L^2 := by ring
    _ ≤ 3*n := by dsimp [d] at hdc; nlinarith only [hdc,hroom]
  refine ⟨hk,?_,?_⟩
  · change 2*(2*k+(c+2))≤n; omega
  · change (2*((n/(n/8))*(c+2))+b)*L^2 ≤ n
    nlinarith only [hz,aux]

/-- The strong induction callback on arbitrary strictly smaller supported vertex types. -/
def Smaller (C n : ℕ) : Prop := ∀ {W : Type u} [Fintype W] (Q : SimpleGraph W),
  Fintype.card W < n → Bounded Q (allowance C (Fintype.card W))

/-- Dense hypothesis in the form consumed by host extraction. -/
def Dense {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (Fintype.card V)^2 ≤ ((Fintype.card V).log2+1)^8 * (Rel.interedges G.Adj Finset.univ Finset.univ).card

lemma sparse_step {V : Type u} [Fintype V] (G : SimpleGraph V) {C : ℕ} (hC : 1 ≤ C)
    (hn : 2^64 ≤ Fintype.card V) (hsp : ¬ Dense G) (ih : Smaller.{u} C (Fintype.card V)) :
    Bounded G (allowance C (Fintype.card V)) := by
  classical
  let n := Fintype.card V
  let L := n.log2+1
  let k := n/8
  let c := n/(256*L^2)
  let s : Finset V := Finset.univ
  have hs : s.card = n := Finset.card_univ
  have hedges : (Rel.interedges G.Adj s s).card = 2*G.edgeFinset.card := by
    rw [G.two_mul_card_edgeFinset]
    simp [Rel.interedges,s]
  have hm : G.edgeFinset.card*L^8 ≤ n^2 := by
    change ¬n^2 ≤ L^8 * (Rel.interedges G.Adj s s).card at hsp
    rw [hedges] at hsp
    nlinarith only [hsp]
  let CP : EGSparseNode.Costs (Bounded (V:=V)) := {
    bot := by
      let Bot : SimpleGraph V := ⊥
      have hBot : Bounded Bot Bot.edgeFinset.card := exists_edge_decomp _
      exact hBot.mono (by simp [Bot])
    join := fun hd hG hH ↦ hG.sup hd hH
    one := fun hp ↦ EGGreedy.bounded_piece _ (cycle_good hp) }
  obtain ⟨R,hR,F,hFR,rfl',b,hb,hcirc,hnum⟩ := EGSparseNode.peel G c CP
  have hroom := logroom hn
  obtain ⟨hk,hhalf,hpay⟩ := chunk_numbers hroom.2 hroom.1 hm (show b*c ≤ _ by omega)
  change 0 < k at hk
  change 2*(2*k+(c+2)) ≤ n at hhalf
  have hn4 : 4 ≤ n := le_trans (by decide : 4≤2^64) hn
  have hsup : R.support ⊆ (s : Set V) := by simp [s]
  have hchunks : EGOverlapChunk.HasChunks R s k (c+2) :=
    fun _ _ hT ↦ EGSeparator.exists_chunk hcirc hk hT
  obtain ⟨r,sz,_,hsz,hsm,hr⟩ := EGOverlapChunk.assemble_chunks R s hk hsup hchunks
    (⟨CP.bot, @CP.join⟩ : EGOverlapChunk.CostRules (Bounded (V:=V))) (allowance C)
    (fun H u _ _ hsu hu ↦ Bounded.of_induce_of_support_subset u hsu (by
      have hh := ih (H.induce u) (by simp; omega)
      convert! hh using 1
      congr 1
      first | exact Subsingleton.elim _ _ | simp))
  rw [hs] at hsm
  have hbudget := EGOverlap.splitting (s:=n) (C:=C) (extra:=(n/k)*(c+2)) (paid:=b)
    Finset.univ sz hn4 hC hsm (fun i _ ↦ by have := hsz i; omega) hpay
  exact rfl' ▸ ((hb.sup hFR hr).mono hbudget)

/-- A local dense contraction hypothesis, ready to call with a strong induction bound. -/
def DenseStep (K N : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) {C : ℕ},
    2*K ≤ C → 1 ≤ C → N ≤ Fintype.card V → Dense G → Smaller.{u} C (Fintype.card V) →
      Bounded G (allowance C (Fintype.card V))

/-- The only remaining case is a single sufficiently large, relatively dense graph. -/
theorem bounded_of_dense_step {K N : ℕ} (h : DenseStep.{u} K N) :
    ∃ D : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Bounded G (D * Fintype.card V) := by
  classical
  let C := 2^64+N+2*K+1
  have hC : 1 ≤ C := by dsimp [C]; omega
  have aux {n : ℕ} : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      Bounded G (allowance C n) := by
    induction n using Nat.strong_induction_on with | h n ih =>
    intro V _ G hcard
    have hsmall : Smaller.{u} C (Fintype.card V) := by
      intro W _ Q hw; exact ih _ (hw.trans_le hcard.le) Q rfl
    by_cases hcn : n ≤ C
    · have hE := G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)
      rw [hcard, sq] at hE
      exact (show Bounded G G.edgeFinset.card from exists_edge_decomp G).mono
        ((hE.trans (Nat.mul_le_mul_right n hcn)).trans (linear_le C n))
    · rw [←hcard]
      by_cases hd : Dense G
      · exact h G (by dsimp [C]; omega) hC (by dsimp [C] at hcn; omega) hd hsmall
      · exact sparse_step G hC (by dsimp [C] at hcn; omega) hd hsmall
  exact ⟨2*C, fun G ↦ (aux G rfl).mono (allowance_le_linear C _)⟩

open Filter in
/-- Interface with the statement of Erdős problem 184. -/
theorem erdos184_of_dense_step {K N : ℕ} (h : DenseStep.{u} K N) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, CE H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨D,hD⟩ := bounded_of_dense_step h
  exact erdos184_of_even D (fun G _ ↦ hD G)

end EGDirect
