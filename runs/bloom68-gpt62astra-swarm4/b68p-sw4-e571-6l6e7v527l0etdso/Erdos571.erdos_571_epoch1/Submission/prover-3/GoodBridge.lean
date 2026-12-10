import Submission.PruneBridge
import Submission.RichAssembly
import Submission.TerminalCore
import Submission.EndpointScan

/-!
# An anchored subdivision transfer for paths of all lengths

Two alternatives govern path counting in an almost regular graph. If path
fibers (with endpoints fixed) are sufficiently large on many paths, an
anchored complete system of routes embeds. Otherwise pruning leaves enough
paths with bounded loads at each position. This file proves the first
alternative via an endpoint scan, peeling, and greedy disjoint routing, then
applies the pruning argument.
-/
namespace Erdos571.Anchor
open Finset SeqCount EndpointScan
open scoped Classical

private theorem richPairMass {V : Type*} [DecidableEq V] {j : ℕ}
    (A : Finset (Seq V j)) (c : ℕ) (X Y : Finset V) :
    (c+1) * ((X ×ˢ Y).filter fun b => Rich A c b.1 b.2).card ≤
      (A.filter fun p => p.first ∈ X ∧ p.last ∈ Y).card := by
  let ends (p : Seq V j) := (p.first, p.last)
  let B := (X ×ˢ Y).filter fun b => Rich A c b.1 b.2
  calc
    (c+1) * B.card = ∑ _ ∈ B, (c+1) := by simp [mul_comm]
    _ ≤ ∑ b ∈ B, (A.filter fun p => ends p = b).card := by
      apply sum_le_sum
      intro b hb
      have hr : Rich A c b.1 b.2 := (mem_filter.mp hb).2
      refine (Nat.succ_le_of_lt hr).trans (card_le_card ?_)
      intro p hp
      rw [filter_congr_decidable A _ _, mem_filter] at hp
      exact mem_filter.mpr ⟨hp.1, Prod.ext hp.2.1 hp.2.2⟩
    _ = (A.filter fun p => ends p ∈ B).card := sum_card_fiberwise_eq_card_filter A B ends
    _ ≤ _ := by
      apply card_le_card
      intro p hp
      obtain ⟨hpA, hb⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpA, mem_product.mp (mem_filter.mp hb).1⟩

private theorem avoid_from_load {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j f c : ℕ} {A : Finset (Seq V j)} (hA : A ⊆ paths G j)
    (hl : Load A f) {x y : V} (hr : Rich A c x y) (S : Finset V)
    (hS : (j+1)*S.card*f ≤ c) :
    ∃ p : Seq V j, p.Steps G ∧ Function.Injective p ∧ p.first = x ∧ p.last = y ∧ Disjoint p.Ints S := by
  let F := A.filter (fun p => p.first = x ∧ p.last = y)
  let I := (univ : Finset (Fin (j+1))).filter (fun i => 0 < i.val ∧ i.val < j)
  let hit := fun (e : Fin (j+1) × V) => A.filter (fun p => p.first = x ∧ p.last = y ∧ p e.1 = e.2)
  let bad := (I ×ˢ S).biUnion hit
  have hbad : bad.card ≤ c := calc
    bad.card ≤ ∑ e ∈ I ×ˢ S, (hit e).card := card_biUnion_le
    _ ≤ (I ×ˢ S).card * f := by
      apply sum_le_card_nsmul
      intro e he
      have hi := (mem_filter.mp (mem_product.mp he).1).2
      have hload := hl x y e.2 e.1 hi.1 hi.2
      rw [filter_congr_decidable A _ _] at hload
      exact hload
    _ = I.card*S.card*f := by rw [card_product]
    _ ≤ (j+1)*S.card*f := by
      gcongr; exact (card_filter_le ..).trans_eq (card_fin _)
    _ ≤ c := hS
  have hcf : c < F.card := by
    unfold Rich at hr
    rw [filter_congr_decidable A _ _] at hr
    exact hr
  have hn : ¬ F ⊆ bad := fun h => (Nat.not_lt_of_ge ((card_le_card h).trans hbad)) hcf
  obtain ⟨p,hp,havoid⟩ := not_subset.mp hn
  have hp' := mem_filter.mp hp
  refine ⟨p,(mem_paths.mp (hA hp'.1)).1,(mem_paths.mp (hA hp'.1)).2,hp'.2.1,hp'.2.2,?_⟩
  rw [disjoint_left]
  intro z hz hzS
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact havoid (mem_biUnion.mpr ⟨(i,p i), mem_product.mpr ⟨by convert hi, hzS⟩,
    mem_filter.mpr ⟨hp'.1,hp'.2.1,hp'.2.2,rfl⟩⟩)

/-- Bound endpoint overflow when an anchored system does not embed. -/
theorem heavyBP (L s t K j : ℕ) (hs : 0 < s) (ht : 0 < t) (hj : 2 ≤ j) (hjL : j ≤ L) :
    HeavyBP L s t K j := by
  intro Q f
  obtain ⟨H,U,hH,hU,scan⟩ := endpointScan j Q f K hj
  obtain ⟨M,W,assembly⟩ := richAssembly j L s t H hj hjL hs ht hH
  let T := M * ((f+1)*K^j) * U
  let c := T + (j+1)*W*f + M + 1
  refine ⟨c,by dsimp [c]; omega,?_⟩
  intro V _ _ G _ d hd hdeg A hA hl
  by_cases good : Q*(overflow A c).card ≤ Fintype.card V * d^j
  · exact Or.inr good
  left
  obtain ⟨w,Y,hXlo,hXhi,hY,hrow,hpairs⟩ := scan G c d hdeg A hA hl (lt_of_not_ge good)
  let X := G.neighborFinset w
  let B := (X ×ˢ Y).filter (fun b => Rich A c b.1 b.2)
  have hd0 : 0 < d := by dsimp [c] at hd; omega
  have hbpos : 0 < B.card := by
    by_contra! h
    have hz : B.card = 0 := Nat.eq_zero_of_le_zero h
    change d^j ≤ U*B.card at hpairs
    rw [hz,mul_zero] at hpairs
    exact (Nat.not_lt_of_ge hpairs) (pow_pos hd0 _)
  have hprod : (K*d)*(K*d)^(j-1) = K^j * d^j := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1≤j), mul_pow]
  have hlarge : M * (X.card*(K*d)^(j-1) + Y.card*X.card*f) <
      (A.filter (fun p => p.first ∈ X ∧ p.last ∈ Y)).card := calc
    _ ≤ M * ((K*d)*(K*d)^(j-1) + (K*d)^(j-1)*(K*d)*f) := by
      gcongr
    _ = (M*((f+1)*K^j))*d^j := by
      rw [mul_comm ((K*d)^(j-1)) (K*d), hprod]; ring
    _ ≤ (M*((f+1)*K^j))*(U*B.card) := Nat.mul_le_mul_left _ hpairs
    _ = T*B.card := by simp only [T,mul_assoc]
    _ < (c+1)*B.card := Nat.mul_lt_mul_of_pos_right (by dsimp[c]; omega) hbpos
    _ ≤ _ := richPairMass A c X Y
  obtain ⟨Y',hsub,Z',-,hneY,hneZ,hdegY,hdegZ⟩ := terminalCore G hj (fun v => (hdeg v).2) A hA hl X Y M hlarge
  refine assembly G w X Y' Z' G.Adj (Rich A c) (fun _ hx => (G.mem_neighborFinset w _).mp hx)
    ((show M ≤ c by dsimp [c]; omega).trans (hd.trans hXlo)) hneY hneZ (fun _ _ _ _ h => h) ?_ ?_
    (fun y hy => hrow y (hsub hy)) ?_
  · intro y hy
    rw [filter_congr_decidable Z' _ _]
    exact hdegY y hy
  · intro z hz
    rw [filter_congr_decidable Y' _ _]
    exact hdegZ z hz
  · intro x _ y _ hr _ S hS
    apply avoid_from_load hA hl hr
    calc (j+1)*S.card*f ≤ (j+1)*W*f := by gcongr
         _ ≤ c := by dsimp[c]; omega

/-- In a regular graph there is an anchored complete system, or else a large
family of low-conflict routes between two anchored neighborhoods. -/
theorem goodBridge (L s t K : ℕ) (hL : 1 ≤ L) (hs : 0<s) (ht : 0<t) (hK : 0<K) :
    GoodBridge L s t K :=
  goodBridge_of_heavy L s t K hL hs ht hK (fun j hj hjL => heavyBP L s t K j hs ht hj hjL)

end Erdos571.Anchor
