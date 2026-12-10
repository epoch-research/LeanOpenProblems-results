import Submission.EG.RoutingPrune

/-! # Short paths from vertex expansion

The balls are finite sets on the original labels. In blocks of `k` steps a
ball doubles, unless it has already passed half the vertices. We use Mathlib's
walk concatenation and loop erasure to return an `EG.IsPath`.
-/

namespace EG.Routing
open Finset

private def graph (W : Vs) (H : Ed) : SimpleGraph ℕ where
  Adj x y := x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ s(x,y) ∈ H
  symm := ⟨fun x y h => ⟨h.2.1,h.1,h.2.2.1.symm, by rw [Sym2.eq_swap]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

private theorem pedges_support {G : SimpleGraph ℕ} {x y : ℕ} (p : G.Walk x y) :
    pedges p.support = p.edges.toFinset := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, List.toFinset_cons, ← ih]
    cases p <;> rfl

private theorem in_graph {W : Vs} {H : Ed} {x y : ℕ} (p : (graph W H).Walk x y) :
    x ∈ W → p.support.toFinset ⊆ W ∧ p.edges.toFinset ⊆ H := by
  induction p with
  | nil => simp
  | cons h p ih =>
    intro hx
    obtain ⟨hv,he⟩ := ih h.2.1
    simpa [insert_subset_iff] using And.intro (And.intro hx hv) (And.intro h.2.2.2 he)

private theorem path_of_walk {W : Vs} {H : Ed} {x y : ℕ} (hx : x ∈ W)
    (p : (graph W H).Walk x y) : ∃ l, IsPath W H x y l ∧ l.length ≤ p.length+1 := by
  let q := p.bypass
  obtain ⟨hv,he⟩ := in_graph q hx
  refine ⟨q.support,⟨?_,?_,p.bypass_isPath.support_nodup,hv,pedges_support q ▸ he⟩,?_⟩
  · rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
  · rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
  · rw [q.length_support]; exact Nat.succ_le_succ p.length_bypass_le_length

/-- Closed balls obtained by repeatedly adjoining the external neighborhood. -/
noncomputable def ball (W : Vs) (H : Ed) (x : ℕ) : ℕ → Vs
  | 0 => {x}
  | r+1 => ball W H x r ∪ extNbr W H (ball W H x r)

private theorem ball_subset {W : Vs} {H : Ed} {x : ℕ} (hx : x ∈ W) (r : ℕ) :
    ball W H x r ⊆ W := by
  induction r with
  | zero => simpa [ball]
  | succ r ih => exact union_subset ih (fun _ h => (mem_extNbr.mp h).1)

private theorem ball_mono (W : Vs) (H : Ed) (x : ℕ) : Monotone (ball W H x) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

private theorem walk_of_mem_ball {W : Vs} {H : Ed} {x : ℕ} (hx : x ∈ W) (r : ℕ)
    {z : ℕ} (hz : z ∈ ball W H x r) : ∃ p : (graph W H).Walk x z, p.length ≤ r := by
  induction r generalizing z with
  | zero =>
    obtain rfl := mem_singleton.mp hz
    exact ⟨.nil, le_rfl⟩
  | succ r ih =>
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨p,hp⟩ := ih hz
      exact ⟨p,Nat.le_succ_of_le hp⟩
    · obtain ⟨hzW,hnot,u,hu,he⟩ := mem_extNbr.mp hz
      obtain ⟨p,hp⟩ := ih hu
      have hadj : (graph W H).Adj u z := ⟨ball_subset hx r hu,hzW,fun h => hnot (h ▸ hu),he⟩
      exact ⟨p.concat hadj, by simpa using Nat.succ_le_succ hp⟩

/-- Integer block-doubling estimate for a monotone ball-size sequence. -/
private theorem growth {a : ℕ → ℕ} {k m n : ℕ} (hk : 0 < k) (hm : m ≤ n)
    (hmono : Monotone a) (hstart : 1 ≤ a 0) (hsize : ∀ r, a r ≤ m)
    (hstep : ∀ r, 2*a r ≤ m → k*a r + a r ≤ k*a (r+1)) :
    m < 2*a (k*lg n) := by
  by_contra! hsmall
  have hshort {r : ℕ} (hr : r ≤ k*lg n) : 2*a r ≤ m :=
    (Nat.mul_le_mul_left _ (hmono hr)).trans hsmall
  have hblock (r : ℕ) (hr : r+k ≤ k*lg n) : 2*a r ≤ a (r+k) := by
    have hsum (j : ℕ) (hj : j ≤ k) : k*a r + j*a r ≤ k*a (r+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hs := hstep (r+j) (hshort (by omega))
        have hi := ih (by omega)
        have ha := hmono (Nat.le_add_right r j)
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact (Nat.add_le_add hi ha).trans hs
    apply Nat.le_of_mul_le_mul_left _ hk
    simpa [two_mul,Nat.mul_add] using hsum k le_rfl
  have hexp (j : ℕ) (hj : j ≤ lg n) : 2^j ≤ a (k*j) := by
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
      have hs := hblock (k*j) (by simpa [Nat.mul_succ] using Nat.mul_le_mul_left k hj)
      rw [Nat.mul_succ, pow_succ, Nat.mul_comm (2^j)]
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans hs
  have hlarge := ((hexp (lg n) le_rfl).trans (hsize _)).trans hm
  exact (Nat.not_le_of_lt (Nat.lt_log2_self (n := n))) hlarge

/-- Once the radius is `k * lg n`, a ball occupies strictly more than half. -/
theorem ball_large {W : Vs} {H : Ed} {k n x : ℕ} (hx : x ∈ W) (hex : Expands W H k)
    (hk : 0 < k) (hn : W.card ≤ n) : W.card < 2*(ball W H x (k*lg n)).card := by
  let B := ball W H x
  have hmono : Monotone (fun i => (B i).card) := fun _ _ hij => card_le_card (ball_mono W H x hij)
  have hbase : 1 ≤ (B 0).card := by simp [B,ball]
  apply growth hk hn hmono hbase (fun r => card_le_card (ball_subset hx r))
  intro r hsmall
  have hxpos := hbase.trans (hmono (Nat.zero_le r))
  have hs := hex (B r) (ball_subset hx r) hxpos hsmall
  have hd : Disjoint (B r) (extNbr W H (B r)) :=
    disjoint_left.mpr fun _ h hz => (mem_extNbr.mp hz).2.1 h
  change k*(B r).card + (B r).card ≤ k*((B r) ∪ extNbr W H (B r)).card
  rw [card_union_of_disjoint hd, Nat.mul_add]; exact Nat.add_le_add_left hs _

/-- Expansion gives a simple path of at most `2*k*lg n` edges, also for equal ends. -/
theorem short_path {W : Vs} {H : Ed} {k n x y : ℕ} (hex : Expands W H k)
    (hk : 0 < k) (hn : W.card ≤ n) (hx : x ∈ W) (hy : y ∈ W) :
    ∃ l, IsPath W H x y l ∧ l.length ≤ 2*k*lg n + 1 := by
  let r := k*lg n
  have hmeet : ¬ Disjoint (ball W H x r) (ball W H y r) := by
    intro hd
    have hs := card_le_card (union_subset (ball_subset (H := H) hx r) (ball_subset (H := H) hy r))
    rw [card_union_of_disjoint hd] at hs
    have hx' := ball_large hx hex hk hn
    have hy' := ball_large hy hex hk hn
    dsimp [r] at hs; omega
  obtain ⟨z,hzx,hzy⟩ := not_disjoint_iff.mp hmeet
  obtain ⟨p,hp⟩ := walk_of_mem_ball hx r hzx
  obtain ⟨q,hq⟩ := walk_of_mem_ball hy r hzy
  obtain ⟨l,hl,hlen⟩ := path_of_walk hx (p.append q.reverse)
  refine ⟨l,hl,?_⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hlen
  dsimp [r] at hp hq
  rw [Nat.mul_assoc, two_mul]; omega

end EG.Routing
