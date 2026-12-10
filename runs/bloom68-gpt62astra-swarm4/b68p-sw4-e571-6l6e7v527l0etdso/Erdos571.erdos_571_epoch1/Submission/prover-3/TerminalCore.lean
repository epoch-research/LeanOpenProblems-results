import Submission.BridgeContracts

/-!
# A minimum-degree core at the last step of a path family

Count paths with specified last vertex `y` and penultimate vertex `z` as weights
on a bipartite relation. A row has budget `|X| f` per neighbor; a column has
budget the number of possible walk prefixes ending at `z` per neighbor. The
latter budgets can be summed *before* applying the maximum-degree bound.
-/

namespace Erdos571.Anchor
open Finset SeqCount

namespace TerminalCore

/-- Dropping a vertex with fewer than `M` neighbors removes at most `M * b`
weight if each nonzero entry is at most `b`. -/
private theorem weight_le_of_low_degree {I : Type*} (S : Finset I) (w : I → ℕ) (b M : ℕ)
    (hb : ∀ i ∈ S, w i ≤ b) (hdeg : (S.filter fun i => 0 < w i).card < M) :
    ∑ i ∈ S, w i ≤ M * b := by
  calc
    ∑ i ∈ S, w i = ∑ i ∈ S.filter (fun i => 0 < w i), w i := by
      symm
      apply sum_subset (filter_subset ..)
      intro i hi hn
      simpa only [mem_filter, hi, true_and, not_lt, nonpos_iff_eq_zero] using hn
    _ ≤ (S.filter fun i => 0 < w i).card • b :=
      sum_le_card_nsmul _ _ _ fun i hi => hb i (mem_filter.mp hi).1
    _ ≤ M * b := Nat.mul_le_mul_right b hdeg.le

/-- Peel rows and columns independently. Restricting one copy has no effect on
membership in the other, even when the two indexing types are identical. -/
private theorem peel {I J : Type*} [DecidableEq I] [DecidableEq J]
    (w : I → J → ℕ) (a : I → ℕ) (b : J → ℕ) (M : ℕ) (S : Finset I) (T : Finset J)
    (ha : ∀ y ∈ S, ∀ z ∈ T, w y z ≤ a y) (hb : ∀ y ∈ S, ∀ z ∈ T, w y z ≤ b z)
    (h : M * ((∑ y ∈ S, a y) + ∑ z ∈ T, b z) < ∑ y ∈ S, ∑ z ∈ T, w y z) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, S'.Nonempty ∧ T'.Nonempty ∧
      (∀ y ∈ S', M ≤ (T'.filter fun z => 0 < w y z).card) ∧
      (∀ z ∈ T', M ≤ (S'.filter fun y => 0 < w y z).card) := by
  classical
  by_cases hS : ∀ y ∈ S, M ≤ (T.filter fun z => 0 < w y z).card
  · by_cases hT : ∀ z ∈ T, M ≤ (S.filter fun y => 0 < w y z).card
    · refine ⟨S, Subset.rfl, T, Subset.rfl, ?_, ?_, hS, hT⟩ <;>
        apply nonempty_iff_ne_empty.mpr <;> rintro rfl <;> simp at h
    · push Not at hT
      obtain ⟨z, hz, hdeg⟩ := hT
      have hloss := weight_le_of_low_degree S (fun y => w y z) (b z) M
        (fun y hy => hb y hy z hz) hdeg
      have hsplit : (∑ y ∈ S, ∑ u ∈ T.erase z, w y u) + (∑ y ∈ S, w y z) =
          ∑ y ∈ S, ∑ u ∈ T, w y u := by
        simp only [← sum_add_distrib, T.sum_erase_add _ hz]
      have h' : M * ((∑ y ∈ S, a y) + ∑ u ∈ T.erase z, b u) <
          ∑ y ∈ S, ∑ u ∈ T.erase z, w y u := by
        rw [← T.sum_erase_add b hz, ← hsplit, ← add_assoc, Nat.mul_add] at h
        omega
      obtain ⟨S', hS', T', hT', hr⟩ := peel w a b M S (T.erase z)
        (fun y hy u hu => ha y hy u (erase_subset _ _ hu))
        (fun y hy u hu => hb y hy u (erase_subset _ _ hu)) h'
      exact ⟨S', hS', T', hT'.trans (erase_subset _ _), hr⟩
  · push Not at hS
    obtain ⟨y, hy, hdeg⟩ := hS
    have hloss := weight_le_of_low_degree T (w y) (a y) M (ha y hy) hdeg
    have h' : M * ((∑ u ∈ S.erase y, a u) + ∑ z ∈ T, b z) <
        ∑ u ∈ S.erase y, ∑ z ∈ T, w u z := by
      rw [← S.sum_erase_add a hy, ← S.sum_erase_add (fun u => ∑ z ∈ T, w u z) hy,
        add_right_comm, Nat.mul_add] at h
      omega
    obtain ⟨S', hS', T', hT', hr⟩ := peel w a b M (S.erase y) T
      (fun u hu z hz => ha u (erase_subset _ _ hu) z hz)
      (fun u hu z hz => hb u (erase_subset _ _ hu) z hz) h'
    exact ⟨S', hS'.trans (erase_subset _ _), T', hT', hr⟩
termination_by S.card + T.card
decreasing_by
  all_goals first | grw [card_erase_lt_of_mem hz] | grw [card_erase_lt_of_mem hy]

variable {V : Type*} {k : ℕ}

/-- The fiber of the ordered pair (last vertex, penultimate vertex). -/
private def edgeFiber [DecidableEq V] (P : Finset (Seq V (k+1))) (y z : V) :=
  (P.filter (fun p => p.last = y)).filter (fun p => p (Fin.last k).castSucc = z)

private theorem mem_edgeFiber [DecidableEq V] {P : Finset (Seq V (k+1))} {y z : V}
    {p : Seq V (k+1)} : p ∈ edgeFiber P y z ↔ p ∈ P ∧ p.last = y ∧ p (Fin.last k).castSucc = z := by
  simp only [edgeFiber, mem_filter, and_assoc]

private theorem card_eq_sum_edgeFiber [Fintype V] [DecidableEq V]
    (P : Finset (Seq V (k+1))) (Y : Finset V) (hY : ∀ p ∈ P, p.last ∈ Y) :
    P.card = ∑ y ∈ Y, ∑ z : V, (edgeFiber P y z).card := by
  calc
    P.card = ∑ y ∈ Y, (P.filter (fun p => p.last = y)).card :=
      card_eq_sum_card_fiberwise (fun p hp => hY p hp)
    _ = _ := by
      apply sum_congr rfl
      intro y _
      exact card_eq_sum_card_fiberwise (f := fun p : Seq V (k+1) => p (Fin.last k).castSucc)
        (fun _ _ => mem_univ _)

/-- Fixing the start as well as the terminal edge incurs the load bound at
internal position `k`. Sum over the possible starts. -/
private theorem edgeFiber_le_load [Fintype V] [DecidableEq V] {P A : Finset (Seq V (k+1))}
    {X : Finset V} {f : ℕ} (hk : 0 < k) (hload : Load A f)
    (hP : ∀ p ∈ P, p ∈ A ∧ p.first ∈ X) (y z : V) : (edgeFiber P y z).card ≤ X.card * f := by
  calc
    (edgeFiber P y z).card = ∑ x ∈ X, ((edgeFiber P y z).filter (fun p => p.first = x)).card :=
      card_eq_sum_card_fiberwise (fun p hp => (hP p (mem_edgeFiber.mp hp).1).2)
    _ ≤ X.card * f := by
      apply sum_le_card_nsmul
      intro x _
      refine (card_le_card ?_).trans (hload x y z (Fin.last k).castSucc hk (Nat.lt_succ_self k))
      intro p hp
      obtain ⟨hpair, hx⟩ := mem_filter.mp hp
      obtain ⟨hpP, hy, hz⟩ := mem_edgeFiber.mp hpair
      -- `Load` uses classical equality, independently of the supplied `DecidableEq V`.
      rw [filter_congr_decidable A _ _, mem_filter]
      exact ⟨(hP p hpP).1, hx, hy, hz⟩

/-- Once the last vertex is fixed, taking the prefix is injective, and its
last vertex is precisely the column index `z`. -/
private theorem edgeFiber_le_prefixes [Fintype V] [DecidableEq V] {P : Finset (Seq V (k+1))}
    {G : SimpleGraph V} {X : Finset V} (hP : ∀ p ∈ P, p.Steps G ∧ p.first ∈ X) (y z : V) :
    (edgeFiber P y z).card ≤ ((walksStartingIn G k X).filter (fun q => q.last = z)).card := by
  apply card_le_card_of_injOn (fun p : Seq V (k+1) => (Fin.init p : Seq V k))
  · intro p hp
    obtain ⟨hpP, _, hz⟩ := mem_edgeFiber.mp hp
    obtain ⟨hs, hx⟩ := hP p hpP
    exact mem_filter.mpr ⟨mem_walksStartingIn.mpr ⟨fun i => hs i.castSucc, hx⟩, hz⟩
  · intro p hp q hq he
    have hl : p.last = q.last := (mem_edgeFiber.mp hp).2.1.trans (mem_edgeFiber.mp hq).2.1.symm
    calc
      p = Fin.snoc (Fin.init p) p.last := (Fin.snoc_init_self p).symm
      _ = Fin.snoc (Fin.init q) q.last := congrArg₂ (Fin.snoc (α := fun _ => V)) he hl
      _ = q := Fin.snoc_init_self q

private theorem adj_of_edgeFiber [DecidableEq V] {P : Finset (Seq V (k+1))} {G : SimpleGraph V}
    (hP : ∀ p ∈ P, p.Steps G) {y z : V} (h : 0 < (edgeFiber P y z).card) : G.Adj y z := by
  obtain ⟨p, hp⟩ := card_pos.mp h
  obtain ⟨hpP, rfl, rfl⟩ := mem_edgeFiber.mp hp
  exact (hP p hpP (Fin.last k)).symm

end TerminalCore

open TerminalCore in
/-- A sufficiently large bounded-load path family from `X` to `Y` forces a
nonempty bipartite minimum-degree-`M` core at its terminal edges. The two copies
are tracked independently: the resulting subsets need not be disjoint. -/
theorem terminalCore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {j D f : ℕ} (hj : 2 ≤ j)
    (hD : ∀ v, G.degree v ≤ D) (A : Finset (Seq V j)) (hA : A ⊆ paths G j)
    (hload : Load A f) (X Y : Finset V) (M : ℕ)
    (hlarge : M * (X.card * D^(j-1) + Y.card * X.card * f) <
      (A.filter (fun p => p.first ∈ X ∧ p.last ∈ Y)).card) :
    ∃ Y' ⊆ Y, ∃ Z' ⊆ (univ : Finset V), Y'.Nonempty ∧ Z'.Nonempty ∧
      (∀ y ∈ Y', M ≤ (Z'.filter (fun z => G.Adj y z)).card) ∧
      (∀ z ∈ Z', M ≤ (Y'.filter (fun y => G.Adj y z)).card) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let P := A.filter (fun p => p.first ∈ X ∧ p.last ∈ Y)
  let w (y z : V) := (edgeFiber P y z).card
  let b (z : V) := ((walksStartingIn G k X).filter (fun q => q.last = z)).card
  have hP (p : Seq V (k+1)) (hp : p ∈ P) : p ∈ A ∧ p.first ∈ X ∧ p.last ∈ Y := mem_filter.mp hp
  have hsteps (p : Seq V (k+1)) (hp : p ∈ P) : p.Steps G := (mem_paths.mp (hA (hP p hp).1)).1
  have hrow (y z : V) : w y z ≤ X.card * f := edgeFiber_le_load (by omega) hload
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) y z
  have hcol (y z : V) : w y z ≤ b z := edgeFiber_le_prefixes
    (fun p hp => ⟨hsteps p hp, (hP p hp).2.1⟩) y z
  have hsum : P.card = ∑ y ∈ Y, ∑ z : V, w y z := card_eq_sum_edgeFiber P Y (fun p hp => (hP p hp).2.2)
  have hprefix : (∑ z : V, b z) ≤ X.card * D^k := by
    have he : (walksStartingIn G k X).card = ∑ z : V, b z :=
      card_eq_sum_card_fiberwise (f := fun q : Seq V k => q.last) (fun _ _ => mem_univ _)
    exact he ▸ card_walksStartingIn_le G hD k X
  have hbud : (∑ _y ∈ Y, X.card * f) + ∑ z : V, b z ≤ X.card * D^k + Y.card * X.card * f := by
    rw [sum_const, Nat.nsmul_eq_mul, ← Nat.mul_assoc, add_comm]
    exact Nat.add_le_add_right hprefix _
  have hsurplus : M * ((∑ _y ∈ Y, X.card * f) + ∑ z : V, b z) < ∑ y ∈ Y, ∑ z : V, w y z := by
    rw [← hsum]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left M hbud) (by simpa only [Nat.succ_sub_one] using hlarge)
  obtain ⟨Y', hY', Z', hZ', hYn, hZn, hYZ, hZY⟩ := peel w (fun _ => X.card * f) b M Y univ
    (fun y _ z _ => hrow y z) (fun y _ z _ => hcol y z) hsurplus
  refine ⟨Y', hY', Z', hZ', hYn, hZn, ?_, ?_⟩
  · intro y hy
    exact (hYZ y hy).trans (card_le_card (monotone_filter_right _ (fun _ _ hw => adj_of_edgeFiber hsteps hw)))
  · intro z hz
    exact (hZY z hz).trans (card_le_card (monotone_filter_right _ (fun _ _ hw => adj_of_edgeFiber hsteps hw)))

end Erdos571.Anchor
