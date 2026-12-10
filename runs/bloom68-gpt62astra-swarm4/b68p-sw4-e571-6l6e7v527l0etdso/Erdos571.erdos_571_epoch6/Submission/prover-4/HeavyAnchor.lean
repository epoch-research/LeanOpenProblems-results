import Submission.ApexPaths

/-! # Anchoring a dense relation of rich endpoints at a second vertex -/

namespace Erdos571.Heavy

open Erdos571.ApexPaths SimpleGraph Finset

/-- All endpoints of `n` steps from `v` fit in a set of size at most `Δ ^ n`. -/
private lemma endpoint_cover {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hd : ∀ u, G.degree u ≤ Δ) (v : V) (n : ℕ) :
    ∃ Y : Finset V, #Y ≤ Δ ^ n ∧ ∀ p : Seq V n, p 0 = v →
      (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) → p (Fin.last n) ∈ Y := by
  classical
  induction n with
  | zero => exact ⟨{v}, by simp, fun _ hp _ => mem_singleton.mpr hp⟩
  | succ n ih =>
    obtain ⟨S, hS, hreach⟩ := ih
    refine ⟨S.biUnion (fun u => G.neighborFinset u), ?_, ?_⟩
    · calc
        _ ≤ #S * Δ := card_biUnion_le_card_mul _ _ _ fun u _ => hd u
        _ ≤ Δ ^ n * Δ := Nat.mul_le_mul_right _ hS
        _ = _ := (pow_succ Δ n).symm
    · intro p hp hadj
      exact mem_biUnion.mpr ⟨p (Fin.last n).castSucc,
        hreach (fun i => p i.castSucc) hp (fun i => hadj i.castSucc),
        (G.mem_neighborFinset _ _).mpr (hadj (Fin.last n))⟩

open scoped Classical in
/-- A vertex shared by many paths in the second position anchors many distinct rich pairs:
heads are neighbors of the anchor, and tails lie within `h - 1` steps of it. -/
theorem anchored {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {h K C F R d : ℕ} (hh : 2 ≤ h) (hd : ∀ v, G.degree v ≤ K*d)
    (P : Finset (Seq V h)) (hv : ∀ p ∈ P, MapPath G h p)
    (hr : ∀ p ∈ P, Rich G h R (p 0) (p (Fin.last h)))
    (ht : ∀ x v y, tripleCount P (by omega) x v y ≤ F)
    (hc : Fintype.card V * d^h < C * P.card) :
    ∃ v : V, ∃ X Y : Finset V, (∀ x ∈ X, G.Adj v x) ∧ #X ≤ K*d ∧
      #Y ≤ K^(h-1)*d^(h-1) ∧ d^h ≤ (C*F)*#(Rel.interedges (Rich G h R) X Y) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  let second (p : Seq V (n+1)) := p (0 : Fin (n+1)).succ
  -- Give each path weight C, so the pigeonhole inequality uses no division.
  obtain ⟨v, _, hlarge⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (s := P) (w := fun _ => C) (b := d ^ (n+1)) (fun p _ => mem_univ (second p))
    (by simpa [Nat.mul_comm] using hc)
  let Q := P.filter fun p => second p = v
  obtain ⟨Y, hY, hreach⟩ := endpoint_cover G hd v n
  let X := G.neighborFinset v
  let E := Rel.interedges (Rich G (n+1) R) X Y
  let fiber (e : V × V) := P.filter fun p =>
    p 0 = e.1 ∧ second p = v ∧ p (Fin.last (n+1)) = e.2
  have hcover : Q ⊆ E.biUnion fiber := by
    intro p hp
    obtain ⟨hpP, hpv⟩ := mem_filter.mp hp
    have hx : p 0 ∈ X := (G.mem_neighborFinset _ _).mpr (hpv ▸ ((hv p hpP).2 0).symm)
    have hy := hreach (fun i => p i.succ) hpv (fun i => (hv p hpP).2 i.succ)
    exact mem_biUnion.mpr ⟨(p 0, p (Fin.last (n+1))),
      Rel.mk_mem_interedges_iff.mpr ⟨hx, hy, hr p hpP⟩, mem_filter.mpr ⟨hpP, rfl, hpv, rfl⟩⟩
  have hcount : #Q ≤ #E * F := (card_le_card hcover).trans
    (card_biUnion_le_card_mul _ _ _ fun e _ => ht e.1 v e.2)
  refine ⟨v, X, Y, fun x hx => (G.mem_neighborFinset v x).mp hx, hd v, ?_, ?_⟩
  · simpa [mul_pow] using hY
  · calc
      d ^ (n+1) ≤ C * #Q := by simpa [Q, Nat.mul_comm] using hlarge.le
      _ ≤ C * (#E * F) := Nat.mul_le_mul_left C hcount
      _ = (C * F) * #E := by ac_rfl

end Erdos571.Heavy
