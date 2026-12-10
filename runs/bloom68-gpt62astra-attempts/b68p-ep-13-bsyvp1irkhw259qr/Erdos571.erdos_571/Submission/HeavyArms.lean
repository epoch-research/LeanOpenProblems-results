import Submission.HeavyPath

/-! Propagate dense neighborhoods of links through the last-edge graph. This
encodes the descending arms without fixing their vertices before the poles:
each step keeps more choices than can be forbidden by all the other arms. -/
namespace T571.HeavyAux
open Finset SimpleGraph
open scoped Classical
variable {X : Type} {G : SimpleGraph X}

structure HighPair (G : SimpleGraph X) (L : ℕ) (a b : Finset X) : Prop where
  left_nonempty : a.Nonempty
  right_nonempty : b.Nonempty
  left_deg : ∀ x ∈ a, L < (row b G.Adj x).card
  right_deg : ∀ y ∈ b, L < (row a G.Adj y).card

theorem HighPair.flip {L : ℕ} {a b : Finset X} (H : HighPair G L a b) : HighPair G L b a :=
  ⟨H.right_nonempty,H.left_nonempty,H.right_deg,H.left_deg⟩

/-- One layer of arms: averaging from eligible tips gives many left poles
having a large supply of eligible neighbors of the new endpoint. -/
theorem extend_one (S a b : Finset X) {L C k M : ℕ} (H : HighPair G L a b)
    (hd : ∀ z ∈ b, S.card ≤ C*(col S (Link G k (M+1)) z).card) (hL : (2*C)*(M+1) ≤ L) :
    ∀ y ∈ a, S.card ≤ (2*C)*(col S (Link G (k+1) M) y).card := by
  classical
  intro y hy
  let N := row b G.Adj y
  let R := Link G k (M+1)
  let w (x : X) := (row N R x).card
  have hN : L < N.card := H.left_deg y hy
  have he : N.card*S.card ≤ C*∑ x ∈ S, w x := calc
    _ ≤ ∑ z ∈ N, C*(col S R z).card := N.card_nsmul_le_sum _ _ (fun z hz ↦ hd z (mem_filter.mp hz).1)
    _ = C*mass S N R := (mul_sum ..).symm
    _ = _ := by rw [mass_rows]
  have hh := retain S w (Nat.zero_lt_of_lt hN) le_rfl (fun x _ ↦ card_filter_le ..) he
  apply hh.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro x hx
  obtain ⟨hxS,hx'⟩ := mem_filter.mp hx
  apply mem_filter.mpr ⟨hxS,?_⟩
  intro hxy Z hZ
  have hw : M+1 < w x := Nat.lt_of_mul_lt_mul_left ((hL.trans_lt hN).trans_le hx')
  have hZ' : (insert x Z).card < (row N R x).card := (card_insert_le ..).trans_lt ((Nat.add_le_add_right hZ 1).trans_lt hw)
  obtain ⟨z,hzN,hzf⟩ := exists_mem_notMem_of_card_lt_card hZ'
  obtain ⟨hz,hl⟩ := mem_filter.mp hzN
  have hxz : x ≠ z := fun he ↦ hzf (he ▸ mem_insert_self ..)
  obtain ⟨p,hp⟩ := hl hxz (insert y Z) ((card_insert_le ..).trans (by omega))
  exact ⟨_,hp.snoc hxy (fun h ↦ hzf (mem_insert_of_mem h)) (mem_filter.mp hz).2.symm⟩

/-- Alternate shores until the links have the full requested length. -/
theorem extend_layers (S a b : Finset X) (j C L M h : ℕ) (H : HighPair G L a b)
    (hd : ∀ y ∈ b, S.card ≤ C*(col S (Link G j (M+h)) y).card)
    (hL : (2^h*C)*(M+h+2) ≤ L) :
    ∃ U V : Finset X, HighPair G L U V ∧
      ∀ y ∈ V, S.card ≤ (2^h*C)*(col S (Link G (j+h) M) y).card := by
  induction h generalizing M with
  | zero => exact ⟨a,b,H,by simpa using hd⟩
  | succ h ih =>
    have he : M+1+h = M+(h+1) := by omega
    have hm : (2^h*C)*((M+1)+h+2) ≤ L := by
      rw [he]
      apply le_trans _ hL
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨U,V,H',hd'⟩ := ih (M+1) (by simpa only [he] using hd) hm
    have hscale : 2*(2^h*C) = 2^(h+1)*C := by rw [pow_succ]; ring
    refine ⟨V,U,H'.flip,?_⟩
    rw [← hscale]
    exact extend_one S U V H' hd' (by rw [hscale]; exact (Nat.mul_le_mul_left _ (by omega)).trans hL)

end T571.HeavyAux
