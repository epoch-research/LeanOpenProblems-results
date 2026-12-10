import Submission.ReserveSparse

/-!
# A uniform linear partition bill for grid-free graphs

At circumference `≤ 4*b^h`, division and KST give density at most `K*b^(h-1)`.
Descending from scale `2*b` to `b` costs at most `K*2^(h-1)*n / b` long
cycles. The induction `stage` sums these geometric charges in natural numbers,
by retaining the slack at the current dyadic scale. No theorem about the
cycle decomposition cost of general graphs is assumed.
-/

namespace EG.Reserve

open Thin

private def K (h : ℕ) := 4*h*32^(h-1)

/-- Absolute integer bill coefficient at excluded-grid size `h`. -/
def billConstant (h : ℕ) : ℕ := K h + 2*K h*2^(h-1)

theorem billConstant_eq (h : ℕ) :
    billConstant h = (4*h*32^(h-1)) * (1 + 2*2^(h-1)) := by
  unfold billConstant K; ring

theorem billConstant_pos {h : ℕ} (hh : 0 < h) : 0 < billConstant h := by
  rw [billConstant_eq]; positivity

private lemma bagBound (bs : List Bag) (p : ℕ) (hb : ∀ d ∈ bs, d.2.card ≤ d.1.card*p) :
    (bagEdges bs).card ≤ bagOrder bs*p := by
  induction bs with
  | nil => simp [bagEdges,bagOrder]
  | cons d bs ih =>
    rw [show bagEdges (d :: bs) = d.2 ∪ bagEdges bs by simp [bagEdges], bagOrder_cons, Nat.add_mul]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (hb d (by simp)) (ih (fun a ha ↦ hb a (by simp [ha]))))

private lemma capBoundsDensity {S : VS} {E : ES} {h b : ℕ} (hh : 0 < h) (hb : 0 < b)
    (hv : Valid S E) (hg : GridFree h E) (hc : NoLongCycle E (4*b^h)) :
    E.card ≤ S.card*K h*b^(h-1) := by
  have hp := pow_pos hb h
  obtain ⟨bs, db, hsum⟩ := bags hv hc (by omega)
  have hn : 8*(4*b^h) ≤ (32*b)^h := by
    rw [mul_pow, ← Nat.mul_assoc]; apply Nat.mul_le_mul_right
    simpa using Nat.pow_le_pow_right (by decide : 0 < 32) hh
  have hm := bagBound bs _ (fun d hd ↦ kst hh (by positivity : 0 < 32*b) d.1 d.2
    (db.valid d hd) (hg.mono (db.edge_subset hd)) ((db.small d hd).trans hn))
  rw [db.edge_cover] at hm
  apply hm.trans ((Nat.mul_le_mul_right _ hsum).trans_eq ?_)
  rw [mul_pow]; unfold K; ring

/-- Delete only long cycles. The edge count of the residual is retained in
this induction so that the number of deletions really is paid in distinct edges. -/
private lemma truncate (E : ES) (t : ℕ) : ∃ J ⊆ E, ∃ l : ℕ,
    NoLongCycle J t ∧ cost E ≤ cost J + l ∧ l*t + J.card ≤ E.card := by
  by_cases hc : NoLongCycle E t
  · exact ⟨E, Finset.Subset.rfl, 0, hc, by simp, by simp⟩
  unfold NoLongCycle at hc; push Not at hc; obtain ⟨C, hC, hcyc, hlen⟩ := hc
  have cnt := Finset.card_sdiff_add_card_eq_card hC
  obtain ⟨J, hJ, l, cap, bill, charge⟩ := truncate (E \ C) t
  have restore := cost_del_cycle hcyc hC
  exact ⟨J, hJ.trans Finset.sdiff_subset, l+1, cap, by omega, by rw [Nat.succ_mul]; omega⟩
termination_by E.card

private lemma stage {h : ℕ} (hh : 2 ≤ h) (i : ℕ) (S : VS) (E : ES) (hv : Valid S E)
    (hg : GridFree h E) (hm : E.card ≤ S.card*K h*(2^i)^(h-1)) :
    cost E * 2^i + S.card*(2*K h*2^(h-1)) ≤ S.card*billConstant h*2^i := by
  induction i generalizing E with
  | zero =>
    simp only [pow_zero, one_pow, Nat.mul_one] at hm ⊢
    rw [billConstant, Nat.mul_add]; exact Nat.add_le_add_right ((cost_le_card E).trans hm) _
  | succ i ih =>
    let b : ℕ := 2^i
    have hb : 0 < b := pow_pos (by decide) _
    obtain ⟨J, hJ, l, cap, hc, he⟩ := truncate E (4*b^h)
    have hvJ := validSub hv hJ; have hgJ := hg.mono hJ
    have bd := capBoundsDensity (by omega : 0 < h) hb hvJ hgJ cap
    have prior := ih J hvJ hgJ bd
    change cost J * b + _ ≤ S.card*billConstant h*b at prior
    rw [pow_succ (2:ℕ) i] at hm ⊢
    change E.card ≤ S.card*K h*(b*2)^(h-1) at hm
    have charge : l*b ≤ S.card*K h*2^(h-1) := by
      apply Nat.le_of_mul_le_mul_right (c := b^(h-1)) _ (pow_pos hb _)
      calc (l*b)*b^(h-1) = l*b^h := by rw [Nat.mul_assoc, ← pow_succ', show h-1+1=h by omega]
           _ ≤ l*(4*b^h) := Nat.mul_le_mul_left _ (by omega)
           _ ≤ E.card := by omega
           _ ≤ S.card*K h*(b*2)^(h-1) := hm
           _ = _ := by rw [mul_pow]; ac_rfl
    have hcharge : (l*b)*2 ≤ S.card*(2*K h*2^(h-1)) :=
      (Nat.mul_le_mul_right _ charge).trans_eq (by ring)
    let slack := S.card*(2*K h*2^(h-1))
    change cost E*(b*2)+slack ≤ S.card*billConstant h*(b*2)
    calc _ ≤ (cost J+l)*(b*2) + slack := Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) slack
         _ = cost J*b*2 + (l*b)*2 + slack := by ring
         _ ≤ cost J*b*2 + slack + slack := Nat.add_le_add_right (Nat.add_le_add_left hcharge _) _
         _ = (cost J*b + slack)*2 := by ring
         _ ≤ (S.card*billConstant h*b)*2 := Nat.mul_le_mul_right _ prior
         _ = _ := by ac_rfl

/-- Every `K_{h,h}`-free valid graph has linear cycle-and-singleton cost.
The explicit coefficient depends only on `h`, not on density or order. -/
theorem gridFree_cost {h : ℕ} (hh : 2 ≤ h) {S : VS} {E : ES} (hv : Valid S E) (hg : GridFree h E) :
    cost E ≤ billConstant h * S.card := by
  have h₁ : 0 < K h := by
    have : 0 < h := by omega
    dsimp [K]; positivity
  have hn : S.card ≤ (2^S.card)^(h-1) := (Nat.lt_two_pow_self.le).trans (by
    simpa using Nat.pow_le_pow_right (pow_pos (by decide : 0 < 2) _) (show 1 ≤ h-1 by omega))
  have hm : E.card ≤ S.card*K h*(2^S.card)^(h-1) := (card_edges hv).trans <|
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ h₁) hn
  have hs := stage hh S.card S E hv hg hm
  rw [Nat.mul_comm S.card (billConstant h)] at hs
  apply Nat.le_of_mul_le_mul_right (c := 2^S.card) _ (pow_pos (by decide) _)
  exact (Nat.le_add_right ..).trans hs

end EG.Reserve
