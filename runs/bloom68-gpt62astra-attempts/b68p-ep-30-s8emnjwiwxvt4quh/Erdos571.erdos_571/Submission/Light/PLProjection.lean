import Submission.Construction.PBase

/-! # Projecting a large core to actual connector tuples

For a path the projection forgets 1 or 2 initial vertices; for an interval it
forgets the actual connectors and one additional position per shifted cut. -/
namespace PP.PL
open Finset
noncomputable section
open Classical

universe u v v'
variable {X : Type u} {Q : Type v} {Z : Type v'}

def slice (S : Finset X) (π : X → Q) (q : Q) := S.filter (fun x => π x=q)
@[simp] theorem mem_slice {S : Finset X} {π : X → Q} {q x} :
    x ∈ slice S π q ↔ x∈S ∧ π x=q := by simp [slice]

theorem card_le_fibres (S : Finset X) (π : X → Q) {m : ℕ}
    (h : ∀ z ∈ S.image π, (slice S π z).card ≤ m) : S.card ≤ (S.image π).card*m := by
  calc S.card = ∑ z ∈ S.image π, (slice S π z).card := card_eq_sum_card_image π S
       _ ≤ _ := sum_le_card_nsmul _ _ _ h

theorem card_le_preimages (S : Finset X) (A : Finset Q) (π : X → Q) {m : ℕ}
    (h : ∀ z ∈ A, (slice S π z).card ≤ m) : (S.filter fun x => π x ∈ A).card ≤ A.card*m := by
  rw [← sum_card_fiberwise_eq_card_filter]; exact sum_le_card_nsmul _ _ _ h

/-- Every fixed image of Q has at most D^r extra peripheral choices per connector tuple.
From a dense family of good references extract a single image of Q with a dense
relation. The output denominator does not depend on the mobility/packing thresholds. -/
theorem project_core (S : Finset X) (π : X → Q) (z : X → Z) {n d K a r u q : ℕ}
    (hn : 0<n) (hd : 0<d) (hmass : n*d^(a+r+u) ≤ q*S.card)
    (hq : (S.image π).card ≤ n*(K*d)^a)
    (hz : ∀ w ∈ S.image π, ∀ x ∈ (slice S π w).image z, (slice (slice S π w) z x).card ≤ (K*d)^r) :
    ∃ w ∈ S.image π, d^u ≤ (q*K^(a+r))*((slice S π w).image z).card := by
  have hne : S.Nonempty := by
    by_contra! hem; rw [hem,card_empty,mul_zero] at hmass
    exact Nat.not_le_of_lt (by positivity) hmass
  let keys (w : Q) := ((slice S π w).image z).card
  obtain ⟨w,hw,hmax⟩ := exists_max_image (S.image π) keys (hne.image π)
  refine ⟨w,hw,?_⟩
  have hr (j) (hj : j ∈ S.image π) : (slice S π j).card ≤ keys w*(K*d)^r :=
    (card_le_fibres (slice S π j) z (hz j hj)).trans (Nat.mul_le_mul_right _ (hmax j hj))
  have hbound := (card_le_fibres S π hr).trans (Nat.mul_le_mul_right _ hq)
  have hh := hmass.trans (Nat.mul_le_mul_left q hbound)
  have h' : (n*d^(a+r))*d^u ≤ (n*d^(a+r))*(q*K^(a+r)*keys w) := by
    simpa only [mul_pow,pow_add,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hh
  exact Nat.le_of_mul_le_mul_left h' (by positivity)

/-- Disregard only references, retaining the whole core as a reservoir of
packings and mobile ends. Both one- and two-port union bounds fit this form. -/
theorem discard_references {S : Finset X} (bad : Finset X) {scale q : ℕ}
    (hcore : scale ≤ q*S.card) (hbad : 2*q*(S ∩ bad).card ≤ scale) :
    scale ≤ (2*q)*(S\bad).card := by
  have hparts := card_sdiff_add_card_inter S bad
  have := congrArg (q*·) hparts
  nlinarith only [hcore,hbad,this]

/-- Loss on the natural full-page scale for one exceptional subtree placement. -/
theorem lift_loss {n d K e f q x : ℕ} (hf : f ≤ e) (hK : 1 ≤ K) (hx : q*x ≤ n*d^f) :
    q*(x*(K*d)^(e-f)) ≤ K^e * (n*d^e) := by
  calc q*(x*(K*d)^(e-f)) = (q*x)*(K*d)^(e-f) := by ring
       _ ≤ (n*d^f)*(K*d)^(e-f) := Nat.mul_le_mul_right _ hx
       _ = K^(e-f)*(n*d^e) := by
         rw [mul_pow,← Nat.add_sub_of_le hf] -- normalized below using pow_add
         simp only [Nat.add_sub_cancel_left,pow_add]; ring
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK (Nat.sub_le ..))

end
end PP.PL
