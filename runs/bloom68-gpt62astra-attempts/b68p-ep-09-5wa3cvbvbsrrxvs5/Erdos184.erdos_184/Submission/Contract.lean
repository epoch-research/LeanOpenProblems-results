import Submission.CtOrder
import Submission.CtPairing
import Submission.CtRoutePay

/-! One-terminal contraction. Pay the shell first. The model on the right is precisely the
simple quotient on the exterior, the high ports and one new label; its partition is lifted
one-for-one, with at most three new batch cycles per terminal vertex. -/
namespace EG
open SimpleGraph Finset Ct
open scoped Classical
noncomputable section

private theorem low_subset {V : Type} (B : Finset V) (E : Finset (B × V)) (P : Finset B) :
    low B E P ⊆ E := filter_subset ..

/-- A finite router with the stated residue guarantee and a payment theorem for strong
expanders imply the uniform contraction theorem for every parent-to-terminal ratio `K`. -/
theorem contract_of_routes (hr : Router) (ht : StrongPay) (K : ℕ) : ∃ H N : ℕ, Contract H K N := by
  classical
  obtain ⟨N,A,pay⟩ := ht
  refine ⟨(2*K+(A+3))*2,N,?_⟩
  intro X B D u
  dsimp only
  intro hBD hN hK dense hmin hsb budget strong
  let s := (B.card : ℝ)*u/2
  let M := PacketCut.links X.graph B (univ \ D)
  change 10^6 ≤ s at hmin
  change s ≤ (B.card : ℝ) at hsb
  change 10^6 * (10*(B.card : ℝ)/s+10) * (M+s) ≤ s^2 at budget
  have spos : 0<s := by linarith only [hmin]
  have bpos : 0<B.card := by exact_mod_cast spos.trans_le hsb
  have hu : 0 ≤ u := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg B.card (α := ℝ)) bad.le
    dsimp only [s] at spos; linarith
  let F := X.graph \ shell X.graph B D
  let E := links F B
  let P := ports B E s
  have dec : (fun x y : Fin X.n => Classical.propDecidable (x=y)) = instDecidableEqFin X.n := Subsingleton.elim _ _
  have bill : (E.card : ℝ) = M := by
    have h := shell_links X.graph B D hBD
    rw [dec] at h; exact h
  have mpos : 0 ≤ M := bill ▸ Nat.cast_nonneg _
  have cap (a : B) : ((row B (low B E P) a).card : ℝ) ≤ s/64 := low_load B E spos.le a
  have pcap : (P.card : ℝ)*s ≤ 64*M := bill ▸ ports_bill B E s
  have sub := low_subset B E P
  have lowcard : ((low B E P).card : ℝ) ≤ M := (by exact_mod_cast card_le_card sub : ((low B E P).card : ℝ) ≤ E.card).trans bill.le
  obtain ⟨tiles,_⟩ := pair_batch_tight (low B E P) s M B.card bpos (Fintype.card_coe B).le hsb lowcard (fun a => by
    have h := cap a
    unfold row at h
    convert h using 4)
  let Z : Board (Fin X.n) := ⟨F,B,P,⟨_,(card_pos.mp bpos).choose_spec⟩,M,tiles⟩
  let Y := asModel Z.Q
  have internal : Expands Z.core s := by
    change Expands ((X.graph \ shell X.graph B D).induce (B : Set _)) s
    rw [shell_internal]; apply expands_induce X.graph B hu; rwa [dec]
  have charge (J : SimpleGraph B) : Expands J ((B.card : ℝ)^(0.99:ℝ)) → q J ≤ A*B.card := by
    simpa only [Fintype.card_coe] using pay J (by simpa only [Fintype.card_coe] using hN)
  have lift : q F ≤ q Z.Q + (A+3)*B.card := Z.routed_payment hr A charge internal hmin hsb bill.le budget pcap cap strong
  have saved := Z.saving mpos hmin hsb budget pcap
  simp only [Fintype.card_fin] at saved
  refine ⟨Y,saved.1,?_⟩
  calc
    X.val ≤ 2*D.card + q F := shell_pay X.graph B D hBD
    _ ≤ 2*(K*B.card) + (q Z.Q + (A+3)*B.card) := Nat.add_le_add (Nat.mul_le_mul_left 2 hK) lift
    _ ≤ Y.val + (2*K+(A+3))*B.card := by
      have hq : q Z.Q ≤ Y.val := cost_asModel Z.Q
      simp only [Nat.add_mul,Nat.mul_assoc]; omega
    _ ≤ Y.val + (2*K+(A+3))*2*(X.n-Y.n) := by
      rw [Nat.mul_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ saved.2) _
end
end EG
