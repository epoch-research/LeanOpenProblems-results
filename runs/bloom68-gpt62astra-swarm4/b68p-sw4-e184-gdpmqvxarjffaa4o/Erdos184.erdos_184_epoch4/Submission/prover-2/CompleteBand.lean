import Submission.AssemblyAPI
import Submission.BandCounting
import Submission.BandHit
import Submission.BandOwner
import Submission.BandBad
import Submission.FewPaths

/-! # Assemble the owner pool, path packing, and logarithmic finishing bound on one band -/

namespace Erdos184
open SimpleGraph Finset
universe u

/-- All fine packets in a band can be paid from a uniform linear budget plus a
geometrically decaying allowance on the owners. -/
theorem bandStep_complete (D : ℕ) : BandStep.{u} D (1 + 2*D)
    (200 * ((D+101)*D) * 2^99) := by
  classical
  intro V _ G T Z j hd hopt
  let M := D * (2^(j+1))^99
  let W := T.biUnion id
  have hwcard : W.card = ∑ Q ∈ T, Q.card := card_biUnion hd
  obtain ⟨U, hUZ, B, hBW, hpool, hbad, hhit⟩ := bandHit G W Z j D (by
    rintro x hx
    obtain ⟨Q,hQ,hxQ⟩ := mem_biUnion.mp hx
    exact (hopt Q hQ).2.2 x hxQ)
  let trim := fun Q : Finset V ↦ Q \ B
  let S := T.image trim
  have hsd : (S : Set (Finset V)).PairwiseDisjoint id := by
    intro R hR R' hR' hne
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hR
    obtain ⟨Q', hQ', rfl⟩ := mem_image.mp hR'
    exact (hd hQ hQ' (ne_of_apply_ne trim hne)).mono sdiff_subset sdiff_subset
  have hsu : ∀ Q ∈ S, Disjoint Q U := by
    intro R hR
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hR
    exact (hopt Q hQ).1.mono sdiff_subset hUZ
  have hsm : ∀ Q ∈ S, Q.card ≤ M := by
    intro R hR
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hR
    exact (card_le_card (s := Q \ B) sdiff_subset).trans (hopt Q hQ).2.1
  have hNh : ∀ Q ∈ S, ∀ x ∈ Q, 2 ≤ (G.neighborFinset x ∩ U).card := by
    intro R hR x hxR
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hR
    obtain ⟨hxQ,hxB⟩ := mem_sdiff.mp hxR
    exact hhit x (mem_biUnion.mpr ⟨Q,hQ,hxQ⟩) hxB
  obtain ⟨P,hPG,hcP,hpcov⟩ := EGApprox.pay_hit_packets EGApprox.fewPaths G S U M
    hsd hsu hsm hNh
  obtain ⟨Q,hQsub,hcQ,hqcov⟩ := EGApprox.pay_bad_clients (G \ P) T B M hd
    (fun Q hQ ↦ (hopt Q hQ).2.1)
  let extra := U.card * ((Nat.clog 2 M + 2) * M)
  refine ⟨P ⊔ Q, extra, sup_le hPG (hQsub.trans sdiff_le), ?_, ?_, ?_⟩
  · have hsum : ∑ R∈S,R.card ≤ W.card := by
      rw [← show (S.biUnion id).card = ∑ R ∈ S,R.card from card_biUnion hsd]
      apply card_le_card
      rintro x hx
      obtain ⟨R,hR,hxR⟩ := mem_biUnion.mp hx
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hR
      exact mem_biUnion.mpr ⟨Q,hQ,(mem_sdiff.mp hxR).1⟩
    apply (hcP.sup hcQ (disjoint_sdiff_self_right.mono_right hQsub)).mono
    change _ + extra + (M * B.card) ≤ _
    change M * B.card ≤ _ at hbad
    rw [← hwcard, Nat.add_mul, one_mul]
    omega
  · have hlog : Nat.clog 2 M + 2 ≤ (D+101)*(j+1) :=
      band_clog_le (by dsimp [M]; rw [← pow_mul, Nat.mul_comm (j+1) 99])
    apply bad_packet_weighted_cost_le hpool
    calc
      (Nat.clog 2 M + 2) * M ≤ ((D+101)*(j+1)) * M := Nat.mul_le_mul_right _ hlog
      _ = (D+101)*D*(2^(j+1))^99*(j+1) := by dsimp only [M]; ac_rfl
  · intro R hR x hx y hy he
    by_cases hpaid : P.Adj x y
    · exact Or.inl hpaid
    by_cases hb : x ∈ B ∨ y ∈ B
    · exact Or.inr (hqcov R hR x hx y hy hb ⟨he,hpaid⟩)
    push Not at hb
    exact Or.inl (hpcov (trim R) (mem_image_of_mem _ hR) x
      (mem_sdiff.mpr ⟨hx,hb.1⟩) y (mem_sdiff.mpr ⟨hy,hb.2⟩) he)

end Erdos184
