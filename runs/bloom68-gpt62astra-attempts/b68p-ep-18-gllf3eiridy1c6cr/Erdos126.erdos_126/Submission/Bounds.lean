import Submission.GapArithmetic
import Submission.Cauchy
import Submission.Concentration
import Submission.Support

/-!
# Counting points by two anchors

Let `D` be the largest reduced gap denominator, and let `s` be the number of
allowed primes. We use the coarse threshold `D ≤ (p ^ k) ^ (s * 3)`: it gives
a polynomial bound without needing to sum over all prime-power depths.
-/

namespace Erdos126Aux

/-- The points having a large `p`-component in their gap denominator from `a`. -/
private def ball (A : Finset ℕ) (a p D s : ℕ) : Finset ℕ :=
  A.filter fun z => D ≤ (p ^ (gap a z).den.factorization p) ^ (s * 3)

private lemma card_ball_le {A : Finset ℕ} {a p D Q s : ℕ} (ha : 0 < a)
    (hpos : ∀ b ∈ A, 0 < b) (hp : p.Prime) (hD : 1 < D) (hQ : 0 < Q)
    (hQD : Q ≤ D ^ s) (hdvd : ∀ b ∈ A, ∀ c ∈ A, (gap b c).den ∣ Q) :
    (ball A a p D s).card ≤ 3 * s ^ 2 + 1 := by
  let B := ball A a p D s
  change B.card ≤ _
  rcases B.eq_empty_or_nonempty with hempty | hB
  · simp [hempty]
  obtain ⟨x, hx, hmin⟩ := B.exists_min_image (fun z => (gap a z).den.factorization p) hB
  let k := (gap a x).den.factorization p
  have ht : D ≤ (p ^ k) ^ (s * 3) := (Finset.mem_filter.mp hx).2
  have hk : k ≠ 0 := by
    rintro he
    simp only [he, pow_zero, one_pow] at ht
    omega
  have hsub : B ⊆ A := Finset.filter_subset _ _
  have hposB : ∀ b ∈ B, 0 < b := fun b hb => hpos b (hsub hb)
  have hall (b : ℕ) (hb : b ∈ B) : p ^ k ∣ (gap a b).den :=
    (pow_dvd_pow p (hmin b hb)).trans (Nat.ordProj_dvd _ _)
  have hden := gap_product_den_dvd B hposB Q hQ
    (fun b hb c hc => hdvd b (hsub hb) c (hsub hc))
  have hn := gap_ball_pow_bound B hposB Q p k hp hQ hden fun b hb c hc _ =>
    gap_num_dvd_of_den ha (hposB b hb) (hposB c hc) hp (Nat.pos_of_ne_zero hk)
      (hall b hb) (hall c hc)
  have he : (p ^ k) ^ (B.card - 1) ≤ (p ^ k) ^ (s * 3 * s) := by
    rw [pow_mul (p ^ k) (s * 3) s]
    exact hn.trans (hQD.trans (Nat.pow_le_pow_left ht _))
  have hlen := (Nat.pow_le_pow_iff_right (one_lt_pow₀ hp.one_lt hk)).mp he
  rw [show s * 3 * s = 3 * s ^ 2 by ring] at hlen
  omega

/-- A set of positive integers whose gap denominators are supported on `S` is
covered by the large-component balls from the two endpoints of a maximal gap denominator. -/
private theorem positive_card_bound (A S : Finset ℕ) (hpos : ∀ b ∈ A, 0 < b)
    (hs : ∀ p ∈ S, Nat.Prime p) (hsupp : ∀ b ∈ A, ∀ c ∈ A, (gap b c).den.primeFactors ⊆ S) :
    A.card ≤ 2 * S.card * (3 * S.card ^ 2 + 1) + 1 := by
  by_cases hsmall : A.card ≤ 1
  · omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hsmall)
  let g := fun z : ℕ × ℕ => (gap z.1 z.2).den
  obtain ⟨⟨u, v⟩, huvA, hmax⟩ := (A ×ˢ A).exists_max_image g
    ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩⟩
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huvA
  let D := (gap u v).den
  have hle (b : ℕ) (hb : b ∈ A) (c : ℕ) (hc : c ∈ A) : (gap b c).den ≤ D :=
    hmax (b,c) (Finset.mem_product.mpr ⟨hb,hc⟩)
  have hD : 1 < D := (gap_den_ge_two (hpos _ hi) (hpos _ hj) hij).trans (hle i hi j hj)
  have huv : u ≠ v := by
    intro e
    simp [D, e, gap] at hD
  have hS : S.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
    exact ⟨p, hsupp _ hu _ hv (Nat.mem_primeFactors.mpr ⟨hp,hpd,(gap u v).den_nz⟩)⟩
  let T := (A ×ˢ A).image g
  have hT (b : ℕ) (hb : b ∈ A) (c : ℕ) (hc : c ∈ A) : (gap b c).den ∈ T :=
    Finset.mem_image.mpr ⟨(b,c),Finset.mem_product.mpr ⟨hb,hc⟩,rfl⟩
  obtain ⟨Q,hQ,hQD,hQdvd⟩ := common_den_bound T S D (by omega) (by
    rintro d hd
    obtain ⟨w,-,rfl⟩ := Finset.mem_image.mp hd
    exact Rat.den_pos _) (by
    rintro d hd
    obtain ⟨⟨b,c⟩,hw,rfl⟩ := Finset.mem_image.mp hd
    exact hle _ (Finset.mem_product.mp hw).1 _ (Finset.mem_product.mp hw).2) (by
    rintro d hd
    obtain ⟨⟨b,c⟩,hw,rfl⟩ := Finset.mem_image.mp hd
    exact hsupp _ (Finset.mem_product.mp hw).1 _ (Finset.mem_product.mp hw).2)
  let F : Finset ℕ := {u,v}
  have hFA : F ⊆ A := by
    intro z hz
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hfar (z : ℕ) (hz : z ∈ A) : ∃ a ∈ F, D ≤ (gap a z).den ^ 3 := by
    let d₁ := (gap u z).den
    let d₂ := (gap v z).den
    have h₂ : 2 ≤ max d₁ d₂ := by
      by_cases e : u = z
      · exact le_max_of_le_right (gap_den_ge_two (hpos _ hv) (hpos _ hz) (by grind))
      · exact le_max_of_le_left (gap_den_ge_two (hpos _ hu) (hpos _ hz) e)
    have hh : D ≤ (max d₁ d₂) ^ 3 := calc
      D ≤ 2 * d₁ * d₂ := gap_den_triangle (hpos _ hu) (hpos _ hz) (hpos _ hv)
      _ ≤ (max d₁ d₂) * (max d₁ d₂) * (max d₁ d₂) :=
        Nat.mul_le_mul (Nat.mul_le_mul h₂ (le_max_left _ _)) (le_max_right _ _)
      _ = _ := by ring
    rcases le_total d₁ d₂ with h | h
    · exact ⟨v,by simp [F],by simpa only [max_eq_right h] using hh⟩
    · exact ⟨u,by simp [F],by simpa only [max_eq_left h] using hh⟩
  let U := fun a => S.biUnion fun p => ball A a p D S.card
  have hcover : A ⊆ F.biUnion U := by
    intro z hz
    obtain ⟨a, ha, hda⟩ := hfar z hz
    obtain ⟨p, hp, hcomp⟩ := large_component S (gap a z).den (Rat.den_pos _) hS
      (hsupp _ (hFA ha) _ hz)
    refine Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hz,?_⟩⟩⟩
    rw [pow_mul _ S.card 3]
    exact hda.trans (Nat.pow_le_pow_left hcomp 3)
  have hU (a : ℕ) (ha : a ∈ F) : (U a).card ≤ S.card * (3 * S.card ^ 2 + 1) := by
    apply Finset.card_biUnion_le_card_mul
    intro p hp
    exact card_ball_le (hpos _ (hFA ha)) hpos (hs _ hp) hD hQ hQD
      (fun b hb c hc => hQdvd _ (hT b hb c hc))
  have hF : F.card = 2 := by simp [F, huv]
  calc
    A.card ≤ (F.biUnion U).card := Finset.card_le_card hcover
    _ ≤ F.card * (S.card * (3 * S.card ^ 2 + 1)) := Finset.card_biUnion_le_card_mul _ _ _ hU
    _ ≤ _ := by rw [hF, ← mul_assoc]; omega

/-- A uniform polynomial bound in the size of the prime support of the restricted sums. -/
theorem sum_card_cubic (A : Finset ℕ) :
    A.card ≤ 16 * ((∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card + 1) ^ 3 := by
  let M := ∏ z ∈ A.offDiag, (z.1 + z.2)
  let S := M.primeFactors
  let B := A.erase 0
  have hM : M ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun z hz => ?_
    obtain ⟨_,_,hne⟩ := Finset.mem_offDiag.mp hz
    omega
  have hpos (b : ℕ) (hb : b ∈ B) : 0 < b := Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
  have hsupp (b : ℕ) (hb : b ∈ B) (c : ℕ) (hc : c ∈ B) : (gap b c).den.primeFactors ⊆ S := by
    intro p hp
    by_cases he : b = c
    · simp [he,gap] at hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr ⟨hpp,?_,hM⟩
    apply hpd.trans (gap_den_dvd (Nat.add_pos_left (hpos _ hb) _)) |>.trans
    exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
      (a := (b,c)) (Finset.mem_offDiag.mpr ⟨(Finset.mem_erase.mp hb).2,(Finset.mem_erase.mp hc).2,he⟩)
  have h := positive_card_bound B S hpos (fun _ hp => (Nat.mem_primeFactors.mp hp).1) hsupp
  have hB : A.card ≤ B.card + 1 := by
    by_cases hz : 0 ∈ A
    · exact (Finset.card_erase_add_one hz).symm.le
    · simp [B, Finset.erase_eq_of_notMem hz]
  change A.card ≤ 16 * (S.card + 1) ^ 3
  calc A.card ≤ 2 * S.card * (3 * S.card ^ 2 + 1) + 2 := by omega
       _ ≤ 16 * (S.card + 1) ^ 3 := by nlinarith [Nat.zero_le (S.card ^ 3), Nat.zero_le (S.card ^ 2)]

end Erdos126Aux
