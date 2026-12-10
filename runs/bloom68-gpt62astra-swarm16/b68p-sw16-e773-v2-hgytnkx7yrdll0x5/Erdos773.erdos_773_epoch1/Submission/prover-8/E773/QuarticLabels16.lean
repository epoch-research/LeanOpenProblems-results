import Submission.E773.FourthRoots9
import Submission.E773.Base

/-! # Uniform fixed-modulus bad-label count for the bounded-leg tail sieve

The two exceptional prime coordinates dividing the fixed modulus are counted separately;
the fourth-root estimate is used only on its unit classes. All estimates are uniform over
subsets and over label-dependent divisors of the physical quartic. -/

namespace E773.QuarticLabels16
open Finset

private def hits (Y t n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 0 Y).filter (fun m => m^4 ≡ n^4 [MOD t])).image (fun m => (m,n))

private def unitPairs (Y t : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 0 Y).filter (fun n => n.Coprime t)).biUnion (hits Y t)

private def cover (Y B k : ℕ) : Finset (ℕ × ℕ) :=
  (B.divisors ×ˢ Icc 0 Y) ∪ (Icc 0 Y ×ˢ B.divisors) ∪
    ((B.divisors.filter (fun t => k < t)).biUnion (unitPairs Y))

private theorem card_union_cap {ι β : Type*} [DecidableEq β] (s : Finset ι) (f : ι → Finset β)
    (a : ℕ) (h : ∀ i ∈ s, (f i).card ≤ a) : (s.biUnion f).card ≤ s.card*a :=
  card_biUnion_le.trans (s.sum_le_card_nsmul _ a h)

private theorem card_unitPairs (Y B k t : ℕ) (hB : 0<B) (hk : 0<k) (hkt : k<t)
    (ht : t ∈ B.divisors) : (unitPairs Y t).card ≤ (Y+1)*((1+Y/k)*B.divisors.card^3) := by
  have htc := card_le_card (Nat.divisors_subset_of_dvd hB.ne' (Nat.mem_divisors.mp ht).1)
  have ht0 := Nat.pos_of_mem_divisors ht
  have hb (n : ℕ) (hn : n.Coprime t) : (hits Y t n).card ≤ (1+Y/k)*B.divisors.card^3 := by
    refine card_image_le.trans ((AxisGcd.Fourth.card_Icc_le t n Y ht0).trans ?_)
    refine Nat.mul_le_mul (Nat.add_le_add_left (Nat.div_le_div_left hkt.le hk) 1) ?_
    exact (AxisGcd.Fourth.rootCount_le_divisors ht0 hn).trans (Nat.pow_le_pow_left htc _)
  unfold unitPairs
  refine (card_union_cap _ _ _ (fun n hn => hb n (mem_filter.mp hn).2)).trans ?_
  apply Nat.mul_le_mul_right
  simpa only [Nat.card_Icc, Nat.sub_zero] using (card_filter_le (Icc 0 Y) (fun n => n.Coprime t))

private theorem card_cover (Y B k : ℕ) (hB : 0<B) (hk : 0<k) :
    (cover Y B k).card ≤ 3 * B.divisors.card^4 * (Y+1) * (1+Y/k) := by
  let I := Icc 0 Y
  let R := B.divisors.filter (fun t => k < t)
  have hR : R.card ≤ B.divisors.card := card_filter_le ..
  have hU : (R.biUnion (unitPairs Y)).card ≤
      B.divisors.card*((Y+1)*((1+Y/k)*B.divisors.card^3)) :=
    (card_union_cap _ _ _ (fun t ht => card_unitPairs Y B k t hB hk (mem_filter.mp ht).2
      (mem_filter.mp ht).1)).trans (Nat.mul_le_mul_right _ hR)
  have hc : I.card = Y+1 := by simp [I, Nat.card_Icc]
  have hp' : B.divisors.card ≤ B.divisors.card^4 := Nat.le_self_pow (by decide) _
  have hcap : B.divisors.card*(Y+1) ≤ B.divisors.card^4*(Y+1)*(1+Y/k) := by
    calc _ ≤ B.divisors.card^4*(Y+1) := Nat.mul_le_mul_right _ hp'
         _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.add_pos_left Nat.one_pos _)
  change ((B.divisors ×ˢ I) ∪ (I ×ˢ B.divisors) ∪ (R.biUnion (unitPairs Y))).card ≤ _
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) hU).trans ?_)
  rw [card_product, card_product, hc, mul_comm (Y+1) B.divisors.card]
  calc
    _ ≤ B.divisors.card^4*(Y+1)*(1+Y/k) + B.divisors.card^4*(Y+1)*(1+Y/k) +
        B.divisors.card*((Y+1)*((1+Y/k)*B.divisors.card^3)) := by gcongr
    _ = _ := by ring

private theorem mem_cover {Y B k m n q : ℕ} (hB : 0<B) (hmY : m≤Y) (hnY : n≤Y)
    (hm : m.Prime) (hn : n.Prime) (hg : k<q.gcd B)
    (hq : q ∣ m*n*((m:ℤ)^4-(n:ℤ)^4).natAbs) : (m,n) ∈ cover Y B k := by
  let t := q.gcd B
  have ht : t ∣ B := Nat.gcd_dvd_right q B
  have hI : m ∈ Icc 0 Y := mem_Icc.mpr ⟨Nat.zero_le _,hmY⟩
  have hJ : n ∈ Icc 0 Y := mem_Icc.mpr ⟨Nat.zero_le _,hnY⟩
  unfold cover
  by_cases hmb : m ∣ B
  · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hmb,hB.ne'⟩,hJ⟩))
  by_cases hnb : n ∣ B
  · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hI,Nat.mem_divisors.mpr ⟨hnb,hB.ne'⟩⟩))
  have hmc := (hm.coprime_iff_not_dvd.mpr hmb).of_dvd_right ht
  have hnc := (hn.coprime_iff_not_dvd.mpr hnb).of_dvd_right ht
  have hunit : t.Coprime (m*n) := Nat.coprime_mul_iff_right.mpr ⟨hmc.symm,hnc.symm⟩
  have hd := hunit.dvd_of_dvd_mul_left ((Nat.gcd_dvd_left q B).trans hq)
  have hz : (t:ℤ) ∣ (m:ℤ)^4-(n:ℤ)^4 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
  have hmod : m^4 ≡ n^4 [MOD t] := by
    symm; apply Nat.modEq_iff_dvd.mpr; simpa using hz
  exact mem_union_right _ (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ht,hB.ne'⟩, hg⟩,
    mem_biUnion.mpr ⟨n, mem_filter.mpr ⟨hJ,hnc⟩, mem_image.mpr ⟨m,mem_filter.mpr ⟨hI,hmod⟩,rfl⟩⟩⟩)

/-- Finite fixed-`B` estimate with arbitrary shift window `W`; the complementary period `q`
may even depend on all three coordinates, subject only to divisibility on `T`. -/
theorem rare_card {Y B k : ℕ} (T : Finset (ℕ×ℕ×ℤ)) (q : ℕ×ℕ×ℤ → ℕ) (W : Finset ℤ)
    (hB : 0<B) (hk : 0<k)
    (hT : ∀ l∈T, l.1.Prime ∧ l.1≤Y ∧ l.2.1.Prime ∧ l.2.1≤Y ∧ l.2.2∈W)
    (hq : ∀ l∈T, q l ∣ l.1*l.2.1*((l.1:ℤ)^4-(l.2.1:ℤ)^4).natAbs) :
    (T.filter fun l => k < (q l).gcd B).card ≤
      (3*B.divisors.card^4*(Y+1)*(1+Y/k))*W.card := by
  calc
    _ ≤ ((cover Y B k) ×ˢ W).card := by
      apply card_le_card_of_injOn (fun l : ℕ×ℕ×ℤ => ((l.1,l.2.1),l.2.2))
      · intro l hl
        obtain ⟨hl,hg⟩ := mem_filter.mp hl
        obtain ⟨hp,hy,hp',hy',hd⟩ := hT l hl
        exact mem_product.mpr ⟨mem_cover hB hy hy' hp hp' hg (hq l hl),hd⟩
      · rintro ⟨a,b,c⟩ _ ⟨d,e,f⟩ _ h; simpa [and_assoc] using h
    _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul_right _ (card_cover Y B k hB hk)

/-- In the actual height normalization, a natural budget of exactly the form consumed by
`TailPrice.rareOn_of_nat`. Neither positivity nor smallness of `q` is needed for this count. -/
theorem rare_nat {Y B k : ℕ} (T : Finset (ℕ×ℕ×ℤ)) (q : ℕ×ℕ×ℤ → ℕ)
    (hY : 0<Y) (hB : 0<B) (hk : 0<k)
    (hT : ∀ l∈T, l.1∈palette Y ∧ l.2.1∈palette Y ∧ l.2.2∈intBox (8*gapH Y))
    (hq : ∀ l∈T, q l ∣ l.1*l.2.1*((l.1:ℤ)^4-(l.2.1:ℤ)^4).natAbs) :
    (T.filter fun l => k < (q l).gcd B).card * k * Y ≤
      102 * B.divisors.card^4 * rootN Y * (Y+k) := by
  have hc := rare_card T q (intBox (8*gapH Y)) hB hk (fun l hl => by
    obtain ⟨ha,hb,hd⟩ := hT l hl
    exact ⟨(mem_filter.mp ha).2.1,(mem_Icc.mp (mem_filter.mp ha).1).2,
      (mem_filter.mp hb).2.1, (mem_Icc.mp (mem_filter.mp hb).1).2, hd⟩) hq
  have hgap : 0<gapH Y := pow_pos hY _
  have hW : (intBox (8*gapH Y)).card ≤ 17*gapH Y := by
    rw [intBox, Int.card_Icc]; push_cast; omega
  have hd : (1+Y/k)*k ≤ Y+k := by rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self Y k; omega
  have hN : Y*gapH Y*Y=rootN Y := by unfold gapH rootN; ring
  calc
    _ ≤ (3*B.divisors.card^4*(Y+1)*(1+Y/k))* (intBox (8*gapH Y)).card *k*Y := by gcongr
    _ = 3*B.divisors.card^4*(Y+1)* (intBox (8*gapH Y)).card *((1+Y/k)*k)*Y := by ring
    _ ≤ 3*B.divisors.card^4*(2*Y)*(17*gapH Y)*(Y+k)*Y := by gcongr; omega
    _ = _ := by rw [← hN]; ring

end E773.QuarticLabels16
