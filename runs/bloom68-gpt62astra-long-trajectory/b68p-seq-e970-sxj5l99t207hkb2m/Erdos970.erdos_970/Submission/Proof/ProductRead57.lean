import Submission.Proof.SiftProduct57

/-! # Counting distinct product sites lost beyond the square-root prefix

The intermediate-prime estimate can count *pairs* to bound an image. Above
the final cutoff we instead count distinct physical sites, not all their
product representations. All head flags concern the original signed sites.
-/
namespace Erdos970.Research.Sheet57
open Finset Real Filter
noncomputable section

/-- A picture in the actual signed interval, with coincident products counted once. -/
def picture (h : ℤ) (A B : Finset ℤ) : Finset ℤ :=
  (A ×ˢ B).image fun z => h + z.1*z.2

/-- Both literal factors lie between `1` and `x` inclusive; at a prime
strictly above the side, an aligned zero target cannot be represented. -/
def axis (x : ℕ) : Finset ℤ := Ico 1 (1+(x:ℤ))

/-- One trace may be any subset of a picture, cropped after multiplication. -/
def taken (q : ℕ) (T : Finset ℤ) := T.filter fun z => (q:ℤ) ∣ z

private theorem no_axis {x q : ℕ} (hx : x < q) {u : ℤ} (hu : u ∈ axis x) : ¬(q:ℤ) ∣ u := by
  obtain ⟨hu₀,hu₁⟩ := mem_Ico.mp hu
  have hlt : u < (q:ℤ) := by omega
  exact fun hd => (not_le.mpr hlt) (Int.le_of_dvd (by omega) hd)

private theorem taken_price {R n q : ℕ} {h : ℤ} {A B T : Finset ℤ}
    (hR : 1 ≤ log (R:ℝ)) (hQ : R^2 ≤ X R) (hq : q ∈ middlePrimes R n.primeFactors)
    (hA : A ⊆ axis (X R)) (hB : B ⊆ axis (X R))
    (hu : ∀ u ∈ A, RoughAt R u) (hv : ∀ v ∈ B, RoughAt R v)
    (hT : T ⊆ picture h A B) : ((taken q T).card : ℝ) ≤ productPrimeDebit R q := by
  obtain ⟨hqn,hx,_⟩ := mem_filter.mp hq
  have hpr := Nat.prime_of_mem_primeFactors hqn
  by_cases hh : (q:ℤ) ∣ h
  · have he : taken q T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzT,hdz⟩ := mem_filter.mp hz
      obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp (hT hzT)
      obtain ⟨huA,hvB⟩ := mem_product.mp huv
      rcases (pairHit_aligned hpr hh u v).mp hdz with H | H
      · exact no_axis hx (hA huA) H
      · exact no_axis hx (hB hvB) H
    rw [he,card_empty,Nat.cast_zero]
    unfold productPrimeDebit; positivity
  · have hsub : taken q T ⊆ (pairHits A B h q).image fun z => h+z.1*z.2 := by
      intro z hz
      obtain ⟨hzT,hdz⟩ := mem_filter.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hT hzT)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hdz⟩,rfl⟩
    exact (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans
      (pairHits_le_productPrimeDebit hR hpr (hQ.trans_lt hx) hx.le hh hA hB hu hv)

private theorem taken_far {m d : ℕ} (hd : 0 < d) {a : ℤ} {T : Finset ℤ}
    (hT : T ⊆ Ico a (a+m)) : ((taken d T).card : ℝ) ≤ 1 + (m:ℝ)/d := by
  have hs : taken d T ⊆ Brun.liv ∅ d a m := by
    intro z hz
    obtain ⟨hzT,hdz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hT hzT,Int.natCast_dvd.mp hdz,by simp⟩
  have hb := Brun.approx_empty d hd (by simp) a m
  simp only [Brun.vol, prod_empty, mul_one, mul_zero, zero_add] at hb
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (by linarith only [(abs_le.mp hb).2])

/-- On any displayed set passing every *original* small payer, an actual
nonunit costs the two-axis tariff or a visit by a far prime. -/
theorem product_loss {R n : ℕ} {a h : ℤ} {A B T : Finset ℤ}
    (hR : 1 ≤ log (R:ℝ)) (hQ : R^2 ≤ X R) (hcut : 0 < cut R)
    (hn : 0 < n) (hk : n.primeFactors.card ≤ X R)
    (hA : A ⊆ axis (X R)) (hB : B ⊆ axis (X R))
    (hu : ∀ u ∈ A, RoughAt R u) (hv : ∀ v ∈ B, RoughAt R v)
    (hT : T ⊆ picture h A B) (hI : T ⊆ Ico a (a+((X R)^2:ℕ)))
    (hpass : ∀ z ∈ T, ∀ q ∈ n.primeFactors, q ≤ X R → ¬(q:ℤ) ∣ z) :
    ((T.filter fun z => ¬z.natAbs.Coprime n).card : ℝ) ≤ productTailDebit R n.primeFactors := by
  let M := middlePrimes R n.primeFactors
  let F := n.primeFactors.filter (cut R < ·)
  have hsub : (T.filter fun z => ¬z.natAbs.Coprime n) ⊆
      M.biUnion (fun q => taken q T) ∪ F.biUnion (fun q => taken q T) := by
    intro z hz
    obtain ⟨hzT,hnot⟩ := mem_filter.mp hz
    obtain ⟨q,hp,hd,hdn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqn := hp.mem_primeFactors hdn hn.ne'
    have hqz := Int.natCast_dvd.mpr hd
    have hqx : X R < q := lt_of_not_ge fun he => hpass z hzT q hqn he hqz
    have ht : z ∈ taken q T := mem_filter.mpr ⟨hzT,hqz⟩
    by_cases H : q ≤ cut R
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hqn,hqx,H⟩,ht⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hqn,lt_of_not_ge H⟩,ht⟩)
  have hcards := (card_le_card hsub).trans (card_union_le ..) |>.trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le)
  have hm : (∑ q ∈ M, ((taken q T).card : ℝ)) ≤ ∑ q ∈ M, productPrimeDebit R q :=
    sum_le_sum fun q hq => taken_price hR hQ hq hA hB hu hv hT
  have hf (q) (hq : q ∈ F) : ((taken q T).card : ℝ) ≤ 1 + (X R:ℝ)^2/cut R := by
    have hh := (mem_filter.mp hq).2
    have hpos : (0:ℝ) < cut R := Nat.cast_pos.mpr hcut
    apply (taken_far (hcut.trans hh) hI).trans
    rw [Nat.cast_pow]
    exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hpos (Nat.cast_le.mpr hh.le)) _
  have hF : F.card ≤ X R := (card_filter_le ..).trans hk
  have hf' : (∑ q ∈ F, ((taken q T).card : ℝ)) ≤ productFarDebit R := calc
    _ ≤ ∑ _q ∈ F, (1 + (X R:ℝ)^2 / cut R) := sum_le_sum hf
    _ = (F.card:ℝ) * (1 + (X R:ℝ)^2 / cut R) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF) (by positivity)
  have hreal := (Nat.cast_le (α:=ℝ)).mpr hcards
  push_cast at hreal
  exact hreal.trans (add_le_add hm hf')

/-- Unconditioned price on any posterior subtrace, with one numerical prime
pool. The complement in this upper bound consists of true original units. -/
theorem eventually_product_loss (ε : ℝ) (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop,
    ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ X R → ∀ a h : ℤ, ∀ A B T : Finset ℤ,
      A ⊆ axis (X R) → B ⊆ axis (X R) →
      (∀ u ∈ A, RoughAt R u) → (∀ v ∈ B, RoughAt R v) → T ⊆ picture h A B →
      T ⊆ Ico a (a+((X R)^2:ℕ)) →
      (∀ z ∈ T, ∀ q ∈ n.primeFactors, q ≤ X R → ¬(q:ℤ) ∣ z) →
      ((T.filter fun z => ¬z.natAbs.Coprime n).card : ℝ) ≤ ε * debitScale R := by
  filter_upwards [eventually_productTailDebit_le ε hε,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with R hbudget hL hR n hn hk a h A B T hA hB hu hv hT hI hpass
  have hQ : R^2 ≤ X R := Nat.pow_le_pow_right hR (by decide : 2 ≤ 100)
  exact (product_loss hL hQ (pow_pos (by omega : 0 < R) 110) hn hk hA hB hu hv hT hI hpass).trans
    (hbudget n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) hk)

end
end Erdos970.Research.Sheet57
