import FormalConjecturesUtil

/-! Bounding families of vertices with unusually divisible sums at the same prime. -/

namespace Erdos126

theorem bucket_boost31 {p k a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : b ≠ c) (hk : (2*a).factorization p < k)
    (h₁ : p^k ∣ a + b) (h₂ : p^k ∣ a + c) :
    k ≤ (Nat.dist b c).factorization p ∧ (b+c).factorization p = (2*a).factorization p := by
  constructor
  · apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').mp
    rcases le_total b c with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₂ h₁
    · rw [Nat.dist_eq_sub_of_le_right h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₁ h₂
  · have ha' : 2*a ≠ 0 := by positivity
    have hbc' : b+c ≠ 0 := by positivity
    have hsum : p^k ∣ 2*a + (b+c) := by
      simpa only [show 2*a + (b+c) = (a+b)+(a+c) by ring] using dvd_add h₁ h₂
    have hiff (j : ℕ) (hj : j ≤ k) : j ≤ (b+c).factorization p ↔ j ≤ (2*a).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hbc', ← hp.pow_dvd_iff_le_factorization ha']
      have hd := (pow_dvd_pow p hj).trans hsum
      exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr hd, fun h => (Nat.dvd_add_iff_right h).mpr hd⟩
    have hlo := (hiff _ hk.le).2 le_rfl
    have hhi := (hiff ((2*a).factorization p + 1) hk).not.mpr (Nat.not_succ_le_self _)
    omega

theorem bucket_boost_log31 {p k a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : b ≠ c) (hk : (2*a).factorization p < k)
    (h₁ : p^k ∣ a + b) (h₂ : p^k ∣ a + c) :
    (k - (2*a).factorization p : ℕ) * Real.log p ≤
      (((Nat.dist b c).factorization p : ℝ) - (b+c).factorization p) * Real.log p := by
  obtain ⟨hd, hs⟩ := bucket_boost31 hp ha hb hne hk h₁ h₂
  rw [hs, Nat.cast_sub hk.le]
  gcongr

theorem opp_trans31 {p a b c : ℕ} {T : ℝ}
    (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hne : b ≠ c)
    (hT : 0 < T)
    (h₁ : T ≤ ((a+b).factorization p - (2*a).factorization p : ℕ) * Real.log p)
    (h₂ : T ≤ ((a+c).factorization p - (2*a).factorization p : ℕ) * Real.log p) :
    T ≤ (((Nat.dist b c).factorization p : ℝ) - (b+c).factorization p) * Real.log p := by
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  have hk' : T ≤ (k - (2*a).factorization p : ℕ) * Real.log p := by
    dsimp only [k]
    rcases le_total ((a+b).factorization p) ((a+c).factorization p) with h|h
    · simpa only [min_eq_left h] using h₁
    · simpa only [min_eq_right h] using h₂
  have hk : (2*a).factorization p < k := by
    by_contra! h
    simp only [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul] at hk'
    exact (not_lt_of_ge hk') hT
  refine hk'.trans (bucket_boost_log31 hp ha hb hne hk ?_ ?_)
  · exact (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left _ _)
  · exact (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right _ _)

/-- Bound a bucket using the boost at a distinguished prime and energy bounds at the rest. -/
theorem aggregate_bucket6 {B S : Finset ℕ} {p : ℕ} {L T : ℝ} (K : ℕ × ℕ → ℕ → ℝ)
    (hp : p ∈ S) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hedge : ∀ z ∈ B.offDiag, ∑ q ∈ S, K z q ≤ 0)
    (hpedge : ∀ z ∈ B.offDiag, T ≤ K z p)
    (henergy : ∀ q ∈ S, q ≠ p → -(B.card : ℝ) * L ≤ ∑ z ∈ B.offDiag, K z q) :
    (B.card : ℝ) * T ≤ T + S.card * L := by
  classical
  have hall : ∑ q ∈ S, ∑ z ∈ B.offDiag, K z q ≤ 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_nonpos hedge
  have hrem := Finset.sum_le_sum (s := S.erase p) (f := fun _ ↦ -(B.card : ℝ) * L)
    (g := fun q ↦ ∑ z ∈ B.offDiag, K z q)
    (fun q hq ↦ henergy q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1)
  have hkey := Finset.sum_le_sum hpedge
  simp only [Finset.sum_const, nsmul_eq_mul] at hrem hkey
  rw [← Finset.add_sum_erase S (fun q ↦ ∑ z ∈ B.offDiag, K z q) hp] at hall
  have hbr : (S.erase p).card ≤ S.card := Finset.card_le_card (Finset.erase_subset p S)
  have hneg : -(B.card : ℝ) * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hL
  have hrem' := mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hbr : ((S.erase p).card:ℝ) ≤ S.card) hneg
  by_cases hz : B.card = 0
  · rw [hz]; simp only [Nat.cast_zero, zero_mul]; exact add_nonneg hT (mul_nonneg (Nat.cast_nonneg _) hL)
  have hB : (1:ℕ) ≤ B.card := Nat.one_le_iff_ne_zero.mpr hz
  have hcard := Nat.mul_le_mul_left B.card hB
  simp only [Nat.mul_one] at hcard
  rw [Finset.offDiag_card, Nat.cast_sub hcard, Nat.cast_mul] at hkey
  have hpos : 0 < (B.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  nlinarith only [hall, hrem, hkey, hrem']

theorem scaled_card_le_of_cover24 {α ι : Type*} {A E : Finset α} {I : Finset ι}
    {C : ι → Finset α} {T U : ℝ} (hT : 0 ≤ T)
    (hcov : ∀ b ∈ A, b ∈ E ∨ ∃ i ∈ I, b ∈ C i)
    (hcell : ∀ i ∈ I, ((C i).card : ℝ) * T ≤ U) :
    (A.card : ℝ) * T ≤ (E.card : ℝ) * T + (I.card : ℝ) * U := by
  classical
  have hsub : A ⊆ E ∪ I.biUnion C := by
    intro b hb
    simpa only [Finset.mem_union, Finset.mem_biUnion] using hcov b hb
  have hcard : A.card ≤ E.card + ∑ i ∈ I, (C i).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hcast : (A.card : ℝ) ≤ E.card + ∑ i ∈ I, ((C i).card : ℝ) := by
    exact_mod_cast hcard
  calc
    (A.card : ℝ) * T ≤ ((E.card : ℝ) + ∑ i ∈ I, ((C i).card : ℝ)) * T :=
      mul_le_mul_of_nonneg_right hcast hT
    _ = (E.card : ℝ) * T + ∑ i ∈ I, (C i).card * T := by rw [add_mul, Finset.sum_mul]
    _ ≤ (E.card : ℝ) * T + ∑ _i ∈ I, U := add_le_add_right (Finset.sum_le_sum hcell) _
    _ = _ := by simp

theorem weighted_pivot_cover24 {α β γ : Type*} {A E : Finset α} {P : Finset β} {S : Finset γ}
    {T U : ℝ} (hT : 0 ≤ T) (B : β → γ → Finset α)
    (hcov : ∀ b ∈ A, b ∈ E ∨ ∃ a ∈ P, ∃ p ∈ S, b ∈ B a p)
    (hcell : ∀ a ∈ P, ∀ p ∈ S, ((B a p).card : ℝ) * T ≤ U) :
    (A.card : ℝ) * T ≤ E.card * T + P.card * S.card * U := by
  have h := scaled_card_le_of_cover24 (A := A) (E := E) (U := U) (I := P ×ˢ S) (C := fun i => B i.1 i.2)
      hT (fun b hb => ?_) (fun i hi => ?_)
  · simpa using h
  · rcases hcov b hb with he | ⟨a, ha, p, hp, hc⟩
    · exact Or.inl he
    · exact Or.inr ⟨(a, p), Finset.mem_product.mpr ⟨ha, hp⟩, hc⟩
  · exact hcell _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2

theorem raw_star_cover24 {A E P S : Finset ℕ} {U T : ℝ} (hT : 0 ≤ T)
    {w : ℕ → ℕ → ℕ → ℝ}
    (hcov : ∀ b ∈ A, b ∉ E → ∃ a ∈ P, ∃ p ∈ S, T ≤ w p a b)
    (hcell : ∀ a ∈ P, ∀ p ∈ S, ∀ B ⊆ A, (∀ b ∈ B, T ≤ w p a b) →
      (B.card : ℝ) * T ≤ U) :
    (A.card : ℝ) * T ≤ E.card * T + P.card * S.card * U := by
  classical
  let B : ℕ → ℕ → Finset ℕ := fun a p => A.filter (T ≤ w p a ·)
  apply weighted_pivot_cover24 hT B
  · intro b hb
    by_cases he : b ∈ E
    · exact Or.inl he
    · obtain ⟨a, ha, p, hp, hw⟩ := hcov b hb he
      exact Or.inr ⟨a, ha, p, hp, Finset.mem_filter.mpr ⟨hb, hw⟩⟩
  · intro a ha p hp
    exact hcell a ha p hp (B a p) (Finset.filter_subset ..)
      (fun b hb => (Finset.mem_filter.mp hb).2)

end Erdos126
