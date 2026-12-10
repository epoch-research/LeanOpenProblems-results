import Submission.E773.Ensemble

/-! # Rich angles from distinct witnessed labels

Count the actual retained labels in each angle fiber. Filtering these fibers at
`N ≤ 2 * K * H * count` keeps at least `H / (130 * K)` angles (in division-free
form). Here `H = height l`; the uniform capacity comes from `kBox l`.
-/

namespace E773

noncomputable section
open scoped BigOperators Pointwise

/-- Weighted pigeonholing, without rounding the richness threshold. -/
private theorem syncPigeon14_rich_card {α : Type*} (S : Finset α) (f : α → ℕ)
    {N H K : ℕ} (hN : 0 < N) (hS : S.card ≤ H)
    (hmass : N ≤ K * ∑ a ∈ S, f a) (hcap : ∀ a ∈ S, H * f a ≤ 65 * N) :
    H ≤ 130 * K * (S.filter fun a => N ≤ 2 * K * H * f a).card := by
  classical
  let w (a : α) := 2 * K * H * f a
  let p (a : α) := N ≤ w a
  let A := S.filter p
  let B := S.filter fun a => ¬ p a
  have hsplit : (∑ a ∈ A, w a) + (∑ a ∈ B, w a) = ∑ a ∈ S, w a :=
    Finset.sum_filter_add_sum_filter_not S p w
  have hB : ∑ a ∈ B, w a ≤ H * N := calc
    _ ≤ ∑ _a ∈ B, N := Finset.sum_le_sum fun _a ha =>
      (lt_of_not_ge (Finset.mem_filter.mp ha).2).le
    _ = B.card * N := by simp
    _ ≤ H * N := Nat.mul_le_mul_right N ((Finset.card_filter_le ..).trans hS)
  have hA : ∑ a ∈ A, w a ≤ A.card * (130 * K * N) := calc
    _ ≤ ∑ _a ∈ A, 130 * K * N := Finset.sum_le_sum fun a ha => calc
      w a = (2 * K) * (H * f a) := mul_assoc ..
      _ ≤ (2 * K) * (65 * N) := Nat.mul_le_mul_left _ (hcap a (Finset.mem_filter.mp ha).1)
      _ = 130 * K * N := by ring
    _ = _ := by simp
  have hlower : 2 * (H * N) ≤ ∑ a ∈ S, w a := calc
    _ ≤ 2 * (H * (K * ∑ a ∈ S, f a)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left H hmass)
    _ = (2 * K * H) * ∑ a ∈ S, f a := by ring
    _ = _ := Finset.mul_sum S f _
  change H ≤ 130 * K * A.card
  apply Nat.le_of_mul_le_mul_right _ hN
  calc
    H * N ≤ A.card * (130 * K * N) := by omega
    _ = 130 * K * A.card * N := by ring

/-- If `l ≥ 2`, the possible times per angle have scaled capacity at most `65N`. -/
private theorem syncPigeon14_capacity {l : ℕ} (hl : 2 ≤ l) :
    height l * (kBox l).card ≤ 65 * bigN l := by
  have hH : 0 < height l := pow_pos (by omega : 0 < l) _
  have hHN : height l ≤ bigN l := by
    unfold height bigN
    exact pow_le_pow_right₀ (by omega : 1 ≤ l) (by decide : 4 ≤ 100000)
  have hq := Nat.div_pos hHN hH
  have hcard : (kBox l).card ≤ 65 * (bigN l / height l) := by
    rw [kBox, box, Int.card_Icc]
    push_cast
    omega
  calc
    _ ≤ height l * (65 * (bigN l / height l)) := Nat.mul_le_mul_left _ hcard
    _ = 65 * (height l * (bigN l / height l)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 65 (Nat.mul_div_le ..)

/-- Distinct retained, witnessed angle-time labels give synchronized data at any
budget `M ≥ 130*K`. The frames are selected using the retained labels alone. -/
theorem syncData_of_many_labels_of_linear_loss {l K P M : ℕ} {X Y Z : Finset Plane}
    (R : Finset (Ang × ℤ)) (hl : 2 ≤ l) (hK : 2 ≤ K) (hsize : bigN l ≤ K * R.card)
    (hgeom : ∀ z ∈ R, 0 < z.1.2 ∧ z.1.2 < z.1.1 ∧ z.1.1 ≤ (short l : ℤ) ∧
      (height l : ℤ) ≤ (K : ℤ) * U z.1 ∧ (height l : ℤ) ≤ (K : ℤ) * V z.1 ∧
      IsCoprime (U z.1) (V z.1))
    (hbox : ∀ z ∈ R, z.2 ∈ kBox l)
    (hhit : ∀ z ∈ R, hit (P : ℤ) z.1 z.2 X Y Z) (hM : 130 * K ≤ M) :
    syncData l M P X Y Z := by
  classical
  let S := R.image Prod.fst
  let f (a : Ang) := (R.filter fun z => z.1 = a).card
  let A := S.filter fun a => bigN l ≤ 2 * K * height l * f a
  have witness {a : Ang} (ha : a ∈ S) : ∃ k, (a,k) ∈ R := by
    obtain ⟨⟨b,k⟩, hz, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨k, hz⟩
  have hS_card : S.card ≤ height l := calc
    _ ≤ (pos (short l) ×ˢ pos (short l)).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨k, hk⟩ := witness ha
      obtain ⟨hp, hlt, hd, -⟩ := hgeom (a,k) hk
      dsimp only at hp hlt hd
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hd⟩,
        Finset.mem_Icc.mpr ⟨by omega, hlt.le.trans hd⟩⟩
    _ = height l := by
      have hpos (n : ℕ) : (pos n).card = n := by simp [pos, Int.card_Icc]
      rw [Finset.card_product, hpos, short, height]
      ring
  -- On a fixed first-coordinate fiber, `Prod.snd` is injective into the *true* hit set.
  have hle (a : Ang) : f a ≤ ((kBox l).filter (fun k => hit (P : ℤ) a k X Y Z)).card := by
    apply Finset.card_le_card_of_injOn (Prod.snd : Ang × ℤ → ℤ)
    · intro z hz
      obtain ⟨hzR, he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hbox z hzR, he ▸ hhit z hzR⟩
    · intro z hz z' hz' he
      exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm) he
  have hsum : R.card = ∑ a ∈ S, f a := Finset.card_eq_sum_card_image Prod.fst R
  have hA_card : height l ≤ 130 * K * A.card := by
    apply syncPigeon14_rich_card S f (N := bigN l) (K := K) _ hS_card
    · rwa [← hsum]
    · intro a _
      exact (Nat.mul_le_mul_left _ ((hle a).trans (Finset.card_filter_le ..))).trans
        (syncPigeon14_capacity hl)
    · unfold bigN
      exact pow_pos (by omega : 0 < l) _
  have h2M : 2 * K ≤ M := (Nat.mul_le_mul_right K (by decide : 2 ≤ 130)).trans hM
  have hKM : (K : ℤ) ≤ (M : ℤ) := by omega
  have hkpos : 0 < (K : ℤ) := by omega
  refine ⟨A, ⟨hA_card.trans (Nat.mul_le_mul_right _ hM), ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨k, hk⟩ := witness (Finset.mem_filter.mp ha).1
    obtain ⟨hp, hlt, hd, hu, hv, hc⟩ := hgeom (a,k) hk
    have mono (c : ℤ) (h : (height l : ℤ) ≤ (K : ℤ) * c) : (height l : ℤ) ≤ (M : ℤ) * c :=
      h.trans (Int.mul_le_mul_of_nonneg_right hKM
        (Int.nonneg_of_mul_nonneg_right ((Int.natCast_nonneg _).trans h) hkpos))
    exact ⟨hp, hlt, hd, mono _ hu, mono _ hv, hc⟩
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right (height l) h2M) (hle a))

/-- The polynomial-budget ABI: the absolute exponent is `9`. -/
theorem syncData_of_many_labels {l K P : ℕ} {X Y Z : Finset Plane}
    (R : Finset (Ang × ℤ)) (hl : 2 ≤ l) (hK : 2 ≤ K) (hsize : bigN l ≤ K * R.card)
    (hgeom : ∀ z ∈ R, 0 < z.1.2 ∧ z.1.2 < z.1.1 ∧ z.1.1 ≤ (short l : ℤ) ∧
      (height l : ℤ) ≤ (K : ℤ) * U z.1 ∧ (height l : ℤ) ≤ (K : ℤ) * V z.1 ∧
      IsCoprime (U z.1) (V z.1))
    (hbox : ∀ z ∈ R, z.2 ∈ kBox l) (hhit : ∀ z ∈ R, hit (P : ℤ) z.1 z.2 X Y Z) :
    syncData l (K ^ 9) P X Y Z := by
  apply syncData_of_many_labels_of_linear_loss R hl hK hsize hgeom hbox hhit
  calc
    130 * K ≤ K ^ 8 * K := Nat.mul_le_mul_right _
      ((by decide : 130 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left hK 8))
    _ = K ^ 9 := (pow_succ ..).symm

end
end E773
