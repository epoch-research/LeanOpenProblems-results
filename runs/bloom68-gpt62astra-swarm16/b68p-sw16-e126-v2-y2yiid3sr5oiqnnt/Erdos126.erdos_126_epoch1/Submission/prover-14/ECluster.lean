import Submission.EPSD

/-! ## Size of a common p-adic cluster -/

namespace E126

/-- An energy estimate: each prime can pay at most `B.card * H` in the negative
direction. A positive contribution of `t` from one prime on every ordered
pair therefore bounds the number of vertices in the cluster. -/
theorem cluster_card {B S : Finset ℕ} {p : ℕ} {H t : ℝ} (hp : p ∈ S) (ht : 0 < t)
    (hW₁ : ∀ z∈B.offDiag, t ≤ W p z.1 z.2)
    (hW₂ : ∀ z∈B.offDiag, (∑ q∈S, W q z.1 z.2) ≤ 0)
    (hW₃ : ∀ q∈S, - (B.card:ℝ) * H ≤ ∑ z∈B.offDiag, W q z.1 z.2)
    (hH : 0 ≤ H) : ((B.card : ℝ) - 1) * t ≤ S.card * H := by
  classical
  let E (q : ℕ) : ℝ := ∑ z ∈ B.offDiag, W q z.1 z.2
  change ∀ q ∈ S, - (B.card:ℝ) * H ≤ E q at hW₃
  have hEneg : (∑ q ∈ S, E q) ≤ 0 := by
    simp only [E, Finset.sum_comm (s := S)]
    exact Finset.sum_nonpos hW₂
  have hEp : (B.offDiag.card:ℝ) * t ≤ E p := by
    calc
      _ = ∑ _z ∈ B.offDiag, t := by simp
      _ ≤ _ := Finset.sum_le_sum hW₁
  have hIso := Finset.single_le_sum (f := fun q => E q + (B.card:ℝ) * H)
    (fun q hq => by linarith [hW₃ q hq]) hp
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hIso
  have hoff (hm : 1 ≤ B.card) : (B.offDiag.card:ℝ) = B.card * (B.card - 1 : ℝ) := by
    have hw : B.card * 1 ≤ B.card * B.card := Nat.mul_le_mul_left B.card hm
    rw [Finset.offDiag_card, Nat.cast_sub (by simpa using hw), Nat.cast_mul]
    ring
  by_cases hm : B.card = 0
  · simpa [hm] using (show -t ≤ (S.card:ℝ) * H by
      exact (neg_nonpos.mpr ht.le).trans (mul_nonneg (Nat.cast_nonneg _) hH))
  · have hmp : (0:ℝ) < B.card := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [hoff (by omega)] at hEp
    have hmH := mul_nonneg hmp.le hH
    have hh : (B.card:ℝ) * ((B.card - 1 : ℝ) * t) ≤ B.card * ((S.card:ℝ) * H) := by
      nlinarith only [hEp,hIso,hEneg,hmH]
    exact le_of_mul_le_mul_left hh hmp

theorem cluster_le (B S : Finset ℕ) {p : ℕ} {H t : ℝ} (hp : p ∈ S) (ht : 0 < t)
    (hS : ∀ q∈S, Nat.Prime q) (hB : ∀ b∈B, 0 < b)
    (hpos : ∀ a∈B, ∀ b∈B, a ≠ b → t ≤ W p a b)
    (hneg : ∀ a∈B, ∀ b∈B, a ≠ b → (∑ q ∈ S, W q a b) ≤ 0)
    (hbound : ∀ q∈S, ∀ a∈B, ∀ b∈B, a ≠ b →
      (wp q a b : ℝ) * L q ≤ H ∧ (wm q a b : ℝ) * L q ≤ H)
    (hH : 0 ≤ H) : (B.card:ℝ) ≤ 1 + S.card * H / t := by
  classical
  have hL {q} (hq : q ∈ S) : 0 < L q :=
    Real.log_pos (by exact_mod_cast (hS q hq).one_lt)
  have hE (q) (hq : q ∈ S) : - (B.card:ℝ) * H ≤ ∑ z ∈ B.offDiag, W q z.1 z.2 := by
    let M := ⌊H / L q⌋₊
    have hML : (M : ℝ) * L q ≤ H :=
      (le_div_iff₀ (hL hq)).mp (Nat.floor_le (div_nonneg hH (hL hq).le))
    have hqM : ∀ a∈B, ∀ b∈B, a≠b → wp q a b ≤ M ∧ wm q a b ≤ M := by
      intro a ha b hb hab
      obtain ⟨hs,hd⟩ := hbound q hq a ha b hb hab
      exact ⟨Nat.le_floor ((le_div_iff₀ (hL hq)).mpr hs),
        Nat.le_floor ((le_div_iff₀ (hL hq)).mpr hd)⟩
    have hsum := sum_W_ge B (hS q hq) hB hqM
    nlinarith only [hsum, mul_le_mul_of_nonneg_left hML (Nat.cast_nonneg B.card : (0:ℝ) ≤ _)]
  have hc := cluster_card hp ht
    (fun z hz => let h := Finset.mem_offDiag.mp hz; hpos z.1 h.1 z.2 h.2.1 h.2.2)
    (fun z hz => let h := Finset.mem_offDiag.mp hz; hneg z.1 h.1 z.2 h.2.1 h.2.2)
    hE hH
  linarith [(le_div_iff₀ ht).mpr hc]

end E126
