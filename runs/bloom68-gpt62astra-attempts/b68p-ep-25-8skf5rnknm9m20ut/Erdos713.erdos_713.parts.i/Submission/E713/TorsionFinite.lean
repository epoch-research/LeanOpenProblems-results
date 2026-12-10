import Submission.E713.TorsionRows

/-! # A finite sufficient error scale for the power-order obstruction -/

namespace E713.Torsion
open Round SimpleGraph Finset
noncomputable section

/-- Allow the coarse comparison `n ≤ 2m` here. Only the last comparison of
orders, after the exact exponent conclusion, needs a one-percent window. -/
private lemma quarter_budget {n m t b d T E : ℕ} (hn : 0 < n) (hscale : 128000*t ≤ n)
    (hm : n ≤ 2*m) (hb : b ≤ 70*t*n) (hd : d ≤ 54*t*n + T + E)
    (hT : 1024*T ≤ n^2) (hE : 1024*E ≤ n^2) : 4*(b+4*d) < m^2 := by
  have ht := Nat.mul_le_mul_right n hscale
  have hsq := Nat.mul_le_mul hm hm
  have hp : 0 < n^2 := by positivity
  nlinarith only [ht, hsq, hp, hb, hd, hT, hE]

variable {V : Type*} [Fintype V] (G : SimpleGraph V) {D : Steiner V} {t : ℕ}

open Classical in
/-- Finite, with the original ordered tail and the full diagonal cost explicit. -/
theorem powerNear_of_model (M : D.AffineModel t) (hs : SoundAt G D) (hn : 0 < Fintype.card V)
    (hscale : 128000*t ≤ Fintype.card V)
    (hT : 1024 * tail G 4 ≤ (Fintype.card V)^2)
    (hE : 1024 * (2 * G.edgeFinset.card) ≤ (Fintype.card V)^2) : PowerNear (Fintype.card V) := by
  classical
  let n := Fintype.card V
  let m := Fintype.card M.K
  have h₁ : n ≤ m+t := M.order_lower
  have h₂ : m ≤ n+12*t := M.order_upper
  change 128000*t ≤ n at hscale
  have hmn : m ≤ 2*n := by omega
  have ht : loss (Valid M) ≤ 18*t*n := M.table
  have hb : loss (BlockWitness (labelledRows G M) M.c) ≤ 70*t*n := by
    apply (witness_budget G M hs).trans
    exact (Nat.add_le_add ht (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmn) M.unused_labels)).trans_eq (by ring)
  have hd : ∑ w, defect (labelledRows G M w) M.c ≤ 54*t*n + tail G 4 + 2*G.edgeFinset.card := by
    apply (defect_budget G M hs).trans
    exact Nat.add_le_add_right (Nat.add_le_add_right ((Nat.mul_le_mul_left 3 ht).trans_eq (by ring)) _) _
  have h := exponent_of_rows (labelledRows G M) M.c
    (quarter_budget hn hscale (show n ≤ 2*m by omega) hb hd hT hE)
  have finish (p : ℕ) [Fact p.Prime] (hp : p = 2 ∨ p = 3) (he : ∀ x : M.K, p • x = 0) : PowerNear n := by
    obtain ⟨k,hk⟩ := prime_power_card he
    rw [Nat.card_eq_fintype_card] at hk
    change m = p^k at hk
    exact ⟨p,k,hp,by rw [← hk]; omega,by rw [← hk]; omega⟩
  rcases h with he | ⟨he,_⟩
  · exact finish 2 (Or.inl rfl) he
  · exact finish 3 (Or.inr rfl) he

end
end E713.Torsion
