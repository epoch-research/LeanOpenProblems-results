import Submission.FactorialPairs

/-!
# A power bound for the support of factorials

For `B^1000 ≤ p ≤ B^1001`, a set of `B^503` values can account for fewer than `B^997`
positions. This estimate is pointwise in the prime and uses no character sum estimates.
-/

set_option exponentiation.threshold 4000

namespace Erdos478
open Finset
variable {B p : ℕ} {S A : Finset ℕ}

lemma pow_slack {a m n : ℕ} (hB : 0 < B) (ha : a ≤ B) (hmn : m < n) : a * B^m ≤ B^n := by
  calc
    _ ≤ B * B^m := Nat.mul_le_mul_right _ ha
    _ = B^(m+1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right hB hmn

lemma core_large (hb : 24 ≤ B) (hp : p ≤ B^1001) (hS : ∀ u ∈ S, u < p) (hs : B^997 ≤ #S) :
    B^996 ≤ #(core S (B^17) (B^300) (B^295)) := by
  have hB : 0 < B := by omega
  have he := card_core S (B^17) (B^295) hS (Nat.pow_pos (n := 300) hB)
    (Q := B^701) (hp.trans (by ring_nf; exact le_rfl))
  have h₁ : B^17 ≤ B^295 := Nat.pow_le_pow_right hB (by decide)
  have h₂ : 1 ≤ B^295 := Nat.pow_pos hB
  have h₃ : B^300 ≤ B^996 := Nat.pow_le_pow_right hB (by decide)
  have h₄ : B^701 * (B^17 + 1 + B^295) ≤ 3 * B^996 := by
    calc
      _ ≤ B^701 * (B^295 + B^295 + B^295) := by gcongr
      _ = _ := by ring
  have h₅ : 5 * B^996 ≤ B^997 := pow_slack hB (by omega) (by decide)
  omega

private lemma clash {T C D N : ℕ} (ht : 0 < T)
    (hc : T^2 ≤ C * (T * D^3 + 6 * N^5 * D^7))
    (h₁ : 4 * C * D^3 ≤ T) (h₂ : 24 * C * N^5 * D^7 ≤ T^2) : False := by
  nlinarith only [hc, Nat.mul_le_mul_right T h₁, h₂, Nat.pow_pos (n := 2) ht]

private lemma clash_powers {T M : ℕ} (hb : 24 ≤ B) (hp : p ≤ B^1001)
    (hM : M ≤ B^503) (ht : B^1568 ≤ T)
    (hc : T^2 ≤ p*M * (T * (B^17)^3 + 6 * (B^300)^5 * (B^17)^7)) : False := by
  have hB : 0 < B := by omega
  have hC : p*M ≤ B^1504 := (Nat.mul_le_mul hp hM).trans (by ring_nf; exact le_rfl)
  apply clash ((Nat.pow_pos hB).trans_le ht) hc
  · calc
      _ ≤ 4 * B^1504 * (B^17)^3 := by gcongr
      _ = 4 * B^1555 := by ring
      _ ≤ B^1568 := pow_slack hB (by omega) (by decide)
      _ ≤ T := ht
  · calc
      _ ≤ 24 * B^1504 * (B^300)^5 * (B^17)^7 := by gcongr
      _ = 24 * B^3123 := by ring
      _ ≤ B^3136 := pow_slack hB hb (by decide)
      _ = (B^1568)^2 := by ring
      _ ≤ T^2 := Nat.pow_le_pow_left ht _

/-- A small dictionary cannot contain factorials from too many positions. -/
theorem sparse (hb : 24 ≤ B) (hp : p.Prime) (hl : B^1000 ≤ p) (hu : p ≤ B^1001)
    (hS : ∀ u ∈ S, u < p) (hA : ∀ u ∈ S, value p u ∈ A) (ha : #A ≤ B^503) : #S < B^997 := by
  have hB : 0 < B := by omega
  by_contra! hs
  let U := core S (B^17) (B^300) (B^295)
  have hU : B^996 ≤ #U := core_large hb hu hS hs
  have hD : 0 < B^17 := Nat.pow_pos hB
  have hQ : p ≤ B^984 * B^17 := hu.trans (by ring_nf; exact le_rfl)
  have h₁ : 2 * B^984 ≤ #U := (pow_slack hB (by omega) (show 984 < 996 by decide)).trans hU
  have h₂ : 4 * B^984 * B^1007 ≤ (#U)^2 := by
    calc
      _ = 4 * B^1991 := by ring
      _ ≤ B^1992 := pow_slack hB (by omega) (by decide)
      _ = (B^996)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hU _
  have h₃ : #A * #A ≤ B^1006 := (Nat.mul_le_mul ha ha).trans (by ring_nf; exact le_rfl)
  have h₄ : 2 * B^1006 ≤ B^1007 := pow_slack hB (by omega) (by decide)
  have h₅ : 4 * B^1006 * (B^17 * B^17 * B^973) ≤ (B^1007)^2 := by
    calc
      _ = 4 * B^2013 := by ring
      _ ≤ B^2014 := pow_slack hB (by omega) (by decide)
      _ = _ := by ring
  have h₆ : ∀ u ∈ U, u < p := fun _ he => hS _ (mem_core.mp he).1
  have h₇ : ∀ u ∈ U, value p u ∈ A := fun _ he => hA _ (mem_core.mp he).1
  obtain ⟨d,h,hh,hd,hD',V,hV,hm⟩ := exists_matches (value p) hD (Nat.pow_pos hB) h₆ hQ h₇
    h₁ h₂ (Nat.pow_pos hB) h₃ h₄ (Nat.pow_pos hB) h₅
  have hNp : B^300 * B^300 ≤ p := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right hB (by decide)).trans hl
  have hc := match_bound hp hS hA hh hd hD' (Nat.pow_le_pow_right hB (show 17 ≤ 300 by decide))
    hNp V hm
  have ht : B^1568 ≤ #V * (B^300 * B^295) := by
    calc
      _ = B^973 * (B^300 * B^295) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hV
  exact clash_powers hb hu ha ht hc

lemma choose_scale (hp : (2^1000)^1000 ≤ p) :
    ∃ B : ℕ, 2^1000 ≤ B ∧ B^1000 ≤ p ∧ p ≤ B^1001 := by
  let P := fun n : ℕ => n^1000 ≤ p
  have h₀ : 2^1000 ≤ p := (Nat.le_pow (by decide : 0 < 1000)).trans hp
  let B := Nat.findGreatest P p
  have hB : 2^1000 ≤ B := Nat.le_findGreatest (P := P) h₀ hp
  have hl : B^1000 ≤ p := Nat.findGreatest_spec (P := P) h₀ hp
  have hu : p < (B+1)^1000 := by
    by_contra! he
    have h' : B+1 ≤ p := (Nat.le_pow (by decide : 0 < 1000)).trans he
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self B) h' he
  refine ⟨B,hB,hl,hu.le.trans ?_⟩
  have hb : 1 ≤ B := (Nat.one_le_pow _ _ (show 0 < 2 by decide)).trans hB
  calc
    _ ≤ (2*B)^1000 := Nat.pow_le_pow_left (by omega) _
    _ = 2^1000 * B^1000 := by rw [mul_pow]
    _ ≤ B * B^1000 := Nat.mul_le_mul_right _ hB
    _ = B^1001 := by rw [pow_succ B 1000, mul_comm]

/-- An elementary pointwise lower bound stronger than the square root. -/
theorem support_power (hp : p.Prime) (hp' : (2^1000)^1000 ≤ p) :
    p^503 < (((Ico 1 p).image (fun k => Nat.factorial k % p)).card)^1001 := by
  obtain ⟨B,hb,hl,hu⟩ := choose_scale hp'
  have hB : 24 ≤ B := le_trans (show 24 ≤ 2^5 by decide) ((Nat.pow_le_pow_right (by decide) (show 5 ≤ 1000 by decide)).trans hb)
  have hs : B^997 ≤ #(Ico 1 p) := by
    rw [Nat.card_Ico]
    have he : B^997 < B^1000 := Nat.pow_lt_pow_right (by omega) (by decide)
    omega
  have ha : B^503 < #((Ico 1 p).image (value p)) := by
    by_contra! ha
    exact hs.not_gt (sparse hB hp hl hu (fun _ h => (mem_Ico.mp h).2)
      (fun _ h => mem_image_of_mem (value p) h) ha)
  calc
    _ ≤ (B^1001)^503 := Nat.pow_le_pow_left hu _
    _ = (B^503)^1001 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ < _ := Nat.pow_lt_pow_left ha (by decide)

end Erdos478
