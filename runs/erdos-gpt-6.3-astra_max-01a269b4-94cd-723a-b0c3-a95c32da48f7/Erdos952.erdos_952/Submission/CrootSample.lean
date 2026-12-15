import Submission.Hoeffding

/-! A positive proportion of tuples approximate the sumset averages off a small exceptional set. -/
noncomputable section
namespace Moat.Croot
open Finset
open scoped BigOperators Pointwise

def approx (A : Finset GaussianInt) (x : GaussianInt) : ℝ :=
  𝔼 a ∈ A, if x+a ∈ A+A then (1:ℝ) else 0

def emp {n : ℕ} (A : Finset GaussianInt) (p : Fin n → GaussianInt) (x : GaussianInt) : ℝ :=
  𝔼 i, if x+p i ∈ A+A then (1:ℝ) else 0

private theorem card_support {b : ℕ} {A : Finset GaussianInt} (ha : A.Nonempty)
    (hd : ((A+A).card:ℝ) ≤ E b * A.card) :
    (((A+A)-A).card:ℝ) ≤ E b ^ 3 * A.card := by
  have h := NNRat.cast_mono (K := ℝ)
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ha A 2 1)
  rw [two_nsmul, one_nsmul] at h
  push_cast at h
  have hr := (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ha))).mpr hd
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 3)
    (Nat.cast_nonneg _))

private theorem sample_size_le {b : ℕ} (hb : 100 ≤ b) : 1000*(10*b)*(4*b^3)^2 ≤ b^13 := by
  have h6 : 160000 ≤ b^6 := le_trans (by norm_num : 160000 ≤ 100^6) (Nat.pow_le_pow_left hb 6)
  calc
    _ = 160000 * b^7 := by ring
    _ ≤ b^6 * b^7 := Nat.mul_le_mul_right _ h6
    _ = _ := by ring

private theorem scaled_error_le_one {b : ℕ} (hb : 100 ≤ b) :
    2 * (↑(4 * b^3 : ℕ) : ℝ) * E b ^ 3 * E (-(↑(10*b):ℤ)) ≤ 1 := by
  have hbE : (b:ℝ) ≤ E b := by rw [← E_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n:=b)).le
  calc
    _ ≤ E 3 * E b ^ 3 * E b ^ 3 * E (-(↑(10*b):ℤ)) := by
      push_cast
      rw [show E 3 = 8 by norm_num [E], ← mul_assoc, show (2:ℝ)*4 = 8 by norm_num]
      gcongr
    _ ≤ 1 := by
      rw [E_pow, E_mul, E_mul, E_mul]
      apply E_le_one
      omega

private theorem half_good {α : Type*} (F : Finset α) (f : α → ℕ)
    {a : ℕ} (ha : 0 < a) (h : 2 * ∑ p ∈ F, f p ≤ F.card * a) :
    F.card ≤ 2 * (F.filter (fun p ↦ f p ≤ a)).card := by
  have hu : 2 * (F.filter (fun p ↦ ¬ f p ≤ a)).card ≤ F.card := by
    refine Nat.le_of_mul_le_mul_right ?_ ha
    rw [mul_assoc, ← smul_eq_mul _ a, ← sum_const, sum_filter]
    refine le_trans (Nat.mul_le_mul_left 2 <| sum_le_sum fun p _ ↦ ?_) h
    split
    · exact le_of_not_ge ‹_›
    · exact Nat.zero_le _
  have hpart := card_filter_add_card_filter_not (s:=F) fun p ↦ f p ≤ a
  omega

/-- Count bad pairs by points of `H` and then by samples of `F`. At least half the samples
have at most `a/c` bad points when the per-point failure rate `q` is small enough. -/
private theorem many_small {α β : Type*} (F : Finset α) (H : Finset β)
    (bad : α → β → Prop) [∀ p x, Decidable (bad p x)] {c a : ℕ} {q : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ H, ((F.filter fun p ↦ bad p x).card : ℝ) ≤ q * F.card)
    (hq : 2 * c * (H.card:ℝ) * q ≤ a) :
    F.card ≤ 2 * (F.filter fun p ↦ c * (H.filter (bad p)).card ≤ a).card := by
  apply half_good _ _ ha
  rw [← mul_sum]
  have hex : (∑ p ∈ F, (H.filter (bad p)).card) = ∑ x ∈ H, (F.filter (fun p ↦ bad p x)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow bad
  rw [hex]
  have hs := sum_le_card_nsmul H _ _ h
  rw [nsmul_eq_mul] at hs
  have hr : (2:ℝ) * (c * ∑ x ∈ H, ((F.filter fun p ↦ bad p x).card:ℝ)) ≤ F.card * (a:ℝ) := by
    calc
      _ ≤ 2 * (c * (H.card * (q * (F.card:ℝ)))) := by gcongr
      _ = F.card * (2 * c * (H.card:ℝ) * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  exact_mod_cast hr

theorem many_good {b : ℕ} (hb : 100 ≤ b) (A : Finset GaussianInt) (ha : A.Nonempty)
    (hd : ((A+A).card:ℝ) ≤ E b * A.card) :
    let t := b^3
    let n := b^13
    let F := Fintype.piFinset (fun _ : Fin n ↦ A)
    ∃ G ⊆ F, F.card ≤ 2*G.card ∧ ∀ p ∈ G, ∃ B : Finset GaussianInt,
       4*t*B.card ≤ A.card ∧ ∀ x ∉ B, |emp A p x - approx A x| ≤ (1:ℝ)/(4*(t:ℝ)) := by
  intro t n F
  let H := (A+A)-A
  let q := E (-(↑(10*b):ℤ))
  let bad (p : Fin n → GaussianInt) (x : GaussianInt) :=
    (1:ℝ)/(4*(t:ℝ)) < |emp A p x - approx A x|
  have hbad (x : GaussianInt) (_hx : x ∈ H) :
      ((F.filter fun p ↦ bad p x).card : ℝ) ≤ q * F.card := by
    have hu : 1 ≤ 4*t := by unfold t; exact Nat.succ_le_of_lt (by positivity)
    have h := sample_concentration A ha (fun a ↦ if x+a ∈ A+A then (1:ℝ) else 0)
      (by intro a _; split <;> simp) n (10*b) (4*t) (by omega) hu (sample_size_le hb)
    simpa only [q, Nat.cast_mul, Nat.cast_ofNat] using! h
  have hq : 2 * (↑(4*t):ℝ) * H.card * q ≤ A.card := by
    have hH : (H.card:ℝ) ≤ E b ^ 3 * A.card := card_support ha hd
    calc
      _ ≤ 2 * (↑(4*t):ℝ) * (E b^3 * A.card) * q := by unfold q; gcongr
      _ = 2 * (↑(4*t):ℝ) * E b^3 * q * A.card := by ring
      _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) (scaled_error_le_one hb)
  let B p := H.filter (bad p)
  refine ⟨F.filter fun p ↦ 4*t*(B p).card ≤ A.card, filter_subset ..,
    many_small F H bad (card_pos.mpr ha) hbad hq, ?_⟩
  intro p hp
  obtain ⟨hp, hB⟩ := mem_filter.mp hp
  refine ⟨B p, hB, fun x hx ↦ ?_⟩
  by_cases hxH : x ∈ H
  · exact le_of_not_gt (fun h ↦ hx (mem_filter.mpr ⟨hxH,h⟩))
  -- Outside `H` no translate by an element of `A` can lie in the sumset.
  have hout (a : GaussianInt) (ha : a ∈ A) : x + a ∉ A+A :=
    fun h ↦ hxH (mem_sub.mpr ⟨x+a, h, a, ha, add_sub_cancel_right _ _⟩)
  have hemp : emp A p x = 0 :=
    expect_eq_zero fun i _ ↦ if_neg (hout _ (Fintype.mem_piFinset.mp hp i))
  have happ : approx A x = 0 := expect_eq_zero fun a ha ↦ if_neg (hout a ha)
  rw [hemp, happ, sub_zero, abs_zero]
  positivity

end Moat.Croot
