import Submission.Season
import Submission.Place

/-! Realize a logarithmic layout by prime blocks of the color opposite to the labels. -/
namespace E821
open Finset Real

private lemma harvest_large {a : Frame} {l C r u v p : ℕ} (ha : Season a l C r)
    (hu : l*C*4000 < 4*u) (hp : p ∈ fieldLots u v 0) : a.large p := by
  obtain ⟨hpr, hlo, _⟩ := field_coord hp
  have hbig : a.K^4000 < p := by
    rw [ha.K, ← pow_mul]
    exact (Nat.pow_lt_pow_right (by decide) hu).trans_le hlo
  refine ⟨⟨hpr.pos, ?_⟩, ?_⟩
  · intro q hq hle hd
    have he := (Nat.prime_dvd_prime_iff_eq hq hpr).mp hd
    exact hbig.not_ge (he ▸ hle)
  · intro q hq hd
    have he := (Nat.prime_dvd_prime_iff_eq (a.b.prime q hq) hpr).mp hd
    rw [he, ha.P] at hq
    exact disjoint_left.mp (colors u v _ _) hp hq

private lemma harvest_disjoint {u v w x : ℕ} (h : v ≤ w) :
    Disjoint (fieldLots u v 0) (fieldLots w x 0) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have hle : 2^(4*v) ≤ 2^(4*w) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 h)
  exact (field_coord hp).2.2.not_ge (hle.trans (field_coord hq).2.1)

/-- The even lots along the layout give disjoint blocks with sufficient room and mass. -/
theorem harvest {d : ℕ} (hd : Stocks d) (a : Frame) (l C r z : ℕ) (hr : 10 ≤ r)
    (hl : 1 ≤ l) (hz : 1 ≤ z) (hb : 1/(2:ℝ)^z ≤ baseLot d (1000*r))
    (hC : 401*(1000*r)*z ≤ C) (h0 : 4*(1000*r) ≤ 1100*(l*C)) (hd' : d ≤ 1100*(l*C))
    (hs : (1000*r)*(4*(1100*(l*C))) ≤ (2^l)^200) (ha : Season a l C r) :
    ∃ b : Blocks a, b.Ready r := by
  let A := l*C
  let D := 1000*r
  obtain ⟨m, hm, lay⟩ := layout_exists A r l hr hl h0 hs
  let W (j : ℕ) := fieldLots (place A D j) (place A D (j+1)) 0
  let L (j : ℕ) : ℕ := 2^(4*place A D j)
  let B (j : ℕ) : ℕ := 2^(4*place A D (j+1))
  have mono : Monotone (place A D) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [place]
    exact Nat.le_add_right _ _
  have hmin (i : ℕ) : 1100*(l*C) ≤ place A D i := mono (Nat.zero_le i)
  have habove (i : ℕ) : l*C*4000 < 4*place A D i := by
    have := hmin i
    omega
  have hL (i : ℕ) : (∏ j ∈ range i, L j) = 2^botSum A D i :=
    prod_pow_eq_pow_sum (range i) (fun j => 4*place A D j) 2
  let b : Blocks a := {
    m := m
    W := W
    L := L
    B := B
    prime := fun _ _ _ hp => (field_coord hp).1
    large := fun i _ _ hp => harvest_large ha (habove i) hp
    disj := fun _ _ hij _ => harvest_disjoint (mono hij)
    lo := fun _ _ _ hp => (field_coord hp).2.1
    hi := fun _ _ _ hp => (field_coord hp).2.2.le
    cover := by
      intro i hi
      rw [hL, ha.K, ← pow_mul, mul_comm (l*C) 8000, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (lay.cover i hi)
  }
  -- The same exponent budget pays for the number of choices and the loss of mass.
  have hbudget : 2^(z*m) ≤ a.K := by
    rw [ha.K]
    apply Nat.pow_le_pow_right (by decide)
    calc
      z*m ≤ z*(401*D*l) := Nat.mul_le_mul_left z hm
      _ = l*(401*D*z) := by ac_rfl
      _ ≤ l*C := Nat.mul_le_mul_left l hC
  refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [b]
  · exact (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left m hz)).trans hbudget
  · rw [hL, ← pow_mul, ha.X]
    exact Nat.pow_le_pow_right (by decide) lay.big
  · rw [hL, ← pow_mul, ha.X, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) lay.size
  · intro j hj
    unfold B
    rw [← pow_mul, ha.X]
    exact Nat.pow_le_pow_right (by decide) (lay.small j hj)
  · have hB : (∏ j ∈ range m, B j) = 2^topSum A D m :=
      prod_pow_eq_pow_sum (range m) (fun j => 4*place A D (j+1)) 2
    rw [hB, ha.U, ← pow_mul, ← pow_add, ha.X]
    exact Nat.pow_le_pow_right (by decide) lay.room
  · have hD : 1 ≤ D := by unfold D; omega
    have hw (j : ℕ) : 1/(2:ℝ)^z ≤ harm (W j) := by
      refine hb.trans ?_
      unfold W
      rw [place]
      exact block_mass hd (place A D j) D (hd'.trans (hmin j)) hD (h0.trans (hmin j))
    calc
      1/(a.K:ℝ) ≤ 1/(2:ℝ)^(z*m) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbudget)
      _ = ∏ _j ∈ range m, 1/(2:ℝ)^z := by
        rw [prod_const, card_range, one_div_pow, ← pow_mul]
      _ ≤ _ := prod_le_prod (fun _ _ => by positivity) (fun j _ => hw j)

end E821
