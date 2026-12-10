import Submission.Common

/-! Decomposition of the excess into prime-power levels and localization of its
positive contributions using the height bound. -/

namespace Erdos126Aux.EnergyUpper

open Finset

/-- Signed contribution from one divisibility test, at modulus `q`. -/
def level (q : ℕ) (xy : ℕ × ℕ) : ℝ :=
  (if q ∣ xy.1 + xy.2 then 1 else 0) - (if q ∣ Nat.dist xy.1 xy.2 then 1 else 0)

private theorem factorization_eq_sum {p n K : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hK : n.factorization p ≤ K) :
    (n.factorization p : ℝ) = ∑ k ∈ range K, if p ^ (k + 1) ∣ n then 1 else 0 := by
  have heq : (range K).filter (fun k => p ^ (k + 1) ∣ n) = range (n.factorization p) := by
    ext k
    simp only [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hn]
    omega
  rw [sum_boole, heq, card_range]

theorem excess_eq_sum_levels {p x y K : ℕ} (hp : p.Prime) (hx : 0 < x) (hne : x ≠ y)
    (hs : (x + y).factorization p ≤ K) (hd : (Nat.dist x y).factorization p ≤ K) :
    excess p x y = ∑ k ∈ range K, level (p ^ (k + 1)) (x, y) := by
  simp only [excess, level, sum_sub_distrib]
  rw [factorization_eq_sum hp (show x + y ≠ 0 by omega) hs,
    factorization_eq_sum hp (Nat.dist_pos_of_ne hne).ne' hd]

/-- At level `k + 1` only elements in this set need be retained: the interval
starts at the valuation of the element and has length `L`. -/
def active (p L k : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.filter fun x => k ∈ Ico (x.factorization p) (x.factorization p + L)

/-- The valuation in excess of the common GCD is bounded by the logarithm of
the sum of the two entries of the reduced ratio. -/
private theorem val_sum_le {p x y H : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hb : ht x y ≤ H) :
    (x + y).factorization p ≤ min (x.factorization p) (y.factorization p) + Nat.log p (2 * H) := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hxg : g ∣ x := Nat.gcd_dvd_left x y
  have hyg : g ∣ y := Nat.gcd_dvd_right x y
  have hsg := Nat.dvd_add hxg hyg
  have hs : 0 < x + y := by omega
  have hq := Nat.div_pos (Nat.le_of_dvd hs hsg) hg
  have hsmall : (x + y) / g ≤ 2 * H := by
    have h₁ : x / g ≤ H := (Nat.div_le_div_right (le_max_left x y)).trans hb
    have h₂ : y / g ≤ H := (Nat.div_le_div_right (le_max_right x y)).trans hb
    rw [Nat.add_div_of_dvd_right hxg]
    omega
  have hv := Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hq.ne').trans hsmall)
  rw [Nat.factorization_div hsg, Finsupp.tsub_apply] at hv
  have h₁ := ((Nat.factorization_le_iff_dvd hg.ne' hx.ne').mpr hxg) p
  have h₂ := ((Nat.factorization_le_iff_dvd hg.ne' hy.ne').mpr hyg) p
  omega

private theorem dvd_dist {q x y : ℕ} (hx : q ∣ x) (hy : q ∣ y) : q ∣ Nat.dist x y :=
  Nat.dvd_add (Nat.dvd_sub hx hy) (Nat.dvd_sub hy hx)

private theorem mem_windows {p x y H k : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hb : ht x y ≤ H) (hs : p ^ (k + 1) ∣ x + y) (hd : ¬ p ^ (k + 1) ∣ Nat.dist x y) :
    k ∈ Ico (x.factorization p) (x.factorization p + Nat.log p (2 * H)) ∧
    k ∈ Ico (y.factorization p) (y.factorization p + Nat.log p (2 * H)) := by
  have hnx : ¬ p ^ (k + 1) ∣ x := fun h => hd (dvd_dist h ((Nat.dvd_add_iff_right h).mpr hs))
  have hny : ¬ p ^ (k + 1) ∣ y := fun h => hd (dvd_dist ((Nat.dvd_add_iff_left h).mpr hs) h)
  rw [hp.pow_dvd_iff_le_factorization hx.ne'] at hnx
  rw [hp.pow_dvd_iff_le_factorization hy.ne'] at hny
  rw [hp.pow_dvd_iff_le_factorization (show x + y ≠ 0 by omega)] at hs
  have hupper := val_sum_le hp hx hy hb
  simp only [mem_Ico]
  omega

/-- At an absolute level `k + 1`, deleting all inactive elements cannot
decrease the signed sum. -/
theorem sum_level_le_active {p H : ℕ} {B : Finset ℕ} (hp : p.Prime)
    (hb : ∀ x ∈ B, 0 < x) (hbound : ∀ x ∈ B, ∀ y ∈ B, ht x y ≤ H) (k : ℕ) :
    ∑ xy ∈ B.offDiag, level (p ^ (k + 1)) xy ≤
      ∑ xy ∈ (active p (Nat.log p (2 * H)) k B).offDiag, level (p ^ (k + 1)) xy := by
  let C := active p (Nat.log p (2 * H)) k B
  have hsub : C.offDiag ⊆ B.offDiag := offDiag_mono (filter_subset ..)
  have hnonpos : ∑ xy ∈ B.offDiag \ C.offDiag, level (p ^ (k + 1)) xy ≤ 0 := by
    apply sum_nonpos
    rintro ⟨x, y⟩ hxy
    obtain ⟨hxy, hout⟩ := mem_sdiff.mp hxy
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
    by_cases hs : p ^ (k + 1) ∣ x + y <;> by_cases hd : p ^ (k + 1) ∣ Nat.dist x y
    all_goals try simp [level, hs, hd]
    obtain ⟨wx, wy⟩ := mem_windows hp (hb x hx) (hb y hy) (hbound x hx y hy) hs hd
    exact False.elim <| hout (mem_offDiag.mpr ⟨mem_filter.mpr ⟨hx, wx⟩, mem_filter.mpr ⟨hy, wy⟩, hne⟩)
  have heq := sum_sdiff (f := level (p ^ (k + 1))) hsub
  change _ ≤ ∑ xy ∈ C.offDiag, _
  linarith

end Erdos126Aux.EnergyUpper
