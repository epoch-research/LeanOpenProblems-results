import Submission.Proof.KlooBox57
import Submission.Proof.KlooOrbit57

/-! # Divisor expansions on signed integer boxes

Multiples of a positive divisor in a half-open integer interval form an affine
progression indexed by a half-open interval of ceiling quotients. Completing
these rectangles separately allows signed divisor coefficients, while retaining
the actual interval sums of the weights in the zero-frequency term.
-/

namespace Erdos970.Research.Sheet57

open Finset

noncomputable section

/-- Sum `f(u)g(v)` over ordered integer pairs whose integer product reduces to `c`. -/
def bilinearHits (q : ℕ) [NeZero q] (c : ZMod q) (I J : Finset ℤ) (f g : ℤ → ℝ) : ℝ :=
  ∑ p ∈ (I ×ˢ J).filter (fun p => ((p.1 * p.2 : ℤ) : ZMod q) = c), f p.1 * g p.2

/-- With unit weights this is the cardinality of the literal product fibre. -/
theorem bilinearHits_one_one (q : ℕ) [NeZero q] (c : ZMod q) (I J : Finset ℤ) :
    bilinearHits q c I J (fun _ => 1) (fun _ => 1) =
      (((I ×ˢ J).filter fun p => ((p.1 * p.2 : ℤ) : ZMod q) = c).card : ℝ) := by
  simp [bilinearHits]

/-! ## The unweighted divisor rectangles -/

/-- `⌈a/d⌉` for positive `d`, using Euclidean division also at negative `a`. -/
private def ceilQuot (a : ℤ) (d : ℕ) : ℤ := (a - 1) / (d : ℤ) + 1

private theorem ceilQuot_le {a i : ℤ} {d : ℕ} (hd : 0 < d) :
    ceilQuot a d ≤ i ↔ a ≤ (d : ℤ) * i := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  calc
    _ ↔ (a - 1) / (d : ℤ) < i := by unfold ceilQuot; omega
    _ ↔ a - 1 < i * d := Int.ediv_lt_iff_lt_mul hd'
    _ ↔ _ := by rw [mul_comm]; omega

private def indices (a A : ℤ) (d : ℕ) : Finset ℤ := Ico (ceilQuot a d) (ceilQuot A d)

private theorem mem_indices {a A i : ℤ} {d : ℕ} (hd : 0 < d) :
    i ∈ indices a A d ↔ (d : ℤ) * i ∈ Ico a A := by
  simp only [indices, mem_Ico, lt_iff_not_ge, ceilQuot_le hd]

private def scale (d : ℕ) (hd : 0 < d) : ℤ ↪ ℤ :=
  ⟨((d : ℤ) * ·), fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') h⟩

private theorem map_indices (a A : ℤ) (d : ℕ) (hd : 0 < d) :
    (indices a A d).map (scale d hd) = (Ico a A).filter fun u => (d : ℤ) ∣ u := by
  ext u
  rw [mem_map, mem_filter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(mem_indices hd).mp hi, i, rfl⟩
  · rintro ⟨hu, i, rfl⟩
    exact ⟨i, (mem_indices hd).mpr hu, rfl⟩

private theorem card_indices_le (a A : ℤ) (d : ℕ) (hd : 0 < d) :
    (indices a A d).card ≤ (Ico a A).card := by
  rw [← card_map (f := scale d hd), map_indices]
  exact card_filter_le ..

/-- Select the pairs meeting the two divisibility tests, inside any pair set. -/
private def divisorPairs (T : Finset (ℤ × ℤ)) (d e : ℕ) : Finset (ℤ × ℤ) :=
  T.filter fun p => (d : ℤ) ∣ p.1 ∧ (e : ℤ) ∣ p.2

private theorem divisorPairs_product (I J : Finset ℤ) (d e : ℕ) :
    divisorPairs (I ×ˢ J) d e =
      (I.filter fun u => (d : ℤ) ∣ u) ×ˢ (J.filter fun v => (e : ℤ) ∣ v) := by
  ext p
  simp only [divisorPairs, mem_filter, mem_product]
  tauto

private theorem divisorPairs_filter (T : Finset (ℤ × ℤ)) (P : ℤ × ℤ → Prop) [DecidablePred P]
    (d e : ℕ) : divisorPairs (T.filter P) d e = (divisorPairs T d e).filter P :=
  filter_comm ..

private theorem divisor_rectangle {q : ℕ} [Fact q.Prime] {c : ZMod q} (hc : c ≠ 0)
    (a A b B : ℤ) (hI : (Ico a A).card ≤ q) (hJ : (Ico b B).card ≤ q)
    {d e : ℕ} (hd : 0 < d) (hdq : d < q) (he : 0 < e) (heq : e < q) :
    |((divisorPairs ((Ico a A ×ˢ Ico b B).filter fun p => ((p.1 * p.2 : ℤ) : ZMod q) = c)
        d e).card : ℝ) - ((q : ℝ) - 1) / (q : ℝ) ^ 2 * (divisorPairs (Ico a A ×ˢ Ico b B) d e).card| ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) * (2 + Real.log q) ^ 2 := by
  have hn {n : ℕ} (hn₀ : 0 < n) (hnq : n < q) : (n : ZMod q) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt hn₀ hnq) ((ZMod.natCast_eq_zero_iff ..).mp h)
  have hS : Curtain.OffZeroBound (hyper q c) ((3 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ)) :=
    fun ⟨u, v⟩ huv => kloosterman_norm_le hc u v huv
  have h := Curtain.signed_Ico_affine_le_log (hyper q c) (ceilQuot a d) (ceilQuot A d)
    (ceilQuot b e) (ceilQuot B e) 0 d 0 e hS (hn hd hdq) (hn he heq)
    ((card_indices_le a A d hd).trans hI) ((card_indices_le b B e he).trans hJ)
  rw [divisorPairs_filter, divisorPairs_product, ← map_indices a A d hd, ← map_indices b B e he,
    ← prodMap_map_product, filter_map, card_map, card_map, card_product, Nat.cast_mul]
  change |(((indices a A d ×ˢ indices b B e).filter fun p =>
    ((((d : ℤ) * p.1) * ((e : ℤ) * p.2) : ℤ) : ZMod q) = c).card : ℝ) - _| ≤ _
  simpa only [indices, Int.cast_mul, Int.cast_natCast, zero_add, mem_hyper, hyper_card hc,
    Nat.cast_sub (Fact.out : q.Prime).one_le, Nat.cast_one, div_mul_eq_mul_div, mul_assoc] using h

/-! ## Exact expansion and transfer -/

/-- Expand on any pair set. We use this identity on both the level set and the whole box. -/
private theorem expand_pairs (T : Finset (ℤ × ℤ)) {s t : Finset ℕ} {f g : ℤ → ℝ} {F G : ℕ → ℝ}
    (hf : ∀ u, f u = ∑ d ∈ s, F d * (if (d : ℤ) ∣ u then 1 else 0))
    (hg : ∀ v, g v = ∑ e ∈ t, G e * (if (e : ℤ) ∣ v then 1 else 0)) :
    ∑ p ∈ T, f p.1 * g p.2 =
      ∑ k ∈ s ×ˢ t, F k.1 * G k.2 * (divisorPairs T k.1 k.2).card := by
  calc
    _ = ∑ p ∈ T, ∑ k ∈ s ×ˢ t, F k.1 * G k.2 *
        (if (k.1 : ℤ) ∣ p.1 ∧ (k.2 : ℤ) ∣ p.2 then 1 else 0) := by
      refine sum_congr rfl fun p _ => ?_
      rw [hf, hg, sum_mul_sum, sum_product]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      by_cases h₁ : (d : ℤ) ∣ p.1 <;> by_cases h₂ : (e : ℤ) ∣ p.2 <;> simp [h₁, h₂]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum, sum_boole]
      rfl

/-- Signed coefficients multiply discrepancies, not separate upper bounds for counts. -/
private theorem signed_transfer {ι : Type*} {s : Finset ι} {C n N : ι → ℝ} {ρ K : ℝ}
    (h : ∀ i ∈ s, |n i - ρ * N i| ≤ K) :
    |(∑ i ∈ s, C i * n i) - ρ * ∑ i ∈ s, C i * N i| ≤ K * ∑ i ∈ s, |C i| := by
  calc
    _ = |∑ i ∈ s, C i * (n i - ρ * N i)| := by
      congr 1
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ s, |C i * (n i - ρ * N i)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ s, K * |C i| := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, mul_comm K]
      exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
    _ = _ := (mul_sum ..).symm

/-- Two-sided discrepancy with the exact hyperbola density `(q-1)/q²`. No sign
conditions on the weights or their divisor coefficients are needed here. -/
theorem abs_bilinearHits_sub_le_of_divisor_expansions {q : ℕ} [Fact q.Prime] {c : ZMod q}
    (hc : c ≠ 0) (a A b B : ℤ) (hI : (Ico a A).card ≤ q) (hJ : (Ico b B).card ≤ q)
    {D E : ℕ} (hD : D < q) (hE : E < q) {f g : ℤ → ℝ} {F G : ℕ → ℝ}
    (hf : ∀ u, f u = ∑ d ∈ Icc 1 D, F d * (if (d : ℤ) ∣ u then 1 else 0))
    (hg : ∀ v, g v = ∑ e ∈ Icc 1 E, G e * (if (e : ℤ) ∣ v then 1 else 0)) :
    |bilinearHits q c (Ico a A) (Ico b B) f g - ((q : ℝ) - 1) / (q : ℝ) ^ 2 *
        ((∑ u ∈ Ico a A, f u) * (∑ v ∈ Ico b B, g v))| ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) * (2 + Real.log q) ^ 2 *
        (∑ d ∈ Icc 1 D, |F d|) * (∑ e ∈ Icc 1 E, |G e|) := by
  let K := (3 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) * (2 + Real.log q) ^ 2
  have hprod : (∑ u ∈ Ico a A, f u) * (∑ v ∈ Ico b B, g v) =
      ∑ p ∈ Ico a A ×ˢ Ico b B, f p.1 * g p.2 := by rw [sum_mul_sum, sum_product]
  rw [bilinearHits, hprod, expand_pairs _ hf hg, expand_pairs _ hf hg]
  calc
    _ ≤ K * ∑ k ∈ Icc 1 D ×ˢ Icc 1 E, |F k.1 * G k.2| := by
      apply signed_transfer
      intro k hk
      obtain ⟨hd, he⟩ := mem_product.mp hk
      exact divisor_rectangle hc a A b B hI hJ (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans_lt hD)
        (mem_Icc.mp he).1 ((mem_Icc.mp he).2.trans_lt hE)
    _ = _ := by rw [sum_product, mul_assoc K]; simp only [sum_mul_sum, abs_mul]

/-- Transfer for nonnegative weights on intervals of lengths `m,l ≤ q`. The
main term uses their actual integer sums, including at negative starts. -/
theorem bilinearHits_le_of_divisor_expansions {q : ℕ} [Fact q.Prime] {c : ZMod q}
    (hc : c ≠ 0) (a b : ℤ) {m l D E : ℕ} (hm : m ≤ q) (hl : l ≤ q) (hD : D < q) (hE : E < q)
    {f g : ℤ → ℝ} {F G : ℕ → ℝ} (hf₀ : ∀ u, 0 ≤ f u) (hg₀ : ∀ v, 0 ≤ g v)
    (hf : ∀ u, f u = ∑ d ∈ Icc 1 D, F d * (if (d : ℤ) ∣ u then 1 else 0))
    (hg : ∀ v, g v = ∑ e ∈ Icc 1 E, G e * (if (e : ℤ) ∣ v then 1 else 0)) :
    bilinearHits q c (Ico a (a + m)) (Ico b (b + l)) f g ≤
      (∑ u ∈ Ico a (a + m), f u) * (∑ v ∈ Ico b (b + l), g v) / (q : ℝ) +
        (3 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) * (2 + Real.log q) ^ 2 *
          (∑ d ∈ Icc 1 D, |F d|) * (∑ e ∈ Icc 1 E, |G e|) := by
  have h := abs_bilinearHits_sub_le_of_divisor_expansions hc a (a + m) b (b + l)
    (by simpa only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] using hm)
    (by simpa only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] using hl) hD hE hf hg
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hρ : ((q : ℝ) - 1) / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hq) hq).mpr
    nlinarith
  apply (sub_le_iff_le_add'.mp ((le_abs_self _).trans h)).trans
  apply add_le_add_left
  simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_right hρ
    (mul_nonneg (sum_nonneg (s := Ico a (a + m)) fun i _ => hf₀ i)
      (sum_nonneg (s := Ico b (b + l)) fun j _ => hg₀ j))

end

end Erdos970.Research.Sheet57
