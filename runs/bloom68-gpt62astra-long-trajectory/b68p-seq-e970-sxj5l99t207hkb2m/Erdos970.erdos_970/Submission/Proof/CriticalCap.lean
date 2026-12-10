import Submission.Proof.SharpCap
import Submission.Proof.HighTailMertens

/-! # Upper cost of completing a sieve on a square-length interval

Take a *common* quadratic weight level for all tail rows, including very large
primes. This incurs a boundary error proportional to the number of labels, not
the number of primes up to the largest one. On an interval of length `x²`, the
loss beyond `x` in units `2*x²/log(x)^2` is at most `log x * (∑ 1/p)` plus
`128 h/x`, with `h` the actual number of labels beyond `x`.
-/

namespace Erdos970.Research.Brun.Sharp
open Finset

/-- No disjointness between rows is assumed. The common-level union bound gives
an additive rather than relative charge for each additional prime. -/
theorem common_level_loss {s t : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (hst : Disjoint s t) {X : ℝ} (hX : 1 < X) (hf : Nat.primesLE ⌊Real.sqrt X⌋₊ ⊆ s)
    (a : ℤ) (m : ℕ) :
    ((liv s 1 a m).card : ℝ) ≤ ((liv (s ∪ t) 1 a m).card : ℝ) +
      ((2*m / Real.log X) * ∑ p ∈ t, (p:ℝ)⁻¹ + t.card * (256*X/(Real.log X)^2)) := by
  classical
  have hrow (p : ℕ) (hp : p ∈ t) : ((liv s p a m).card : ℝ) ≤
      (2*m / Real.log X) * (p:ℝ)⁻¹ + 256*X/(Real.log X)^2 := by
    apply (sharp_row_cap hs hX hf (ht p hp).pos (fun q hq =>
      (Nat.coprime_primes (ht p hp) (hs q hq)).mpr fun he => disjoint_left.mp hst hq (he ▸ hp)) a m).trans_eq
    ring
  have hsub : liv s 1 a m ⊆ liv (s ∪ t) 1 a m ∪ t.biUnion (fun p => liv s p a m) := by
    intro x hx
    obtain ⟨hxI, hd, hsx⟩ := mem_filter.mp hx
    by_cases hmiss : ∀ p ∈ t, ¬ p ∣ x.natAbs
    · exact mem_union_left _ (mem_filter.mpr ⟨hxI, hd, forall_mem_union.mpr ⟨hsx, hmiss⟩⟩)
    · push Not at hmiss
      obtain ⟨p, hp, hhit⟩ := hmiss
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hxI, hhit, hsx⟩⟩)
  have hcard : (liv s 1 a m).card ≤ (liv (s ∪ t) 1 a m).card + ∑ p ∈ t, (liv s p a m).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hcR : ((liv s 1 a m).card : ℝ) ≤ ((liv (s ∪ t) 1 a m).card : ℝ) + ∑ p ∈ t, ((liv s p a m).card : ℝ) := by
    exact_mod_cast hcard
  apply hcR.trans
  apply add_le_add (le_refl _)
  exact (sum_le_sum hrow).trans_eq (by rw [sum_add_distrib, ←mul_sum, sum_const, nsmul_eq_mul])

/-- The number of sites surviving the square-root prefix, measured in units
of `2*x^2/log(x)^2`. -/
noncomputable def squareHeight (x : ℕ) (a : ℤ) : ℝ :=
  ((liv (Nat.primesLE x) 1 a (x^2)).card : ℝ) * (Real.log x)^2 / (2*(x:ℝ)^2)

/-- Normalized number of sites avoiding a prescribed pool. -/
noncomputable def poolHeight (x : ℕ) (a : ℤ) (S : Finset ℕ) : ℝ :=
  ((liv S 1 a (x^2)).card : ℝ) * (Real.log x)^2 / (2*(x:ℝ)^2)

/-- Only the rows in the pool above `x` can pay for prefix survivors lost.
The index set below `x` need not actually be present in the original pool. -/
theorem square_loss {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x : ℕ} (hx : 1 < x) (a : ℤ) :
    squareHeight x a ≤ poolHeight x a S + Real.log x * (∑ p ∈ S.filter (fun p => x < p), (p:ℝ)⁻¹) +
      128*((S.filter (fun p => x < p)).card : ℝ)/x := by
  let s := Nat.primesLE x
  let t := S.filter fun p => x < p
  have hxR : 1 < (x:ℝ) := by exact_mod_cast hx
  have hxpos := zero_lt_one.trans hxR
  have hL := Real.log_pos hxR
  have hsub : Nat.primesLE ⌊Real.sqrt x⌋₊ ⊆ s := by
    intro p hp
    refine Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans ?_, (Nat.mem_primesLE.mp hp).2⟩
    exact (Nat.floor_le_floor (Real.sqrt_le_self_iff.mpr (Or.inr hxR.le))).trans_eq (Nat.floor_natCast _)
  have hdis : Disjoint s t := disjoint_left.mpr (fun p hp ht =>
    (not_lt_of_ge (Nat.mem_primesLE.mp hp).1) (mem_filter.mp ht).2)
  have h := common_level_loss (fun _ => Nat.prime_of_mem_primesLE) (fun p hp => hS p (mem_filter.mp hp).1)
    hdis hxR hsub a (x^2)
  have hmono : liv (s ∪ t) 1 a (x^2) ⊆ liv S 1 a (x^2) := by
    intro i hi
    obtain ⟨hI, hd, hav⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hI, hd, fun p hp => hav p ?_⟩
    by_cases hpx : p ≤ x
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨hpx, hS p hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, lt_of_not_ge hpx⟩)
  have hcount : ((liv (s ∪ t) 1 a (x^2)).card : ℝ) ≤ (liv S 1 a (x^2)).card := by exact_mod_cast card_le_card hmono
  have h' := h.trans (add_le_add hcount (le_refl _))
  let f := (Real.log x)^2 / (2*(x:ℝ)^2)
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hh := mul_le_mul_of_nonneg_right h' hf
  push_cast at hh
  dsimp only [squareHeight, poolHeight]
  rw [mul_div_assoc]
  apply hh.trans
  apply le_of_eq
  dsimp only [f]
  field_simp [hxpos.ne', hL.ne']
  ring

/-- The harmonic mass of the largest labels can use only the actual number
`h` of those labels. Splitting at the real cutoff `max(x,h log x)` avoids any
prime-counting assumption about the largest label. -/
theorem log_tail_cost {t : Finset ℕ} {x : ℕ} (hx : 1 < x)
    (ht : ∀ p ∈ t, p.Prime ∧ x < p) :
    Real.log x * (∑ p ∈ t, (p:ℝ)⁻¹) ≤
      Real.log (max 1 ((t.card:ℝ)*Real.log x/x)) + (Real.log 4 + 6) := by
  classical
  let L := Real.log x
  let U := max 1 ((t.card:ℝ)*L/x)
  let w := ⌊(x:ℝ)*U⌋₊
  let v := t.filter (fun p => p ≤ w)
  let b := t.filter (fun p => ¬ p ≤ w)
  have hxR : 1 < (x:ℝ) := by exact_mod_cast hx
  have hxpos := zero_lt_one.trans hxR
  have hL : 0 < L := Real.log_pos hxR
  have hU : 1 ≤ U := le_max_left ..
  have hUp := zero_lt_one.trans_le hU
  have hwR : (x:ℝ) ≤ x * U := by simpa using (mul_le_mul_of_nonneg_left hU hxpos.le)
  have hw : x ≤ w := Nat.le_floor hwR
  have hwpos : (0:ℝ) < w := hxpos.trans_le (by exact_mod_cast hw)
  have hv (p : ℕ) (hp : p ∈ v) : p.Prime ∧ x < p ∧ p ≤ w :=
    ⟨(ht p (mem_filter.mp hp).1).1, (ht p (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have hwlog : Real.log w ≤ Real.log x + Real.log U := by
    rw [← Real.log_mul hxpos.ne' hUp.ne']
    exact Real.log_le_log hwpos (Nat.floor_le (by positivity))
  have hnear := HighTail.log_mul_prime_mass_le (by omega : 1 ≤ x) hw hv
  have hfar : L * (∑ p ∈ b, (p:ℝ)⁻¹) ≤ 1 := by
    have hsum : (∑ p ∈ b, (p:ℝ)⁻¹) ≤ ∑ _p ∈ b, ((x:ℝ)*U)⁻¹ := by
      refine sum_le_sum fun p hp => inv_anti₀ (mul_pos hxpos hUp) ?_
      exact le_of_lt ((Nat.floor_lt (by positivity)).mp (lt_of_not_ge (mem_filter.mp hp).2))
    rw [sum_const, nsmul_eq_mul] at hsum
    have hbc : (b.card:ℝ) ≤ t.card := by exact_mod_cast card_filter_le t _
    have hU' := (div_le_iff₀ hxpos).mp (le_max_right 1 ((t.card:ℝ)*L/x))
    calc
      _ ≤ L * ((t.card:ℝ)*((x:ℝ)*U)⁻¹) := mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_right hbc (by positivity))) hL.le
      _ = ((t.card:ℝ)*L)/((x:ℝ)*U) := by ring
      _ ≤ 1 := (div_le_one (mul_pos hxpos hUp)).mpr (by change (t.card:ℝ)*L ≤ U*x at hU'; rwa [mul_comm (x:ℝ) U])
  have heq : (∑ p ∈ v, (p:ℝ)⁻¹) + (∑ p ∈ b, (p:ℝ)⁻¹) = ∑ p ∈ t, (p:ℝ)⁻¹ :=
    sum_filter_add_sum_filter_not ..
  rw [← heq, mul_add]
  change L*_ + L*_ ≤ Real.log U + _
  dsimp only [L] at hfar ⊢
  linarith only [hnear, hfar, hwlog]

/-- One common second-order error for completing the square prefix. -/
theorem square_completion {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x : ℕ} (hx : 1 < x)
    (ht : (S.filter (fun p => x < p)).card ≤ x) (a : ℤ) :
    squareHeight x a ≤ poolHeight x a S +
      Real.log (max 1 (((S.filter (fun p => x < p)).card:ℝ) * Real.log x/x)) + (Real.log 4 + 134) := by
  let t := S.filter fun p => x < p
  have hlog := log_tail_cost (t := t) hx (fun p hp => ⟨hS p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
  have hxR : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hr : 128*(t.card:ℝ)/x ≤ 128 := (div_le_iff₀ hxR).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by norm_num))
  linarith only [square_loss hS hx a, hlog, hr]

end Erdos970.Research.Brun.Sharp
