import Submission.Base
import Submission.RLargeDef
import Submission.Col

/-!
# Matching the extended discrepancy to a residue

For an integer index `q`, translate the window for the witness `w` by `V*q`.
Every translated window is then the same interval `[shift U r, shift U r + V)`.
This lets us work with *integer* indices first and reduce to `[0,d)` only when
we need to identify the terms in a finite sum.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Finset

variable {U η : ℤ} {V d r : ℕ}

/-- The original witness `w` is `u - V*q` in the common window coordinates. -/
private lemma reads_window {s q : ℤ} :
    reads η V d r (s - (V:ℤ)*q) ↔
      r.Coprime (V*d) ∧ ∃ u ∈ Ico s (s + V), (V:ℤ)*d ∣ r*(u - V*q) + η := by
  simp only [reads, mem_Ico, Nat.cast_mul]
  constructor
  · rintro ⟨hc, w, hw, hd⟩
    exact ⟨hc, w + V*q, by omega, by rwa [add_sub_cancel_right]⟩
  · rintro ⟨hc, u, hu, hd⟩
    exact ⟨hc, u - V*q, by omega, hd⟩

/-- Two representatives modulo `V` in a common window agree. -/
private lemma window_unique {s u v : ℤ} (hu : u ∈ Ico s (s + V)) (hv : v ∈ Ico s (s + V))
    (h : u ≡ v [ZMOD V]) : u = v := by
  rw [mem_Ico] at hu hv
  have he := (h.sub_right s).eq
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at he
  omega

private lemma match_card (U η : ℤ) (V d r : ℕ) (hV : 0 < V) :
    ((range d).filter (matchesAt U η V d r)).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj k hk
  obtain ⟨hj, hjm⟩ := mem_filter.mp hj
  obtain ⟨hk, hkm⟩ := mem_filter.mp hk
  unfold matchesAt at hjm hkm
  obtain ⟨hc, u, hu, hdu⟩ := reads_window.mp hjm
  obtain ⟨_, v, hv, hdv⟩ := reads_window.mp hkm
  -- The original witnesses agree modulo V*d since we can cancel r.
  have he : u - (V:ℤ)*j ≡ v - (V:ℤ)*k [ZMOD (V:ℤ)*d] := by
    have hdiff := dvd_sub hdv hdu
    rw [add_sub_add_right_eq_sub, ← mul_sub] at hdiff
    have hcop : IsCoprime ((V:ℤ)*d) (r:ℤ) := by
      rw [← Nat.cast_mul]
      exact hc.symm.isCoprime
    exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hdiff)
  -- First identify the position in the window, then cancel V to read the index.
  have huv : u ≡ v [ZMOD V] := by
    simpa only [Int.sub_modulus_mul_modEq_iff, Int.modEq_sub_modulus_mul_iff] using
      he.of_mul_right (d:ℤ)
  have huv' := window_unique hu hv huv
  subst v
  have hjk : (j:ℤ) ≡ k [ZMOD d] := by
    apply Int.ModEq.mul_left_cancel' (Int.natCast_pos.mpr hV).ne'
    simpa only [sub_sub_cancel] using he.sub_left u
  exact (Int.natCast_modEq_iff.mp hjk).eq_of_lt_of_lt (mem_range.mp hj) (mem_range.mp hk)

/-- Reduce an arbitrary signed index to its representative in `range d`.
The witness in common window coordinates stays fixed. -/
private lemma match_rep {q : ℤ} (hd : 0 < d)
    (h : reads η V d r (shift U r - (V:ℤ)*q)) :
    ∃ j ∈ (range d).filter (matchesAt U η V d r), (j:ℤ) ≡ q [ZMOD d] := by
  obtain ⟨j, hj, he⟩ := Int.existsUnique_equiv_nat q (Int.natCast_pos.mpr hd)
  refine ⟨j, mem_filter.mpr ⟨mem_range.mpr (Int.ofNat_lt.mp hj), ?_⟩, he⟩
  unfold matchesAt
  obtain ⟨hc, u, hu, hdu⟩ := reads_window.mp h
  refine reads_window.mpr ⟨hc, u, hu, ?_⟩
  have hVj : (V:ℤ)*j ≡ (V:ℤ)*q [ZMOD (V:ℤ)*d] := he.mul_left'
  exact (((hVj.sub_left u).mul_left r).add_right η).dvd_iff.mpr hdu

/-- Invert `r` modulo `V*d`, then locate a solution in the tiling of the line
by all integer translates of the common window. -/
private lemma match_nonempty (U η : ℤ) (hV : 0 < V) (hd : 0 < d) (hc : r.Coprime (V*d)) :
    ((range d).filter (matchesAt U η V d r)).Nonempty := by
  obtain ⟨b, hb⟩ := Int.mod_coprime hc
  let w := b * (-η)
  let q := shift (shift U r - w) V
  have hread : reads η V d r (shift U r - (V:ℤ)*q) := by
    refine ⟨hc, w, mem_Ico.mpr ?_, ?_⟩
    · have hlo := neg_lt_rem (shift U r - w) V hV
      have hhi := rem_le (shift U r - w) V hV
      unfold rem at hlo hhi
      dsimp only [q]
      omega
    · apply Int.modEq_zero_iff_dvd.mp
      dsimp only [w]
      rw [← mul_assoc]
      simpa only [one_mul, neg_add_cancel] using (hb.mul_right (-η)).add_right η
  obtain ⟨j, hj, _⟩ := match_rep hd hread
  exact ⟨j, hj⟩

private lemma match_singleton {j : ℕ} (hV : 0 < V)
    (hj : j ∈ (range d).filter (matchesAt U η V d r)) :
    (range d).filter (matchesAt U η V d r) = {j} :=
  eq_singleton_iff_unique_mem.mpr
    ⟨hj, fun k hk ↦ card_le_one.mp (match_card U η V d r hV) k hk j hj⟩

private lemma match_empty (U η : ℤ) (hc : ¬ r.Coprime (V*d)) :
    (range d).filter (matchesAt U η V d r) = ∅ := by
  rw [filter_eq_empty_iff]
  intro _ _ hj
  exact hc hj.1

/-- The discrepancy can be evaluated at the signed index itself, since
reducing it modulo `d` changes neither the match nor the progression count. -/
private lemma fluct_of_read (x : ℝ) {q : ℤ} (hV : 0 < V) (hd : 0 < d)
    (h : reads η V d r (shift U r - (V:ℤ)*q)) :
    fluct x U η V r d = countMod x q d - (⌊x⌋₊:ℝ)/d := by
  obtain ⟨j, hj, he⟩ := match_rep hd h
  have hf : (seg x).filter (fun n : ℕ ↦ (d:ℤ) ∣ (n:ℤ) - j) =
      (seg x).filter (fun n : ℕ ↦ (d:ℤ) ∣ (n:ℤ) - q) :=
    filter_congr fun n _ ↦ (he.sub_left (n:ℤ)).dvd_iff
  simp only [fluct, match_singleton hV hj, sum_singleton, dev, countMod, hf]

/-- On passing from `d` to a divisor `m`, the original witness still works;
`fluct_of_read` handles the reduction of `j` to its representative modulo `m`. -/
private lemma fluct_of_match (x : ℝ) {m j : ℕ} (hV : 0 < V) (hm : 0 < m)
    (hmd : m ∣ d) (hj : matchesAt U η V d r j) :
    fluct x U η V r m = dev x j m := by
  obtain ⟨hc, w, hw, hd⟩ := hj
  have hdiv := Nat.mul_dvd_mul_left V hmd
  apply fluct_of_read x hV hm (q := (j:ℤ))
  exact ⟨hc.of_dvd_right hdiv, w, hw, (Int.natCast_dvd_natCast.mpr hdiv).trans hd⟩

private lemma fluct_pair (x : ℝ) (U η : ℤ) (V r m n : ℕ) (hV : 0 < V)
    (hm : 0 < m) (hn : 0 < n) :
    fluct x U η V r m * fluct x U η V r n =
      ∑ j ∈ range (Nat.lcm m n) with matchesAt U η V (Nat.lcm m n) r j,
        dev x j m * dev x j n := by
  by_cases hc : r.Coprime (V * Nat.lcm m n)
  · -- A single representative for the lcm evaluates both discrepancies.
    obtain ⟨j, hj⟩ := match_nonempty U η hV (Nat.lcm_pos hm hn) hc
    have hjm := (mem_filter.mp hj).2
    rw [match_singleton hV hj, sum_singleton,
      fluct_of_match x hV hm (Nat.dvd_lcm_left m n) hjm,
      fluct_of_match x hV hn (Nat.dvd_lcm_right m n) hjm]
  · -- Otherwise at least one factor vanishes, as does the lcm sum.
    rw [match_empty U η hc, sum_empty]
    have hbad : ¬ r.Coprime (V*m) ∨ ¬ r.Coprime (V*n) := by
      apply not_and_or.mp
      simp only [Nat.coprime_mul_iff_right] at hc ⊢
      rintro ⟨⟨hV', hm'⟩, _, hn'⟩
      exact hc ⟨hV', (hm'.mul_right hn').of_dvd_right (Nat.lcm_dvd_mul m n)⟩
    rcases hbad with h|h <;> simp [fluct, match_empty U η h]

/-- When `V*a - U = r*t`, the signed index `shift a r` works with witness `-t`.
The window condition follows from the two remainders in `(-r,0]`. -/
private lemma actual_read (a U : ℤ) (V r m : ℕ) (hV : 0 < V) (hr : 0 < r)
    (hc : r.Coprime (V*m)) (hd : (r:ℤ) ∣ (V:ℤ)*a - U) :
    reads (V*a - U) V m r (shift U r - (V:ℤ)*shift a r) := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨hc, -t, mem_Ico.mpr ?_, ?_⟩
  · -- δ measures the position of -t relative to the left endpoint. We get
    -- -r < r*δ < V*r, hence 0 ≤ δ < V by integrality.
    let δ := (V:ℤ)*shift a r - t - shift U r
    have he : (r:ℤ)*δ = rem U r - (V:ℤ)*rem a r := by
      dsimp only [δ, rem]
      linear_combination ht
    have hVZ := Int.natCast_pos.mpr hV
    have hrZ := Int.natCast_pos.mpr hr
    have hlo : -1 < δ := by
      apply (mul_lt_mul_iff_right₀ hrZ).mp
      rw [he]
      linarith only [neg_lt_rem U r hr, mul_nonpos_of_nonneg_of_nonpos hVZ.le (rem_le a r hr)]
    have hhi : δ < V := by
      apply (mul_lt_mul_iff_right₀ hrZ).mp
      rw [he]
      linarith only [rem_le U r hr, mul_lt_mul_of_pos_left (neg_lt_rem a r hr) hVZ]
    dsimp only [δ] at hlo hhi
    omega
  · rw [ht, mul_neg, neg_add_cancel]
    exact dvd_zero _

/-- The extended discrepancy has compatible matching residues and recovers
the actual progression discrepancy for aligned columns. -/
theorem matching : Matching where
  at_most_one U η V d r hV _ _ := match_card U η V d r hV
  pair x U η V r m n hV _ hm hn := fluct_pair x U η V r m n hV hm hn
  actual x a U V r m hV hr hm hc hd :=
    fluct_of_read x hV hm (actual_read a U V r m hV hr hc hd)

end E970.RatCol
