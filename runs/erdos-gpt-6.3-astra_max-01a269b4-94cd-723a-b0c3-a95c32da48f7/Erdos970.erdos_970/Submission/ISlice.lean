import Submission.ISliceCons
import Submission.ISliceScale

/-!
# Passing from many exceptional triples to one slice

Count the exceptional triples whose pair is covered. The other exceptions
come from either a light pair or one of the few missed products. After
summing in the other order, even discarding the primes excluded by
consistency must leave a dense slice. All arguments use unnormalized
counts, so there is no need to divide by a block cardinality.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Loc
open Real Finset Filter E970.Inc

namespace SliceAux

variable {A x R S P : ℝ} {a : ℤ} {G : Finset Centre}

/-- Products count pairs without multiplicity, since the two prime blocks
are separated. In particular a bound on missed products bounds missed pairs. -/
private lemma product_count (hR : 2*S < R) (D : Finset ℕ) :
    (∑ r ∈ block R, ∑ s ∈ block S, if r*s ∈ D then (1:ℝ) else 0) ≤ D.card := by
  rw [← sum_product (block R) (block S) (fun t ↦ if t.1*t.2 ∈ D then (1:ℝ) else 0),
    sum_boole]
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun t ↦ t.1*t.2) ?_ ?_)
  · exact fun _ ht ↦ (mem_filter.mp ht).2
  intro t ht u hu h
  obtain ⟨htr, -⟩ := mem_product.mp (mem_filter.mp ht).1
  obtain ⟨hur, hus⟩ := mem_product.mp (mem_filter.mp hu).1
  obtain ⟨htp, htR, -⟩ := mem_pr.mp htr
  obtain ⟨hup, -, huS⟩ := mem_pr.mp hus
  have hnd : ¬ t.1 ∣ u.2 := by
    intro hd
    have hle : (t.1:ℝ) ≤ u.2 := Nat.cast_le.mpr (Nat.le_of_dvd hup.pos hd)
    exact (huS.trans_lt (hR.trans htR)).not_ge hle
  change t.1*t.2 = u.1*u.2 at h
  have hd : t.1 ∣ u.1*u.2 := h ▸ dvd_mul_right _ _
  have he := (Nat.prime_dvd_prime_iff_eq htp (mem_pr.mp hur).1).mp
    ((htp.dvd_mul.mp hd).resolve_right hnd)
  exact Prod.ext he (Nat.mul_left_cancel htp.pos (by rw [h, he]))

private def missed (A x R S P : ℝ) (a : ℤ) (G : Finset Centre) :=
  (pairs A x R S P a).filter fun d ↦ ¬ covered a G d

/-- At each pair charge the third block to non-exceptions, covered
exceptions, missed products, and the light-pair allowance, respectively. -/
private lemma charge (A x P : ℝ) (a : ℤ) (G : Finset Centre)
    {r s : ℕ} (hr : r ∈ block R) (hs : s ∈ block S) :
    ((block P).card:ℝ) ≤
      (∑ p ∈ block P, if ¬ exc A x a r s p then (1:ℝ) else 0) +
      (∑ p ∈ block P, if covered a G (r*s) ∧ exc A x a r s p then (1:ℝ) else 0) +
      (if r*s ∈ missed A x R S P a G then (1:ℝ) else 0) * (block P).card +
      ((block P).card:ℝ)/1000 := by
  rw [sum_boole, sum_boole]
  by_cases hm : r*s ∈ missed A x R S P a G
  · rw [if_pos hm, one_mul]
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rw [if_neg hm, zero_mul, add_zero]
  have hpart : (((block P).filter fun p ↦ ¬ exc A x a r s p).card:ℝ) +
      ((block P).filter (exc A x a r s)).card = (block P).card := by
    rw [← Nat.cast_add, add_comm, card_filter_add_card_filter_not]
  by_cases hc : covered a G (r*s)
  · simp only [hc, true_and]
    rw [hpart]
    exact le_add_of_nonneg_right (by positivity)
  -- If the pair were heavy, it would give a missed product.
  have hlight : (((block P).filter (exc A x a r s)).card:ℝ) < ((block P).card:ℝ)/1000 := by
    by_contra! hheavy
    apply hm
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(r,s),
      mem_filter.mpr ⟨mem_product.mpr ⟨hr,hs⟩, hheavy⟩, rfl⟩, hc⟩
  have hn := Nat.cast_nonneg (α := ℝ)
    ((block P).filter fun p ↦ covered a G (r*s) ∧ exc A x a r s p).card
  linarith only [hpart, hlight, hn]

/-- The bad columns that retain coverage account for more than 96% of all
triples: losses are at most 1%, 1% and 0.1%. -/
private lemma covered_many (hR : 2*S < R)
    (hm : ((missed A x R S P a G).card:ℝ) ≤ ((block R).card:ℝ) * (block S).card / 100)
    (hgood : (∑ r ∈ block R, ∑ s ∈ block S, ∑ p ∈ block P,
      if ¬ exc A x a r s p then (1:ℝ) else 0) <
        ((block R).card:ℝ) * (block S).card * (block P).card / 100) :
    0.96 * ((block R).card:ℝ) * (block S).card * (block P).card <
      ∑ r ∈ block R, ∑ s ∈ block S, ∑ p ∈ block P,
        if covered a G (r*s) ∧ exc A x a r s p then (1:ℝ) else 0 := by
  have ht := sum_le_sum (s := block R) fun _ hr ↦
    sum_le_sum (s := block S) fun _ hs ↦ charge A x P a G hr hs
  simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at ht
  have hu := mul_le_mul_of_nonneg_right ((product_count hR _).trans hm)
    (Nat.cast_nonneg (α := ℝ) (block P).card)
  have hpos : 0 ≤ ((block R).card:ℝ) * (block S).card * (block P).card := by positivity
  linarith only [ht, hu, hpos, hgood]

/-- Sum in `r` first. Without a dense slice, the average is at most 95%
plus a 1% allowance for the excluded `s`. -/
private lemma dense_slice {E : Finset ℕ} (hE : (E.card:ℝ) ≤ ((block S).card:ℝ) / 100)
    (hmany : 0.96 * ((block R).card:ℝ) * (block S).card * (block P).card <
      ∑ r ∈ block R, ∑ s ∈ block S, ∑ p ∈ block P,
        if covered a G (r*s) ∧ exc A x a r s p then (1:ℝ) else 0) :
    ∃ s ∈ block S, s ∉ E ∧ ∃ p ∈ block P,
      0.95 * ((block R).card:ℝ) <
        (((block R).filter fun r ↦ covered a G (r*s) ∧ exc A x a r s p).card:ℝ) := by
  by_contra hno
  have hu (s : ℕ) (hs : s ∈ block S) (p : ℕ) (hp : p ∈ block P) :
      (∑ r ∈ block R, if covered a G (r*s) ∧ exc A x a r s p then (1:ℝ) else 0) ≤
        0.95 * ((block R).card:ℝ) + (if s ∈ E then (1:ℝ) else 0) * (block R).card := by
    rw [sum_boole]
    by_cases he : s ∈ E
    · rw [if_pos he, one_mul]
      exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (le_add_of_nonneg_left (by positivity))
    rw [if_neg he, zero_mul, add_zero]
    exact le_of_not_gt fun h ↦ hno ⟨s, hs, he, p, hp, h⟩
  have hu' := sum_le_sum (s := block S) fun s hs ↦ sum_le_sum (s := block P) (hu s hs)
  simp only [sum_const, nsmul_eq_mul] at hu'
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_boole] at hu'
  have hsub : (((block S).filter fun s ↦ s ∈ E).card:ℝ) ≤ ((block S).card:ℝ) / 100 :=
    (Nat.cast_le.mpr (card_le_card (fun _ h ↦ (mem_filter.mp h).2))).trans hE
  have hcost := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg (α := ℝ) (block R).card))
    (Nat.cast_nonneg (α := ℝ) (block P).card)
  rw [sum_comm, sum_congr rfl fun _ _ ↦ sum_comm] at hmany
  linarith only [hmany, hu', hcost]

end SliceAux
open SliceAux

/-- First locate a dense covered slice away from the exceptional second
primes. Then replace its coverage condition by alignment to a single centre. -/
theorem slice_step (hc : E970.Inc.Consistent) (hp : Paired) : SliceStep := by
  intro A C hA hC
  filter_upwards [hp A C hA hC] with B hB
  filter_upwards [hB, budget B C] with x hpair hbudget
  intro R S P hreg a hlow
  have b := hbudget R S P hreg
  obtain ⟨G, hG, hsz, hm⟩ := hpair R S P hreg a
  obtain ⟨E, hE, hcon⟩ := hc x (J x) S b.hJ b.hX b.hlog b.hS a G hG hsz
  have hmiss : ((missed A x R S P a G).card:ℝ) ≤ ((block R).card:ℝ) * (block S).card / 100 :=
    hm.trans b.pairs
  have hmany := covered_many hreg.1.hR hmiss (by simpa only [exc, not_lt] using hlow)
  obtain ⟨s, hs, he, p, hp', hd⟩ := dense_slice (hE.trans b.primes) hmany
  have first (r : ℕ) (hr : r ∈ block R) : r.Prime ∧ S < r := by
    obtain ⟨hrp, hrR, -⟩ := mem_pr.mp hr
    exact ⟨hrp, by linarith only [hrR, hreg.1.hR, hreg.1.hS]⟩
  -- The strict inequality supplies the initial covered pair for consistency.
  obtain ⟨r₀, hr₀⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hd))
  obtain ⟨hr₀, hcov, -⟩ := mem_filter.mp hr₀
  obtain ⟨hrp, hrS⟩ := first r₀ hr₀
  obtain ⟨c, hsize, hcs, hcr⟩ := hcon s hs he ⟨r₀, hrp, hrS, hcov⟩
  refine ⟨s, hs, p, hp', c, hsize, hcs, hd.trans_le (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro r hr
  obtain ⟨hr, hcov, hex⟩ := mem_filter.mp hr
  obtain ⟨hrp, hrS⟩ := first r hr
  exact mem_filter.mpr ⟨hr, hcr r hrp hrS hcov, hex⟩

end E970.Loc
