import Submission.Harness
/-! Selecting groups using the larger sieve on a prefix cell. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j h l r d m v c : ℕ} {I : Finset SP} {z : Path}

/-- Generic for the positive, negative and terminal cases. Here l=log length. -/
theorem choose_cells (hI : Band j I) (hn : E ((j:ℤ)-v) ≤ (I.card:ℝ))
    (M : Mask) (m d l : ℕ) (z : Path) (pen : SP → Finset ℕ → ℝ)
    (p1 : ∀ S ⊆ times l, S.Nonempty → ∀ i ∈ I, pen i S ≤ 1)
    (goodCell : ∀ S ⊆ times l, S.Nonempty →
      E ((l:ℤ) - ((j:ℤ)+2)*↑(2^m:ℕ) - d) ≤ (S.card:ℝ) →
      ∀ U ⊆ I, E ((j:ℤ)-v-d) ≤ (U.card:ℝ) →
      (𝔼 i ∈ U, pen i S) ≤ E (-(d:ℤ))) :
    ∃ D : Pref, Groups I (2^m) D ∧
       (𝔼 i ∈ I, 𝔼 t ∈ times l, pen i (part l z M (D i) t)) ≤ E (2-(d:ℤ)) := by
  let δ := E (-(d:ℤ))
  let A := E ((l:ℤ) - ((j:ℤ)+2)*↑(2^m:ℕ) - d)
  let P (J : Finset SP) (i : SP) := 𝔼 t ∈ times l, pen i (part l z M J t)
  have hd : 0 ≤ δ := E_nonneg _
  have h1 (J : Finset SP) (_ : J ⊆ I) (_ : J.card < 2^m) (i) (hi : i ∈ I) (_ : i ∉ J) :
      P J i ≤ 1 := expect_le (times_ne l) fun t ht ↦
    p1 _ (part_sub ..) ⟨t, part_mem ht ..⟩ i hi
  have step (U : Finset SP) (hU : U ⊆ I) (J : Finset SP) (hJ : J ⊆ I) (_ : Disjoint J U)
      (hJm : J.card < 2^m) (hu : δ * I.card < (U.card:ℝ)) : ∃ i ∈ U, P J i ≤ δ + δ := by
    have hsize : E ((j:ℤ)-v-d) ≤ (U.card:ℝ) := by
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hn hd).trans hu.le)
      dsimp only [δ]; rw [E_mul, E_le]; omega
    have hne := card_nonempty hsize
    -- Small cells cost at most δ in total, since there are few prefix observations.
    have hsmall : (𝔼 t ∈ times l, if ((part l z M J t).card:ℝ) < A then (1:ℝ) else 0) ≤ δ := by
      have him : (((times l).image (prior z M J)).card:ℝ) ≤ E (((j:ℤ)+2)*↑(2^m:ℕ)) := by
        simpa using nat_E ((prior_card hI hJ l z M).trans
          (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left (j+2) hJm.le)))
      rw [avg_ind, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (times_ne l)))]
      refine (small_cells (times l) (prior z M J) A (E_nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_right him (E_nonneg _)).trans ?_
      dsimp only [δ, A]; rw [times_card, E_natCast, E_mul, E_mul, E_le]; omega
    obtain ⟨i, hi, hp⟩ := ex_le_avg hne (P J)
    refine ⟨i, hi, hp.trans ?_⟩
    dsimp only [P]
    rw [expect_comm]
    calc
      _ ≤ 𝔼 t ∈ times l, ((if ((part l z M J t).card:ℝ) < A then 1 else 0) + δ) := by
        refine expect_le_expect fun t ht ↦ ?_
        have hs : (part l z M J t).Nonempty := ⟨t, part_mem ht ..⟩
        split
        · exact (expect_le hne (fun i hi ↦ p1 _ (part_sub ..) hs i (hU hi))).trans
            (le_add_of_nonneg_right hd)
        · rename_i h
          rw [zero_add]
          exact goodCell _ (part_sub ..) hs (le_of_not_gt h) U hU hsize
      _ ≤ _ := by
        rw [expect_add_distrib, expect_const (times_ne l)]
        exact add_le_add hsmall le_rfl
  obtain ⟨D, gr, hp⟩ := greedy hd (add_nonneg hd hd) Nat.one_le_two_pow P h1 step
  refine ⟨D, gr, hp.trans ?_⟩
  refine (add_le_add le_rfl (le_add_of_nonneg_left hd)).trans ?_
  dsimp only [δ]; rw [E_add, E_add, E_le]; omega

/-- Cell large enough for larger sieve in the stated regime. -/
theorem cell_size (sc : Scale K j h) (hr : m+10*h ≤ r) (hd : d ≤ 2^(r-2))
    {S : Finset ℕ} (hs : E ((↑(2^r:ℕ):ℤ) - ((j:ℤ)+2)*↑(2^m:ℕ) - d) ≤ (S.card:ℝ)) :
    2^(j+1) ≤ S.card := by
  have hh := sc.hbig
  have hj : j+2 ≤ 2^(h+1) := by
    rw [pow_succ]; have := sc.jle; have := sc.hj; omega
  have hmid : (j+2)*2^m ≤ 2^(r-2) := by
    refine (Nat.mul_le_mul_right _ hj).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by omega)
  have hj' := (Nat.le_mul_of_pos_right (j+2) (by positivity : 0 < (2:ℕ)^m)).trans hmid
  have hmid' : ((j:ℤ)+2)*↑(2^m:ℕ) ≤ ↑(2^(r-2):ℕ) := by exact_mod_cast hmid
  have he : (2:ℕ)^(r-2)*4 = 2^r := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [E_natCast]
  refine (order_E ?_).trans hs
  omega

/-- For the positive case (also useful to clip g in the endpoint). -/
theorem choose_heavy (sc : Scale K j h) (hI : Band j I) (hn : E ((j:ℤ)-v) ≤ (I.card:ℝ))
    (M : Mask) (w : Walk K (2^(2^r)) z) (hr : m+10*h ≤ r)
    (hd : d ≤ 2^(r-2)) (hc : r+v+2*d+10 ≤ c) :
    ∃ D : Pref, Groups I (2^m) D ∧
       (𝔼 i ∈ I, 𝔼 t ∈ times (2^r), heavy c (predict (2^r) z M D i t)) ≤ E (2-(d:ℤ)) := by
  have choose := choose_cells hI hn M m d (2^r) z (fun i S ↦ heavy c (freq S z i))
    (fun S _ hs i _ ↦ (heavy_le c (law_nn S (pos z i))).trans (law_total hs (pos z i)).le)
  obtain ⟨D, gr, hp⟩ := choose (by
    intro S hS hs hsize U hU hu
    have hl : h ≤ 2^r := sc.hj.trans (sc.jle.trans (pow_le_pow_right₀ (by decide) (by omega)))
    have hsum := larger_walk sc w (hI.sub hU) hS hs (cell_size sc hr hd hsize) hl
    rw [avg_le_sum (card_nonempty hu)]
    calc
      _ ≤ ∑ i ∈ U, E (j+1) * coll S z i / E c := by
        refine sum_le_sum fun i hi ↦ (heavy_sq c (law_nn S (pos z i))).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hI.hi (hU hi))
          (sum_nonneg fun _ _ ↦ sq_nonneg _)) (E_nonneg _)
      _ ≤ E (j+1) * (8 * (↑(2^r:ℕ):ℝ)) / E c := by
        rw [← sum_div, ← mul_sum]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (E_nonneg _)) (E_nonneg _)
      _ ≤ _ := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (E_nonneg _))
        rw [E_natCast, show (8:ℝ) = E 3 by norm_num [E], E_mul, E_mul, E_div, E_mul, E_le]
        omega)
  refine ⟨D, gr, le_trans ?_ hp⟩
  refine expect_le_expect fun i _ ↦ expect_le_expect fun t _ ↦ ?_
  -- Centering only permutes the atoms; masking only decreases their masses.
  let u := raw (2^r) z M (D i) i t
  refine le_trans (b := heavy c u) ?_ ?_
  · exact (shift_sum (pos z i t) (fun a ↦ if E c < (i.p:ℝ) * u a then u a else 0)).le
  unfold heavy
  refine sum_le_sum fun a _ ↦ ?_
  have ha := raw_le (2^r) z M (D i) i t a
  split
  · rename_i h
    rw [if_pos (lt_of_lt_of_le h (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)))]
    exact ha
  · split
    · exact law_nn ..
    · exact le_rfl
end Moat
