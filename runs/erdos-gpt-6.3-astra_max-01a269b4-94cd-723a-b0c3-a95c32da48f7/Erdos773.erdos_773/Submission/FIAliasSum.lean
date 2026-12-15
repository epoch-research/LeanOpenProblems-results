import Submission.FIInterfaces
import Submission.FICorr
import Submission.FIGap

/-! # Summing the high alias tails

For each sign we retain the real representatives of the gaps `k/u ± j/m`.
The denominator controls which parameters can contribute; within one parameter
we count the possible pairs of indices by a congruence modulo `m / gcd m u`.
-/

noncomputable section
open Finset
namespace E773.FI

/-- The least positive denominator divides every denominator. -/
private lemma least_den {b : ℝ} (hb : ∃ d : ℕ, 0 < d ∧ ∃ w : ℤ, (d:ℝ)*b = w) :
    ∃ (q : ℕ) (z : ℤ), 0 < q ∧ (q:ℝ)*b = z ∧
      ∀ d : ℕ, (∃ w : ℤ, (d:ℝ)*b = w) → q ∣ d := by
  classical
  let q := Nat.find hb
  obtain ⟨hq, z, hz⟩ := Nat.find_spec hb
  refine ⟨q, z, hq, hz, ?_⟩
  rintro d ⟨w, hw⟩
  by_contra hd
  have hr : 0 < d % q := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  refine (not_le.mpr (Nat.mod_lt d hq)) (Nat.find_min' hb ⟨hr, w - (d/q:ℕ) * z, ?_⟩)
  have he := congrArg (fun t : ℕ => (t:ℝ)*b) (Nat.mod_add_div' d q)
  change (q:ℝ)*b = z at hz
  push_cast at he
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hw, ← hz]
  linear_combination he

private def gapVal (s : ℤ) (u m : ℕ) (x : ℕ × ℕ) : ℝ :=
  (x.2:ℝ)/u + s * ((x.1:ℝ)/m)

section
variable {s : ℤ} {u m T g q : ℕ}

private lemma gap_den (s : ℤ) (hu : 0 < u) (hm : 0 < m) (x : ℕ × ℕ) :
    ∃ z : ℤ, ((u*m:ℕ):ℝ) * gapVal s u m x = z := by
  refine ⟨(x.2:ℤ)*m + s*x.1*u, ?_⟩
  unfold gapVal
  push_cast
  field_simp

private lemma gap_range (hs : s = 1 ∨ s = -1) {x : ℕ × ℕ}
    (hx : x ∈ high m T ×ˢ range u) : -1 ≤ gapVal s u m x ∧ gapVal s u m x ≤ 2 := by
  obtain ⟨hj,hk⟩ := mem_product.mp hx
  have hj' := mem_range.mp (mem_filter.mp hj).1
  have hk' := mem_range.mp hk
  have hm := (Nat.zero_le _).trans_lt hj'
  have hu := (Nat.zero_le _).trans_lt hk'
  have hj1 : (x.1:ℝ)/m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hj'.le)
  have hk1 : (x.2:ℝ)/u ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk'.le)
  have hj0 : 0 ≤ (x.1:ℝ)/m := by positivity
  have hk0 : 0 ≤ (x.2:ℝ)/u := by positivity
  unfold gapVal
  rcases hs with rfl | rfl <;> push_cast <;> constructor <;> linarith

/-- Clearing denominators gives `m ∣ (q*j - j')*u`. This handles both an
integral multiple of a gap and equality of two gaps. -/
private lemma gap_congr (hs : s = 1 ∨ s = -1) (hu : 0 < u) (hm : 0 < m)
    (x y : ℕ × ℕ) (q : ℕ) (h : ∃ z : ℤ, (q:ℝ)*gapVal s u m x - gapVal s u m y = z) :
    q*x.1 ≡ y.1 [MOD m / (m.gcd u)] := by
  obtain ⟨z,hz⟩ := h
  apply Nat.ModEq.cancel_right_div_gcd hm
  rw [Nat.modEq_iff_dvd]
  refine ⟨s * ((q:ℤ)*x.2 - y.2 - z*u), ?_⟩
  apply Int.cast_injective (α := ℝ)
  unfold gapVal at hz
  field_simp at hz
  rcases hs with rfl | rfl <;> push_cast at hz ⊢
  · linear_combination -hz
  · linear_combination hz

private lemma gap_high (hs : s = 1 ∨ s = -1) (hu : 0 < u) (hm : 0 < m)
    (hg : u.gcd m ≤ g) {x : ℕ × ℕ} (hx : x.1 ∈ high m T) (hq : 0 < q)
    (hz : ∃ z : ℤ, (q:ℝ)*gapVal s u m x = z) : T < q * g := by
  have h1 : m / m.gcd u ∣ q * x.1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact gap_congr hs hu hm x (0,0) q (by simpa [gapVal] using hz)
  have h2 : m ∣ q * (m.gcd u) * x.1 := by
    rw [mul_comm q, mul_assoc]
    exact Nat.dvd_mul_of_div_dvd (Nat.gcd_dvd_left m u) h1
  have h3 : m / x.1.gcd m ∣ q * (m.gcd u) := by
    rw [Nat.gcd_comm, ← Nat.modEq_zero_iff_dvd]
    apply Nat.ModEq.cancel_right_div_gcd hm
    rwa [zero_mul, Nat.modEq_zero_iff_dvd]
  have h4 := Nat.le_of_dvd (Nat.mul_pos hq (Nat.gcd_pos_of_pos_left u hm)) h3
  rw [Nat.gcd_comm] at hg
  exact (mem_filter.mp hx).2.trans_le (h4.trans (Nat.mul_le_mul_left q hg))

/-- In a fixed fibre, the quotient of `j` by `m / gcd m u` determines `j`,
and then `k` is determined since the equality of gaps is in `ℝ`. -/
private lemma gap_fiber_le (hs : s = 1 ∨ s = -1) (hu : 0 < u) (hm : 0 < m) (T : ℕ) (b : ℝ) :
    ((high m T ×ˢ range u).filter fun x => gapVal s u m x = b).card ≤ u.gcd m := by
  rw [Nat.gcd_comm]
  have hdiv := Nat.div_pos (Nat.gcd_le_left u hm) (Nat.gcd_pos_of_pos_left u hm)
  refine (card_le_card_of_injOn (t := range (m.gcd u))
    (fun x => x.1 / (m / m.gcd u)) ?_ ?_).trans_eq (card_range _)
  · intro x hx
    have hj := mem_range.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).1
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hdiv).mpr
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left m u)]
  · intro x hx y hy hxy
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hmod := gap_congr hs hu hm x y 1 ⟨0, by simp [he]⟩
    rw [one_mul] at hmod
    have hj := Nat.ext_div_modEq hxy hmod
    refine Prod.ext hj ?_
    unfold gapVal at he
    rw [hj] at he
    exact Nat.cast_injective (R := ℝ) ((div_left_inj' (by positivity : (u:ℝ) ≠ 0)).mp
      (add_right_cancel he))

end

/-- Group equal real gaps across parameters as well as within each parameter. -/
private lemma sum_by_gap (P : Finset ZZ) (S : ZZ → Finset (ℕ × ℕ))
    (F : ZZ → ℕ × ℕ → ℝ) (w : ℝ → ℝ) :
    (∑ p ∈ P, ∑ x ∈ S p, w (F p x)) =
      ∑ b ∈ P.biUnion (fun p => (S p).image (F p)),
        (∑ p ∈ P, (((S p).filter fun x => F p x = b).card:ℝ)) * w b := by
  have hG (p : ZZ) (hp : p ∈ P) : ∀ x ∈ S p,
      F p x ∈ P.biUnion (fun p => (S p).image (F p)) :=
    fun x hx => mem_biUnion.mpr ⟨p, hp, mem_image_of_mem _ hx⟩
  simp_rw [sum_mul]
  rw [sum_comm (t := P)]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_fiberwise_of_maps_to (hG p hp)]
  refine sum_congr rfl fun b _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2

private def signSum (n T : ℕ) (P : Finset ZZ) (u m : ZZ → ℕ) (s : ℤ) (f : Fn) : ℝ :=
  ∑ p ∈ P, ∑ j ∈ high (m p) T, ∑ k ∈ range (u p), corr n f (gapVal s (u p) (m p) (j,k))

variable {n D T g : ℕ} {P : Finset ZZ} {u m : ZZ → ℕ} {A B : ℝ} {f : Fn}

/-- For a single sign each distinct gap has at most `B * g` preimages. -/
private lemma sign_le {s : ℤ} (hs : s = 1 ∨ s = -1) (hn : 0 < n) (hd : 0 < D)
    (hD : D^5 ≤ n) (hB : 0 ≤ B) (hf : Bounded A f)
    (hP : ∀ p ∈ P, 0 < u p ∧ 0 < m p ∧ u p * m p ≤ D ∧ (u p).gcd (m p) ≤ g)
    (hcount : ∀ q : ℕ, q ≤ D → T < q * g → ((P.filter fun p => q ∣ u p * m p).card:ℝ) ≤ B) :
    signSum n T P u m s f ≤ B * g * (10000 * A^4) := by
  let S p := high (m p) T ×ˢ range (u p)
  let F p := gapVal s (u p) (m p)
  let G := P.biUnion (fun p => (S p).image (F p))
  -- One occurrence gives a high least denominator, common to all occurrences.
  have hgap (b : ℝ) (hb : b ∈ G) : -1 ≤ b ∧ b ≤ 2 ∧
      ∃ (q : ℕ) (z : ℤ), 0 < q ∧ q ≤ D ∧ (q:ℝ)*b = z ∧ T < q*g ∧
        ∀ d : ℕ, (∃ w : ℤ, (d:ℝ)*b = w) → q ∣ d := by
    obtain ⟨p,hp,hb'⟩ := mem_biUnion.mp hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb'
    obtain ⟨hu,hm,hprod,hg⟩ := hP p hp
    have hden := gap_den s hu hm x
    obtain ⟨q,z,hq,hz,hdvd⟩ := least_den ⟨_, Nat.mul_pos hu hm, hden⟩
    have hqD := (Nat.le_of_dvd (Nat.mul_pos hu hm) (hdvd _ hden)).trans hprod
    obtain ⟨hl,hr⟩ := gap_range hs hx
    exact ⟨hl,hr,q,z,hq,hqD,hz,gap_high hs hu hm hg (mem_product.mp hx).1 hq ⟨z,hz⟩,hdvd⟩
  have hcard (b : ℝ) (hb : b ∈ G) :
      (∑ p ∈ P, (((S p).filter fun x => F p x = b).card:ℝ)) ≤ B * g := by
    obtain ⟨_,_,q,_,_,hqD,_,hT,hdvd⟩ := hgap b hb
    calc
      _ ≤ ∑ p ∈ P, if q ∣ u p * m p then (g:ℝ) else 0 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hu,hm,_,hg⟩ := hP p hp
        split_ifs with h
        · exact_mod_cast (gap_fiber_le hs hu hm T b).trans hg
        · have hem : ((S p).filter fun x => F p x = b).card = 0 := by
            refine card_filter_eq_zero_iff.mpr fun x _ hx => h (hdvd _ ?_)
            rw [← hx]
            exact gap_den s hu hm x
          simp [hem]
      _ = ((P.filter fun p => q ∣ u p * m p).card:ℝ) * g := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcount q hqD hT) (by positivity)
  have hc : ∑ b ∈ G, corr n f b ≤ 10000 * A^4 := by
    refine gap_bound hn hd hD hf G fun b hb => ?_
    obtain ⟨hl,hr,q,z,hq,hqD,hz,_⟩ := hgap b hb
    exact ⟨hl,hr,q,z,hq,hqD,hz⟩
  calc
    _ = ∑ p ∈ P, ∑ x ∈ S p, corr n f (F p x) := by simp only [S, F, signSum, sum_product]
    _ = ∑ b ∈ G, (∑ p ∈ P, (((S p).filter fun x => F p x = b).card:ℝ)) * corr n f b :=
      sum_by_gap P S F (corr n f)
    _ ≤ ∑ b ∈ G, B * g * corr n f b := by
      refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hcard b hb) ?_
      unfold corr
      positivity
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- Interchange the high offsets with the divisible shifts, apply alias symmetry,
then put the unrestricted shift on the outside. -/
private lemma sum_symmetry (hn : 0 < n) (hf : Supported n f) (hu : ∀ p ∈ P, 0 < u p) :
    2 * (∑ p ∈ P, (u p : ℝ) * ∑ h ∈ (bs (2*n)).filter (fun h => (u p:ℤ) ∣ h),
      aliasTail n (diff f h) (m p) T) ≤
      ∑ r ∈ bs (2*n), (signSum n T P u m 1 (diff f r) + signSum n T P u m (-1) (diff f r)) := by
  unfold aliasTail signSum gapVal
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, ← sub_eq_add_neg, ← sum_add_distrib]
  rw [mul_sum, sum_comm (s := bs (2*n)) (t := P)]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_assoc, sum_comm, mul_sum, sum_comm (s := bs (2*n))]
  exact sum_le_sum fun j _ => alias_symmetry hn hf (hu p hp) ((j:ℝ)/m p)

/-- The total high alias tail, with the input divisor count as the only
parameter-dependent loss besides the gcd bound. -/
theorem alias_sum : AliasSum := by
  intro n D T g P u m A B f hn hd hD hA hB hs hf hP hcount
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  refine (sum_symmetry (T := T) (m := m) hn hs (fun p hp => (hP p hp).1)).trans ?_
  let L := B * g * (10000 * (A^2)^4)
  calc
    _ ≤ ∑ _r ∈ bs (2*n), (L + L) := by
      refine sum_le_sum fun r _ => ?_
      have hr : Bounded (A^2) (diff f r) := by
        intro x
        rw [diff, norm_mul, norm_star, pow_two]
        exact mul_le_mul (hf _) (hf x) (norm_nonneg _) hA
      exact add_le_add (sign_le (Or.inl rfl) hn hd hD hB hr hP hcount)
        (sign_le (Or.inr rfl) hn hd hD hB hr hP hcount)
    _ = ((bs (2*n)).card:ℝ) * (L + L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (5*n:ℝ) * (L + L) := by
      have hc : (bs (2*n)).card ≤ 5*n := by rw [card_bs]; omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by dsimp [L]; positivity)
    _ = 100000 * ((n:ℝ)*g*B*A^8) := by dsimp [L]; ring
    _ ≤ 20000000 * ((n:ℝ)*g*B*A^8) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end E773.FI
