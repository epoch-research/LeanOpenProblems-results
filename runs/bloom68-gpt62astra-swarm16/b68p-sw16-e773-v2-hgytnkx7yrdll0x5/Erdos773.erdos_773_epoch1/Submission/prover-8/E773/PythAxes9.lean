import Submission.E773.Base

/-!
# Clearing denominators on the Pythagorean prime chart

Axes are ordered; neither the definitions of the face moduli nor their estimates
require choosing the larger prime.  The `Fin 3` order is product, plus, minus.
Use `HalfFactors7.prime_triple` for the primitive-triple (positivity/coprimality)
constructor.  The arithmetic below is independent of that construction, and in
particular most results do not require primality.
-/

namespace E773.PythAxes
open Finset

def b0 (m n : ℕ) : ℕ := m*n
def bp (m n : ℕ) : ℕ := (m^2+n^2)/2
def bm (m n : ℕ) : ℕ := ((m:ℤ)^2-(n:ℤ)^2).natAbs/2

def P (m n : ℕ) : ℕ := b0 m n * bp m n * bm m n

def b (m n : ℕ) : Fin 3 → ℕ := ![b0 m n, bp m n, bm m n]

def q (m n : ℕ) : Fin 3 → ℕ :=
  ![bp m n * bm m n, b0 m n * bm m n, b0 m n * bp m n]

/-- `natAbs` of the signed subtraction agrees with two-sided natural distance. -/
theorem natAbs_sub_cast (m n : ℕ) : ((m:ℤ)-n).natAbs = Nat.dist m n := by
  unfold Nat.dist
  omega

theorem natAbs_pow_sub_pow (m n k : ℕ) :
    ((m:ℤ)^k-(n:ℤ)^k).natAbs = Nat.dist (m^k) (n^k) := by
  simpa only [Nat.cast_pow] using natAbs_sub_cast (m^k) (n^k)

theorem bm_eq_dist (m n : ℕ) : bm m n = Nat.dist (m^2) (n^2)/2 := by
  rw [bm, natAbs_pow_sub_pow]

theorem natAbs_sq_sub_sq (m n : ℕ) :
    ((m:ℤ)^2-(n:ℤ)^2).natAbs = (m+n)*Nat.dist m n := by
  rw [sq_sub_sq, Int.natAbs_mul, ← Nat.cast_add, Int.natAbs_natCast, natAbs_sub_cast]

theorem b0_comm (m n : ℕ) : b0 m n = b0 n m := Nat.mul_comm ..
theorem bp_comm (m n : ℕ) : bp m n = bp n m := by rw [bp, bp, Nat.add_comm]
theorem bm_comm (m n : ℕ) : bm m n = bm n m := by rw [bm_eq_dist, bm_eq_dist, Nat.dist_comm]

theorem P_comm (m n : ℕ) : P m n = P n m := by
  rw [P, P, b0_comm m, bp_comm m, bm_comm m]

theorem b_comm (m n : ℕ) : b m n = b n m := by
  rw [b, b, b0_comm m, bp_comm m, bm_comm m]

theorem q_comm (m n : ℕ) : q m n = q n m := by
  rw [q, q, b0_comm m, bp_comm m, bm_comm m]

variable {m n Y : ℕ}

theorem two_mul_bp (hm : Odd m) (hn : Odd n) : 2*bp m n = m^2+n^2 :=
  Nat.mul_div_cancel' (hm.pow.add_odd hn.pow).two_dvd

theorem two_mul_bm (hm : Odd m) (hn : Odd n) :
    2*bm m n = ((m:ℤ)^2-(n:ℤ)^2).natAbs := by
  apply Nat.mul_div_cancel'
  rw [natAbs_sq_sub_sq]
  exact ((hm.add_odd hn).mul_right _).two_dvd

theorem two_mul_bm_int (hm : Odd m) (hn : Odd n) :
    2*(bm m n:ℤ) = |(m:ℤ)^2-(n:ℤ)^2| := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs] using
    congrArg (Nat.cast : ℕ → ℤ) (two_mul_bm hm hn)

/-- Halve the signed difference in `ℤ` before taking `natAbs`. Exactness of the
halving is essential for this statement to work in the negative orientation. -/
theorem natAbs_half_diff (hm : Odd m) (hn : Odd n) :
    (((m:ℤ)^2-(n:ℤ)^2)/2).natAbs = bm m n := by
  have hv : (2:ℤ) ∣ (m:ℤ)^2-(n:ℤ)^2 := Int.natCast_dvd.mpr ⟨_, (two_mul_bm hm hn).symm⟩
  exact Int.natAbs_ediv_of_dvd hv

theorem two_mul_bm_factored (hm : Odd m) (hn : Odd n) :
    2*bm m n = (m+n)*Nat.dist m n := (two_mul_bm hm hn).trans (natAbs_sq_sub_sq ..)

theorem separation_le (hm : Odd m) (hn : Odd n) (hlm : Y ≤ 2*m) (hln : Y ≤ 2*n) :
    Y*Nat.dist m n ≤ 2*bm m n := by
  rw [two_mul_bm_factored hm hn]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Also covers the convention `Y/2 ≤ p` with *floor* division. On the
diagonal both sides vanish; off it `m+n≥Y` despite a possible odd endpoint. -/
theorem separation_le_of_floor (hm : Odd m) (hn : Odd n)
    (hlm : Y/2 ≤ m) (hln : Y/2 ≤ n) : Y*Nat.dist m n ≤ 2*bm m n := by
  by_cases e : m=n
  · rw [e, Nat.dist_self, Nat.mul_zero]; exact Nat.zero_le _
  rw [two_mul_bm_factored hm hn]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Exact polynomial, including its power of two, clearing all face moduli. -/
theorem natAbs_fourth_sub_fourth (m n : ℕ) :
    ((m:ℤ)^4-(n:ℤ)^4).natAbs = (m^2+n^2)*((m:ℤ)^2-(n:ℤ)^2).natAbs := by
  rw [show (m:ℤ)^4-(n:ℤ)^4 = ((m:ℤ)^2+(n:ℤ)^2)*((m:ℤ)^2-(n:ℤ)^2) by ring,
    Int.natAbs_mul, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast]

theorem four_mul_P (hm : Odd m) (hn : Odd n) :
    4*P m n = m*n*((m:ℤ)^4-(n:ℤ)^4).natAbs := by
  rw [natAbs_fourth_sub_fourth, ← two_mul_bp hm hn, ← two_mul_bm hm hn, P, b0]
  ring

theorem b_mul_q (m n : ℕ) (i : Fin 3) : b m n i * q m n i = P m n := by
  fin_cases i <;> dsimp [b, q, P] <;> ring

theorem q_mul_b (m n : ℕ) (i : Fin 3) : q m n i * b m n i = P m n := by
  rw [mul_comm, b_mul_q]

theorem q_eq_div (i : Fin 3) (hi : 0 < b m n i) : q m n i = P m n / b m n i := by
  rw [← b_mul_q m n i, Nat.mul_div_cancel_left _ hi]

theorem q_dvd_P (m n : ℕ) (i : Fin 3) : q m n i ∣ P m n :=
  ⟨b m n i, (q_mul_b ..).symm⟩

theorem q_dvd_quartic (hm : Odd m) (hn : Odd n) (i : Fin 3) :
    q m n i ∣ m*n*((m:ℤ)^4-(n:ℤ)^4).natAbs := by
  rw [← four_mul_P hm hn]
  exact dvd_mul_of_dvd_right (q_dvd_P m n i) 4

theorem q_dvd_dist_quartic (hm : Odd m) (hn : Odd n) (i : Fin 3) :
    q m n i ∣ m*n*Nat.dist (m^4) (n^4) := by
  rw [← natAbs_pow_sub_pow]
  exact q_dvd_quartic hm hn i

theorem q_dvd_int_quartic (hm : Odd m) (hn : Odd n) (i : Fin 3) :
    (q m n i:ℤ) ∣ (m:ℤ)*n*((m:ℤ)^4-(n:ℤ)^4) := by
  apply Int.natCast_dvd.mpr
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using q_dvd_quartic hm hn i

/-- Away from the two axis primes a divisor of *any* face enforces exactly
the fourth-power congruence counted in `AxisGcd.Fourth`. -/
theorem modEq_fourth_of_dvd_q (hm : Odd m) (hn : Odd n) (i : Fin 3) {k : ℕ}
    (hk : k ∣ q m n i) (hu : k.Coprime (m*n)) : m^4 ≡ n^4 [MOD k] := by
  apply Nat.ModEq.symm
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  exact Int.natCast_dvd.mpr <| hu.dvd_of_dvd_mul_left (hk.trans (q_dvd_quartic hm hn i))

theorem b0_le (hm : m ≤ Y) (hn : n ≤ Y) : b0 m n ≤ Y^2 := by
  simpa only [b0, sq] using Nat.mul_le_mul hm hn

theorem bp_le (hm : m ≤ Y) (hn : n ≤ Y) : bp m n ≤ Y^2 := by
  unfold bp; have := Nat.pow_le_pow_left hm 2; have := Nat.pow_le_pow_left hn 2; omega

theorem two_bm_le (hm : m ≤ Y) (hn : n ≤ Y) : 2*bm m n ≤ Y^2 := by
  rw [bm_eq_dist, Nat.dist]
  have := Nat.pow_le_pow_left hm 2; have := Nat.pow_le_pow_left hn 2; omega

theorem bm_le (hm : m ≤ Y) (hn : n ≤ Y) : bm m n ≤ Y^2 := by
  have := two_bm_le hm hn; omega

theorem b_le (hm : m ≤ Y) (hn : n ≤ Y) (i : Fin 3) : b m n i ≤ Y^2 := by
  fin_cases i
  · exact b0_le hm hn
  · exact bp_le hm hn
  · exact bm_le hm hn

theorem P_le (hm : m ≤ Y) (hn : n ≤ Y) : P m n ≤ Y^6 := by
  calc P m n ≤ Y^2*Y^2*Y^2 := Nat.mul_le_mul (Nat.mul_le_mul (b0_le hm hn) (bp_le hm hn)) (bm_le hm hn)
       _ = Y^6 := by ring

theorem q_le (hm : m ≤ Y) (hn : n ≤ Y) (i : Fin 3) : q m n i ≤ Y^4 := by
  rw [show Y^4 = Y^2*Y^2 by ring]
  fin_cases i
  · exact Nat.mul_le_mul (bp_le hm hn) (bm_le hm hn)
  · exact Nat.mul_le_mul (b0_le hm hn) (bm_le hm hn)
  · exact Nat.mul_le_mul (b0_le hm hn) (bp_le hm hn)

theorem sq_le_four_b0 (hlm : Y ≤ 2*m) (hln : Y ≤ 2*n) : Y^2 ≤ 4*b0 m n := by
  simpa only [sq, b0, show (4:ℕ) = 2*2 by decide, mul_assoc, mul_left_comm, mul_comm] using
    Nat.mul_le_mul hlm hln

theorem sq_le_four_bp (hm : Odd m) (hn : Odd n) (hlm : Y ≤ 2*m) (hln : Y ≤ 2*n) :
    Y^2 ≤ 4*bp m n := by
  have h₁ := Nat.pow_le_pow_left hlm 2
  have h₂ := Nat.pow_le_pow_left hln 2
  rw [mul_pow] at h₁ h₂
  have h₃ := two_mul_bp hm hn
  omega

theorem dist_mul_le_P (hm : Odd m) (hn : Odd n) (hlm : Y ≤ 2*m) (hln : Y ≤ 2*n) :
    Y^5*Nat.dist m n ≤ 32*P m n := calc
  _ = Y^2*Y^2*(Y*Nat.dist m n) := by ring
  _ ≤ (4*b0 m n)*(4*bp m n)*(2*bm m n) := Nat.mul_le_mul
    (Nat.mul_le_mul (sq_le_four_b0 hlm hln) (sq_le_four_bp hm hn hlm hln))
    (separation_le hm hn hlm hln)
  _ = _ := by unfold P; ring

theorem pow_six_le_P_of_sep (hm : Odd m) (hn : Odd n) (hlm : Y ≤ 2*m) (hln : Y ≤ 2*n)
    {K : ℕ} (hs : Y ≤ K*Nat.dist m n) : Y^6 ≤ 32*K*P m n := calc
  _ = Y^5*Y := by ring
  _ ≤ Y^5*(K*Nat.dist m n) := Nat.mul_le_mul_left _ hs
  _ = K*(Y^5*Nat.dist m n) := by ring
  _ ≤ K*(32*P m n) := Nat.mul_le_mul_left _ (dist_mul_le_P hm hn hlm hln)
  _ = _ := by ring

/- ## Interfaces on the prime dyad -/

theorem palette_data (hm : m ∈ palette Y) : m.Prime ∧ m ≤ Y ∧ Y ≤ 2*m :=
  ⟨(mem_filter.mp hm).2.1, (mem_Icc.mp (mem_filter.mp hm).1).2, (mem_filter.mp hm).2.2⟩

theorem odd_of_palette (hY : 5 ≤ Y) (hm : m ∈ palette Y) : Odd m := by
  obtain ⟨hp, _, hl⟩ := palette_data hm
  exact hp.odd_of_ne_two (by omega)

theorem q_dvd_quartic_of_palette (hY : 5 ≤ Y) (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (i : Fin 3) : q m n i ∣ m*n*((m:ℤ)^4-(n:ℤ)^4).natAbs :=
  q_dvd_quartic (odd_of_palette hY hm) (odd_of_palette hY hn) i

theorem palette_size_bounds (hm : m ∈ palette Y) (hn : n ∈ palette Y) :
    P m n ≤ Y^6 ∧ ∀ i : Fin 3, b m n i ≤ Y^2 ∧ q m n i ≤ Y^4 := by
  have hl := (palette_data hm).2.1; have hl' := (palette_data hn).2.1
  exact ⟨P_le hl hl', fun i => ⟨b_le hl hl' i, q_le hl hl' i⟩⟩

theorem palette_period_lower (hY : 5 ≤ Y) (hm : m ∈ palette Y) (hn : n ∈ palette Y) {K : ℕ}
    (hs : Y ≤ K*Nat.dist m n) : Y^6 ≤ 32*K*P m n :=
  pow_six_le_P_of_sep (odd_of_palette hY hm) (odd_of_palette hY hn)
    (palette_data hm).2.2 (palette_data hn).2.2 hs

/- ## Counting near-diagonal ordered axes

Counting signed nonzero offsets avoids both a boundary error near zero and an
extra diagonal term. In particular the estimate at radius zero is exact.
-/

def offPairs (S : Finset ℕ) : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p => p.1 ≠ p.2

def nearPairs (S : Finset ℕ) (R : ℕ) : Finset (ℕ × ℕ) :=
  (offPairs S).filter fun p => Nat.dist p.1 p.2 ≤ R

def farPairs (S : Finset ℕ) (R : ℕ) : Finset (ℕ × ℕ) :=
  (offPairs S).filter fun p => R < Nat.dist p.1 p.2

@[simp] theorem mem_offPairs {S : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ offPairs S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 := by
  simp only [offPairs, mem_product, mem_filter, and_assoc]

@[simp] theorem mem_nearPairs {S : Finset ℕ} {R : ℕ} {p : ℕ × ℕ} :
    p ∈ nearPairs S R ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ Nat.dist p.1 p.2 ≤ R := by
  simp only [nearPairs, mem_filter, mem_offPairs, and_assoc]

@[simp] theorem mem_farPairs {S : Finset ℕ} {R : ℕ} {p : ℕ × ℕ} :
    p ∈ farPairs S R ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ R < Nat.dist p.1 p.2 := by
  simp only [farPairs, mem_filter, mem_offPairs, and_assoc]

private theorem card_offsetBox (R : ℕ) : ((intBox R).erase 0).card = 2*R := by
  rw [card_erase_of_mem (by simp [intBox] : (0:ℤ) ∈ intBox R), intBox, Int.card_Icc]
  omega

/-- Works for arbitrary ordered candidate sets; even the second coordinate
need not lie in `S`. There are at most `2R` nonzero offsets per first coordinate. -/
theorem near_edges_le (S : Finset ℕ) (E : Finset (ℕ × ℕ)) (R : ℕ)
    (h : ∀ p ∈ E, p.1 ∈ S ∧ p.1 ≠ p.2 ∧ Nat.dist p.1 p.2 ≤ R) : E.card ≤ 2*R*S.card := by
  calc
    E.card ≤ (S ×ˢ ((intBox R).erase 0)).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, (p.2:ℤ)-(p.1:ℤ)))
      · intro p hp
        obtain ⟨hs, hne, hd⟩ := h p hp
        unfold Nat.dist at hd
        change (p.1, (p.2:ℤ)-p.1) ∈ S ×ˢ (intBox R).erase 0
        refine mem_product.mpr ⟨hs, mem_erase.mpr ⟨?_, mem_Icc.mpr ⟨?_, ?_⟩⟩⟩ <;> dsimp only <;> omega
      · rintro ⟨a,b'⟩ _ ⟨c,d⟩ _ eq
        simp only [Prod.mk.injEq] at eq ⊢
        exact ⟨eq.1, by omega⟩
    _ = _ := by rw [card_product, card_offsetBox, mul_comm]

theorem nearPairs_card_le (S : Finset ℕ) (R : ℕ) : (nearPairs S R).card ≤ 2*R*S.card := by
  apply near_edges_le S _ R
  intro p hp
  obtain ⟨hs, _, hne, hd⟩ := mem_nearPairs.mp hp
  exact ⟨hs, hne, hd⟩

/-- The same estimate with no denominator, in the finite budget used for
prime-rich scales. In particular `R=Y/L` costs at most `2K/L` of all pairs. -/
theorem nearPairs_card_budget (S : Finset ℕ) {R L K : ℕ} (hR : R*L ≤ Y)
    (hrich : Y ≤ K*S.card) : (nearPairs S R).card*L ≤ 2*K*S.card^2 := calc
  _ ≤ (2*R*S.card)*L := Nat.mul_le_mul_right _ (nearPairs_card_le S R)
  _ = 2*S.card*(R*L) := by ring
  _ ≤ 2*S.card*(K*S.card) := Nat.mul_le_mul_left _ (hR.trans hrich)
  _ = _ := by ring

theorem nearPairs_fraction_le (S : Finset ℕ) (R : ℕ) :
    ((nearPairs S R).card:ℝ)/(S.card:ℝ)^2 ≤ 2*(R:ℝ)/S.card := by
  by_cases hs : S.card = 0
  · simp [hs]
  have hpos : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  calc
    ((nearPairs S R).card:ℝ) ≤ 2*(R:ℝ)*S.card := by exact_mod_cast nearPairs_card_le S R
    _ = _ := by field_simp

theorem nearPairs_fraction_on_rich (S : Finset ℕ) {L K : ℕ}
    (hrich : Y ≤ K*S.card) :
    ((nearPairs S (Y/L)).card:ℝ)/(S.card:ℝ)^2 ≤ 2*(K:ℝ)/L := by
  by_cases hL : L = 0
  · have h := nearPairs_card_le S 0
    simp only [mul_zero, zero_mul, Nat.le_zero] at h
    simp [hL, h]
  by_cases hs : S.card = 0
  · simp only [hs, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero]; positivity
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hp' : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) hp').mpr
  exact_mod_cast nearPairs_card_budget S (Nat.div_mul_le_self Y L) hrich

/-- Labels keep the independent shift coordinate; zero can be either included
or excluded depending on `D`. No factor is lost from the direction of the gap. -/
theorem near_labels_le (S : Finset ℕ) (D : Finset ℤ) (T : Finset (ℕ × ℕ × ℤ)) (R : ℕ)
    (h : ∀ p ∈ T, (p.1,p.2.1) ∈ nearPairs S R ∧ p.2.2 ∈ D) :
    T.card ≤ 2*R*S.card*D.card := calc
  _ ≤ (nearPairs S R ×ˢ D).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ × ℤ => ((p.1, p.2.1),p.2.2))
    · exact fun p hp => mem_product.mpr (h p hp)
    · rintro ⟨m',n',d'⟩ _ ⟨u,v,w⟩ _ eq; simpa only [Prod.mk.injEq, and_assoc] using eq
  _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul_right _ (nearPairs_card_le S R)

/-- If the product period is small, the axis really is in the thin strip.
This directly prices a deletion phrased in terms of the *computed period*. -/
theorem small_period_subset (hY : 5 ≤ Y) {K : ℕ} (hK : 0 < K) :
    ((offPairs (palette Y)).filter fun p => 32*K*P p.1 p.2 < Y^6) ⊆ nearPairs (palette Y) (Y/K) := by
  intro p hp
  obtain ⟨hp', hs⟩ := mem_filter.mp hp
  obtain ⟨hm, hn, hne⟩ := mem_offPairs.mp hp'
  have hd : K*Nat.dist p.1 p.2 < Y := lt_of_not_ge fun he => hs.not_ge (palette_period_lower hY hm hn he)
  exact mem_nearPairs.mpr ⟨hm, hn, hne, (Nat.le_div_iff_mul_le hK).mpr (by simpa only [mul_comm] using hd.le)⟩

theorem small_period_card_budget (hY : 5 ≤ Y) {K A : ℕ} (hK : 0 < K)
    (hrich : Y ≤ A*(palette Y).card) :
    (((offPairs (palette Y)).filter fun p => 32*K*P p.1 p.2 < Y^6).card)*K ≤
      2*A*(palette Y).card^2 :=
  (Nat.mul_le_mul_right _ (card_le_card (small_period_subset hY hK))).trans
    (nearPairs_card_budget _ (Nat.div_mul_le_self Y K) hrich)

/- ## Real radii and the actual trade normalization -/

theorem dist_cast_int (m n : ℕ) : (Nat.dist m n:ℤ) = |(m:ℤ)-n| := by
  rw [← natAbs_sub_cast, Int.natCast_natAbs]

theorem dist_cast_real (m n : ℕ) : (Nat.dist m n:ℝ) = |(m:ℝ)-n| := by
  exact_mod_cast dist_cast_int m n

noncomputable def nearPairsReal (S : Finset ℕ) (t : ℝ) : Finset (ℕ × ℕ) :=
  (offPairs S).filter fun p => |(p.1:ℝ)-p.2| ≤ t

theorem nearPairsReal_eq (S : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    nearPairsReal S t = nearPairs S ⌊t⌋₊ := by
  ext p
  simp only [nearPairsReal, nearPairs, mem_filter, Nat.le_floor_iff ht, dist_cast_real]

theorem nearPairsReal_card_le (S : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((nearPairsReal S t).card:ℝ) ≤ 2*t*S.card := by
  rw [nearPairsReal_eq S ht]
  calc
    ((nearPairs S ⌊t⌋₊).card:ℝ) ≤ 2*(⌊t⌋₊:ℝ)*S.card := by exact_mod_cast nearPairs_card_le S ⌊t⌋₊
    _ ≤ _ := by gcongr; exact Nat.floor_le ht

theorem nearPairsReal_fraction (S : Finset ℕ) {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hrich : (Y:ℝ) ≤ C*S.card) :
    ((nearPairsReal S (ρ*Y)).card:ℝ)/(S.card:ℝ)^2 ≤ 2*ρ*C := by
  by_cases hs : S.card = 0
  · simp only [hs, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero]; positivity
  have hpos : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  calc
    ((nearPairsReal S (ρ*Y)).card:ℝ) ≤ 2*(ρ*Y)*S.card := nearPairsReal_card_le S (by positivity)
    _ ≤ 2*(ρ*(C*S.card))*S.card := by gcongr
    _ = _ := by ring

theorem palette_near_fraction {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrich : (Y:ℝ) ≤ 64*Real.log (Y:ℝ)*(palette Y).card) :
    ((nearPairsReal (palette Y) (ρ*Y)).card:ℝ)/((palette Y).card:ℝ)^2 ≤ 128*ρ*Real.log Y := by
  have h := nearPairsReal_fraction (palette Y) hρ (by positivity : 0 ≤ 64*Real.log (Y:ℝ)) hrich
  linarith

/-- A uniform per-axis bound pays only the fraction of axes discarded, with
the chart's full palette-square denominator, not the number of starred rows. -/
theorem norm_mean_le_fraction {S : Finset ℕ} (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℂ)
    {C : ℝ} (hw : ∀ p ∈ E, ‖w p‖ ≤ C) :
    ‖(∑ p ∈ E, w p)/(S.card:ℂ)^2‖ ≤ (E.card:ℝ)/(S.card:ℝ)^2*C := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  calc
    ‖∑ p ∈ E, w p‖/(S.card:ℝ)^2 ≤ (∑ _p ∈ E, C)/(S.card:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (norm_sum_le ..).trans (sum_le_sum hw)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem norm_near_mean_on_rich (S : Finset ℕ) (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℂ)
    {L K : ℕ} {C : ℝ} (hrich : Y ≤ K*S.card) (hE : E ⊆ nearPairs S (Y/L))
    (hC : 0 ≤ C) (hw : ∀ p ∈ E, ‖w p‖ ≤ C) :
    ‖(∑ p ∈ E, w p)/(S.card:ℂ)^2‖ ≤ (2*(K:ℝ)/L)*C := by
  apply (norm_mean_le_fraction E w hw).trans
  apply mul_le_mul_of_nonneg_right _ hC
  apply le_trans _ (nearPairs_fraction_on_rich S hrich)
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hE) (sq_nonneg _)

private theorem sum_offPairs {A : Type*} [AddCommMonoid A] (S : Finset ℕ) (w : ℕ × ℕ → A) :
    ∑ p ∈ offPairs S, w p = ∑ m' ∈ S, ∑ n' ∈ S.erase m', w (m',n') := by
  rw [offPairs, sum_filter, sum_product]
  apply sum_congr rfl
  intro m' _
  change (∑ n' ∈ S, if m' ≠ n' then w (m',n') else 0) = _
  rw [← sum_filter]
  congr 1
  ext n'; simp only [mem_filter, mem_erase, ne_comm, and_comm]

theorem near_add_far {A : Type*} [AddCommMonoid A] (S : Finset ℕ) (R : ℕ) (w : ℕ × ℕ → A) :
    (∑ p ∈ nearPairs S R, w p) + (∑ p ∈ farPairs S R, w p) =
      ∑ m' ∈ S, ∑ n' ∈ S.erase m', w (m',n') := by
  rw [← sum_offPairs]
  simpa only [nearPairs, farPairs, not_le] using
    sum_filter_add_sum_filter_not (offPairs S) (fun p => Nat.dist p.1 p.2 ≤ R) w

/-- Exact comparison with `tradeForm`: the only analytic input is a bound
on the near axes (for example `Cap.norm_axis_le`). No bound is needed on the
far axes, nor is a positivity/nonempty hypothesis on the palette required. -/
theorem trade_minus_far (Y R : ℕ) (f g h k : Wave) :
    tradeForm Y f g h k - (∑ p ∈ farPairs (palette Y) R, axis Y p.1 p.2 f g h k)/((palette Y).card:ℂ)^2 =
      (∑ p ∈ nearPairs (palette Y) R, axis Y p.1 p.2 f g h k)/((palette Y).card:ℂ)^2 := by
  rw [tradeForm, ← near_add_far (palette Y) R (fun p => axis Y p.1 p.2 f g h k), add_div]
  abel

theorem norm_trade_minus_far (Y : ℕ) {L K : ℕ} (f g h k : Wave) {C : ℝ}
    (hrich : Y ≤ K*(palette Y).card) (hC : 0 ≤ C)
    (hw : ∀ p ∈ nearPairs (palette Y) (Y/L), ‖axis Y p.1 p.2 f g h k‖ ≤ C) :
    ‖tradeForm Y f g h k - (∑ p ∈ farPairs (palette Y) (Y/L), axis Y p.1 p.2 f g h k)/
        ((palette Y).card:ℂ)^2‖ ≤ (2*(K:ℝ)/L)*C := by
  rw [trade_minus_far]
  exact norm_near_mean_on_rich (palette Y) _ _ hrich Subset.rfl hC hw

/-- Logarithmically prime-rich normalization from `PrimeSupply.cofinal_dyad`,
at the genuine real radius `ρY`. `floor` appears only in the finite far sum. -/
theorem norm_trade_minus_far_rich_log (Y : ℕ) (f g h k : Wave) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hrich : (Y:ℝ) ≤ 64*Real.log (Y:ℝ)*(palette Y).card) (hC : 0 ≤ C)
    (hw : ∀ p ∈ nearPairsReal (palette Y) (ρ*Y), ‖axis Y p.1 p.2 f g h k‖ ≤ C) :
    ‖tradeForm Y f g h k - (∑ p ∈ farPairs (palette Y) ⌊ρ*Y⌋₊, axis Y p.1 p.2 f g h k)/
        ((palette Y).card:ℂ)^2‖ ≤ 128*ρ*Real.log Y*C := by
  rw [trade_minus_far, ← nearPairsReal_eq (palette Y) (show 0 ≤ ρ*(Y:ℝ) by positivity)]
  exact (norm_mean_le_fraction _ _ hw).trans (mul_le_mul_of_nonneg_right (palette_near_fraction hρ hrich) hC)

end E773.PythAxes
