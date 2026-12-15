import Submission.Target
import Submission.Buffer
import Submission.Period

/-!
# Designs of prime order

Insert a free digit, then repeat the resulting cyclic design up to a nearby
prime. Both the digit and the period index have bounded size, independent of
the scale `X`.
-/

namespace Erdos66
open Filter Finset

namespace PrimeDesign

/-- On encountering an excluded prime, discard it and move to the next
Bertrand interval, with three times the lower endpoint. -/
private lemma prime_outside {E n : ℕ} (hn : 0 < n) (F : Finset ℕ) (hF : #F ≤ E) :
    ∃ D : ℕ, D.Prime ∧ D ∉ F ∧ n ≤ D ∧ D ≤ 2 * 3 ^ E * n := by
  induction E generalizing n F with
  | zero =>
    obtain ⟨D, hD, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
    have h : F = ∅ := card_eq_zero.mp (by omega)
    exact ⟨D, hD, by simp [h], hlo.le, by simpa using hhi⟩
  | succ E ih =>
    obtain ⟨D, hD, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
    by_cases h : D ∈ F
    · have herase : #(F.erase D) ≤ E := by rw [card_erase_of_mem h]; omega
      obtain ⟨P, hP, hnot, h₁, h₂⟩ := ih (n := 3 * n) (by positivity) (F.erase D) herase
      refine ⟨P, hP, fun h' ↦ hnot (mem_erase.mpr ⟨by omega, h'⟩), by omega, ?_⟩
      simpa only [pow_succ, mul_assoc] using h₂
    · exact ⟨D, hD, h, hlo.le, hhi.trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))⟩

/-- Between `q` and `q+1` copies of a set of size `N` with `N² = R*m`,
the new mean representation count is within `3*R` of `R*q`. -/
private lemma density_bounds {R N m D q : ℕ} (A : Design D) (hD : 0 < D) (hq : 1 ≤ q)
    (hlo : q * m ≤ D) (hhi : D ≤ (q + 1) * m) (hN : N ^ 2 = R * m)
    (hl : q * N ≤ A.S.card) (hu : A.S.card ≤ (q + 1) * N) :
    (R : ℝ) * q ≤ A.g + R ∧ A.g ≤ (R : ℝ) * q + 3 * R := by
  have hD' : 0 < (D : ℝ) := by positivity
  unfold Design.g
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hD', sub_mul, sub_le_iff_le_add]
    suffices R * q * D ≤ A.S.card ^ 2 + R * D by exact_mod_cast this
    calc
      _ ≤ R * q * ((q + 1) * m) := Nat.mul_le_mul_left _ hhi
      _ = (q * N) ^ 2 + R * (q * m) := by rw [mul_pow, hN]; ring
      _ ≤ _ := Nat.add_le_add (Nat.pow_le_pow_left hl 2) (Nat.mul_le_mul_left _ hlo)
  · rw [div_le_iff₀ hD']
    suffices A.S.card ^ 2 ≤ (R * q + 3 * R) * D by exact_mod_cast this
    calc
      _ ≤ ((q + 1) * N) ^ 2 := Nat.pow_le_pow_left hu 2
      _ = (q ^ 2 + 2 * q + 1) * (R * m) := by rw [mul_pow, hN]; ring
      _ ≤ (q ^ 2 + 2 * q + q) * (R * m) := Nat.mul_le_mul_right _ (by omega)
      _ = (R * q + 3 * R) * (q * m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hlo

/-- Buffering costs at most `3η` in relative error. The two partial periods
then cost at most `4η` more. -/
private lemma propagated_error {k s q e η : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hη : 3 * η ≤ 1) (hηs : 1 ≤ η * s) (hηq : 1 ≤ η * q) (he : e ≤ η * k) :
    (e * s + k + e) * q + 2 * (k * s + (e * s + k + e)) ≤ 7 * η * (k * s * q) := by
  have he' : e ≤ k := he.trans (mul_le_of_le_one_left hk (by linarith only [hη]))
  have hbuf : e * s + k + e ≤ 3 * η * (k * s) := by
    linarith only [mul_le_mul_of_nonneg_right he hs, mul_le_mul_of_nonneg_left hηs hk, he']
  have hbuf' := hbuf.trans (mul_le_of_le_one_left (mul_nonneg hk hs) hη)
  linarith only [hbuf', mul_le_mul_of_nonneg_right hbuf hq,
    mul_le_mul_of_nonneg_left hηq (mul_nonneg hk hs)]

/-- Change from the nominal mean `R*q` to the actual mean `A.g`. -/
private lemma regular_good {D R q e b : ℕ} {η ε ρ : ℝ} (A : Design D)
    (hr : Regular A.S A.c (R * q) e b) (hR : 0 < R) (hq : 2 ≤ q)
    (hη : 0 < η) (hηε : 20 * η ≤ ε) (hηq : 1 ≤ η * q) (hρ : 0 < ρ)
    (hl : (R : ℝ) * q ≤ A.g + R) (hu : A.g ≤ (R : ℝ) * q + 3 * R)
    (he : (e : ℝ) ≤ 7 * η * ((R : ℝ) * q)) (hb : (b : ℝ) ≤ ρ / 2 * ((R : ℝ) * q)) :
    A.Good ε ρ ∧ A.g ≤ 4 * (R : ℝ) * q := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have htwice := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℝ) R)
  have hone : 1 ≤ A.g := by linarith only [hl, htwice, hR']
  have hmean : (R : ℝ) * q ≤ 2 * A.g := by linarith only [hl, htwice]
  have hsmall : (R : ℝ) ≤ η * ((R : ℝ) * q) := by
    linarith only [mul_le_mul_of_nonneg_left hηq (Nat.cast_nonneg (α := ℝ) R)]
  have hrel : 10 * η * ((R : ℝ) * q) ≤ ε * A.g := by
    calc
      _ ≤ 10 * η * (2 * A.g) := mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = 20 * η * A.g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hηε (by linarith only [hone])
  refine ⟨⟨hone, ?_, ?_, ?_, hr.mult⟩, ?_⟩
  · intro t
    have h : (R : ℝ) * q ≤ (#(reps A.S t) : ℝ) + e := by exact_mod_cast hr.lo t
    linarith only [h, hu, he, hsmall, hrel]
  · intro t
    have h : (#(reps A.S t) : ℝ) ≤ (R : ℝ) * q + e := by exact_mod_cast hr.hi t
    linarith only [h, hl, he, hsmall, hrel, hR']
  · intro t
    calc
      _ ≤ (b : ℝ) := by exact_mod_cast hr.exc t
      _ ≤ _ := hb
      _ ≤ ρ / 2 * (2 * A.g) := mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = _ := by ring
  · linarith only [hu, htwice, hR']

/-- Split the logarithmic budget between the original labels and the bounded
extra factor `L` from the digit and period index. -/
private lemma label_cost {C k L N n : ℕ} {δ x : ℝ} (hC : 0 < C) (hn : 0 < n)
    (hcard : n ≤ N * L) (hcore : k * Real.log N ≤ δ / 2 / C * x)
    (hfixed : ((C * k : ℕ) : ℝ) * Real.log L ≤ δ / 2 * x) :
    ((C * k : ℕ) : ℝ) * Real.log n ≤ δ * x := by
  have hN := Nat.pos_of_mul_pos_right (hn.trans_le hcard)
  have hL := Nat.pos_of_mul_pos_left (hn.trans_le hcard)
  have hlog : Real.log n ≤ Real.log N + Real.log L := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hcard)
  have hcore' : ((C * k : ℕ) : ℝ) * Real.log N ≤ δ / 2 * x := by
    rw [Nat.cast_mul, mul_assoc]
    rw [div_mul_eq_mul_div] at hcore
    exact (le_div_iff₀' (Nat.cast_pos.mpr hC)).mp hcore
  calc
    _ ≤ ((C * k : ℕ) : ℝ) * (Real.log N + Real.log L) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ δ / 2 * x + δ / 2 * x := by rw [mul_add]; exact add_le_add hcore' hfixed
    _ = _ := by ring

end PrimeDesign

open PrimeDesign in
/-- Pass from the product-group supply to designs of prime order, allowing
any prescribed set of at most `E` excluded primes. -/
theorem prime_supply (core : CoreSupply) : Supply := by
  intro ε ρ δ hε hρ hδ E
  let η := min (ε / 20) (1 / 3)
  have hη : 0 < η := by unfold η; positivity
  have hηε : 20 * η ≤ ε := (le_div_iff₀' (by norm_num : (0 : ℝ) < 20)).mp (min_le_left ..)
  have hη₁ : 3 * η ≤ 1 := (le_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mp (min_le_right ..)
  -- Use the same lower bound `s` for the buffer and for the number of periods.
  obtain ⟨s, hs⟩ := exists_nat_gt (max 3 (1 / η))
  have hs₃ : 3 ≤ s := by exact_mod_cast (max_lt_iff.mp hs).1.le
  have hs₂ : 2 ≤ s := by omega
  have hs₀ : 0 < s := by omega
  have hηs : 1 ≤ η * s := (div_le_iff₀' hη).mp (max_lt_iff.mp hs).2.le
  let V := 2 * s * 3 ^ E
  let C := 4 * s * V
  let L := s * (V + 1)
  have hV : 0 < V := by unfold V; positivity
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨k, hk, hcore⟩ := core η (ρ / 8) (δ / 2 / C) hη (by positivity) (by positivity) s hs₂
  have hk₀ : 0 < k := by omega
  have : NeZero k := NeZero.of_pos hk₀
  let G := C * k
  refine ⟨G, show 0 < G by unfold G; positivity, ?_⟩
  filter_upwards [hcore, eventually_ge_atTop (Real.log (V * k * s : ℕ)),
    eventually_ge_atTop (G * Real.log L / (δ / 2))] with X hsup hXV hXL
  obtain ⟨p, e, b, S, c, hp, hX, hpX, hcop, hS, hr, he, hb, hcol⟩ := hsup
  have hp₀ := hp.pos
  have : NeZero p := NeZero.of_pos hp₀
  obtain ⟨B, f, hB, hf, hrB⟩ := cyclic_buffer hs₂ hcop hr
  rw [hS] at hB
  let m := k * (p * s * p)
  have hm : 0 < m := by unfold m; positivity
  have : NeZero m := NeZero.of_pos hm
  intro excl hexcl
  obtain ⟨D, hD, hnot, hlo, hhi'⟩ := prime_outside (n := s * m) (by positivity) excl hexcl
  have hhi : D ≤ V * m := hhi'.trans_eq (by unfold V; ring)
  have : NeZero D := ⟨hD.ne_zero⟩
  let q := D / m
  have hsq : s ≤ q := (Nat.le_div_iff_mul_le hm).mpr hlo
  have hqV : q ≤ V := (Nat.div_le_div_right hhi).trans_eq (Nat.mul_div_cancel V hm)
  have hq₀ := hs₀.trans_le hsq
  have hηq : 1 ≤ η * q := hηs.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsq) hη.le)
  -- The buffered set has size `k*p*s`, with square exactly `k*s*m`.
  have hD₃ : 3 * m ≤ D := (Nat.mul_le_mul_right m hs₃).trans hlo
  obtain ⟨T, l, hl, hu, hlab, hrT⟩ := cyclic_period hD₃ hrB
  rw [hB] at hl hu
  let A : Design D := ⟨T, l⟩
  have hupper : D ≤ (q + 1) * m := by rw [mul_comm]; exact (Nat.lt_mul_div_succ D hm).le
  obtain ⟨hgl, hgu⟩ := density_bounds (R := k * s) (N := k * p * s) A hD.pos hq₀
    (Nat.div_mul_le_self D m) hupper (by unfold m; ring) hl hu
  have hgood : A.Good ε ρ ∧ A.g ≤ 4 * ((k * s : ℕ) : ℝ) * q := by
    refine regular_good (q := q) A hrT (by positivity) (hs₂.trans hsq) hη hηε hηq hρ hgl hgu ?_ ?_
    · push_cast
      exact propagated_error (by positivity) (by positivity) (by positivity) hη₁ hηs hηq he
    · push_cast
      have hq' : (q : ℝ) + 2 ≤ 2 * q := by exact_mod_cast (show q + 2 ≤ 2 * q by omega)
      calc
        _ ≤ 2 * q * (2 * s * (ρ / 8 * k)) := by gcongr
        _ = _ := by ring
  have hpD : Real.log p ≤ Real.log D := by
    apply Real.log_le_log (by positivity)
    apply Nat.cast_le.mpr
    calc
      p ≤ p * s * p := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ m := Nat.le_mul_of_pos_left _ hk₀
      _ ≤ s * m := Nat.le_mul_of_pos_left _ hs₀
      _ ≤ D := hlo
  refine ⟨D, A, hD, hnot, hX.trans hpD, ?_, hgood.1, hgood.2.trans ?_, ?_⟩
  · have hbound : D ≤ V * k * s * p ^ 2 := hhi.trans_eq (by unfold m; ring)
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hD.pos)
      (show (D : ℝ) ≤ ((V * k * s : ℕ) : ℝ) * (p : ℝ) ^ 2 by exact_mod_cast hbound)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog
    linarith only [hlog, hXV, hX, hpX]
  · suffices 4 * (k * s) * q ≤ G by exact_mod_cast this
    exact (Nat.mul_le_mul_left (4 * (k * s)) hqV).trans_eq (by unfold G C; ring)
  · have hT : 0 < #T := (show 0 < q * (k * p * s) by positivity).trans_le hl
    have hpos : 0 < A.labels.card := card_pos.mpr ((card_pos.mp hT).image l)
    have hcard : A.labels.card ≤ #(S.image c) * L := by
      refine hlab.trans ?_
      unfold L
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul hf (Nat.add_le_add_right hqV _)
    have hfixed : (G : ℝ) * Real.log L ≤ δ / 2 * Real.log p :=
      (div_le_iff₀' (half_pos hδ)).mp (hXL.trans hX)
    exact (label_cost hC hpos hcard hcol hfixed).trans (mul_le_mul_of_nonneg_left hpD hδ.le)

end Erdos66
