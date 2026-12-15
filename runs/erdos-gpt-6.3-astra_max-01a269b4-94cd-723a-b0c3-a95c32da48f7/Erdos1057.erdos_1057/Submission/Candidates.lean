import Submission.Weights
import Submission.PrimeIntervals
import Submission.UpperAP

/-!
# Many admissible classes for the correcting primes

Remove the primes whose predecessors have medium-sized prime factors or
excessive small-prime valuations. An upper bound for one class then forces
a positive density of classes to contain many primes still available.
-/

namespace Erdos1057
open Finset Filter

private lemma rejection {L Z : ℕ} (hL : L ^ 2 ≤ Z) (hZ : 1 < Z)
    (A : Finset ℕ) (hA : ∀ q ∈ A, q.Prime ∧ q ≤ Z) (P : Finset ℕ) (e : ℕ → ℕ)
    (he : ∀ p ∈ P, p.Prime ∧ 0 < e p ∧ p ^ e p ≤ L) :
    ((P.biUnion fun p => A.filter fun q => p ^ e p ∣ q-1).card : ℝ) * Real.log Z ≤
      96 * Z * ∑ p ∈ P, ((p ^ e p : ℕ) : ℝ)⁻¹ := by
  have hz : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hZ)
  calc
    _ ≤ ((∑ p ∈ P, (A.filter fun q => p ^ e p ∣ q-1).card : ℕ) : ℝ) * Real.log Z :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) hz.le
    _ ≤ _ := by
      rw [Nat.cast_sum, sum_mul, mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h, hm, hl⟩ := he p hp
      have hmpos := pow_pos h.pos (e p)
      have htot : p ^ e p ≤ 2 * (p ^ e p).totient := by
        rw [Nat.totient_prime_pow h hm, mul_left_comm]
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
        exact Nat.mul_le_mul_left _ (by have := h.two_le; omega)
      let B := A.filter fun q => p ^ e p ∣ q-1
      have hu := upper_AP_explicit Z (p ^ e p) 1 hmpos
        (le_trans (Nat.pow_le_pow_left hl _) hL) B (by
          intro q hq
          obtain ⟨hq, hd⟩ := mem_filter.mp hq
          obtain ⟨hq', hle⟩ := hA q hq
          exact ⟨hq', hle, (Nat.modEq_of_dvd' hq'.pos hd).symm⟩)
      rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr hmpos)]
      calc
        _ = (B.card : ℝ) * (p ^ e p : ℕ) * Real.log Z := by rw [mul_right_comm]
        _ ≤ (B.card : ℝ) * (2 * ((p ^ e p).totient : ℝ)) * Real.log Z := by
          have hcast : ((p ^ e p : ℕ) : ℝ) ≤ 2 * ((p ^ e p).totient : ℝ) := by
            exact_mod_cast htot
          gcongr
        _ ≤ 96 * (Z : ℝ) := by linarith only [hu]

private lemma small_prime_power_dvd {p q L : ℕ} (hL : 0 < L)
    (hd : p ∣ remainderPart L q) : p ^ L.factorization p ∣ q-1 := by
  have hg := Nat.gcd_pos_of_pos_right (q-1) hL
  have hc := (Nat.coprime_div_gcd_div_gcd hg).of_dvd_left hd
  refine dvd_trans ((hc.pow_left (L.factorization p)).dvd_of_dvd_mul_right ?_)
    (Nat.gcd_dvd_left (q-1) L)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact Nat.ordProj_dvd ..

private lemma remove_rejected {n a L Z : ℕ} (hn : 64 ≤ n) (ha : 1000000 ≤ a)
    (hL : n ^ (a+3) ≤ L) (hZ : 1 < Z) (hLZ : L ^ 2 ≤ Z)
    (hsupp : Nat.primesLE (n ^ a) ⊆ L.primeFactors) (hcount : L.primeFactors.card ≤ 2 * n ^ a)
    (hpow : ∀ p ∈ L.primeFactors, n ^ (a+3) ≤ p ^ L.factorization p)
    (A : Finset ℕ) (hA : ∀ q ∈ A, q.Prime ∧ q ≤ Z)
    (hcard : (Z:ℝ) ≤ 64 * A.card * Real.log Z) :
    ∃ U : Finset ℕ, U ⊆ A ∧ (Z:ℝ) ≤ 128 * U.card * Real.log Z ∧
      ∀ q ∈ U, Rough (n ^ (a+3)) (remainderPart L q) ∧
        L.Coprime (remainderPart L q) := by
  let T := n ^ (a+3)
  have hn0 : 0 < n := by omega
  have hL0 : 0 < L := (pow_pos hn0 _).trans_le hL
  have hlog : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hZ)
  let U₁ := L.primeFactors.biUnion fun p => A.filter fun q => p ^ L.factorization p ∣ q-1
  let P := (Nat.primesLE T).filter fun p => n ^ a < p
  let U₂ := P.biUnion fun p => A.filter fun q => p ^ (1 : ℕ) ∣ q-1
  have h₁ : (U₁.card : ℝ) * Real.log Z ≤ (Z:ℝ) / 256 := by
    refine (rejection hLZ hZ A hA L.primeFactors L.factorization (fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp,
       (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hL0.ne'
         (Nat.dvd_of_mem_primeFactors hp), Nat.ordProj_le p hL0.ne'⟩)).trans ?_
    calc
      _ ≤ 96 * (Z:ℝ) * ∑ _p ∈ L.primeFactors, (T : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
        exact inv_anti₀ (Nat.cast_pos.mpr (pow_pos hn0 _)) (Nat.cast_le.mpr (hpow p hp))
      _ ≤ 96 * (Z:ℝ) * (((2 * n ^ a : ℕ) : ℝ) * (T : ℝ)⁻¹) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
      _ ≤ _ := by
        have hh : (96:ℝ) * 256 * (2 * n ^ a : ℕ) ≤ (T : ℝ) := by
          have hnat : 96 * 256 * (2 * n ^ a) ≤ T := by
            rw [← mul_assoc, show T = n^3 * n^a by simp [T, pow_add, mul_comm]]
            exact Nat.mul_le_mul_right _ ((by decide : 96*256*2 ≤ 64^3).trans
              (Nat.pow_le_pow_left hn _))
          exact_mod_cast hnat
        have ht : (0:ℝ) < T := by unfold T; positivity
        rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ ht (by norm_num)]
        linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) Z)]
  have h₂ : (U₂.card : ℝ) * Real.log Z ≤ (Z:ℝ) / 256 := by
    have hpred : ∀ p ∈ P, p.Prime ∧ n^a < p ∧ p ≤ T := by
      intro p hp
      obtain ⟨h, hx⟩ := mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primesLE h, hx, Nat.le_of_mem_primesLE h⟩
    refine (rejection hLZ hZ A hA P (fun _ => 1) (fun p hp =>
      ⟨(hpred p hp).1, one_pos, by simpa using (hpred p hp).2.2.trans hL⟩)).trans ?_
    simp only [pow_one]
    have hs := short_prime_reciprocals (by omega : 4 ≤ n) (by omega : 1 ≤ a) P hpred
    have h' : (32:ℝ) / a ≤ 1 / (256*96) := by
      have h : (1000000:ℝ) ≤ a := by exact_mod_cast ha
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith only [mul_le_mul_of_nonneg_left (hs.trans h') (Nat.cast_nonneg (α := ℝ) Z)]
  refine ⟨A \ (U₁ ∪ U₂), sdiff_subset, ?_, ?_⟩
  · have hb : (A.card:ℝ) ≤ (A \ (U₁ ∪ U₂)).card + ((U₁.card:ℝ) + U₂.card) := by
      exact_mod_cast (card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_union_le U₁ U₂) _)
        : A.card ≤ (A \ (U₁ ∪ U₂)).card + (U₁.card + U₂.card))
    linarith only [h₁, h₂, hcard, mul_le_mul_of_nonneg_right hb hlog.le]
  · intro q hq
    obtain ⟨hq, hno⟩ := mem_sdiff.mp hq
    have hq' := (hA q hq).1
    refine ⟨?_, ?_⟩
    case refine_2 =>
      apply Nat.coprime_of_dvd
      intro p hp hpL hd
      exact hno <| mem_union_left _ (mem_biUnion.mpr ⟨p, hp.mem_primeFactors hpL hL0.ne',
        mem_filter.mpr ⟨hq, small_prime_power_dvd hL0 hd⟩⟩)
    refine ⟨Nat.pos_of_dvd_of_pos (remainderPart_dvd L q) (Nat.sub_pos_of_lt hq'.one_lt), ?_⟩
    intro p hp hd
    by_contra! hmid
    apply hno
    by_cases h : p ≤ n ^ a
    · have hm : p ∈ L.primeFactors := hsupp (Nat.mem_primesLE.mpr ⟨h, hp⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨p, hm, mem_filter.mpr
        ⟨hq, small_prime_power_dvd hL0 hd⟩⟩)
    · have hm : p ∈ P := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hmid, hp⟩, lt_of_not_ge h⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hm, mem_filter.mpr
        ⟨hq, by simpa using hd.trans (remainderPart_dvd L q)⟩⟩)

/-- Take the unit represented by a natural number, with a default value off
the units. -/
def asUnit (L q : ℕ) : (ZMod L)ˣ :=
  if h : q.Coprime L then ZMod.unitOfCoprime q h else 1

lemma coe_asUnit {q L : ℕ} (h : q.Coprime L) : (asUnit L q : ZMod L) = q := by
  rw [asUnit, dif_pos h, ZMod.coe_unitOfCoprime]

lemma modEq_of_asUnit {L q : ℕ} [NeZero L] (h : q.Coprime L) {b : (ZMod L)ˣ}
    (heq : asUnit L q = b) : q ≡ b.val.val [MOD L] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← heq]
  exact (coe_asUnit h).symm

private lemma many_classes {L Z r : ℕ} [NeZero L] (hZ : 1 < Z)
    (hLZ : L ^ 2 ≤ Z) (hr : 12288 ≤ r)
    (A : Finset ℕ) (hA : ∀ q ∈ A, q.Prime ∧ q ≤ Z ∧ q.Coprime L)
    (hcard : (Z:ℝ) ≤ 128 * A.card * Real.log Z) :
    ∃ B : Finset (ZMod L)ˣ, Fintype.card (ZMod L)ˣ ≤ r * B.card ∧
      ∀ b ∈ B, ∃ U : Finset ℕ,
        (Z:ℝ) ≤ (r:ℝ) * U.card * L.totient * Real.log Z ∧
        ∀ q ∈ U, q ∈ A ∧ asUnit L q = b := by
  classical
  let U := fun b : (ZMod L)ˣ => A.filter fun q => asUnit L q = b
  let v := fun b => ((U b).card:ℝ) * L.totient * Real.log Z
  let B := univ.filter fun b => (Z:ℝ) ≤ 256 * v b
  have hZ0 : (0:ℝ) < Z := by exact_mod_cast zero_lt_one.trans hZ
  have hlo : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hZ)
  have hL : 0 < L := NeZero.pos _
  refine ⟨B, ?_, ?_⟩
  · have hb (b : (ZMod L)ˣ) : v b ≤ 48 * (Z:ℝ) := by
      refine upper_AP_explicit Z L b.val.val hL hLZ (U b) ?_
      intro q hq
      obtain ⟨hq, he⟩ := mem_filter.mp hq
      obtain ⟨hp, hle, hc⟩ := hA q hq
      exact ⟨hp, hle, modEq_of_asUnit hc he⟩
    have hu : (∑ b, v b) ≤ (L.totient:ℝ) * (Z / 256) + (B.card:ℝ) * (48 * Z) := by
      calc
        _ ≤ ∑ b, ((Z:ℝ) / 256 + if b ∈ B then (48:ℝ) * Z else 0) := by
          refine sum_le_sum fun b _ => ?_
          split_ifs with h
          · exact (hb b).trans (le_add_of_nonneg_left (by positivity))
          · have hn : ¬ (Z:ℝ) ≤ 256 * v b := fun hx => h (mem_filter.mpr ⟨mem_univ _, hx⟩)
            linarith only [hn]
        _ = _ := by
          rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
            ZMod.card_units_eq_totient, nsmul_eq_mul, nsmul_eq_mul]
    have hx : A.card = ∑ b, (U b).card :=
      card_eq_sum_card_fiberwise (f := asUnit L) fun _ _ => mem_univ _
    have hy : (∑ b, v b) = (A.card:ℝ) * L.totient * Real.log Z := by
      rw [hx, Nat.cast_sum, sum_mul, sum_mul]
    have hv : (L.totient:ℝ) ≤ 12288 * (B.card:ℝ) := by
      apply le_of_mul_le_mul_right _ hZ0
      linarith only [hy, hu, mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α := ℝ) L.totient)]
    rw [ZMod.card_units_eq_totient]
    exact (show L.totient ≤ 12288 * B.card by exact_mod_cast hv).trans (Nat.mul_le_mul_right _ hr)
  · intro b hb
    refine ⟨U b, (mem_filter.mp hb).2.trans ?_, fun _ h => mem_filter.mp h⟩
    unfold v
    rw [← mul_assoc, ← mul_assoc]
    have h : (256:ℝ) ≤ r := by exact_mod_cast (show 256 ≤ r by omega)
    gcongr

/-- A dense set of unit classes, each well populated by usable correcting primes.
The same dyadic interval is used in all classes. -/
theorem window_candidates : ∀ᶠ Z : ℕ in atTop, ∀ (n a r L : ℕ) [NeZero L],
    64 ≤ n → 1000000 ≤ a → 12288 ≤ r → n ^ (a+3) ≤ L → L ^ 2 ≤ Z →
    Nat.primesLE (n ^ a) ⊆ L.primeFactors → L.primeFactors.card ≤ 2 * n ^ a →
    (∀ p ∈ L.primeFactors, n ^ (a+3) ≤ p ^ L.factorization p) →
    ∃ Y : ℕ, L ≤ Y ∧ ∃ B : Finset (ZMod L)ˣ, Fintype.card (ZMod L)ˣ ≤ r * B.card ∧
      ∀ b ∈ B, ∃ U : Finset ℕ, (Z:ℝ) ≤ (r:ℝ) * U.card * L.totient * Real.log Z ∧
      ∀ q ∈ U, q.Prime ∧ q ≤ Z ∧ Y < q ∧ q ≤ 2*Y ∧ asUnit L q = b ∧
        Rough (n ^ (a+3)) (remainderPart L q) ∧
        L.Coprime (remainderPart L q) := by
  filter_upwards [dyadic_primes, eventually_gt_atTop 1] with Z hdy hZ
  intro n a r L _ hn ha hr hL hLZ hs hcount hp
  obtain ⟨Y, hY, A, hc, hA⟩ := hdy L hLZ
  obtain ⟨T, hTA, ht, hT⟩ := remove_rejected hn ha hL hZ hLZ hs hcount hp A
    (fun q hq => ⟨(hA q hq).1, (hA q hq).2.1⟩) hc
  have hg (q : ℕ) (hq : q ∈ T) : q.Prime ∧ q ≤ Z ∧ q.Coprime L := by
    obtain ⟨h, h', h'', _⟩ := hA q (hTA hq)
    exact ⟨h, h', h.coprime_iff_not_dvd.mpr fun hd =>
      not_lt_of_ge (Nat.le_of_dvd (NeZero.pos _) hd) (hY.trans_lt h'')⟩
  obtain ⟨B, hB, hu⟩ := many_classes hZ hLZ hr T hg ht
  refine ⟨Y, hY, B, hB, fun b hb => ?_⟩
  obtain ⟨U, hsize, hm⟩ := hu b hb
  refine ⟨U, hsize, fun q hq => ?_⟩
  obtain ⟨hqt, hqb⟩ := hm q hq
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hA q (hTA hqt)
  exact ⟨h₁, h₂, h₃, h₄, hqb, hT q hqt⟩

/-- A dense set of unit classes, each well populated by usable correcting primes.
The same dyadic interval is used in all classes. -/
theorem candidates : ∀ᶠ Z : ℕ in atTop, ∀ (n a r L : ℕ) [NeZero L],
    64 ≤ n → 1000000 ≤ a → 12288 ≤ r → n ^ (a+3) ≤ L → L ^ 2 ≤ Z →
    L.primeFactors = Nat.primesLE (n ^ a) →
    (∀ p ∈ L.primeFactors, n ^ (a+3) ≤ p ^ L.factorization p) →
    ∃ Y : ℕ, L ≤ Y ∧ ∃ B : Finset (ZMod L)ˣ, Fintype.card (ZMod L)ˣ ≤ r * B.card ∧
      ∀ b ∈ B, ∃ U : Finset ℕ, (Z:ℝ) ≤ (r:ℝ) * U.card * L.totient * Real.log Z ∧
      ∀ q ∈ U, q.Prime ∧ q ≤ Z ∧ Y < q ∧ q ≤ 2*Y ∧ asUnit L q = b ∧
        Rough (n ^ (a+3)) (remainderPart L q) := by
  filter_upwards [window_candidates] with Z hZ
  intro n a r L _ hn ha hr hL hLZ hs hp
  have hcount : L.primeFactors.card ≤ 2 * n ^ a := by
    rw [hs]
    have hsub : Nat.primesLE (n ^ a) ⊆ Icc 1 (n ^ a) := fun p h =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).pos, Nat.le_of_mem_primesLE h⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  obtain ⟨Y, hY, B, hB, hu⟩ := hZ n a r L hn ha hr hL hLZ hs.ge hcount hp
  refine ⟨Y, hY, B, hB, fun b hb => ?_⟩
  obtain ⟨U, hsize, hm⟩ := hu b hb
  refine ⟨U, hsize, fun q hq => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := hm q hq
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

end Erdos1057
