import Submission.Proof.Definitions

/-! # Elementary bounds and the CRT formulation of the interval problem -/

namespace Erdos970.Research

/-- Every choice of one residue class for each of at most `k` distinct primes misses
some element of the interval `{0, ..., m - 1}`. -/
def ResidueAvoidance (k m : ℕ) : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → s.card ≤ k → ∀ r : ℕ → ℕ,
    ∃ i : ℕ, i < m ∧ ∀ p ∈ s, ¬ Nat.ModEq p i (r p)

/-- CRT changes forbidden residues to divisibility in a translated interval. -/
theorem bound_iff_residueAvoidance (k m : ℕ) :
    IntervalBound k m ↔ ResidueAvoidance k m := by
  constructor
  · intro h s hs hk r
    let u := Nat.chineseRemainderOfFinset r id s (fun p hp => (hs p hp).ne_zero)
      (fun p hp q hq hpq => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
    have hprod : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hs p hp).pos
    obtain ⟨i, hi, hc⟩ := h _ hprod (by rwa [Nat.primeFactors_prod hs]) (-(u.val : ℤ))
    refine ⟨i, hi, ?_⟩
    intro p hp he
    have hm : Nat.ModEq p u.val i := (u.property p hp).trans he.symm
    have hd : (p : ℤ) ∣ -(u.val : ℤ) + (i : ℤ) := by
      simpa [sub_eq_add_neg, add_comm] using
        (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hm))
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hs p hp,
      by simpa using (Int.natAbs_dvd_natAbs.mpr hd), Finset.dvd_prod_of_mem _ hp⟩ hc
  · intro h n hn hk a
    let r (p : ℕ) := ((-a) % (p : ℤ)).toNat
    obtain ⟨i, hi, hav⟩ := h n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) hk r
    refine ⟨i, hi, ?_⟩
    by_contra hnc
    obtain ⟨p, hp, hd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hd' : (p : ℤ) ∣ a + (i : ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
    have hm : Int.ModEq (p : ℤ) (-a) (i : ℤ) := Int.modEq_iff_dvd.mpr (by
      simpa [sub_eq_add_neg, add_comm] using hd')
    apply hav p (hp.mem_primeFactors hpn hn.ne')
    apply Int.natCast_modEq_iff.mp
    have hnonneg : 0 ≤ (-a) % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
    rw [show (r p : ℤ) = (-a) % (p : ℤ) from Int.toNat_of_nonneg hnonneg]
    change (i : ℤ) % (p : ℤ) = ((-a) % (p : ℤ)) % (p : ℤ)
    simpa only [Int.emod_emod] using hm.symm.eq

theorem bound_mono_length {k m l : ℕ} (h : IntervalBound k m) (hml : m ≤ l) :
    IntervalBound k l := by
  intro n hn hk a
  obtain ⟨i, hi, hc⟩ := h n hn hk a
  exact ⟨i, hi.trans_le hml, hc⟩

theorem bound_antitone_count {k l m : ℕ} (hkl : k ≤ l) (h : IntervalBound l m) :
    IntervalBound k m := fun n hn hk => h n hn (hk.trans hkl)

theorem function_le_of_bound {k m : ℕ} (h : IntervalBound k m) : uniformLength k ≤ m :=
  Nat.sInf_le h

/-- An elementary, non-quadratic bound witnessing nonemptiness of the defining set.
Take `k+1` positions in one suitable residue class modulo `primorial k`.
A prime `> k` can hit at most one of them. -/
theorem bound_primorial_length (k : ℕ) :
    IntervalBound k ((k + 1) * primorial k) := by
  apply (bound_iff_residueAvoidance _ _).mpr
  intro s hs hsk r
  classical
  let q := Nat.primesLE k
  have hpq : ∀ p ∈ q, p.Prime := fun _ => Nat.prime_of_mem_primesLE
  let u := Nat.chineseRemainderOfFinset (fun p => r p + 1) id q
    (fun p hp => (hpq p hp).ne_zero)
    (fun p hp t ht hpt => (Nat.coprime_primes (hpq p hp) (hpq t ht)).mpr hpt)
  have hu : u.val < primorial k := by
    rw [primorial_eq_prod_primesLE]
    exact Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
  let idx (t : Fin (k + 1)) : ℕ := u.val + t.val * primorial k
  have hi (t : Fin (k+1)) : idx t < (k + 1) * primorial k := by
    have hm := Nat.mul_le_mul_right (primorial k) (Nat.le_of_lt_succ t.isLt)
    dsimp [idx]; rw [Nat.add_mul, Nat.one_mul]; omega
  by_contra! h
  have bad (t : Fin (k+1)) : ∃ p ∈ s, Nat.ModEq p (idx t) (r p) := h _ (hi t)
  choose f hf hr using bad
  obtain ⟨t,v,htv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t => (⟨f t, hf t⟩ : s)) (by simpa using Nat.lt_succ_of_le hsk)
  have he' : f t = f v := congrArg Subtype.val he
  have hrv := hr v
  rw [← he'] at hrv
  have hp := hs (f t) (hf t)
  have hbig : k < f t := by
    by_contra! hle
    have hres := u.property (f t) (Nat.mem_primesLE.mpr ⟨hle, hp⟩)
    have ht0 : Nat.ModEq (primorial k) (idx t) u.val := by simp [idx]
    have ht1 := ht0.of_dvd (hp.dvd_primorial_iff.mpr hle)
    have impossible : Nat.ModEq (f t) (r (f t) + 1) (r (f t)) :=
      hres.symm.trans (ht1.symm.trans (hr t))
    exact hp.not_dvd_one (Nat.add_modEq_left_iff.mp impossible)
  have hcop := hp.coprime_iff_not_dvd.mpr (fun hd => hbig.not_ge (hp.dvd_primorial_iff.mp hd))
  have htvmod := Nat.ModEq.add_left_cancel' u.val ((hr t).trans hrv.symm)
  have hEq : Nat.ModEq (f t) t.val v.val := Nat.ModEq.cancel_right_of_coprime hcop htvmod
  exact htv (Fin.ext (hEq.eq_of_lt_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ t.isLt) hbig)
    (lt_of_le_of_lt (Nat.le_of_lt_succ v.isLt) hbig)))

theorem function_isBound (k : ℕ) : IntervalBound k (uniformLength k) :=
  Nat.sInf_mem (s := {m : ℕ | IntervalBound k m}) ⟨_, bound_primorial_length k⟩

theorem function_mono : Monotone uniformLength := fun _ _ h =>
  function_le_of_bound (bound_antitone_count h (function_isBound _))

theorem bound_iff_function_le (k m : ℕ) : IntervalBound k m ↔ uniformLength k ≤ m :=
  ⟨function_le_of_bound, bound_mono_length (function_isBound k)⟩

theorem not_bound_iff_cover (k m : ℕ) : ¬ IntervalBound k m ↔
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ s.card ≤ k ∧
      ∃ r : ℕ → ℕ, ∀ i : ℕ, i < m → ∃ p ∈ s, Nat.ModEq p i (r p) := by
  classical
  rw [bound_iff_residueAvoidance, ResidueAvoidance]
  push Not
  rfl

/-- The negation of the quadratic estimate requires counterexamples for *every*
positive integer multiplier, not just a finite exceptional example. -/
theorem not_quadratic_iff_bad :
    (¬ ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (uniformLength k : ℝ) ≤ C * k ^ 2) ↔
      ∀ A : ℕ, 0 < A → ∃ k : ℕ, 0 < k ∧ ¬ IntervalBound k (A * k ^ 2) := by
  classical
  constructor
  · intro h A hA
    by_contra! hall
    apply h
    refine ⟨A, by exact_mod_cast hA, ?_⟩
    intro k hk
    exact_mod_cast function_le_of_bound (hall k hk)
  · rintro h ⟨C, _, hC⟩
    let A : ℕ := ⌈C⌉₊ + 1
    obtain ⟨k,hk,hbad⟩ := h A (by simp [A])
    apply hbad
    apply (bound_iff_function_le _ _).mpr
    have hCA : C ≤ (A : ℝ) := (Nat.le_ceil C).trans (by simp [A])
    exact_mod_cast (hC k hk).trans (mul_le_mul_of_nonneg_right hCA (sq_nonneg _))

theorem function_zero : uniformLength 0 = 1 := by
  have htop : uniformLength 0 ≤ 1 := by simpa using function_le_of_bound (bound_primorial_length 0)
  have hbot : ¬ IntervalBound 0 0 := by
    intro h
    obtain ⟨i, hi, _⟩ := h 1 (by decide) (by simp) 0
    omega
  rw [bound_iff_function_le] at hbot
  omega

theorem function_one : uniformLength 1 = 2 := by
  have htop : uniformLength 1 ≤ 2 := by simpa using function_le_of_bound (bound_primorial_length 1)
  have hbot : ¬ IntervalBound 1 1 := by
    intro h
    obtain ⟨i, hi, hc⟩ := h 2 (by decide) (by simp [Nat.prime_two.primeFactors]) 0
    have : i = 0 := by omega
    subst i
    norm_num at hc
  rw [bound_iff_function_le] at hbot
  omega

/-- Specializing the uniform estimate to a primorial costs exactly `primeCounting x` primes.
The converse is not a consequence of specialization. -/
theorem primorial_interval (x : ℕ) (a : ℤ) :
    ∃ i : ℕ, i < uniformLength x.primeCounting ∧ (a + i).natAbs.Coprime (primorial x) :=
  function_isBound x.primeCounting (primorial x) (primorial_pos x)
    (by rw [primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]) a

open Finset

/-- Multiples of `d` in the interval that survive the sieve by `s`. -/
private def leftSet (d : ℕ) (s : Finset ℕ) (a : ℤ) (m : ℕ) : Finset ℤ :=
  (Ico a (a + m)).filter (fun x => d ∣ x.natAbs ∧ ∀ p ∈ s, ¬p ∣ x.natAbs)

private def density (s : Finset ℕ) : ℚ := ∏ p ∈ s, (1 - 1 / (p : ℚ))

private theorem multiples_error (d m : ℕ) (a : ℤ) (hd : 0 < d) :
    |((leftSet d ∅ a m).card : ℚ) - m / (d : ℚ)| ≤ 1 := by
  have hset : leftSet d ∅ a m = (Ico a (a+m)).filter (fun x => (d : ℤ) ∣ x) := by
    ext x
    simp [leftSet, ← Int.natAbs_dvd_natAbs]
  rw [hset]
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have h := Int.Ico_filter_dvd_card a (a + m) (r := (d : ℤ)) (by exact_mod_cast hd)
  have hn : (a : ℚ) / d ≤ ((a + m : ℤ) : ℚ) / d := by push_cast; gcongr; simp
  simp only [Int.cast_natCast] at h
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hn))] at h
  have h' := congrArg (fun v : ℤ => (v : ℚ)) h
  push_cast at h'
  rw [h']
  have h1 := Int.le_ceil ((a : ℚ) / d)
  have h2 := Int.ceil_lt_add_one ((a : ℚ) / d)
  have h3 := Int.le_ceil (((a : ℚ) + m) / d)
  have h4 := Int.ceil_lt_add_one (((a : ℚ) + m) / d)
  rw [abs_le]; constructor <;> linarith [add_div (a : ℚ) m d]

private theorem split_count (d p : ℕ) (s : Finset ℕ) (a : ℤ) (m : ℕ) (hdp : d.Coprime p) :
    (leftSet (d*p) s a m).card + (leftSet d (insert p s) a m).card =
      (leftSet d s a m).card := by
  classical
  have A : (leftSet d s a m).filter (fun x => p ∣ x.natAbs) = leftSet (d*p) s a m := by
    ext x
    simp only [leftSet, mem_filter]
    constructor
    · rintro ⟨⟨h, h1, h2⟩, h3⟩
      exact ⟨h, hdp.mul_dvd_of_dvd_of_dvd h1 h3, h2⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨⟨h, (dvd_mul_right _ _).trans h1, h2⟩, (dvd_mul_left _ _).trans h1⟩
  have B : (leftSet d s a m).filter (fun x => ¬ p ∣ x.natAbs) = leftSet d (insert p s) a m := by
    ext x; simp [leftSet, and_assoc, and_left_comm, and_comm]
  rw [← A, ← B]
  exact card_filter_add_card_filter_not _

/-- Elementary sieve remainder, with no restriction on the shift or sieve level. -/
private theorem count_error (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (d : ℕ) (hd : 0 < d)
    (hds : ∀ p ∈ s, d.Coprime p) (a : ℤ) (m : ℕ) :
    |((leftSet d s a m).card : ℚ) - (m / (d : ℚ)) * density s| ≤ (2:ℚ)^s.card := by
  induction s using Finset.induction_on generalizing d with
  | empty => simpa [density] using multiples_error d m a hd
  | @insert p s hp ih =>
    have hpP := hs p (mem_insert_self ..)
    have hdP := hds p (mem_insert_self ..)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs _ (mem_insert_of_mem hq)
    have hds' : ∀ q ∈ s, d.Coprime q := fun q hq => hds _ (mem_insert_of_mem hq)
    have hcs : ∀ q ∈ s, (d*p).Coprime q := fun q hq => (hds' q hq).mul_left
      ((Nat.coprime_primes hpP (hs' q hq)).mpr (fun he => hp (he ▸ hq)))
    have h1 := ih hs' d hd hds'
    have h2 := ih hs' (d*p) (Nat.mul_pos hd hpP.pos) hcs
    have hsplit : ((leftSet (d*p) s a m).card : ℚ) + ((leftSet d (insert p s) a m).card : ℚ)
        = (leftSet d s a m).card := by exact_mod_cast split_count d p s a m hdP
    have he : density (insert p s) = (1-1/(p:ℚ)) * density s := Finset.prod_insert hp
    rw [he, card_insert_of_notMem hp, pow_succ]
    push_cast at h2
    rw [abs_le] at h1 h2 ⊢
    have eq : (m / (d : ℚ)) * ((1 - 1 / (p : ℚ)) * density s) =
        m / (d : ℚ) * density s - m / ((d : ℚ) * p) * density s := by ring
    rw [eq]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem density_card_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    1 / (s.card + 1 : ℚ) ≤ density s := by
  induction s using Finset.induction_on_max with
  | empty => simp [density]
  | insert p s hlt ih =>
    have hp : p.Prime := hs _ (mem_insert_self ..)
    have hps : p ∉ s := fun h => (lt_irrefl _) (hlt p h)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs _ (mem_insert_of_mem hq)
    have hsub : s ⊆ Ico 2 p := fun q hq => mem_Ico.mpr ⟨(hs' _ hq).two_le, hlt _ hq⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hcard' : (s.card : ℚ) + 2 ≤ p := by
      exact_mod_cast (show s.card + 2 ≤ p by have := hp.two_le; omega)
    have hpq : (0:ℚ) < p := by exact_mod_cast hp.pos
    have hh := ih hs'
    have hrat : (s.card + 1 : ℚ) / (s.card + 2 : ℚ) ≤ 1 - 1/(p:ℚ) := by
      have hsc : (0:ℚ) < s.card + 2 := by positivity
      rw [le_sub_iff_add_le, div_add_div _ _ hsc.ne' hpq.ne', div_le_iff₀ (mul_pos hsc hpq)]
      linarith
    rw [show density (insert p s) = (1-1/(p:ℚ))*density s from Finset.prod_insert hps,
      card_insert_of_notMem hps, Nat.cast_add_one]
    calc
      1 / ((s.card : ℚ) + 1 + 1) = ((s.card + 1 : ℚ) / (s.card + 2 : ℚ)) *
          (1 / (s.card + 1 : ℚ)) := by field_simp; ring
      _ ≤ _ := mul_le_mul hrat hh (by positivity) ((by positivity : (0:ℚ) ≤
        (s.card + 1 : ℚ) / (s.card + 2 : ℚ)).trans hrat)

/-- All primes larger than `2*k` can be removed after the small sieve using a union bound. -/
private theorem split_survival (k n m : ℕ) (hk : 0 < k) (hn : 0 < n)
    (hcard : n.primeFactors.card ≤ k) (s := n.primeFactors.filter (· ≤ 2*k))
    (hs : s = n.primeFactors.filter (· ≤ 2*k))
    (hm : 2 * ((k : ℚ) + 1) * (2:ℚ)^s.card < m * density s) (a : ℤ) :
    ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n := by
  classical
  let t := n.primeFactors.filter (fun p => 2*k < p)
  have htc : t.card ≤ k := (card_filter_le ..).trans hcard
  have hsP : ∀ p ∈ s, p.Prime := fun p h => Nat.prime_of_mem_primeFactors
    (mem_filter.mp (hs ▸ h)).1
  have hsd := density_card_bound s hsP
  have hpos : 0 ≤ density s := (by positivity : (0:ℚ) ≤ 1 / (s.card+1 : ℚ)).trans hsd
  have hsmall := (abs_le.mp (count_error s hsP 1 (by decide) (by simp) a m)).1
  simp only [Nat.cast_one, div_one] at hsmall
  have hcap (p : ℕ) (hp : p ∈ t) :
      ((leftSet p s a m).card : ℚ) ≤ (m : ℚ) / (2*k) * density s + 2^s.card := by
    have hP := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hPk : 2*k < p := (mem_filter.mp hp).2
    have hcop : ∀ q ∈ s, p.Coprime q := fun q hq =>
      (Nat.coprime_primes hP (hsP q hq)).mpr (by
        have := (mem_filter.mp (hs ▸ hq)).2; omega)
    have h := (abs_le.mp (count_error s hsP p hP.pos hcop a m)).2
    have h' : (m:ℚ)/p ≤ (m:ℚ)/(2*k) := by
      apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) hk))
      exact_mod_cast hPk.le
    linarith [mul_le_mul_of_nonneg_right h' hpos]
  by_contra! hc
  have hsub : leftSet 1 s a m ⊆ t.biUnion (fun p => leftSet p s a m) := by
    intro x hx
    have h := mem_filter.mp hx
    have hxI := mem_Ico.mp h.1
    have hz : (↑((x-a).toNat) : ℤ) = x-a := Int.toNat_of_nonneg (by omega)
    obtain ⟨p,hP,hd,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp
      (hc (x-a).toNat (by omega))
    rw [hz, add_sub_cancel] at hd
    have hpn' := hP.mem_primeFactors hpn hn.ne'
    obtain ⟨_, hrem⟩ := h.2
    have hbig : 2*k < p := by
      by_contra! hle
      exact hrem p (hs ▸ mem_filter.mpr ⟨hpn',hle⟩) hd
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpn',hbig⟩, mem_filter.mpr ⟨h.1, hd, hrem⟩⟩
  have hnat := (card_le_card hsub).trans card_biUnion_le
  have hq : ((leftSet 1 s a m).card : ℚ) ≤ ∑ p ∈ t, ((leftSet p s a m).card : ℚ) := by
    exact_mod_cast hnat
  have hq' := hq.trans (Finset.sum_le_card_nsmul _ _ _ hcap)
  simp only [nsmul_eq_mul] at hq'
  have hid : (k:ℚ) * (m / (2*k:ℚ) * density s) = (m:ℚ) * density s / 2 := by
    have hne : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hq'' := hq'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast htc : (t.card:ℚ) ≤ k)
    (by positivity))
  rw [mul_add,hid] at hq''
  linarith

/-- Quadratic subcase: the number `r` of prime factors at most `2*k` satisfies `(r+1)*2^r ≤ k`.
There is no size restriction on any prime factor. -/
theorem sparse_small_primes_quadratic (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (hcard : n.primeFactors.card ≤ k)
    (hsmall : let r := (n.primeFactors.filter (· ≤ 2*k)).card; (r+1)*2^r ≤ k) (a : ℤ) :
    ∃ i : ℕ, i < 5*k^2 ∧ (a+i).natAbs.Coprime n := by
  let s := n.primeFactors.filter (· ≤ 2*k)
  apply split_survival k n _ hk hn hcard s rfl _ a
  have hdens := density_card_bound s (fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)
  have h0 : (0:ℚ) < k := by exact_mod_cast hk
  have h1 : (1:ℚ) ≤ k := by exact_mod_cast hk
  have h2 : ((s.card:ℚ)+1) * (2:ℚ)^s.card ≤ k := by exact_mod_cast hsmall
  push_cast
  calc
    2 * ((k:ℚ)+1) * 2^s.card < 5 * (k:ℚ)^2 * (1/(s.card+1:ℚ)) := by
      rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℚ) ≤ 2*(k+1:ℚ) by positivity),
        mul_le_mul_of_nonneg_right h1 h0.le, sq_pos_of_pos h0]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdens (by positivity)

/-- Equivalent remaining dense case, with an integer constant. -/
theorem quadratic_iff_dense_case :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (uniformLength k : ℝ) ≤ C*k^2) ↔
    ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k → ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      (let r := (n.primeFactors.filter (· ≤ 2*k)).card; k < (r+1)*2^r) →
      ∀ a : ℤ, ∃ i : ℕ, i < A*k^2 ∧ (a+i).natAbs.Coprime n := by
  constructor
  · rintro ⟨C, _, hC⟩
    let A : ℕ := ⌈C⌉₊ + 1
    have hCA : C ≤ (A : ℝ) := (Nat.le_ceil C).trans (by simp [A])
    refine ⟨A, by simp [A], fun k hk n hn hc _ a => ?_⟩
    apply (bound_iff_function_le k (A*k^2)).mpr _ n hn hc a
    exact_mod_cast (hC k hk).trans (mul_le_mul_of_nonneg_right hCA (sq_nonneg _))
  · rintro ⟨A, _, hA⟩
    let B := max 5 A
    have hB : 0 < B := lt_of_lt_of_le (by decide : 0 < 5) (le_max_left ..)
    refine ⟨B, by exact_mod_cast hB, fun k hk => ?_⟩
    suffices hh : IntervalBound k (B*k^2) by exact_mod_cast function_le_of_bound hh
    intro n hn hcard a
    let r := (n.primeFactors.filter (· ≤ 2*k)).card
    rcases le_or_gt ((r+1)*2^r) k with hs | hd
    · obtain ⟨i, hi, hh⟩ := sparse_small_primes_quadratic k n hk hn hcard hs a
      exact ⟨i, hi.trans_le (Nat.mul_le_mul_right _ (le_max_left ..)), hh⟩
    · obtain ⟨i, hi, hh⟩ := hA k hk n hn hcard hd a
      exact ⟨i, hi.trans_le (Nat.mul_le_mul_right _ (le_max_right ..)), hh⟩

end Erdos970.Research
