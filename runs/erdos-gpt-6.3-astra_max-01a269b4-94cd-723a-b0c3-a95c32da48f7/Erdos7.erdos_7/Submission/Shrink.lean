import Submission.Minimal

/-! # Decreasing prime bases in a minimal example -/

namespace Erdos7.Family
open Finset
attribute [local instance] finiteIndex

/-- Read the first `k` base-`b` digits as base-`p` digits. -/
private def embed (b p x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => x % b + p * embed b p (x/b) k

private lemma reflect_digits {b p x y k e : ℕ} (hb : 0 < b) (hle : b ≤ p) (he : e ≤ k)
    (h : embed b p x k ≡ embed b p y k [MOD p^e]) : x ≡ y [MOD b^e] := by
  induction k generalizing e x y with
  | zero => simp [show e = 0 by omega, Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    cases e with
    | zero => simp [Nat.ModEq, Nat.mod_one]
    | succ e =>
      rw [embed, embed, pow_succ'] at h
      have hm := h.of_dvd (dvd_mul_right p (p^e))
      have hx := Nat.mod_lt x hb
      have hy := Nat.mod_lt y hb
      have hd : x % b = y % b := by
        simpa only [Nat.ModEq, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hx.trans_le hle), Nat.mod_eq_of_lt (hy.trans_le hle)] using hm
      rw [hd] at h
      have ht := Nat.ModEq.mul_left_cancel' (show p ≠ 0 by omega)
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h)
      have hz := ih (Nat.le_of_succ_le_succ he) ht
      rw [pow_succ']
      simpa only [Nat.mod_add_div] using
        (show x % b ≡ y % b [MOD b*b^e] from hd ▸ Nat.ModEq.refl _).add (hz.mul_left' b)

private lemma lift_base {b p K : ℕ} (hb : 0 < b) (hle : b ≤ p) :
    ∃ g : ℤ → ℕ, ∀ x y e, e ≤ K → g x ≡ g y [MOD p^e] → x ≡ y [ZMOD ↑(b^e : ℕ)] := by
  let r (x : ℤ) := (x % (↑(b^K : ℕ) : ℤ)).toNat
  refine ⟨fun x ↦ embed b p (r x) K, ?_⟩
  intro x y e he h
  have heq (z : ℤ) : z ≡ (r z : ℤ) [ZMOD ↑(b^e : ℕ)] := by
    apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow b he))
    unfold r Int.ModEq
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_emod]
  exact (heq x).trans ((Int.natCast_modEq_iff.mpr (reflect_digits hb hle he h)).trans (heq y).symm)

private lemma transport (F : Family) (b : F.primes → ℕ) (bp : ∀ j, Nat.Prime (b j))
    (bi : Function.Injective b) (bl : ∀ j, b j ≤ j.val) :
    ∃ f : ℤ → ℕ, ∀ i x y, (F.m i : ℤ) ∣ (f x : ℤ) - F.a i →
      (F.m i : ℤ) ∣ (f y : ℤ) - F.a i →
      ((∏ j, b j ^ F.shape i j : ℕ) : ℤ) ∣ y - x := by
  classical
  have lifts (j : F.primes) := lift_base (K := F.period) (bp j).pos (bl j)
  choose g hg using lifts
  let m (j : F.primes) := j.val ^ F.period
  have hn (j : F.primes) (_ : j ∈ univ) : m j ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors j.property).ne_zero
  have hp : (↑(univ : Finset F.primes) : Set F.primes).Pairwise (Function.onFun Nat.Coprime m) := by
    intro j _ l _ h
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors j.property)
      (Nat.prime_of_mem_primeFactors l.property)).mpr (fun e ↦ h (Subtype.ext e)))
  let f (x : ℤ) := Nat.chineseRemainderOfFinset (fun j ↦ g j x) m univ hn hp
  refine ⟨fun x ↦ (f x).val, ?_⟩
  intro i x y hx hy
  rw [Nat.cast_prod]
  apply prod_dvd_of_coprime
  · intro j _ l _ h
    exact (Nat.Coprime.pow _ _ ((Nat.coprime_primes (bp j) (bp l)).mpr (bi.ne h))).isCoprime
  intro j _
  have he := Prefix.mem_shapes.mp (F.mem_shape i) j
  have hc (z : ℤ) := ((f z).property j (mem_univ _)).of_dvd (Nat.pow_dvd_pow j.val he)
  have h0 : (f x).val ≡ (f y).val [MOD j.val ^ F.shape i j] := by
    apply Int.natCast_modEq_iff.mp
    exact ((Int.modEq_iff_dvd.mpr hx).symm.trans (Int.modEq_iff_dvd.mpr hy)).of_dvd
      (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd _ _))
  exact (hg j x y _ he ((hc x).symm.trans (h0.trans (hc y)))).dvd

private lemma no_smaller {F : Family} (h : F.Minimal) (b : F.primes → ℕ)
    (bp : ∀ j, Nat.Prime (b j)) (bo : ∀ j, Odd (b j))
    (bi : Function.Injective b) (bl : ∀ j, b j ≤ j.val) (t : F.primes) : ¬ b t < t.val := by
  classical
  intro ht
  let m (i : F.ι) := ∏ j, b j ^ F.shape i j
  have hfac (i : F.ι) (j : F.primes) : (m i).factorization (b j) = F.shape i j := by
    unfold m
    rw [Nat.factorization_prod_apply (fun k _ ↦ pow_ne_zero _ (bp k).ne_zero),
      sum_eq_single j _ (by simp), Nat.factorization_pow_self (bp j)]
    intro k _ hkj
    rw [(bp k).factorization_pow]
    simp [bi.ne hkj]
  have hm (i : F.ι) : 1 < m i := by
    have hp : 0 < m i := prod_pos (fun j _ ↦ pow_pos (bp j).pos _)
    have hne : m i ≠ 1 := by
      intro he
      apply F.shape_nonzero i
      funext j
      rw [← hfac, he]
      simp
    omega
  have hodd (i : F.ι) : Odd (m i) := by
    unfold m
    generalize (univ : Finset F.primes) = S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [prod_insert hj]; exact (bo j).pow.mul ih
  have hinj : Function.Injective m := by
    intro i k hik
    apply F.shape_injective
    funext j
    rw [← hfac, ← hfac, hik]
  obtain ⟨f,hf⟩ := transport F b bp bi bl
  have hex (i : F.ι) : ∃ c : ℤ, ∀ y : ℤ, (F.m i : ℤ) ∣ (f y : ℤ) - F.a i →
      (m i : ℤ) ∣ y - c := by
    by_cases e : ∃ x, (F.m i : ℤ) ∣ (f x : ℤ) - F.a i
    · obtain ⟨x,hx⟩ := e
      exact ⟨x, fun y ↦ hf i x y hx⟩
    · exact ⟨0, fun y hy ↦ False.elim (e ⟨y,hy⟩)⟩
  choose a ha using hex
  let G : Family := ⟨F.ι,m,a,hm,hodd,hinj⟩
  have hc : G.Covers := by
    intro x
    obtain ⟨i,hi⟩ := h.covers (f x)
    exact ⟨i, ha i x hi⟩
  apply (h.least G hc).not_gt
  change (∏ i, m i) < ∏ i, F.m i
  have hp (i : F.ι) (j : F.primes) (_ : j ∈ univ) := pow_pos (bp j).pos (F.shape i j)
  have hl (i : F.ι) (j : F.primes) (_ : j ∈ univ) := Nat.pow_le_pow_left (bl j) (F.shape i j)
  apply prod_lt_prod (fun i _ ↦ Nat.zero_lt_of_lt (hm i))
  · intro i _
    rw [F.modulus_eq i]
    exact prod_le_prod (fun _ _ ↦ Nat.zero_le _) (hl i)
  obtain ⟨i,_,hi⟩ := (Prime.dvd_finsetProd_iff (S := univ)
    (Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors t.property)) F.m).mp
      (Nat.mem_primeFactors.mp t.property).2.1
  have he : F.shape i t ≠ 0 := by
    have hh : t.val ∈ (F.m i).primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors t.property, hi, (Nat.zero_lt_of_lt (F.large i)).ne'⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hh
    exact hh
  refine ⟨i, mem_univ _, ?_⟩
  rw [F.modulus_eq i]
  exact prod_lt_prod (hp i) (hl i) ⟨t, mem_univ _, Nat.pow_lt_pow_left ht he⟩

/-- A minimal family has no gaps in its list of odd prime factors. -/
theorem Minimal.initial {F : Family} (h : F.Minimal) (t : F.primes)
    {r : ℕ} (hr : Nat.Prime r) (ho : Odd r) (hlt : r < t.val) : r ∈ F.primes := by
  classical
  by_contra hn
  let b (j : F.primes) := if j = t then r else j.val
  apply no_smaller h b _ _ _ _ t (by simpa [b] using hlt)
  · intro j; unfold b; split; exact hr; exact Nat.prime_of_mem_primeFactors j.property
  · intro j; unfold b; split; exact ho; exact F.period_odd.of_dvd_nat (Nat.mem_primeFactors.mp j.property).2.1
  · intro i j he
    unfold b at he
    split_ifs at he with h1 h2
    · exact h1.trans h2.symm
    · exact (hn (he.symm ▸ j.property)).elim
    · exact (hn (he ▸ i.property)).elim
    · exact Subtype.ext he
  · intro j; unfold b; split
    · next hj => subst j; exact hlt.le
    · exact le_rfl

/-- All five initial odd primes occur as moduli, not merely as divisors. -/
theorem Minimal.first_five {F : Family} (h : F.Minimal) (r : ℕ)
    (hr : Nat.Prime r) (lo : 3 ≤ r) (hi : r ≤ 13) : ∃ i, F.m i = r := by
  have ht : ∃ t : F.primes, 13 ≤ t.val := by
    by_contra! hn
    have hs : F.primes ⊆ {3,5,7,11} := by
      intro k hk
      have h1 := F.prime_ge_three ⟨k,hk⟩
      have h2 := hn ⟨k,hk⟩
      change 3 ≤ k at h1
      change k < 13 at h2
      have hp := Nat.prime_of_mem_primeFactors hk
      interval_cases k <;> revert hp <;> decide
    have := (F.five_primes h.covers).trans (card_le_card hs)
    exact (by decide : ¬ 5 ≤ ({3,5,7,11} : Finset ℕ).card) this
  obtain ⟨t, ht⟩ := ht
  have ho : Odd r := Nat.odd_iff.mpr (hr.eq_two_or_odd.resolve_left (by omega))
  have he : r ∈ F.primes := by
    rcases (hi.trans ht).eq_or_lt with he|he
    · exact he.symm ▸ t.property
    · exact h.initial t hr ho he
  obtain ⟨i,_,hd⟩ := (Prime.dvd_finsetProd_iff (S := univ) (Nat.prime_iff.mp hr) F.m).mp
    (Nat.mem_primeFactors.mp he).2.1
  exact h.divisor i hr.one_lt hd

end Erdos7.Family
