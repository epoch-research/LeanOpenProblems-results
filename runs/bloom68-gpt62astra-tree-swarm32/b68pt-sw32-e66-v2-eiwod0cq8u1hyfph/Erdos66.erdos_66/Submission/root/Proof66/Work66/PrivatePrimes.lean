import FormalConjecturesUtil

/-! # A progression with distinct private primes in its entries -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Aux

open scoped Function

/-- A shift of the first `J` offsets which prescribes distinct private odd primes
with exponent exactly one in the shifted values. -/
theorem exists_private_congr (J : ℕ) :
    ∃ a : ℕ, 0 < a ∧ ∃ q : Fin J → ℕ, Function.Injective q ∧
      ∀ i, J + 2 < q i ∧ (q i).Prime ∧ a + i.val ≡ q i [MOD q i ^ 2] := by
  classical
  have h : ∀ n : ℕ, ∃ p > n, J+2 < p ∧ p.Prime := by
    intro n
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (n + J + 3)
    exact ⟨p, by omega, by omega, hp'⟩
  obtain ⟨f, hmono, hp⟩ := Nat.exists_strictMono_subsequence h
  let q (i : Fin J) : ℕ := f i.val
  have hinj : Function.Injective q := fun i j hij => Fin.ext (hmono.injective hij)
  have hp' (i : Fin J) : (q i).Prime := (hp i.val).2
  have hbig (i : Fin J) : J+2 < q i := (hp i.val).1
  let r (i : Fin J) := q i - (1 + i.val)
  let s (i : Fin J) := q i ^ 2
  have hn : ∀ i ∈ Finset.univ, s i ≠ 0 := fun i _ => pow_ne_zero 2 (hp' i).ne_zero
  have hpair : Set.Pairwise (Finset.univ : Finset (Fin J)) (Nat.Coprime on s) := by
    intro i _ j _ hij
    exact Nat.coprime_pow_primes 2 2 (hp' i) (hp' j) (hinj.ne hij)
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset r s Finset.univ hn hpair
  refine ⟨x+1, by omega, q, hinj, fun i => ⟨hbig i, hp' i, ?_⟩⟩
  have hle : 1 + i.val ≤ q i := by have := i.isLt; have := hbig i; omega
  simpa only [r, s, Nat.sub_add_cancel hle, add_assoc] using
    (hx i (Finset.mem_univ _)).add_right (1+i.val)

/-- A progression with identity matrix of valuations at specified odd primes. -/
theorem exists_private_primes (J : ℕ) :
    ∃ a : ℕ, 0 < a ∧ ∃ q : Fin J → ℕ, Function.Injective q ∧ ∀ i,
        J+2 < q i ∧ (q i).Prime ∧ Odd (q i) ∧
        (∀ j, q i ∣ a+j.val ↔ i = j) ∧
        (∀ j, (a+j.val).factorization (q i) = if i = j then 1 else 0) := by
  classical
  obtain ⟨a, ha, q, hq, hall⟩ := exists_private_congr J
  refine ⟨a, ha, q, hq, fun i => ?_⟩
  obtain ⟨hbig, hp, hc⟩ := hall i
  have hd : q i ∣ a+i.val := by
    exact (hc.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans (Nat.modulus_modEq_zero) |>
      Nat.modEq_zero_iff_dvd.mp
  have hnot : ¬ q i ^ 2 ∣ a+i.val := by
    intro hs
    have hbad := Nat.modEq_zero_iff_dvd.mp (hc.symm.trans hs.modEq_zero_nat)
    have hle := Nat.le_of_dvd hp.pos hbad
    have hlt := hp.one_lt
    nlinarith
  have hdvd (j : Fin J) : q i ∣ a+j.val ↔ i = j := by
    refine ⟨fun hj => ?_, fun hij => hij ▸ hd⟩
    have h := hd.modEq_zero_nat.trans hj.zero_modEq_nat
    apply Fin.ext
    exact (Nat.ModEq.add_left_cancel' a h).eq_of_lt_of_lt
      (by have := i.isLt; omega) (by have := j.isLt; omega)
  refine ⟨hbig, hp, hp.odd_iff.mpr (by omega), hdvd, fun j => ?_⟩
  split_ifs with hij
  · subst j
    have hne : a+i.val ≠ 0 := by omega
    have hge := (hp.dvd_iff_one_le_factorization hne).mp hd
    have hlt := mt (hp.pow_dvd_iff_le_factorization hne).mpr hnot
    omega
  · exact Nat.factorization_eq_zero_of_not_dvd (mt (hdvd j).mp hij)

end Erdos66Aux
