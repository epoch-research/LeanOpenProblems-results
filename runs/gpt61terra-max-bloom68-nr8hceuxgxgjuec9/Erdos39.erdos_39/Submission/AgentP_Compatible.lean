import Submission.AgentP_Log

/-!
# Existence and coherence of principal-unit logarithms

For every odd prime `p`, every integer congruent to `1 mod p` has a unique
logarithm to base `1+p` at each precision. The resulting representatives are
compatible at *all* pairs of levels. These facts, and finite prime Sidonicity,
do not by themselves imply an infinite integer Sidon set.
-/

namespace AgentP
set_option maxHeartbeats 1000000

lemma power_val_mod_prime {p : ℕ} (hp : p.Prime) (k e : ℕ) :
    (((1 + (p : ZMod (p ^ (k + 1)))) ^ e).val) % p = 1 := by
  have hcast : (1 + (p : ZMod (p ^ (k + 1)))) ^ e =
      (((1+p)^e : ℕ) : ZMod (p ^ (k+1))) := by
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [hcast, ZMod.val_natCast]
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : k + 1 ≠ 0))]
  simp [Nat.pow_mod, Nat.mod_eq_of_lt hp.one_lt]

lemma nat_pair_eq_of_div_mod {p a b : ℕ} (hdiv : a / p = b / p)
    (hmod : a % p = b % p) : a = b := by
  have ha := Nat.mod_add_div a p
  have hb := Nat.mod_add_div b p
  rw [hdiv, hmod] at ha
  omega

/-- Every residue congruent to `1` modulo `p` has a principal-unit log. -/
theorem principal_log_exists {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k a : ℕ) (ha : a % p = 1) :
    ∃ e, e < p ^ k ∧ (1 + (p : ZMod (p ^ (k + 1)))) ^ e = (a : ZMod (p ^ (k + 1))) := by
  let N := p ^ (k + 1)
  let g : ZMod N := 1 + p
  have hp0 : 0 < p := hp.pos
  have hN0 : 0 < N := pow_pos hp0 _
  let : NeZero N := ⟨hN0.ne'⟩
  have hN : N = p ^ k * p := by simp [N, pow_succ]
  have hvaldiv (z : ZMod N) : z.val / p < p ^ k := by
    apply (Nat.div_lt_iff_lt_mul hp0).2
    rw [← hN]
    exact ZMod.val_lt z
  let F : Fin (p ^ k) → Fin (p ^ k) := fun e =>
    ⟨(g ^ e.val).val / p, hvaldiv (g ^ e.val)⟩
  have hmod (e : Fin (p ^ k)) : (g ^ e.val).val % p = 1 := by
    simpa [g, N] using power_val_mod_prime hp k e.val
  have horder : orderOf g = p ^ k := by
    simpa [g, N] using ZMod.orderOf_one_add_prime hp hp2 k
  have hinj : Function.Injective F := by
    intro e f hef
    have hdiv : (g ^ e.val).val / p = (g ^ f.val).val / p := Fin.ext_iff.mp hef
    have hval : (g ^ e.val).val = (g ^ f.val).val :=
      nat_pair_eq_of_div_mod hdiv ((hmod e).trans (hmod f).symm)
    have hpow : g ^ e.val = g ^ f.val := ZMod.val_injective N hval
    have he : e.val < orderOf g := by simp [horder, e.isLt]
    have hf : f.val < orderOf g := by simp [horder, f.isLt]
    exact Fin.ext (pow_injOn_Iio_orderOf he hf hpow)
  have hsurj : Function.Surjective F := Finite.injective_iff_surjective.mp hinj
  let v : ZMod N := a
  let j : Fin (p ^ k) := ⟨v.val / p, hvaldiv v⟩
  obtain ⟨e, he⟩ := hsurj j
  refine ⟨e.val, e.isLt, ?_⟩
  have hdiv : (g ^ e.val).val / p = v.val / p := Fin.ext_iff.mp he
  have hmodv : v.val % p = 1 := by
    dsimp [v, N]
    rw [ZMod.val_natCast]
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : k + 1 ≠ 0))]
    exact ha
  have hval : (g ^ e.val).val = v.val :=
    nat_pair_eq_of_div_mod hdiv ((hmod e).trans hmodv.symm)
  exact ZMod.val_injective N hval


/-- Equality of principal-unit powers is equality modulo the exact period. -/
theorem principal_exponents_congruent {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k a b : ℕ)
    (h : (1 + (p : ZMod (p ^ (k + 1)))) ^ a =
      (1 + (p : ZMod (p ^ (k + 1)))) ^ b) :
    a % p ^ k = b % p ^ k := by
  let g : ZMod (p ^ (k+1)) := 1 + p
  have hf : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p^k, pow_pos hp.pos _, principal_period hp hp2 k⟩
  have hh : a % orderOf g = b % orderOf g := hf.pow_inj_mod.mp h
  simpa only [g, ZMod.orderOf_one_add_prime hp hp2 k] using hh

/-- A discrete logarithm at a higher precision is still a logarithm at
any lower precision. -/
theorem principal_log_reduce {p : ℕ} (k j a e : ℕ) (hkj : k ≤ j)
    (h : (1 + (p : ZMod (p ^ (j + 1)))) ^ e =
      (a : ZMod (p ^ (j + 1)))) :
    (1 + (p : ZMod (p ^ (k + 1)))) ^ e = (a : ZMod (p ^ (k + 1))) := by
  let f := ZMod.castHom (pow_dvd_pow p (show k+1 ≤ j+1 by omega)) (ZMod (p^(k+1)))
  have hh := congrArg f h
  simpa only [map_pow, map_add, map_one, map_natCast] using hh

/-- Canonical representative of a principal logarithm. -/
noncomputable def principalLog (p k a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a % p = 1) : ℕ := Nat.find (principal_log_exists hp hp2 k a ha)

theorem principalLog_spec (p k a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a % p = 1) :
    principalLog p k a hp hp2 ha < p ^ k ∧
    (1 + (p : ZMod (p ^ (k + 1)))) ^ (principalLog p k a hp hp2 ha) =
      (a : ZMod (p ^ (k + 1))) :=
  Nat.find_spec (principal_log_exists hp hp2 k a ha)

/-- The canonical logarithms form a genuine inverse system at every pair of
precisions, not just consecutive ones. -/
theorem principalLog_compatible (p k j a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a % p = 1) (hkj : k ≤ j) :
    principalLog p j a hp hp2 ha % p ^ k = principalLog p k a hp hp2 ha := by
  have hj := (principalLog_spec p j a hp hp2 ha).2
  have hk := principalLog_spec p k a hp hp2 ha
  have hred := principal_log_reduce k j a _ hkj hj
  have hcong := principal_exponents_congruent hp hp2 k _ _ (hred.trans hk.2.symm)
  simpa only [Nat.mod_eq_of_lt hk.1] using hcong

/-- Total version: non-principal inputs are deliberately assigned zero. -/
noncomputable def principalLogTotal (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (a : ℕ) : ℕ :=
  if ha : a % p = 1 then principalLog p k a hp hp2 ha else 0

theorem principalLogTotal_spec (p k a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a % p = 1) :
    principalLogTotal p k hp hp2 a < p ^ k ∧
    (1 + (p : ZMod (p ^ (k + 1)))) ^ (principalLogTotal p k hp hp2 a) =
      (a : ZMod (p ^ (k + 1))) := by
  simpa only [principalLogTotal, dif_pos ha] using principalLog_spec p k a hp hp2 ha

theorem principalLogTotal_compatible (p k j a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a % p = 1) (hkj : k ≤ j) :
    principalLogTotal p j hp hp2 a % p ^ k = principalLogTotal p k hp hp2 a := by
  simpa only [principalLogTotal, dif_pos ha] using
    principalLog_compatible p k j a hp hp2 ha hkj

/-- Any in-range exponent witnessing the same principal power is the
canonical logarithm. This is useful for exact modular certificates. -/
theorem principalLogTotal_eq_of_power (p k a e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a % p = 1) (he : e < p ^ k)
    (hpow : (1 + (p : ZMod (p ^ (k + 1)))) ^ e =
      (a : ZMod (p ^ (k + 1)))) :
    principalLogTotal p k hp hp2 a = e := by
  have hs := principalLogTotal_spec p k a hp hp2 ha
  have hcong := principal_exponents_congruent hp hp2 k _ _ (hs.2.trans hpow.symm)
  simpa only [Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt he] using hcong

/-- Equality of the canonical logs at precision `k` is exactly equality of
principal-unit residues modulo `p^(k+1)`. This describes every log fiber. -/
theorem principalLogTotal_eq_iff_residue (p k a b : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a % p = 1) (hb : b % p = 1) :
    principalLogTotal p k hp hp2 a = principalLogTotal p k hp hp2 b ↔
      a % p ^ (k + 1) = b % p ^ (k + 1) := by
  have hA := principalLogTotal_spec p k a hp hp2 ha
  have hB := principalLogTotal_spec p k b hp hp2 hb
  constructor
  · intro heq
    have hmod : (a : ZMod (p ^ (k + 1))) = (b : ZMod (p ^ (k + 1))) := by
      calc
        _ = (1 + (p : ZMod (p ^ (k + 1)))) ^ (principalLogTotal p k hp hp2 a) := hA.2.symm
        _ = (1 + (p : ZMod (p ^ (k + 1)))) ^ (principalLogTotal p k hp hp2 b) := by rw [heq]
        _ = _ := hB.2
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 hmod
  · intro hmod
    have hcast : (a : ZMod (p ^ (k + 1))) = (b : ZMod (p ^ (k + 1))) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 hmod
    have hpows := hA.2.trans (hcast.trans hB.2.symm)
    have hcong := principal_exponents_congruent hp hp2 k _ _ hpows
    simpa only [Nat.mod_eq_of_lt hA.1, Nat.mod_eq_of_lt hB.1] using hcong

/-- The same fiber criterion after casting logarithms to the cyclic group. -/
theorem principalLogZMod_eq_iff_residue (p k a b : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a % p = 1) (hb : b % p = 1) :
    (principalLogTotal p k hp hp2 a : ZMod (p ^ k)) =
      (principalLogTotal p k hp hp2 b : ZMod (p ^ k)) ↔
        a % p ^ (k + 1) = b % p ^ (k + 1) := by
  have hA := (principalLogTotal_spec p k a hp hp2 ha).1
  have hB := (principalLogTotal_spec p k b hp hp2 hb).1
  constructor
  · intro h
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hm
    exact (principalLogTotal_eq_iff_residue p k a b hp hp2 ha hb).1 hm
  · intro h
    have hm := (principalLogTotal_eq_iff_residue p k a b hp hp2 ha hb).2 h
    exact congrArg (fun x : ℕ => (x : ZMod (p ^ k))) hm




/-- Inputs below the product modulus have distinct canonical logarithms.
This verifies that the finite Sidon image has the full prime cardinality. -/
theorem principalLogTotal_injective_below (p k a b : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a % p = 1) (hb : b % p = 1)
    (haM : a < p ^ (k + 1)) (hbM : b < p ^ (k + 1))
    (heq : principalLogTotal p k hp hp2 a = principalLogTotal p k hp hp2 b) :
    a = b := by
  have hA := (principalLogTotal_spec p k a hp hp2 ha).2
  have hB := (principalLogTotal_spec p k b hp hp2 hb).2
  have h : (a : ZMod (p ^ (k + 1))) = (b : ZMod (p ^ (k + 1))) := by
    calc
      _ = (1 + (p : ZMod (p ^ (k + 1)))) ^ (principalLogTotal p k hp hp2 a) := hA.symm
      _ = (1 + (p : ZMod (p ^ (k + 1)))) ^ (principalLogTotal p k hp hp2 b) := by rw [heq]
      _ = _ := hB
  have hm := (ZMod.natCast_eq_natCast_iff' a b (p ^ (k + 1))).1 h
  simpa only [Nat.mod_eq_of_lt haM, Nat.mod_eq_of_lt hbM] using hm

/-- Injectivity also holds after passing to the finite cyclic logarithm group. -/
theorem principalLogZMod_injective_below (p k a b : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a % p = 1) (hb : b % p = 1)
    (haM : a < p ^ (k + 1)) (hbM : b < p ^ (k + 1))
    (heq : (principalLogTotal p k hp hp2 a : ZMod (p ^ k)) =
      (principalLogTotal p k hp hp2 b : ZMod (p ^ k))) : a = b := by
  have hA := (principalLogTotal_spec p k a hp hp2 ha).1
  have hB := (principalLogTotal_spec p k b hp hp2 hb).1
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).1 heq
  rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hm
  exact principalLogTotal_injective_below p k a b hp hp2 ha hb haM hbM hm


/-- The actual canonical logs of all principal primes below `X` are a Sidon
set modulo `p^k` when `X²` does not exceed the product modulus. -/
theorem canonical_prime_block_sidon (p k X : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hX : X * X ≤ p ^ (k + 1)) :
    IsSidon ((fun a : ℕ => (principalLogTotal p k hp hp2 a : ZMod (p ^ k))) ''
      {a : ℕ | a.Prime ∧ a % p = 1 ∧ a < X}) := by
  apply principal_prime_logs_sidon hp hp2 k _ _
  · intro a ha
    exact ha.1
  · intro a ha b hb
    have hXpos : 0 < X := lt_trans ha.1.pos ha.2.2
    calc
      a * b ≤ a * X := Nat.mul_le_mul_left a (le_of_lt hb.2.2)
      _ < X * X := Nat.mul_lt_mul_of_pos_right ha.2.2 hXpos
      _ ≤ p ^ (k + 1) := hX
  · intro a ha
    exact (principalLogTotal_spec p k a hp hp2 ha.2.1).2

#print axioms principal_log_exists
#print axioms principalLog_compatible
#print axioms principalLogTotal_injective_below
#print axioms canonical_prime_block_sidon

end AgentP
