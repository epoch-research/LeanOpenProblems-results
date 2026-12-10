import Submission.FieldsHost

/-! Comparison of arbitrary host sizes to the polynomial graphs over prime fields.
We compare to a *larger* host by monotonicity of normalized extremal numbers;
this does not require the forbidden graph to have no isolated vertices. -/

namespace Erdos571.Work.Fields
open SimpleGraph Asymptotics Filter

private theorem prime_above {e n : ℕ} (he : 0 < e) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ n ≤ p^e ∧ p^e ≤ 4^e * n := by
  let j := Nat.log (2^e) n
  let q := 2^(j+1)
  have two : 1 < 2^e := Nat.one_lt_pow he.ne' (by decide)
  obtain ⟨p,hp,hqp,hpq⟩ := Nat.bertrand q (by dsimp [q]; positivity)
  have hq : q^e = (2^e)^(j+1) := by dsimp [q]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  refine ⟨p,hp, ?_, ?_⟩
  · exact ((Nat.lt_pow_succ_log_self two n).le.trans_eq hq.symm).trans (Nat.pow_le_pow_left hqp.le e)
  · calc
      p ^ e ≤ (2*q)^e := Nat.pow_le_pow_left hpq e
      _ = 4^e * (2^e)^j := by rw [mul_pow, hq, pow_succ, show (4 : ℕ) = 2*2 by decide, mul_pow]; ring
      _ ≤ 4^e * n := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')

private theorem extremal_compare {W : Type*} (H : SimpleGraph W) {n N : ℕ} {D : ℝ}
    (hn : 2 ≤ n) (hnN : n ≤ N) (hD : (N : ℝ) ≤ D * n) (_hD0 : 0 ≤ D) :
    (extremalNumber N H : ℝ) ≤ 2*D^2 * extremalNumber n H := by
  have hrel := antitoneOn_extremalNumber_div_choose_two H (show n ∈ Set.Ici 2 from hn)
    (show N ∈ Set.Ici 2 from hn.trans hnN) hnN
  dsimp at hrel
  have hcn : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hcN : 0 < (N.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hnN)
  have hratio : (N.choose 2 : ℝ) ≤ (2*D^2) * (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : (N : ℝ)^2 ≤ (D * n)^2 := by gcongr
    have haux : 0 ≤ D^2 * ((n : ℝ) * (n-2)) := by positivity [sub_nonneg.mpr h₂]
    nlinarith only [hsq, haux, Nat.cast_nonneg (α := ℝ) N]
  apply (le_of_mul_le_mul_right · hcn)
  calc
    (extremalNumber N H : ℝ) * (n.choose 2) ≤ (extremalNumber n H : ℝ) * (N.choose 2) :=
      (div_le_div_iff₀ hcN hcn).mp hrel
    _ ≤ (extremalNumber n H : ℝ) * ((2*D^2) * (n.choose 2)) := by gcongr
    _ = _ := by ring

/-- A lower bound at all sufficiently large prime-field sizes implies one at every large size. -/
theorem lower_of_primes {W : Type*} (H : SimpleGraph W) {e a : ℕ} (ha : 0 < a) (hae : a ≤ e)
    {B : ℕ} (h : ∀ p : ℕ, B ≤ p → p.Prime → p^(e+(e-a)) ≤ extremalNumber (2*p^e) H) :
    (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/e)) =O[atTop] (fun n => (extremalNumber n H : ℝ)) := by
  let D : ℝ := 2 * (4:ℝ)^e
  let α : ℝ := 2 - (a : ℝ)/e
  have he := lt_of_lt_of_le ha hae
  have her : 0 < (e : ℝ) := by exact_mod_cast he
  have hae' : (a : ℝ) ≤ e := by exact_mod_cast hae
  have hα : 0 ≤ α := by dsimp [α]; have := (div_le_one her).mpr hae'; linarith
  refine isBigO_iff.mpr ⟨2^α * (2*D^2), eventually_atTop.mpr ⟨max 2 (B^e+1), ?_⟩⟩
  intro n hn
  have hn2 : 2 ≤ n := (le_max_left ..).trans hn
  obtain ⟨p,hp,hnp,hpn⟩ := prime_above he (by omega : 0 < n)
  have hBp : B ≤ p := by
    by_contra! hsmall
    have hle := Nat.pow_le_pow_left hsmall.le e
    have hh : B^e+1 ≤ n := (le_max_right ..).trans hn
    omega
  have hnN : n ≤ 2*p^e := by omega
  have hD : ((2*p^e : ℕ) : ℝ) ≤ D*n := by
    dsimp [D]; exact_mod_cast (Nat.mul_le_mul_left 2 hpn).trans_eq (Nat.mul_assoc ..).symm
  have hN := extremal_compare H hn2 hnN hD (by dsimp [D]; positivity)
  have hpow : ((p:ℝ)^e)^α = (p:ℝ)^(e+(e-a)) := by
    rw [← Real.rpow_natCast (p:ℝ) e, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (p:ℝ) (e+(e-a))]
    congr 1
    rw [Nat.cast_add, Nat.cast_sub hae]
    dsimp [α]
    field_simp
    ring
  have hpn' : (n : ℝ) ≤ 2*(p:ℝ)^e := by exact_mod_cast hnN
  have hpEdge : (p:ℝ)^(e+(e-a)) ≤ (extremalNumber (2*p^e) H : ℝ) := by exact_mod_cast h p hBp hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n:ℝ)^α ≤ (2*(p:ℝ)^e)^α := Real.rpow_le_rpow (by positivity) hpn' hα
    _ = 2^α * (p:ℝ)^(e+(e-a)) := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), hpow]
    _ ≤ 2^α * ((2*D^2) * (extremalNumber n H : ℝ)) := by gcongr; exact hpEdge.trans hN
    _ = _ := by ring

/-- Consequently a failure of the lower bound yields arbitrarily large primes at which *every*
choice of polynomial coefficients forces a copy. -/
theorem exists_forcing_prime {e a t m : ℕ} (P : Pattern) (σ : Fin (e-a) ⊕ Fin a ≃ Fin e)
    (ha : 0 < a) (hae : a ≤ e)
    (h : ¬ (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/e)) =O[atTop]
      (fun n => (extremalNumber n (P.graph t) : ℝ))) (B : ℕ) :
    ∃ p ≥ B, ∃ _hprime : Fact p.Prime, ∀ c : Label e (e-a) a m → ZMod p,
      Nonempty (Blocks P (Fin t) σ c) := by
  classical
  have : ∃ p ≥ B, p.Prime ∧ extremalNumber (2*p^e) (P.graph t) < p^(e+(e-a)) := by
    by_contra! hno
    exact h (lower_of_primes (P.graph t) ha hae hno)
  obtain ⟨p,hpB,hp,hpe⟩ := this
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hpB,inferInstance, fun c => ?_⟩
  have hcard : extremalNumber (Fintype.card (Vert e (ZMod p))) (P.graph t) < (host σ c).edgeFinset.card := by
    simpa only [card_vert, card_host, ZMod.card] using hpe
  obtain ⟨f⟩ := IsContained.of_extremalNumber_lt_card_edgeFinset hcard
  exact ⟨Blocks.ofCopy f⟩

end Erdos571.Work.Fields
