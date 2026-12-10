import Submission.Proof.Affine128CRT
import Submission.Proof.Affine128Mod
import Submission.Proof.Affine128Euler

/-! # The final prime upper at fixed sign and multiplier. -/
namespace Erdos970.Research.Affine128
open Finset Real Filter Gate60 Brun
open scoped Classical
noncomputable section

/-- Physical denominator tests after dividing by a signed unit multiplier. -/
def pulledClasses (b : ℕ) (c k : ℤ) (hc : IsUnit (k:ZMod (modulus b))) :=
  (denClasses b c).map (Units.mulLeft hc.unit⁻¹).toEmbedding

theorem mem_pulled {b : ℕ} {c k : ℤ} (h : IsUnit (k:ZMod (modulus b))) (s : ZMod (modulus b)) :
    s ∈ pulledClasses b c k h ↔ (k:ZMod (modulus b))*s ∈ denClasses b c := by
  simp [pulledClasses,Units.mulLeft]

/-- Repeated factors of the denominator do not change the class-count ratio.
`denClasses_units` ensures these classes are reduced for a primitive intercept. Both
multiplication by a sign and division by any admissible multiplier permute units. -/
theorem unit_fraction {b : ℕ} (bp : 0<b) (c k : ℤ) (h : IsUnit (k:ZMod (modulus b))) :
    ((pulledClasses b c k h).card:ℝ)/(modulus b).totient = 1/(b:ℝ) := by
  rw [pulledClasses,card_map,card_denClasses bp,modulus_phi bp,Nat.cast_mul]
  field_simp [(Nat.totient_pos.mpr (rad_pos b)).ne']

/-- Physical head survivors of one sign and one multiplier. `k` is `±m`
or `±mt`; primes of E dividing m are not tested. -/
def lastPrimes (l u : ℝ) (E : Finset ℕ) (m b : ℕ) (c k : ℤ) (h : IsUnit (k:ZMod (modulus b))) :=
  clean (primeRow l u (pulledClasses b c k h)) (Test k c) (E.filter fun q => ¬ q∣m)

/-- Uniform affine *last-prime* bound. The two-sided distribution input is
only for unsieved primes in ordinary reduced classes. Includes the zero
local factor: when 2 is forbidden and m is odd the count vanishes. -/
theorem last_upper (sw : SW) {ε : ℝ} (ep : 0<ε) (C J D : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (l u : ℝ) (b m : ℕ) (c k : ℤ) (E : Finset ℕ)
      (unit : IsUnit (k:ZMod (modulus b))),
      N^(1/5:ℝ) ≤ l → l ≤ u → u ≤ N^2 → 0<b → (b:ℝ) ≤ (log N)^J →
      c.natAbs.Coprime b → (∀ q∈E, q.Prime ∧ (q:ℝ)≤(log N)^C ∧ ¬q∣b ∧ ¬q∣c.natAbs) →
      (∀ q∈E, ¬q∣m → ¬q∣k.natAbs) →
      ((lastPrimes l u E m b c k unit).card:ℝ) ≤
        (1+ε)*V E m/b*((u-l)/log l) + u/(log N)^D := by
  obtain ⟨a,sieve⟩ := precise_mask ep
  let T := 2*J+C*a; let R := D+J+C*a
  filter_upwards [sw T R,tendsto_log_atTop.eventually_ge_atTop 2,(tendsto_rpow_atTop (by norm_num : 0<(1/5:ℝ))).eventually_gt_atTop 2] with N treat hl big
  intro l u b m c k E unit low le up bp bx cp hE hk
  let L := log N; let P := E.filter (fun q => ¬ q∣m); let B := modulus b; let U := pulledClasses b c k unit
  have lp : 1≤L := by dsimp [L]; linarith only [hl]
  have hpr (q) (h : q∈E) := (hE q h).1
  have Bp : 0<B := Nat.mul_pos bp (rad_pos b)
  have rle : rad b ≤ b := Nat.le_of_dvd bp (Nat.prod_primeFactors_dvd _)
  have bnd : (B:ℝ)≤L^(2*J) := calc
    _ ≤ L^J*L^J := by change ((b*rad b:ℕ):ℝ)≤_; rw [Nat.cast_mul]; gcongr; exact (Nat.cast_le.mpr rle).trans bx
    _ = _ := by rw [two_mul,pow_add]
  have uc : U.card=(rad b).totient := (card_map ..).trans (card_denClasses bp c)
  have us : (U.card:ℝ)≤L^J := (Nat.cast_le.mpr (uc.le.trans ((rad b).totient_le.trans rle))).trans bx
  have uu : ∀ v∈U,IsUnit v := by
    intro v hv; have := denClasses_units cp ((mem_pulled unit v).mp hv); exact isUnit_of_mul_isUnit_right this
  have one := zero_lt_one.trans_le lp; have upos := ((by linarith only [big] : 0<N^(1/5:ℝ))).trans_le (low.trans le)
  have hn : 0 ≤ (u-l)/log l := div_nonneg (sub_nonneg.mpr le) (log_nonneg (by linarith only [low,big]))
  have vnn := V_nonneg hpr m
  by_cases even : 2∈P
  · have h2 := mem_filter.mp even
    have empty : lastPrimes l u E m b c k unit = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro s hs
      have ns := (mem_filter.mp hs).2 2 even; apply ns
      have h := (mem_primes.mp (mem_filter.mp (mem_filter.mp hs).1).1)
      have hs2 : s≠2 := by rintro rfl; norm_num at h; linarith only [low,big,h.1]
      have ku : (k:ZMod 2)≠0 := fun ze => hk 2 h2.1 h2.2 (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ze))
      have cu : (c:ZMod 2)≠0 := fun ze => (hE 2 h2.1).2.2.2 (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ze))
      have su : (s:ZMod 2)≠0 := fun ze => hs2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h.1).mp ((ZMod.natCast_eq_zero_iff ..).mp ze)).symm
      have uniq : ∀ v : ZMod 2, v≠0 → v=1 := by decide
      change (k:ZMod 2)*s=c; rw [uniq _ ku,uniq _ su,uniq _ cu,one_mul]
    rw [empty,card_empty,Nat.cast_zero]; positivity
  obtain ⟨M,hm,cap,ap⟩ := treat l u low le up
  let Y := max 2 ⌊L^C⌋₊
  -- For C=0 the head contains no primes; using `L^(C+1)` is unnecessary.
  by_cases c0 : C=0
  · subst C; have e0 : E=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro q hq; have h := (hE q hq).2.1; rw [pow_zero] at h
      exact (by exact_mod_cast (hE q hq).1.one_lt : (1:ℝ)<q).not_ge h
    subst E
    have hb : (B:ℝ)≤L^T := by simpa [T] using bnd
    have he := class_union U uu (ap B Bp hb)
    have counts : lastPrimes l u ∅ m b c k unit=primeRow l u U := by simp [lastPrimes,clean,U]
    rw [counts,V,prod_empty,mul_one]; change ((primeRow l u U).card:ℝ)≤_
    have ar : (U.card:ℝ)*(M/B.totient)=M/b := by rw [uc,modulus_phi bp,Nat.cast_mul]; field_simp [(Nat.totient_pos.mpr (rad_pos b)).ne']
    change |((primeRow l u U).card:ℝ)-_| ≤ _ at he
    have cost : U.card*(u/L^R) ≤ u/L^D := calc
      _ ≤ L^J*(u/L^R) := by gcongr
      _ = _ := by simp [R,pow_add,field]
    change ((primeRow l u U).card:ℝ) ≤ (1+ε)/b*((u-l)/log l)+u/L^D
    rw [ar] at he; have hmain := div_le_div_of_nonneg_right cap (Nat.cast_nonneg b)
    have hpos := mul_nonneg ep.le (div_nonneg hn (Nat.cast_nonneg b)); change |((primeRow l u U).card:ℝ)-M/b| ≤ U.card*(u/L^R) at he
    calc
      _ ≤ M/b+U.card*(u/L^R) := by linarith only [(abs_le.mp he).2]
      _ ≤ _ := add_le_add (hmain.trans ((le_add_of_nonneg_right hpos).trans_eq (by ring))) cost
  have yp : (2:ℝ) ≤ L^C := (show 2≤L from hl).trans (le_self_pow₀ lp c0)
  have yb : (Y:ℝ)≤L^C := by simp only [Y,Nat.cast_max,Nat.cast_ofNat]; exact max_le yp (Nat.floor_le (by positivity))
  let ρ := fun q : ℕ => ((q:ℝ)-1)⁻¹
  have step := sieve (primeRow l u U) (Test k c) P ρ Y ((U.card:ℝ)*(M/B.totient)) (U.card*(u/L^R))
    (le_max_left ..) (fun q h => ⟨hpr q (mem_filter.mp h).1,(Nat.le_floor (hE q (mem_filter.mp h).1).2.1).trans (le_max_right ..)⟩)
  have density (q) (hq : q∈P) : 0≤ρ q ∧ ρ q≤3/(q:ℝ) ∧ ρ q≤8/9 := by
    have hp := hpr q (mem_filter.mp hq).1; have ne : q≠2 := fun eq => even (eq ▸ hq)
    have q3 : 3≤q := by have := hp.two_le; omega
    have qr : (3:ℝ)≤q := by exact_mod_cast q3
    dsimp only [ρ]; constructor
    · exact inv_nonneg.mpr (by linarith)
    · constructor <;> rw [inv_eq_one_div,div_le_div_iff₀ (by linarith) (by positivity)] <;> linarith
  have ub : (Y:ℝ)^a≤L^(C*a) := (pow_le_pow_left₀ (Nat.cast_nonneg _) yb a).trans_eq (pow_mul ..).symm
  have h := step density (by positivity) (by positivity) (fun A sub bill => by
    have pr (q) (hq : q∈A) := hpr q (mem_filter.mp (sub hq)).1
    have cop {v : ℕ} (free : ∀ q∈A, ¬q∣v) : v.Coprime (denom A) := Nat.Coprime.prod_right fun q hq => ((pr q hq).coprime_iff_not_dvd.mpr (free q hq)).symm
    have BC : B.Coprime (denom A) := (coprime_modulus (cop (fun q hq => (hE q (mem_filter.mp (sub hq)).1).2.2.1)).symm).symm
    have KC := cop (fun q hq => hk q (mem_filter.mp (sub hq)).1 (mem_filter.mp (sub hq)).2)
    have CC := cop (fun q hq => (hE q (mem_filter.mp (sub hq)).1).2.2.2)
    have dpos : 0<denom A := prod_pos fun q hq => (pr q hq).pos
    have modBound : ((B*denom A:ℕ):ℝ)≤L^T := by
      rw [Nat.cast_mul,show L^T=L^(2*J)*L^(C*a) by rw [←pow_add]]
      exact mul_le_mul bnd ((by exact_mod_cast bill : (denom A:ℝ)≤(Y:ℝ)^a).trans ub) (Nat.cast_nonneg _) (by positivity)
    exact joint_SW U uu pr BC KC CC (ap _ (Nat.mul_pos Bp dpos) modBound))
  have ar : (U.card:ℝ)*(M/B.totient)=M/b := by rw [uc,modulus_phi bp,Nat.cast_mul]; field_simp [(Nat.totient_pos.mpr (rad_pos b)).ne']
  have vol_eq : vol ρ P=V E m := (V_eq_prod ..).symm
  rw [ar,vol_eq] at h
  refine h.trans (add_le_add ?_ ?_)
  · calc
      _ = ((1+ε)*V E m/b)*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cap (by positivity)
  · calc
      _ ≤ L^(C*a)*(L^J*(u/L^R)) := by gcongr
      _ = _ := by change _=u/L^D; dsimp only [R]; rw [pow_add,pow_add]; field_simp

end
end Erdos970.Research.Affine128
