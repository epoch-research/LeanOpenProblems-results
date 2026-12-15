import Submission.Labels
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of multiplicative relations

For exponents sufficiently large in comparison with the length, allow the
terms of a progression to occur with small nonnegative weights. Equality
of two such products forces a bound on one of the terms from the gcds,
which contradicts largeness of the exponent. In a fixed power class,
products of the same weight have well-separated power parts, even modulo
certain divisors of the common difference.
-/

namespace Erdos672.Weighted
open Finset

variable {n d k h q p a b r x y m : ℕ}

abbrev Box (k h : ℕ) := Fin k → Fin (h+1)

def wt (e : Box k h) := ∑ i, (e i).val

def term (n d : ℕ) (i : Fin k) := n + i.val * d

def value (n d : ℕ) (e : Box k h) := ∏ i, term n d i ^ (e i).val

variable {e f : Box k h}

theorem wt_le (e : Box k h) : wt e ≤ k*h := by
  calc
    _ ≤ ∑ _i : Fin k, h := sum_le_sum fun i _ => Nat.lt_succ_iff.mp (e i).isLt
    _ = _ := by simp

theorem bounds (n d : ℕ) (e : Box k h) :
    n ^ wt e ≤ value n d e ∧ value n d e ≤ (n+k*d) ^ wt e := by
  unfold value wt
  rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]
  constructor
  · exact prod_le_prod' fun i _ => Nat.pow_le_pow_left (Nat.le_add_right ..) _
  · exact prod_le_prod' fun i _ => Nat.pow_le_pow_left (Nat.add_le_add_left
      (Nat.mul_le_mul_right d i.isLt.le) n) _

theorem value_pos (hn : 0 < n) (d : ℕ) (e : Box k h) : 0 < value n d e :=
  lt_of_lt_of_le (Nat.pow_pos hn) (bounds n d e).1

private def Small (a b x : ℕ) := ∀ t : ℕ, t ∣ a → t ∣ b → t ≤ x

private theorem Small.mul {c : ℕ} (h : Small a b x) (h' : Small a c y) : Small a (b*c) (x*y) := by
  intro t ha ht
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ht
  exact Nat.mul_le_mul (h u ((dvd_mul_right ..).trans ha) hu)
    (h' v ((dvd_mul_left ..).trans ha) hv)

private theorem Small.pow (h : Small a b x) (l : ℕ) : Small a (b^l) (x^l) := by
  induction l with
  | zero => simp only [pow_zero]; exact fun _ _ hd => Nat.le_of_dvd (by decide) hd
  | succ l ih => rw [pow_succ, pow_succ]; exact ih.mul h

private theorem Small.prod {s : Finset (Fin k)} (F G : Fin k → ℕ)
    (h : ∀ j ∈ s, Small a (F j) (G j)) : Small a (∏ j ∈ s, F j) (∏ j ∈ s, G j) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact fun _ _ hd => Nat.le_of_dvd (by decide) hd
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih (fun _ hj => h _ (mem_insert_of_mem hj)))

private theorem index_bound (hn : 0 < n) (hc : n.Coprime d) (hv : value n d e = value n d f)
    (i : Fin k) (hlt : (f i).val < (e i).val) : term n d i ≤ k ^ (k*h) := by
  let s := univ.erase i
  let F (j : Fin k) := term n d j ^ (f j).val
  have ht : term n d i ∣ ∏ j ∈ s, F j := by
    have hpos : 0 < term n d i := Nat.add_pos_left hn _
    have h1 : term n d i ^ ((f i).val + 1) ∣ value n d f := by
      rw [← hv]
      exact (pow_dvd_pow (term n d i) hlt).trans (dvd_prod_of_mem (fun j => term n d j ^ (e j).val)
        (mem_univ i))
    unfold value at h1
    rw [pow_succ, ← mul_prod_erase _ _ (mem_univ i)] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hpos) h1
  have hs : Small (term n d i) (∏ j ∈ s, F j) (∏ _j ∈ s, k^h) := by
    apply Small.prod
    intro j hj
    have ne := (mem_erase.mp hj).1
    have h1 : Small (term n d i) (term n d j) k := by
      intro t hi hj
      rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun H => ne (Fin.ext H)) with hl|hl
      · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (progression_prime_dvd hc hj hi hl)).trans
          ((Nat.sub_le ..).trans i.isLt.le)
      · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (progression_prime_dvd hc hi hj hl)).trans
          ((Nat.sub_le ..).trans j.isLt.le)
    exact fun t ha hb => (h1.pow (f j).val t ha hb).trans
      (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (f j).isLt))
  have hb := hs _ (dvd_refl _) ht
  rw [prod_const, ← pow_mul, mul_comm h] at hb
  exact hb.trans (Nat.pow_le_pow_right (Nat.zero_le i.val |>.trans_lt i.isLt) (Nat.mul_le_mul_right h (by
    simpa using card_le_univ s)))

private theorem big (hn : 0 < n) (hd : 0 < d) (hk : 4 ≤ k) (he : apProd n d k = q^p)
    (hp : k^2 * (k*h+2) < p) (i : Fin k) (hi : i.val ≠ 0) (hb : term n d i ≤ k ^ (k*h)) : False := by
  have hq : 2 ≤ q := by
    have hdiv : n + 1*d ∣ q^p := by
      rw [← he]; exact dvd_prod_of_mem (fun i => n+i*d) (mem_range.mpr (by omega))
    have hpos : 0 < q^p := by rw [← he]; exact prod_pos fun _ _ => Nat.add_pos_left hn _
    have hle := Nat.le_of_dvd hpos hdiv
    have h' : 1 < q^p := by omega
    by_contra! h
    exact h'.not_ge (by simpa using Nat.pow_le_pow_left (show q ≤ 1 by omega) p)
  have hbd : n+k*d ≤ k^(k*h+2) := by
    have : d ≤ term n d i := (Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hi)).trans (Nat.le_add_left ..)
    have hnn : n ≤ term n d i := Nat.le_add_right ..
    rw [pow_add, mul_comm _ (k^2)]
    calc
      _ ≤ (1+k) * term n d i := by nlinarith
      _ ≤ _ := Nat.mul_le_mul (by nlinarith) hb
  have hl : q^p ≤ ∏ _j ∈ range k, (2^k)^(k*h+2) := by
    rw [← he]
    exact prod_le_prod' fun j hj => (Nat.add_le_add_left (Nat.mul_le_mul_right d
      (mem_range.mp hj).le) n).trans (hbd.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  rw [prod_const, card_range, ← pow_mul, ← pow_mul, show k*((k*h+2)*k)=k^2*(k*h+2) by ring] at hl
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hp).not_ge
    ((Nat.pow_le_pow_left hq p).trans hl)

theorem value_inj (hn : 0 < n) (hd : 0 < d) (hk : 4 ≤ k) (hc : n.Coprime d)
    (he : apProd n d k = q^p) (hp : k^2 * (k*h+2) < p)
    (hw : wt e = wt f) (hv : value n d e = value n d f) : e = f := by
  have h0 : NeZero k := ⟨by omega⟩
  have eq (i : Fin k) (hi : i ≠ 0) : e i = f i := by
    have hi' : i.val ≠ 0 := fun H => hi (Fin.ext H)
    apply Fin.ext
    rcases lt_trichotomy (e i).val (f i).val with hlt | hlt | hlt
    · exact (big hn hd hk he hp i hi' (index_bound hn hc hv.symm i hlt)).elim
    · exact hlt
    · exact (big hn hd hk he hp i hi' (index_bound hn hc hv i hlt)).elim
  funext i
  by_cases hi : i = 0
  · subst i
    have hsum : ∑ i ∈ univ.erase (0 : Fin k), (e i).val = ∑ i ∈ univ.erase (0 : Fin k), (f i).val :=
      sum_congr rfl fun j hj => by rw [eq _ (mem_erase.mp hj).1]
    unfold wt at hw
    rw [← sum_erase_add _ _ (mem_univ (0 : Fin k)), ← sum_erase_add _ (fun i => (f i).val)
      (mem_univ (0 : Fin k)), hsum] at hw
    exact Fin.ext (Nat.add_left_cancel hw)
  exact eq i hi

/-- Two distinct power parts at the same weight and label cannot be
congruent modulo a large modulus. -/
private theorem spread (_hn : 0 < n) (ha : 0 < a) (hy : 0 < y) (hlt : y < x)
    (hm : 0 < m) (hp : (b+1)*m ≤ p) (hl : n^m ≤ a*y^p) (hu : a*x^p ≤ (n+k*d)^m)
    (hr : k*d < (r+1)^b) (hc : y ≡ x [MOD r]) : False := by
  have hx := hy.trans hlt
  have hrx : r+1 ≤ x := by
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp hc)
    omega
  have hmp : m ≤ p := (Nat.le_mul_of_pos_left m (Nat.succ_pos b)).trans hp
  have hx' : x^(b+1) ≤ n+k*d := by
    apply (Nat.pow_le_pow_iff_left hm.ne').mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hx hp).trans ((Nat.le_mul_of_pos_left _ ha).trans hu)
  have hnx : n*x ≤ (n+k*d)*y := by
    apply (Nat.pow_le_pow_iff_left hm.ne').mp
    rw [mul_pow, mul_pow]
    have heq : y^p*x^m ≤ x^p*y^m := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hmp
      rw [pow_add, pow_add, mul_right_comm, mul_right_comm (x^m), mul_comm (y^m)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le _)
    calc
      _ ≤ a*y^p*x^m := Nat.mul_le_mul_right _ hl
      _ ≤ a*x^p*y^m := by rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ heq
      _ ≤ _ := Nat.mul_le_mul_right _ hu
  have hh : n ≤ k*d*y := by nlinarith [Nat.mul_le_mul_left n (show y+1 ≤ x by omega)]
  rw [pow_succ] at hx'
  have hxu : x^b ≤ k*d := Nat.le_of_mul_le_mul_right (hx'.trans (by
    nlinarith [Nat.mul_le_mul_left (k*d) (show y+1 ≤ x by omega)])) hx
  exact hr.not_ge ((Nat.pow_le_pow_left hrx b).trans hxu)

private theorem root_unique (hn : 0 < n) (hp : (b+1)*(k*h) ≤ p) (hr : k*d < (r+1)^b)
    (hw : wt e = wt f) (ha : 0 < a) (he : value n d e = a*x^p) (hf : value n d f = a*y^p)
    (hc : x ≡ y [MOD r]) : value n d e = value n d f := by
  obtain ⟨h1,h2⟩ := bounds n d e
  obtain ⟨h3,h4⟩ := bounds n d f
  rw [← hw] at h3 h4
  rcases (Nat.eq_zero_or_pos (wt e)) with h|h
  · rw [h, pow_zero] at h1 h2 h3 h4; omega
  have hp' := (Nat.mul_le_mul_left (b+1) (wt_le e)).trans hp
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos b) h) hp').ne'
  rw [he] at h1 h2
  rw [hf] at h3 h4
  have hx : 0 < x := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow hp0, mul_zero] at h1; exact (Nat.pow_pos hn).not_ge h1
  have hy : 0 < y := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow hp0, mul_zero] at h3; exact (Nat.pow_pos hn).not_ge h3
  rcases lt_trichotomy x y with hlt|rfl|hlt
  · exact (spread hn ha hx hlt h hp' h1 h4 hr hc).elim
  · exact he.trans hf.symm
  · exact (spread hn ha hy hlt h hp' h3 h2 hr hc.symm).elim

private theorem high (hn : 0 < n) (hc : n.Coprime d) (he : apProd n d k = q^p)
    (e : Box k h) (u : ℕ) (hu : u ∉ k.primesBelow) : (label p (value n d e)).factorization u = 0 := by
  rw [label_val, Nat.dvd_iff_mod_eq_zero.symm]
  unfold value
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (show term n d i ≠ 0 from
      (Nat.add_pos_left hn _).ne')), Finsupp.finsetSum_apply]
  apply dvd_sum
  intro i _
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  apply dvd_mul_of_dvd_right
  rw [Nat.dvd_iff_mod_eq_zero, ← label_val]
  by_cases hpr : u.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hu'
    exact hu (Nat.mem_primesBelow.mpr ⟨label_ap_bound hn hc he i.isLt hpr hu',hpr⟩)
  exact Nat.factorization_eq_zero_of_not_prime _ hpr

private noncomputable def key (n d : ℕ) (hp : 0 < p) (e : Box k h) :
    Fin (k*h+1) × (↥k.primesBelow → Fin p) :=
  (⟨wt e,Nat.lt_succ_iff.mpr (wt_le e)⟩,fun u =>
    ⟨(label p (value n d e)).factorization u.val, by rw [label_val]; exact Nat.mod_lt _ hp⟩)

private theorem key_eq (hn : 0 < n) (hc : n.Coprime d) (hp : 0 < p) (he : apProd n d k = q^p)
    (hkey : key n d hp e = key n d hp f) :
    wt e = wt f ∧ label p (value n d e) = label p (value n d f) := by
  refine ⟨congrArg (fun z => z.1.val) hkey, Nat.eq_of_factorization_eq
    (label_pos _ _).ne' (label_pos _ _).ne' fun u => ?_⟩
  by_cases hu : u ∈ k.primesBelow
  · exact congrArg (fun z => (z.2 ⟨u,hu⟩).val) hkey
  exact (high hn hc he _ _ hu).trans (high hn hc he _ _ hu).symm

private theorem value_mod (hr : r ∣ d) (e : Box k h) : value n d e ≡ n^(wt e) [MOD r] := by
  unfold value wt
  rw [← prod_pow_eq_pow_sum]
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_prod, Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  rw [ZMod.natCast_eq_natCast_iff]
  exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hr i.val)).pow _

/-- Number of `p`-th roots of unity modulo `r`. -/
def roots (r p : ℕ) [NeZero r] := Fintype.card {u : (ZMod r)ˣ // u^p = 1}

/-- Weighted-product bound. If the step has a large divisor with few
`p`-th roots of unity, the exponent cannot be too large relative to the
length. The box of weights has side `h+1`, and `b` controls how small a
divisor of the step can be used. -/
theorem count [NeZero r] (hn : 0 < n) (hd : 0 < d) (hk : 4 ≤ k) (hc : n.Coprime d)
    (he : apProd n d k = q^p) (hp : k^2 * (k*h+2) < p)
    (hp' : (b+1)*(k*h) ≤ p) (hrd : r ∣ d) (hr : k*d < (r+1)^b) :
    (h+1)^k ≤ (k*h+1)*p^k.primeCounting' * roots r p := by
  classical
  by_contra! hlt
  have hp0 : 0 < p := (Nat.zero_le _).trans_lt hp
  obtain ⟨z, hz⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (key (k:=k) (h:=h) n d hp0)
    (n:=roots r p) (by simpa only [Box, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Nat.primesBelow_card_eq_primeCounting'] using hlt)
  let S := univ.filter fun e : Box k h => key n d hp0 e = z
  change roots r p < S.card at hz
  obtain ⟨e₀,he₀⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hz)
  let a := label p (value n d e₀)
  have ha : 0 < a := label_pos _ _
  have hkey (e : ↥S) : wt e.val = wt e₀ ∧ label p (value n d e.val) = a :=
    key_eq hn hc hp0 he (((mem_filter.mp e.property).2).trans (mem_filter.mp he₀).2.symm)
  have hx (e : ↥S) : ∃ x, value n d e.val = a*x^p := by
    simpa only [(hkey e).2] using label_spec p (value_pos hn d e.val)
  choose X hX using hx
  have hco (e : ↥S) : (a*X e ^ p).Coprime r := by
    rw [← hX e]
    exact Nat.Coprime.prod_left fun i _ => (((Nat.coprime_add_mul_right_left n d i.val).mpr
      hc).of_dvd_right hrd).pow_left _
  let U (e : ↥S) := ZMod.unitOfCoprime (X e) ((hco e).of_dvd_left
      ((dvd_pow_self _ hp0.ne').trans (dvd_mul_left ..)))
  have hu (e : ↥S) : (U e : ZMod r) = X e := ZMod.coe_unitOfCoprime ..
  have hup (e f : ↥S) : U e ^ p = U f ^ p := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu, hu,
      ← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    apply Nat.ModEq.cancel_left_of_coprime ((hco e).of_dvd_left (dvd_mul_right ..)).symm.gcd_eq_one
    rw [← hX e, ← hX f]
    exact (value_mod hrd e.val).trans (by rw [(hkey e).1, ← (hkey f).1]; exact (value_mod hrd f.val).symm)
  let F (e : ↥S) : {u : (ZMod r)ˣ // u^p = 1} :=
    ⟨U e / U ⟨e₀,he₀⟩, by rw [div_pow, hup e ⟨e₀,he₀⟩, div_self']⟩
  have hinj : Function.Injective F := by
    intro e f hef
    have hu' : U e = U f := by
      have hx : U e / U ⟨e₀,he₀⟩ = U f / U ⟨e₀,he₀⟩ := congrArg Subtype.val hef
      simpa only [div_mul_cancel] using congrArg (· * U ⟨e₀,he₀⟩) hx
    have hz' : X e ≡ X f [MOD r] := (ZMod.natCast_eq_natCast_iff ..).mp (by rw [← hu, ← hu, hu'])
    have hw := (hkey e).1.trans (hkey f).1.symm
    exact Subtype.ext (value_inj hn hd hk hc he hp hw
      (root_unique hn hp' hr hw ha (hX e) (hX f) hz'))
  have hle := Fintype.card_le_of_injective F hinj
  rw [Fintype.card_coe] at hle
  exact hz.not_ge hle

theorem roots_le_one [NeZero r] (h : p.Coprime r.totient) : roots r p ≤ 1 := by
  apply Fintype.card_le_one_iff_subsingleton.mpr
  have h' : (Nat.card (ZMod r)ˣ).Coprime p := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; exact h.symm
  exact ⟨fun u v => Subtype.ext ((powCoprime h').injective (u.property.trans v.property.symm))⟩

end Erdos672.Weighted

namespace Erdos672.Weighted

open Finset

private theorem half {k : ℕ} (hk : 4 ≤ k) : k.primeCounting' ≤ k/2 := by
  rw [← Nat.primesBelow_card_eq_primeCounting', ← card_range (k/2)]
  let f (i : ℕ) := if i = 2 then 0 else i / 2
  have spec (i : ℕ) (hi : i ∈ k.primesBelow) :
      (i=2 ∧ f i = 0) ∨ (i=2*f i+1 ∧ 0 < f i ∧ i < k) := by
    obtain ⟨hl,hp⟩ := Nat.mem_primesBelow.mp hi
    have := hp.two_le
    rcases hp.eq_two_or_odd with rfl|ho
    · left; simp [f]
    · right; simp only [f, if_neg (show i ≠ 2 by omega)]; omega
  refine card_le_card_of_injOn f (fun i hi => mem_range.mpr ?_) ?_
  · have := spec i hi; omega
  · intro i hi j hj he
    have := spec i hi
    have := spec j hj
    omega

variable {n d k h q p b r : ℕ}

/-- For every length, a sufficiently large exponent forces nontrivial
torsion modulo any large divisor of the difference. -/
theorem torsion [NeZero r] (hn : 0 < n) (hd : 0 < d) (hk : 4 ≤ k) (hc : n.Coprime d)
    (he : apProd n d k = q^p) (hp : k^16 ≤ p)
    (hrd : r ∣ d) (hr : k*d < (r+1)^k) : ¬p.Coprime r.totient := by
  intro hco
  have hk0 : 0 < k := by omega
  have hk4 : 0 < k^4 := Nat.pow_pos hk0
  have hp0 : 0 < p := (Nat.pow_pos hk0).trans_le hp
  let m := p / k^4
  have hlow : 0 < m := Nat.div_pos ((Nat.pow_le_pow_right hk0 (by decide : 4 ≤ 16)).trans hp) hk4
  have hmp : k^4*m ≤ p := Nat.mul_div_le _ _
  have h1 : k^2*(k*m+2) < p := by
    refine lt_of_lt_of_le ?_ hmp
    rw [show k^4*m = k^2*(k*(k*m)) by ring]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos hk0)
    nlinarith [Nat.mul_le_mul hk (show 1 ≤ m from hlow), Nat.mul_le_mul_right (k*m) hk]
  have h2 : (k+1)*(k*m) ≤ p := by
    refine le_trans ?_ hmp
    rw [show k^4*m = k^3*(k*m) by ring]
    exact Nat.mul_le_mul_right _ ((show k+1 ≤ k^2 by nlinarith).trans
      (Nat.pow_le_pow_right hk0 (by decide : 2 ≤ 3)))
  have h3 : k*m+1 ≤ p := by
    have := (Nat.le_mul_of_pos_left (k*m+2) (Nat.pow_pos hk0 (n:=2))).trans h1.le
    omega
  have hcount := count hn hd hk hc he h1 h2 hrd hr
  have hu : (m+1)^k ≤ p^(k.primeCounting'+1) := by
    rw [pow_succ, mul_comm]
    exact hcount.trans (by simpa using Nat.mul_le_mul (Nat.mul_le_mul_right
      (p^k.primeCounting') h3) (roots_le_one hco))
  have hl : p < k^4*(m+1) := by
    have hh := Nat.mod_lt p hk4
    have heq : p%k^4+k^4*m = p := Nat.mod_add_div ..
    rw [mul_add, mul_one]; omega
  let a := k-(k.primeCounting'+1)
  have ha : k ≤ 4*a := by have := half hk; unfold a; omega
  have hc1 : (k^4)^k ≤ p^a := by
    have h' := Nat.pow_le_pow_right hk4 ha
    rw [← pow_mul k 4 (4*a), show 4*(4*a) = 16*a by ring, pow_mul] at h'
    exact h'.trans (Nat.pow_le_pow_left hp a)
  have hf := Nat.pow_lt_pow_left hl hk0.ne'
  rw [mul_pow] at hf
  have ht : (k^4)^k*(m+1)^k ≤ p^k := by
    apply (Nat.mul_le_mul hc1 hu).trans
    rw [← pow_add, show a + (k.primeCounting'+1) = k by have := half hk; unfold a; omega]
  exact hf.not_ge ht

/-- In particular the difference must admit nontrivial `p`-torsion. -/
theorem totient (hn : 0 < n) (hd : 0 < d) (hk : 4 ≤ k) (hc : n.Coprime d)
    (he : apProd n d k = q^p) (hp : k^16 ≤ p) : ¬p.Coprime d.totient := by
  have : NeZero d := ⟨hd.ne'⟩
  apply torsion hn hd hk hc he hp (dvd_refl d)
  have hh : k < (d+1)^(k-1) := by
    have hl (j : ℕ) (hj : 4 ≤ j) : j < 2^(j-1) := by
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ j hj ih => rw [show j+1-1=(j-1)+1 by omega, pow_succ]; omega
    exact (hl k hk).trans_le (Nat.pow_le_pow_left (by omega) _)
  calc
    _ < (d+1)^(k-1)*(d+1) := Nat.mul_lt_mul_of_lt_of_le' hh (by omega) hd
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]

end Erdos672.Weighted
