import Mathlib

/-!
# Erdős 126: a polynomial bound for the prime support of all restricted pair sums

For every finite set `A` of at least three natural numbers,
`A.card - 1 ≤ 25 * (EP126.pp A).primeFactors.card ^ 3`.
Here `pp A` is the product over `A.offDiag`. No height bound or S-unit theorem is used.

For positive elements, use the height `ht a b = log (max a b / gcd a b)`. Write `D` for
its maximum on the set, and `q` for the number of primes. At each prime, comparing equal
and opposite unit residues gives a kernel with nonnegative sum on every square `B × B`.
A two-color partition then bounds the total height by `4 * A.card * q ^ 2 * D`.
For the reverse bound, every open ball of radius `D / (4 * q + 2)` has size at most `q`:
two elements in the ball cannot have a large sum valuation at the same prime with the
same faraway element. Comparing the two bounds and removing zero gives `card_bound`.
-/

/- Normalized pair heights and prime weights. -/

namespace EP126
open Finset
noncomputable section

def red (a b : ℕ) := a / a.gcd b
def sm (a b : ℕ) := red a b + red b a
def df (a b : ℕ) := Nat.dist (red a b) (red b a)
def htN (a b : ℕ) := max (red a b) (red b a)
def ht (a b : ℕ) : ℝ := Real.log (htN a b : ℕ)

theorem g_red (a b : ℕ) : a.gcd b * red a b = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
theorem g_red' (a b : ℕ) : a.gcd b * red b a = b := by rw [Nat.gcd_comm]; exact g_red ..
theorem red_pos {a : ℕ} (ha : 0<a) (b : ℕ) : 0 < red a b := by
  have h := g_red a b
  by_contra! h'; have : red a b = 0 := by omega
  simp [this] at h; omega

theorem reds_ne {a b : ℕ} (h : a ≠ b) : red a b ≠ red b a := by
  intro he; apply h; rw [← g_red a b, he, g_red']

theorem g_sm (a b : ℕ) : a.gcd b * sm a b = a+b := by rw [sm, mul_add, g_red, g_red']
theorem sm_dvd (a b : ℕ) : sm a b ∣ a+b := g_sm a b ▸ dvd_mul_left ..
theorem sm_pos {a : ℕ} (ha : 0<a) (b : ℕ) : 0 < sm a b := by dsimp [sm]; have := red_pos ha b; omega
theorem df_pos {a b : ℕ} (hne : a≠b) : 0 < df a b := Nat.dist_pos_of_ne (reds_ne hne)
theorem df_le_htN (a b : ℕ) : df a b ≤ htN a b := by unfold df Nat.dist htN; omega
theorem htN_le_sm (a b : ℕ) : htN a b ≤ sm a b := by unfold htN sm; omega
theorem ht_nonneg (a b : ℕ) : 0 ≤ ht a b := Real.log_natCast_nonneg _
theorem ht_comm (a b : ℕ) : ht a b = ht b a := by simp only [ht,htN,max_comm]
theorem ht_self {a : ℕ} (ha : 0 < a) : ht a a = 0 := by simp [ht,htN,red,ha.ne']
theorem htN_pos {a : ℕ} (ha : 0<a) (b : ℕ) : 0 < htN a b := (red_pos ha _).trans_le (le_max_left ..)
theorem ht_pos {a b : ℕ} (ha : 0<a) (hb : 0<b) (hab : a≠b) : 0 < ht a b := by
  have := red_pos ha b; have := red_pos hb a; have := reds_ne hab
  have h : 1 < htN a b := by unfold htN; omega
  exact Real.log_pos (by exact_mod_cast h)

theorem htN_g (a b : ℕ) : htN a b * a.gcd b = max a b := by
  have ha := g_red a b; have hb := g_red' a b
  rcases le_total (red a b) (red b a) with H|H
  · have h := Nat.mul_le_mul_left (a.gcd b) H
    rw [ha,hb] at h
    rw [htN, max_eq_right H, mul_comm, hb, max_eq_right h]
  · have h := Nat.mul_le_mul_left (a.gcd b) H
    rw [ha,hb] at h
    rw [htN, max_eq_left H, mul_comm, ha, max_eq_left h]

theorem ht_tri {a b c : ℕ} (ha : 0<a) (hb : 0<b) (_hc : 0<c) : ht a c ≤ ht a b + ht b c := by
  have hd : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    rw [← Nat.gcd_mul_left b a c]
    exact Nat.dvd_gcd (mul_comm a b ▸ mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
      (mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))
  have hd' := Nat.le_of_dvd (Nat.mul_pos hb (Nat.gcd_pos_of_pos_left _ ha)) hd
  have hmax : max a c * b ≤ max a b * max b c := by
    rcases le_total a c with h|h
    · rw [max_eq_right h, mul_comm]; exact Nat.mul_le_mul (le_max_right ..) (le_max_right ..)
    · rw [max_eq_left h]; exact Nat.mul_le_mul (le_max_left ..) (le_max_left ..)
  have Hmul : htN a c * (a.gcd b * b.gcd c) ≤ (htN a b * htN b c) * (a.gcd b * b.gcd c) := calc
    _ ≤ htN a c * (b * a.gcd c) := Nat.mul_le_mul_left _ hd'
    _ = max a c * b := by rw [mul_comm b, ←mul_assoc, htN_g]
    _ ≤ max a b * max b c := hmax
    _ = _ := by rw [← htN_g a b, ← htN_g b c]; ring
  have H := Nat.le_of_mul_le_mul_right Hmul (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ hb))
  have Hlog := Real.log_le_log (by exact_mod_cast htN_pos ha c) (by exact_mod_cast H : (htN a c:ℝ) ≤ (htN a b:ℝ)*(htN b c:ℝ))
  simpa [ht, Real.log_mul (by exact_mod_cast (htN_pos ha b).ne' : (htN a b:ℝ)≠0) (by exact_mod_cast (htN_pos hb c).ne' : (htN b c:ℝ)≠0)] using Hlog

theorem half_ht_le {a b : ℕ} (ha : 0<a) (hb : 0<b) : ht a b/2 ≤ Real.log (sm a b:ℕ) - Real.log 2 := by
  have h : htN a b + 1 ≤ sm a b := by have := red_pos ha b; have := red_pos hb a; unfold htN sm; omega
  have h' : (htN a b:ℝ)+1 ≤ sm a b := by exact_mod_cast h
  have hm : 0<(sm a b:ℝ) := by exact_mod_cast sm_pos ha b
  have hM : 0<(htN a b:ℝ) := by exact_mod_cast htN_pos ha b
  have he : (htN a b:ℝ) ≤ (sm a b / 2 : ℝ)^2 := by
    nlinarith [sq_nonneg ((htN a b:ℝ)-1), mul_self_le_mul_self (by linarith : 0 ≤ (htN a b:ℝ)+1) h']
  have H := Real.log_le_log hM he
  rw [Real.log_pow, Real.log_div hm.ne' (by norm_num)] at H
  unfold ht; norm_num at H; linarith

theorem log_sm_le {a b : ℕ} (ha : 0<a) (hb : 0<b) (hab : a≠b) : Real.log (sm a b:ℕ) ≤ 2 * ht a b := by
  have h : sm a b ≤ 2*htN a b := by dsimp [sm, htN]; omega
  have hon : 2 ≤ htN a b := by have := red_pos ha b; have := red_pos hb a; have := reds_ne hab; dsimp [htN]; omega
  have h2 : sm a b ≤ htN a b ^ 2 := h.trans (by nlinarith [Nat.mul_le_mul_right (htN a b) hon])
  have H := Real.log_le_log (by exact_mod_cast sm_pos ha b) (by exact_mod_cast h2 : (sm a b:ℝ)≤ (htN a b:ℝ)^2)
  simpa [Real.log_pow,ht] using H

theorem ht_le_log_sm {a b : ℕ} (ha : 0<a) : ht a b ≤ Real.log (sm a b:ℕ) :=
  Real.log_le_log (by exact_mod_cast htN_pos ha b) (by exact_mod_cast htN_le_sm a b)
theorem log_df_le_ht {a b : ℕ} (hab : a≠b) : Real.log (df a b:ℕ) ≤ ht a b :=
  Real.log_le_log (by exact_mod_cast df_pos hab) (by exact_mod_cast df_le_htN a b)

abbrev v (p a : ℕ) := a.factorization p
abbrev core (p a : ℕ) := a / p ^ v p a
def wt (n p : ℕ) : ℝ := (v p n : ℝ) * Real.log (p:ℕ)
theorem wt_nn (n p : ℕ) : 0≤wt n p := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
private theorem wt_zero {n p : ℕ} (h : p ∉ n.primeFactors) : wt n p = 0 := by
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
  simp [wt,v,h]
theorem sum_wt (n : ℕ) (S : Finset ℕ) (hS : n.primeFactors ⊆ S) : ∑ p ∈ S, wt n p = Real.log (n:ℕ) := by
  rw [← Finset.sum_subset hS (fun x _ hx => wt_zero hx), Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]; rfl

theorem sum_wt_le (n : ℕ) (S : Finset ℕ) : ∑ p ∈ S, wt n p ≤ Real.log (n:ℕ) := by
  rw [← sum_wt n (S ∪ n.primeFactors) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => wt_nn ..)
theorem wt_le_log (n p : ℕ) : wt n p ≤ Real.log (n:ℕ) := by simpa using sum_wt_le n {p}

end
end EP126

/- Labels modulo prime powers and their relation to normalized sums/differences. -/

namespace EP126
open Finset
noncomputable section

private theorem v_decomp {a : ℕ} (ha : 0<a) (p b : ℕ) : v p a = v p (a.gcd b) + v p (red a b) := by
  simpa only [g_red, Finsupp.add_apply] using DFunLike.congr_fun
    (Nat.factorization_mul (Nat.gcd_pos_of_pos_left b ha).ne' (red_pos ha b).ne') p
private theorem v_decomp' {b : ℕ} (hb : 0<b) (p a : ℕ) : v p b = v p (a.gcd b) + v p (red b a) := by
  simpa only [Nat.gcd_comm b a] using v_decomp hb p a
private theorem red_cop {a : ℕ} (ha : 0<a) (b : ℕ) : (red a b).Coprime (red b a) := by
  simpa only [red,Nat.gcd_comm b a] using Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)
private theorem core_red {a b p : ℕ} (_hp : p.Prime) (h : ¬p ∣ red a b) :
    core p a = core p (a.gcd b) * red a b := calc
  _ = core p (a.gcd b * red a b) := congrArg (core p) (g_red a b).symm
  _ = core p (a.gcd b) * core p (red a b) := Nat.ordCompl_mul ..
  _ = _ := by simp [core,v,Nat.factorization_eq_zero_of_not_dvd h]
private theorem core_red' {a b p : ℕ} (hp : p.Prime) (h : ¬p ∣ red b a) :
    core p b = core p (a.gcd b) * red b a := by simpa only [Nat.gcd_comm b a] using core_red hp h

private theorem nodivs_of_eq {a b p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime) (h : v p a = v p b) :
    ¬p ∣ red a b ∧ ¬p ∣ red b a := by
  have H : v p (a.gcd b) = min (v p a) (v p b) := DFunLike.congr_fun (Nat.factorization_gcd ha.ne' hb.ne') p
  have h1 := v_decomp ha p b; have h2 := v_decomp' hb p a
  rw [hp.dvd_iff_one_le_factorization (red_pos ha b).ne',hp.dvd_iff_one_le_factorization (red_pos hb a).ne']
  change ¬1≤v p (red a b) ∧ ¬1≤v p (red b a); omega
private theorem eq_of_dvd_iff {a b p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime)
    (h : p ∣ red a b ↔ p ∣ red b a) : v p a = v p b := by
  have hn : ¬ p∣red a b := fun hd => hp.not_dvd_one ((red_cop ha b).gcd_eq_one ▸ Nat.dvd_gcd hd (h.mp hd))
  have hn' : ¬p∣red b a := fun hd => hn (h.mpr hd)
  rw [v_decomp ha p b,v_decomp' hb p a]; simp only [v,Nat.factorization_eq_zero_of_not_dvd hn,Nat.factorization_eq_zero_of_not_dvd hn']

private theorem modEq_iff_dist_dvd {m a b : ℕ} : a ≡ b [MOD m] ↔ m ∣ Nat.dist a b := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h,←Nat.modEq_iff_dvd' h]; exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

def lbl (p k a : ℕ) : ℕ × ZMod (p^(k+1)) := (v p a, (core p a:ℕ))
def flip {M : ℕ} (x : ℕ × ZMod M) := (x.1,-x.2)
theorem flip_invol (M : ℕ) : Function.Involutive (@flip M) := by rintro ⟨i,x⟩; simp [flip]

private theorem opp_dvd (p k a b : ℕ) : lbl p k a = flip (lbl p k b) ↔
    v p a=v p b ∧ p^(k+1) ∣ core p a + core p b := by
  simp only [lbl,flip,Prod.mk.injEq,eq_neg_iff_add_eq_zero,←Nat.cast_add,ZMod.natCast_eq_zero_iff]
private theorem same_mod (p k a b : ℕ) : lbl p k a = lbl p k b ↔
    v p a=v p b ∧ core p a ≡ core p b [MOD p^(k+1)] := by
  simp only [lbl,Prod.mk.injEq,ZMod.natCast_eq_natCast_iff]

theorem lbl_opp_iff {a b p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime) (k : ℕ) :
    lbl p k a = flip (lbl p k b) ↔ k < v p (sm a b) := by
  rw [opp_dvd, ←Nat.succ_le_iff, ←hp.pow_dvd_iff_le_factorization (sm_pos ha b).ne']
  have aux (h : v p a=v p b) : p^(k+1) ∣ core p a+core p b ↔ p^(k+1)∣sm a b := by
    obtain ⟨hx,hy⟩ := nodivs_of_eq ha hb hp h
    rw [core_red hp hx,core_red' hp hy,←mul_add,((Nat.coprime_ordCompl hp (Nat.gcd_pos_of_pos_left _ ha).ne').pow_left (k+1)).dvd_mul_left]; rfl
  constructor
  · rintro ⟨h,h'⟩; exact (aux h).mp h'
  · intro hd
    have hd' : p ∣ sm a b := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hd
    have h := eq_of_dvd_iff ha hb hp (by
      constructor
      · intro h; exact (Nat.dvd_add_iff_right h).mpr hd'
      · intro h; exact (Nat.dvd_add_iff_left h).mpr hd')
    exact ⟨h,(aux h).mpr hd⟩

theorem lbl_same_iff {a b p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hab : a≠b) (k : ℕ) :
    lbl p k a = lbl p k b ↔ k < v p (df a b) := by
  rw [same_mod, ←Nat.succ_le_iff, ←hp.pow_dvd_iff_le_factorization (df_pos hab).ne']
  change (_ ∧ _) ↔ p^(k+1) ∣ Nat.dist (red a b) (red b a)
  rw [←modEq_iff_dist_dvd]
  have aux (h : v p a = v p b) : core p a ≡ core p b [MOD p^(k+1)] ↔ red a b ≡ red b a [MOD p^(k+1)] := by
    obtain ⟨hx,hy⟩ := nodivs_of_eq ha hb hp h
    rw [core_red hp hx,core_red' hp hy]
    exact ⟨Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_ordCompl hp (Nat.gcd_pos_of_pos_left _ ha).ne').pow_left (k+1)).gcd_eq_one, fun he => he.mul_left _⟩
  constructor
  · rintro ⟨h,h'⟩; exact (aux h).mp h'
  · intro hd
    have h := eq_of_dvd_iff ha hb hp (hd.dvd_iff (dvd_pow_self p (Nat.succ_ne_zero k)))
    exact ⟨h,(aux h).mpr hd⟩

/-- Two distinct elements opposite to one fixed element to positive precision agree with each other. -/
theorem common_prime {a b c p : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hp : p.Prime) (hac : a≠c) :
    min (v p (sm a b)) (v p (sm c b)) ≤ v p (df a c) := by
  by_contra! h
  have h1 := (lbl_opp_iff ha hb hp _).mpr (lt_min_iff.mp h).1
  have h2 := (lbl_opp_iff hc hb hp _).mpr (lt_min_iff.mp h).2
  exact lt_irrefl _ ((lbl_same_iff ha hc hp hac _).mp (h1.trans h2.symm))

def m0 (p : ℕ) := if p=2 then 4 else p
def bsign (p a : ℕ) : Bool := decide (2*(core p a % m0 p) < m0 p)
private theorem opp_bit {p a b : ℕ} (hp : p.Prime) (ha : a≠0) (hb : b≠0) (hd : m0 p ∣ core p a + core p b) : bsign p a ≠ bsign p b := by
  have hpa := Nat.not_dvd_ordCompl hp ha
  have hpb := Nat.not_dvd_ordCompl hp hb
  have hm : 0 < m0 p := by unfold m0; split <;> first | omega | exact hp.pos
  have hpm : p ∣ m0 p := by unfold m0; split <;> simp_all
  have hA : core p a % m0 p ≠ 0 := fun h => hpa (hpm.trans (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hB : core p b % m0 p ≠ 0 := fun h => hpb (hpm.trans (Nat.dvd_iff_mod_eq_zero.mpr h))
  have h1 := Nat.mod_lt (core p a) hm
  have h2 := Nat.mod_lt (core p b) hm
  have hz := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [Nat.add_mod] at hz
  have heq : core p a % m0 p + core p b % m0 p = m0 p := by
    by_contra! h
    rcases lt_trichotomy (core p a % m0 p + core p b % m0 p) (m0 p) with hl | he | hg
    · rw [Nat.mod_eq_of_lt hl] at hz; omega
    · exact h he
    · rw [Nat.mod_eq_sub_mod hg.le, Nat.mod_eq_of_lt (by omega)] at hz; omega
  have ha' : 2 * (core p a % m0 p) ≠ m0 p := by
    by_cases h : p = 2
    · subst p; change 2 * ((core 2 a) % 4) ≠ 4
      have hh := Nat.mod_mod_of_dvd (core 2 a) (show 2 ∣ 4 by norm_num)
      have hk : core 2 a % 2 ≠ 0 := fun h => hpa (Nat.dvd_iff_mod_eq_zero.mpr h)
      omega
    · simp only [m0, if_neg h]; obtain ⟨t,ht⟩ := hp.odd_of_ne_two h; omega
  unfold bsign
  by_cases HA : 2 * (core p a % m0 p) < m0 p <;>
    have HB : (2 * (core p b % m0 p) < m0 p) ↔ ¬(2 * (core p a % m0 p) < m0 p) := by omega
  all_goals simp [HA, HB]

private def firstK (p : ℕ) : ℕ := if p=2 then 1 else 0
private theorem pow_first (p : ℕ) : p^(firstK p + 1)=m0 p := by by_cases h : p=2 <;> simp [h,firstK,m0]
def baseCost (p : ℕ) : ℝ := if p=2 then Real.log 2 else 0
private theorem first_wt {n p : ℕ} (h : v p n ≤ firstK p) : wt n p ≤ baseCost p := by
  have H := mul_le_mul_of_nonneg_right (by exact_mod_cast h : (v p n : ℝ)≤(firstK p:ℝ)) (Real.log_natCast_nonneg p)
  by_cases h : p=2 <;> simpa [wt,baseCost,firstK,h] using H

theorem same_bit_small_sum {a b p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime) (he : bsign p a = bsign p b) : wt (sm a b) p ≤ baseCost p := by
  apply first_wt; by_contra! hl
  have hd := ((opp_dvd ..).mp ((lbl_opp_iff ha hb hp _).mpr hl)).2
  rw [pow_first] at hd; exact opp_bit hp ha.ne' hb.ne' hd he

theorem opp_bit_small_diff {a b p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hab : a≠b) (he : bsign p a ≠ bsign p b) : wt (df a b) p ≤ baseCost p := by
  apply first_wt; by_contra! hl
  have hd := ((same_mod ..).mp ((lbl_same_iff ha hb hp hab _).mpr hl)).2
  rw [pow_first] at hd; exact he (by unfold bsign; rw [show core p a % m0 p = core p b % m0 p from hd])

end
end EP126

/- The elementary signed-residue Gram inequality. -/

namespace EP126
open Finset
noncomputable section

-- Count equal labels versus opposite labels. `opp` is any involution on the labels.
private noncomputable def hit {T : Type*} (x y : T) : ℝ := by classical exact if x=y then 1 else 0

private theorem dot_hit {T : Type*} (U : Finset T) {x y : T} (hx : x∈U) :
    ∑ r∈U, hit r x * hit r y = hit x y := by
  classical
  simp only [hit, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq',hx]

theorem layer_sum_nonneg {V T : Type*} (A : Finset V) (L : V → T) (opp : T → T)
    (Hopp : Function.Involutive opp) :
    0 ≤ ∑ a∈A, ∑ b∈A, ((by classical exact if L a=L b then 1 else 0 : ℝ) -
      (by classical exact if L a=opp (L b) then 1 else 0 : ℝ)) := by
  classical
  let U := (A.image L) ∪ (A.image (opp ∘ L))
  have hm {a} (ha : a∈A) : L a ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hn {a} (ha : a∈A) : opp (L a) ∈ U := Finset.mem_union_right _ (Finset.mem_image_of_mem (opp ∘ L) ha)
  let F (r : T) (a : V) := hit r (L a) - hit r (opp (L a))
  have hdot (a b) (ha : a∈A) : ∑ r∈U, F r a * F r b = 2*(hit (L a) (L b) - hit (L a) (opp (L b))) := by
    simp only [F, sub_mul, mul_sub, Finset.sum_sub_distrib, dot_hit _ (hm ha), dot_hit _ (hn ha)]
    have h1 : hit (opp (L a)) (opp (L b)) = hit (L a) (L b) := by simp [hit,Hopp.injective.eq_iff]
    have h2 : hit (opp (L a)) (L b) = hit (L a) (opp (L b)) := by
      have hh : opp (L a) = L b ↔ L a = opp (L b) := ⟨fun h => (Hopp (L a)) ▸ congrArg opp h,fun h => (Hopp (L b)) ▸ congrArg opp h⟩
      simp [hit,hh]
    rw [h1,h2]; ring
  have hpos : 0 ≤ ∑ r∈U, (∑ a∈A, F r a)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hrec : (∑ r∈U, (∑ a∈A, F r a)^2) = 2 * ∑ a∈A, ∑ b∈A, (hit (L a) (L b) - hit (L a) (opp (L b))) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a ha
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => hdot a b ha)
  rw [hrec] at hpos
  change 0 ≤ ∑ a∈A, ∑ b∈A, (hit (L a) (L b) - hit (L a) (opp (L b)))
  linarith

end
end EP126

/- Total height: the cut estimate. -/

namespace EP126
open Finset
noncomputable section

private def lev (D : ℝ) (p : ℕ) : ℕ := ⌊2*D/Real.log (p:ℕ)⌋₊
private def layer (p k a b : ℕ) : ℝ := by classical exact
  (if lbl p k a=lbl p k b then 1 else 0) - (if lbl p k a=flip (lbl p k b) then 1 else 0)
private def ker (D : ℝ) (p a b : ℕ) : ℝ := (∑ k∈range (lev D p), layer p k a b)*Real.log (p:ℕ)
private def cutCost (D : ℝ) (p a b : ℕ) : ℝ := if bsign p a=bsign p b then 0 else -ker D p a b

private theorem ker_nonneg (B : Finset ℕ) (p : ℕ) (D : ℝ) : 0 ≤ ∑ a∈B, ∑ b∈B, ker D p a b := by
  have hl (k : ℕ) : 0 ≤ ∑ a∈B, ∑ b∈B, layer p k a b  := by
    convert layer_sum_nonneg B (lbl p k) flip (flip_invol _) using 1
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    by_cases h1 : lbl p k a = lbl p k b <;> by_cases h2 : lbl p k a = flip (lbl p k b) <;> simp [layer,h1,h2]
  simp only [ker,←Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  exact mul_nonneg (Finset.sum_nonneg (fun k _ => hl k)) (Real.log_natCast_nonneg _)

private theorem ker_diag {D : ℝ} (hD : 0≤D) {p : ℕ} (hp : p.Prime) (a : ℕ) : ker D p a a ≤ 2*D := by
  classical
  have hl : 0 < Real.log (p:ℕ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have H : ∑ k∈range (lev D p), layer p k a a ≤ (lev D p : ℝ) := calc
    _ ≤ ∑ _k∈range (lev D p), (1:ℝ) := by
      apply Finset.sum_le_sum; intro k _; simp only [layer, if_true]; split <;> norm_num
    _ = _ := by simp
  exact (mul_le_mul_of_nonneg_right H hl.le).trans ((le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (by linarith) hl.le)))

private theorem sum_lt_min (J n : ℕ) : (∑ k∈range J, if k<n then (1:ℝ) else 0) = (min J n:ℕ) := by
  rw [Finset.sum_boole]
  have h : (range J).filter (· < n) = range (min J n) := by ext; simp
  rw [h,card_range]

private theorem ker_off {a b p : ℕ} {D : ℝ} (ha : 0<a) (hb : 0<b) (hab : a≠b) (hp : p.Prime) (hD : ht a b≤D) :
    ker D p a b ≤ wt (df a b) p - wt (sm a b) p := by
  classical
  have hl : 0 < Real.log (p:ℕ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have Hs : v p (sm a b) ≤ lev D p := by
    apply Nat.le_floor; apply (le_div_iff₀ hl).mpr
    calc wt (sm a b) p ≤ Real.log (sm a b:ℕ) := wt_le_log ..
      _ ≤ 2*ht a b := log_sm_le ha hb hab
      _ ≤ _ := by linarith
  simp only [ker,layer,lbl_same_iff ha hb hp hab, lbl_opp_iff ha hb hp, Finset.sum_sub_distrib, sum_lt_min, min_eq_right Hs,sub_mul, wt]
  gcongr; exact_mod_cast min_le_right _ _

private theorem pair_ker_bound {a b : ℕ} {S : Finset ℕ} {D : ℝ} (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (hS : ∀ p∈S, Nat.Prime p) (hsm : (sm a b).primeFactors ⊆ S) (hd : ht a b≤D) : ∑ p∈S, ker D p a b ≤ 0 := by
  have H := Finset.sum_le_sum (fun p hp => ker_off ha hb hab (hS p hp) hd)
  rw [Finset.sum_sub_distrib, sum_wt _ _ hsm] at H
  linarith [sum_wt_le (df a b) S, log_df_le_ht hab, ht_le_log_sm (b:=b) ha]

private theorem subset_cap {A S : Finset ℕ} {D : ℝ} (hD : 0≤D)
    (hA : ∀ a∈A, 0<a) (hS : ∀ p∈S, Nat.Prime p)
    (hsm : ∀ a∈A, ∀ b∈A, a≠b → (sm a b).primeFactors ⊆ S) (hd : ∀ a∈A, ∀ b∈A, ht a b≤D)
    {B : Finset ℕ} (hB : B⊆A) {p : ℕ} (hp : p∈S) :
    ∑ a∈B, ∑ b∈B, ker D p a b ≤ B.card * (S.card*(2*D)) := calc
  _ ≤ ∑ r∈S, ∑ a∈B, ∑ b∈B, ker D r a b := Finset.single_le_sum (fun r _ => ker_nonneg B r D) hp
  _ = ∑ a∈B, ∑ b∈B, ∑ r∈S, ker D r a b := Finset.sum_comm_cycle.symm
  _ ≤ ∑ a∈B, ∑ b∈B, if a=b then (S.card:ℝ)*(2*D) else 0 := by
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
    split_ifs with h
    · subst b; simpa using (Finset.sum_le_sum (s:=S) (fun r hr => ker_diag hD (hS r hr) a))
    · exact pair_ker_bound (hA _ (hB ha)) (hA _ (hB hb)) h hS (hsm _ (hB ha) _ (hB hb) h) (hd _ (hB ha) _ (hB hb))
  _ = _ := by simp

private theorem sum_same_color {V : Type*} (A : Finset V) (s : V → Bool) (F : V → V → ℝ) :
    (∑ a∈A, ∑ b∈A, if s a = s b then F a b else 0) =
     (∑ a∈A with s a = true, ∑ b∈A with s b = true, F a b) + (∑ a∈A with ¬s a = true, ∑ b∈A with ¬s b = true, F a b) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not A (fun a => s a = true) (fun a => ∑ b∈A, if s a=s b then F a b else 0)]
  congr 1
  · apply Finset.sum_congr rfl; intro a ha; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro b _; rw [(Finset.mem_filter.mp ha).2]; cases s b <;> simp
  · apply Finset.sum_congr rfl; intro a ha; rw [Finset.sum_filter]
    have h := (Finset.mem_filter.mp ha).2
    apply Finset.sum_congr rfl; intro b _; cases he : s a <;> cases s b <;> simp_all

private theorem cut_cap {A S : Finset ℕ} {D : ℝ} (hD : 0≤D)
    (hA : ∀ a∈A, 0<a) (hS : ∀ p∈S, Nat.Prime p)
    (hsm : ∀ a∈A, ∀ b∈A, a≠b → (sm a b).primeFactors ⊆ S) (hd : ∀ a∈A, ∀ b∈A, ht a b≤D)
    {p : ℕ} (hp : p∈S) : ∑ a∈A, ∑ b∈A, cutCost D p a b ≤ A.card*(S.card*(2*D)) := by
  classical
  let P (a : ℕ) := bsign p a = true
  have h1 := subset_cap hD hA hS hsm hd (Finset.filter_subset P A) hp
  have h2 := subset_cap hD hA hS hsm hd (Finset.filter_subset (fun a=>¬P a) A) hp
  have hh (a b) : cutCost D p a b + ker D p a b = if bsign p a=bsign p b then ker D p a b else 0 := by
    by_cases h : bsign p a=bsign p b <;> simp [cutCost,h]
  have hcap : ∑ a∈A, ∑ b∈A, (cutCost D p a b + ker D p a b) ≤ A.card*(S.card*(2*D)) := calc
    _ = _ := by simp_rw [hh, sum_same_color]; simp only [P]
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by rw [←add_mul, ←Nat.cast_add, Finset.card_filter_add_card_filter_not]
  simp only [Finset.sum_add_distrib] at hcap
  linarith [ker_nonneg A p D]

private theorem sum_baseCost_le (S : Finset ℕ) : ∑ p∈S, baseCost p ≤ Real.log 2 := by
  simp only [baseCost, Finset.sum_ite_eq']
  split_ifs <;> first | rfl | exact Real.log_nonneg (by norm_num)

private theorem pair_energy {a b : ℕ} {S : Finset ℕ} {D : ℝ} (ha : 0<a) (hb : 0<b)
    (hS : ∀ p∈S, Nat.Prime p) (hsm : a≠b → (sm a b).primeFactors ⊆ S) (hd : ht a b≤D) : ht a b/2 ≤ ∑ p∈S, cutCost D p a b := by
  by_cases hab : a=b
  · subst b; simp [ht_self ha,cutCost]
  have H : ∑ p∈S, wt (sm a b) p ≤ ∑ p∈S, (baseCost p + cutCost D p a b) := by
    apply Finset.sum_le_sum; intro p hp; by_cases he : bsign p a = bsign p b
    · simpa [cutCost,he] using same_bit_small_sum ha hb (hS p hp) he
    · simp only [cutCost,if_neg he]
      linarith [opp_bit_small_diff ha hb (hS p hp) hab he, ker_off ha hb hab (hS p hp) hd]
  rw [sum_wt _ _ (hsm hab), Finset.sum_add_distrib] at H
  linarith [sum_baseCost_le S, half_ht_le ha hb]

/-- Total projective height has an elementary upper bound using signed equal/opposite residue layers. -/
theorem energy_bound {A S : Finset ℕ} {D : ℝ} (hD : 0≤D)
    (hA : ∀ a∈A, 0<a) (hS : ∀ p∈S, Nat.Prime p)
    (hsm : ∀ a∈A, ∀ b∈A, a≠b → (sm a b).primeFactors ⊆ S) (hd : ∀ a∈A, ∀ b∈A, ht a b≤D) :
    ∑ a∈A, ∑ b∈A, ht a b ≤ 4*A.card*S.card^2*D := by
  have H : ∑ a∈A, ∑ b∈A, ht a b/2 ≤ _ := Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb =>
    pair_energy (hA _ ha) (hA _ hb) hS (hsm _ ha _ hb) (hd _ ha _ hb)))
  simp only [← Finset.sum_div] at H
  rw [Finset.sum_comm_cycle] at H
  have HC := Finset.sum_le_sum (s:=S) (fun p hp => cut_cap hD hA hS hsm hd hp)
  simp only [Finset.sum_const, nsmul_eq_mul] at HC
  nlinarith [H.trans HC]

end
end EP126

/- Diameter-scale balls: the prime-injection estimate. -/

namespace EP126
open Finset
noncomputable section

private theorem wt_common {a b c p : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hp : p.Prime) (hac : a≠c) :
    min (wt (sm a b) p) (wt (sm c b) p) ≤ wt (df a c) p := by
  unfold wt; rw [←min_mul_of_nonneg _ _ (Real.log_natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast common_prime ha hb hc hp hac) (Real.log_natCast_nonneg _)

private theorem small_ball {A S : Finset ℕ} {R : ℝ} {z b : ℕ} (hR : 0<R)
    (hA : ∀ a∈A, 0<a) (hS : ∀ p∈S, Nat.Prime p)
    (hsm : ∀ a∈A, ∀ b∈A, a≠b → (sm a b).primeFactors ⊆ S) (hz : z∈A) (hb : b∈A)
    (hfar : (2*(S.card:ℝ)+1)*R ≤ ht z b) : (A.filter (fun a=>ht z a < R)).card ≤ S.card := by
  classical
  let B := A.filter (fun a=>ht z a < R)
  have hB : B⊆A := Finset.filter_subset ..
  have ex (a : ↥B) : ∃ p∈S, 2*R < wt (sm a b) p := by
    have hat := (Finset.mem_filter.mp a.property).2
    have ha := hB a.property
    have hlt : (S.card:ℝ)*(2*R) < ht a b := by nlinarith [ht_tri (hA z hz) (hA _ ha) (hA _ hb)]
    have hab : (a:ℕ)≠b := by
      intro h; rw [h,ht_self (hA _ hb)] at hlt; exact (not_lt_of_ge (by positivity)) hlt
    by_contra! hn
    have Hw := Finset.sum_le_sum (s:=S) hn
    rw [sum_wt _ _ (hsm _ ha _ hb hab)] at Hw
    simp only [Finset.sum_const, nsmul_eq_mul] at Hw
    linarith [ht_le_log_sm (b:=b) (hA _ ha)]
  let f : ↥B → ↥S := fun a=> ⟨(ex a).choose,(ex a).choose_spec.1⟩
  have hf (a : ↥B) : 2*R < wt (sm a b) (f a) := (ex a).choose_spec.2
  have hinj : Function.Injective f := by
    intro a c he; apply Subtype.ext; by_contra hac
    have h1 := hf a; have h2 := hf c; rw [←he] at h2
    have ha := hA _ (hB a.property); have hc := hA _ (hB c.property)
    have hmin := (lt_min h1 h2).trans_le (wt_common ha (hA _ hb) hc (hS _ (f a).property) hac)
    have H := ((hmin.trans_le (wt_le_log _ _)).trans_le (log_df_le_ht hac)).trans_le (ht_tri ha (hA _ hz) hc)
    rw [ht_comm (a:ℕ) z] at H
    have hza := (Finset.mem_filter.mp a.property).2
    have hzc := (Finset.mem_filter.mp c.property).2
    linarith
  simpa [B] using Fintype.card_le_of_injective f hinj

theorem ball_energy {A S : Finset ℕ} {R : ℝ} {x y : ℕ} (hR : 0<R)
    (hA : ∀ a∈A, 0<a) (hS : ∀ p∈S, Nat.Prime p)
    (hsm : ∀ a∈A, ∀ b∈A, a≠b → (sm a b).primeFactors ⊆ S) (hx : x∈A) (hy : y∈A)
    (hdiam : (4*(S.card:ℝ)+2)*R = ht x y) :
    (A.card:ℝ)*(((A.card:ℝ)-S.card)*R) ≤ ∑ z∈A, ∑ a∈A, ht z a := by
  classical
  suffices H : ∀ z∈A, ((A.card:ℝ)-S.card)*R ≤ ∑ a∈A, ht z a by simpa using Finset.sum_le_sum H
  intro z hz
  have htri := ht_tri (hA _ hx) (hA _ hz) (hA _ hy)
  rw [ht_comm x z, ←hdiam] at htri
  obtain ⟨b,hb,hfar⟩ : ∃ b∈A, (2*(S.card:ℝ)+1)*R ≤ ht z b := by
    rcases le_total (ht z x) (ht z y) with h|h
    · exact ⟨y,hy,by nlinarith⟩
    · exact ⟨x,hx,by nlinarith⟩
  let P (a : ℕ) := ht z a<R
  have hcard := small_ball hR hA hS hsm hz hb hfar
  have hsplit := Finset.card_filter_add_card_filter_not (s:=A) P
  have hn : A.card ≤ S.card + (A.filter (fun a=>¬P a)).card := by dsimp [P] at *; omega
  have hn' : (A.card:ℝ) ≤ (S.card:ℝ) + (A.filter (fun a=>¬P a)).card := by exact_mod_cast hn
  calc
    _ ≤ ((A.filter (fun a=>¬P a)).card:ℝ)*R := mul_le_mul_of_nonneg_right (by linarith) hR.le
    _ ≤ ∑ a∈A with ¬P a, ht z a := by
      simpa using (Finset.sum_le_sum (s:=A.filter (fun a=>¬P a)) (fun a ha => (le_of_not_gt (Finset.mem_filter.mp ha).2 : R≤ht z a)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => ht_nonneg ..)

end
end EP126

/- Combining the estimates, allowing zero, and the specified limit. -/

namespace EP126
open Finset
noncomputable section

theorem positive_card_bound {A S : Finset ℕ} (hn : 2≤A.card)
    (hA : ∀ a∈A, 0<a) (hS : ∀ p∈S, Nat.Prime p)
    (hsum : ∀ a∈A, ∀ b∈A, a≠b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 25*S.card^3 := by
  classical
  have hsm (a) (ha : a∈A) (b) (hb : b∈A) (hab : a≠b) : (sm a b).primeFactors ⊆ S :=
    (Nat.primeFactors_mono (sm_dvd a b) (by have := hA _ ha; omega)).trans (hsum _ ha _ hb hab)
  have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
  let D := (A×ˢA).sup' (hAn.product hAn) (fun e => ht e.1 e.2)
  have hd (a) (ha : a∈A) (b) (hb : b∈A) : ht a b ≤ D := Finset.le_sup' (fun e : ℕ×ℕ => ht e.1 e.2)
    (Finset.mem_product.mpr (show (a,b).1∈A ∧ (a,b).2∈A from ⟨ha,hb⟩))
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card_iff_nontrivial.mp hn
  have hD : 0<D := (ht_pos (hA _ ha) (hA _ hb) hab).trans_le (hd _ ha _ hb)
  obtain ⟨⟨x,y⟩,hxy,heq⟩ := Finset.exists_mem_eq_sup' (hAn.product hAn) (fun e => ht e.1 e.2)
  change D = ht x y at heq
  have hx : x∈A := (Finset.mem_product.mp hxy).1
  have hy : y∈A := (Finset.mem_product.mp hxy).2
  let R : ℝ := D/(4*S.card+2)
  have hqpos : 0 < 4*(S.card:ℝ)+2 := by positivity
  have hR : 0<R := div_pos hD hqpos
  have hDR : (4*(S.card:ℝ)+2)*R = D := mul_div_cancel₀ _ hqpos.ne'
  have H := (ball_energy hR hA hS hsm hx hy (hDR.trans heq)).trans (energy_bound hD.le hA hS hsm hd)
  have hN : 0 < (A.card:ℝ) := by exact_mod_cast (show 0<A.card by omega)
  have H1 : ((A.card:ℝ)-S.card)*R ≤ 4*(S.card:ℝ)^2*D := by
    apply le_of_mul_le_mul_left _ hN; convert H using 1; ring
  have H2 : (A.card:ℝ)-S.card ≤ 4*(S.card:ℝ)^2*(4*S.card+2) := by
    apply le_of_mul_le_mul_right _ hR
    rw [mul_assoc (4*(S.card:ℝ)^2) _ R, hDR]; exact H1
  have H3 : A.card ≤ S.card + (16*S.card + 8)*S.card^2 := by
    exact_mod_cast (show (A.card:ℝ) ≤ (S.card:ℝ)+(16*S.card+8)*(S.card:ℝ)^2 by linarith)
  have hq : 0<S.card := by
    by_contra! h
    have he : S.card=0 := by omega
    rw [he] at H3
    norm_num only [Nat.zero_eq, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd] at H3
    omega
  have hq3 := Nat.le_self_pow (by decide : (3:ℕ)≠0) S.card
  have hq2 := Nat.pow_le_pow_right hq (by decide : 2≤(3:ℕ))
  nlinarith

abbrev pp (A : Finset ℕ) := ∏ e ∈ A.offDiag, (e.1+e.2)
private theorem pp_ne_zero (A : Finset ℕ) : pp A ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr; rintro ⟨a,b⟩ h
  have h' := (Finset.mem_offDiag.mp h).2.2; change a≠b at h'; dsimp; omega

theorem card_bound (A : Finset ℕ) (hn : 3≤A.card) : A.card-1 ≤ 25*(pp A).primeFactors.card^3 := by
  let B := A.erase 0
  have hc : A.card-1≤B.card := by dsimp [B]; rw [Finset.card_erase_eq_ite]; split <;> omega
  apply hc.trans (positive_card_bound (by omega) (S:=(pp A).primeFactors) ?_ ?_ ?_)
  · exact fun a ha => Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  · exact fun p hp => Nat.prime_of_mem_primeFactors hp
  · intro a ha b hb hab
    exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun e : ℕ×ℕ => e.1+e.2) (Finset.mem_offDiag.mpr
      (show (a,b).1∈A ∧ (a,b).2∈A ∧ (a,b).1≠(a,b).2 from ⟨(Finset.mem_erase.mp ha).2,(Finset.mem_erase.mp hb).2,hab⟩))) (pp_ne_zero _)

end
end EP126
