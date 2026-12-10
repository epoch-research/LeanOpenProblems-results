import FormalConjecturesUtil

/-!
# Prime support of off-diagonal pair sums

We bound the size of a set whose distinct-element pair sums have all their prime factors
in a set `S` of size `s`. For a prime power `q`, count congruences `x = y` minus
congruences `x = -y` modulo `q`. On the square of any finite set this difference is
nonnegative. On the other hand, summing the differences with weight `log p` over powers
of primes in `S` gives a *nonpositive* contribution for each distinct pair: the positive
part is at most `log |x-y|`, and the subtracted part is exactly `log (x+y)`.

Only diagonal terms, therefore, are needed for an upper bound. This limits the number of
elements congruent to the negative of one anchor modulo a large prime power. After gcd
normalization, at most `s+1` anchors suffice to apply this estimate to the whole set.
The resulting polynomial bound `card_bound` does not depend on the maximum element.
-/

namespace Erdos126.PairSums

open Finset
open scoped BigOperators

noncomputable section


private def sig {q : ℕ} (x r : ZMod q) : ℝ :=
  (if r = x then 1 else 0) - (if r = -x then 1 else 0)
private def K {q : ℕ} (x y : ZMod q) : ℝ :=
  (if x = y then 1 else 0) - (if x = -y then 1 else 0)
private lemma twoK {q : ℕ} [NeZero q] (x y : ZMod q) :
    (∑ r : ZMod q, sig x r * sig y r) = 2 * K x y := by
  classical
  unfold sig K
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, neg_inj]
  simp only [neg_eq_iff_eq_neg]
  ring

def kernel (q a b : ℕ) : ℝ := K (q := q) a b

def energy (q : ℕ) (B : Finset ℕ) : ℝ := ∑ a ∈ B, ∑ b ∈ B, kernel q a b

lemma energy_nonneg {q : ℕ} (hq : q ≠ 0) (B : Finset ℕ) : 0 ≤ energy q B := by
  classical
  let : NeZero q := ⟨hq⟩
  have eq : 2 * energy q B = ∑ r : ZMod q, (∑ a ∈ B, sig (a : ZMod q) r)^2 := by
    unfold energy
    simp_rw [Finset.mul_sum, kernel, ← twoK]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [pow_two, Finset.sum_mul_sum]
  have := Finset.sum_nonneg (s := (univ : Finset (ZMod q))) (fun r _ => sq_nonneg (∑ a ∈ B, sig (a : ZMod q) r))
  linarith

lemma energy_const {q a : ℕ} (B : Finset ℕ) (hc : ∀ b ∈ B, (b : ZMod q) = -(a : ZMod q))
    (hn : ¬q ∣ 2*a) : energy q B = (B.card : ℝ)^2 := by
  have hn' : -(a : ZMod q) ≠ (a : ZMod q) := by
    intro h
    apply hn
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, two_mul]
    exact eq_neg_iff_add_eq_zero.mp h.symm
  calc energy q B = ∑ x ∈ B, ∑ y ∈ B, (1 : ℝ) := by
         apply Finset.sum_congr rfl; intro x hx
         apply Finset.sum_congr rfl; intro y hy
         simp [kernel, K, hc x hx, hc y hy, hn']
       _ = _ := by simp [pow_two]

lemma kernel_of_lt {q x y : ℕ} (h : x ≤ y) :
    kernel q x y = (if q ∣ y-x then (1:ℝ) else 0) - (if q ∣ x+y then 1 else 0) := by
  have hsum : ((x : ZMod q) = -(y : ZMod q)) ↔ q ∣ x+y := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  simp only [kernel, K, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h, hsum]

lemma kernel_comm (q x y : ℕ) : kernel q x y = kernel q y x := by
  unfold kernel K
  simp only [eq_comm (a := (x : ZMod q)) (b := (y : ZMod q)), show ((x:ZMod q) = -y) = ((y:ZMod q) = -x) by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]]

/-- Partial weighted prime-power count is at most log n, and exact for S-smooth n. -/
def wsum (S : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p
lemma wsum_eq (S : Finset ℕ) {n : ℕ} (hs : n.primeFactors ⊆ S) : wsum S n = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, wsum]
  symm
  apply Finset.sum_subset hs
  intro p hp hn
  have hz : n.factorization p = 0 := by simpa [← Nat.support_factorization] using hn
  simp [hz]
lemma wsum_le (S : Finset ℕ) (n : ℕ) : wsum S n ≤ Real.log n := by
  have h := wsum_eq (S ∪ n.primeFactors) (Finset.subset_union_right (s₁ := S))
  rw [← h]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p hp hn
  have hp' : p ∈ n.primeFactors := (Finset.mem_union.mp hp).resolve_left hn
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp').one_le))
lemma dvd_smooth {n m : ℕ} (hm : m ≠ 0) (h : n ∣ m) : n.primeFactors ⊆ m.primeFactors := by
  intro p hp
  exact (Nat.mem_primeFactors_of_ne_zero hm).mpr ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans h⟩

/-- Factors of the sum left after removing its gcd with twice the anchor. -/
def W (a b : ℕ) : ℕ := (a+b) / (a+b).gcd (2*a)

lemma W_pos {a b : ℕ} (ha : 0<a) : 0<W a b := by
  have h : 0<a+b := by omega
  apply Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left ..))
  exact Nat.gcd_pos_of_pos_left _ h

lemma W_dvd (a b : ℕ) : W a b ∣ a+b := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

lemma factorization_W {a b p : ℕ} (ha : 0<a) :
    (W a b).factorization p = (a+b).factorization p - (2*a).factorization p := by
  simp only [W, Nat.factorization_div (Nat.gcd_dvd_left ..),
    Nat.factorization_gcd (show a+b ≠ 0 by omega) (show 2*a ≠ 0 by omega),
    Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

lemma gcd_le_twice {a b : ℕ} (ha : 0<a) : (a+b).gcd (2*a) ≤ 2*a.gcd b := by
  let g := (a+b).gcd (2*a)
  have h₁ : g ∣ 2*a := Nat.gcd_dvd_right ..
  have h₂ : g ∣ 2*(a+b) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) 2
  have h₃ : g ∣ 2*b := by simpa [Nat.mul_add] using (Nat.dvd_sub h₂ h₁)
  have hd : g ∣ 2*a.gcd b := by rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd h₁ h₃
  exact Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left _ ha)) hd

lemma logW_height_aux {a b c : ℕ} (ha : 0<a) (hc : 0<c) (hgc : a.gcd b + c ≤ a+b) :
    Real.log (c : ℝ) - Real.log (a.gcd b : ℝ) ≤ 2 * Real.log (W a b) := by
  have g0 := Nat.gcd_pos_of_pos_left b ha
  have e0 := Nat.gcd_pos_of_pos_left (2*a) (show 0<a+b by omega)
  have D := Nat.div_mul_cancel (Nat.gcd_dvd_left (a+b) (2*a))
  change W a b * (a+b).gcd (2*a) = a+b at D
  have w0 := W_pos (b := b) ha
  have gA := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have hn := gcd_le_twice (b := b) ha
  have H : c ≤ a.gcd b * (W a b)^2 := by
    calc c ≤ a.gcd b * ((W a b) * 2 - 1) := by
               have hh := Nat.mul_le_mul_left (W a b) hn
               nlinarith [Nat.sub_add_cancel (show 1 ≤ W a b * 2 by omega),
                          Nat.mul_add (a.gcd b) (W a b * 2 - 1) 1]
         _ ≤ a.gcd b * (W a b)^2 := by
               apply Nat.mul_le_mul_left
               nlinarith [Nat.sub_add_cancel (show 1 ≤ W a b * 2 by omega), Nat.zero_le ((W a b - 1)^2),
                           Nat.sub_add_cancel (show 1 ≤ W a b by omega)]
  have hl := Real.log_le_log (show 0<(c:ℝ) by positivity) (show (c:ℝ) ≤ (a.gcd b:ℝ) * (W a b : ℝ)^2 by exact_mod_cast H)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  norm_num at hl
  linarith

def levels (N p : ℕ) := Finset.Ico 1 (Nat.log p N + 1)
def cost (N : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ p ∈ S, (∑ k ∈ levels N p, f (p^k)) * Real.log p

private lemma cost_sum {ι : Type*} (N : ℕ) (S : Finset ℕ) (I : Finset ι) (f : ι → ℕ → ℝ) :
    cost N S (fun q => ∑ i ∈ I, f i q) = ∑ i ∈ I, cost N S (f i) := by
  unfold cost
  simp_rw [Finset.sum_comm (t := I), Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma count_powers {N p n : ℕ} (hp : p.Prime) (hn : 0<n) (h : n ≤ N) :
    ∑ k ∈ levels N p, (if p^k ∣ n then (1 : ℝ) else 0) = n.factorization p := by
  rw [Finset.sum_boole, levels, ← Nat.factorization_eq_card_pow_dvd_of_lt hp hn
      (h.trans_lt (Nat.lt_pow_succ_log_self hp.one_lt N))]

/-- The weighted off-diagonal term is at most `log (y-x) - log (x+y)`. -/
private lemma pair_le {N : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {x y : ℕ} (hxy : x<y) (hM : x+y≤N) (h : (x+y).primeFactors ⊆ S) :
    cost N S (fun q => kernel q x y) ≤ 0 := by
  have eq : cost N S (fun q => kernel q x y) = wsum S (y-x) - wsum S (x+y) := by
    simp only [cost, wsum, kernel_of_lt hxy.le, Finset.sum_sub_distrib, sub_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p hp
    rw [count_powers (hS p hp) (show 0<y-x by omega) (show y-x ≤ N by omega),
        count_powers (hS p hp) (show 0<x+y by omega) hM]
  rw [eq, wsum_eq S h]
  have hlog := Real.log_le_log (show 0<((y-x:ℕ):ℝ) by exact_mod_cast (Nat.sub_pos_of_lt hxy))
    (show ((y-x:ℕ):ℝ) ≤ ((x+y:ℕ):ℝ) by exact_mod_cast (show y-x ≤ x+y by omega))
  linarith [wsum_le S (y-x)]

private lemma diag_le {N : ℕ} {S : Finset ℕ} (hN : N≠0) (hS : ∀ p ∈ S, p.Prime) (x : ℕ) :
    cost N S (fun q => kernel q x x) ≤ (S.card : ℝ) * Real.log N := by
  calc cost N S (fun q => kernel q x x) ≤ ∑ p ∈ S, Real.log N := by
         apply Finset.sum_le_sum; intro p hp
         have hp' := hS p hp
         have h1 : (∑ k ∈ levels N p, kernel (p^k) x x) ≤ (Nat.log p N : ℝ) := by
           calc _ ≤ ∑ k ∈ levels N p, (1:ℝ) := by
                     apply Finset.sum_le_sum; intro k hk
                     rw [kernel_of_lt le_rfl]
                     split_ifs <;> norm_num
                _ = _ := by simp [levels]
         have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hp'.one_le))
         apply h2.trans
         rw [← Real.log_pow, ← Nat.cast_pow]
         apply Real.log_le_log (by exact_mod_cast (pow_pos hp'.pos (Nat.log p N)))
         exact_mod_cast Nat.pow_log_le_self p hN
       _ = _ := by simp

lemma cost_energy_le {M : ℕ} {S B : Finset ℕ} (hM : 0<M)
    (hS : ∀ p ∈ S, p.Prime) (hb : ∀ b ∈ B, b≤M)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x≠y → (x+y).primeFactors ⊆ S) :
    cost (2*M) S (fun q => energy q B) ≤ (B.card : ℝ) * S.card * Real.log (2*M : ℕ) := by
  simp only [energy, cost_sum]
  calc _ ≤ ∑ x ∈ B, ∑ y ∈ B, (if x = y then (S.card : ℝ) * Real.log (2*M:ℕ) else 0) := by
          apply Finset.sum_le_sum; intro x hx; apply Finset.sum_le_sum; intro y hy
          rcases lt_trichotomy x y with h|rfl|h
          · rw [if_neg h.ne]
            exact pair_le hS h (by linarith [hb x hx, hb y hy]) (hs x hx y hy h.ne)
          · simpa using (diag_le (show 2*M≠0 by omega) hS x)
          · rw [if_neg h.ne']
            simp only [kernel_comm _ x y]
            exact pair_le hS h (by linarith [hb x hx, hb y hy]) (hs y hy x hx h.ne)
       _ = _ := by simp [Finset.sum_ite_eq, mul_assoc]

/-- For a fixed anchor `a` and prime `p`, suppose every `b ∈ B` has a large `p`-part
in `W a b`. Each common level above the valuation of `2*a` puts all of `B` in a single
residue class different from its negative, contributing `B.card^2` to the energy. -/
lemma cluster_capacity {a p M : ℕ} {S B : Finset ℕ} (ha : 0<a) (haM : a≤M)
    (hp : p∈S) (hS : ∀ p ∈ S, p.Prime) (hb : ∀ b ∈ B, b≤M)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x≠y → (x+y).primeFactors ⊆ S)
    {threshold : ℝ} (hf : ∀ b ∈ B, threshold ≤ ((W a b).factorization p : ℝ) * Real.log p) :
    (B.card : ℝ) * threshold ≤ (S.card : ℝ) * Real.log (2*M:ℕ) := by
  have hM : 0<M := lt_of_lt_of_le ha haM
  have hl : 0 ≤ Real.log (2*M:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1≤2*M by omega))
  rcases B.eq_empty_or_nonempty with rfl|hB
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg S.card) hl
  obtain ⟨c,hc,hmin⟩ := B.exists_min_image (fun b => (a+b).factorization p) hB
  let u := (2*a).factorization p
  let t := (a+c).factorization p
  have pp := hS p hp
  have lp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast pp.one_le)
  have tbound : t ≤ Nat.log p (2*M) := by
    apply (Nat.le_log_iff_pow_le pp.one_lt (by omega)).mpr
    exact (Nat.le_of_dvd (by omega : 0<a+c) ((pp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl)).trans (by linarith [hb c hc])
  have sub : Ioc u t ⊆ levels (2*M) p := by
    intro k hk; have := Finset.mem_Ioc.mp hk
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have en : ∀ k ∈ Ioc u t, energy (p^k) B = (B.card:ℝ)^2 := by
    intro k hk; have hh := Finset.mem_Ioc.mp hk
    apply energy_const (a := a)
    · intro b hb'
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, add_comm]
      exact (pp.pow_dvd_iff_le_factorization (by omega)).mpr (hh.2.trans (hmin b hb'))
    · exact fun h => hh.1.not_ge ((pp.pow_dvd_iff_le_factorization (by omega)).mp h)
  have T : (∑ k ∈ Ioc u t, energy (p^k) B) * Real.log p ≤ cost (2*M) S (fun q => energy q B) := by
    calc _ ≤ (∑ k ∈ levels (2*M) p, energy (p^k) B) * Real.log p := by
              apply mul_le_mul_of_nonneg_right _ lp
              apply Finset.sum_le_sum_of_subset_of_nonneg sub
              exact fun k _ _ => energy_nonneg (pow_ne_zero _ pp.ne_zero) B
         _ ≤ _ := by
              apply Finset.single_le_sum (f := fun q => (∑ k ∈ levels (2*M) q, energy (q^k) B) * Real.log q) _ hp
              intro q hq
              exact mul_nonneg (Finset.sum_nonneg fun j _ => energy_nonneg (pow_ne_zero _ (hS q hq).ne_zero) B)
                (Real.log_nonneg (by exact_mod_cast (hS q hq).one_le))
  have Wt := hf c hc
  rw [factorization_W ha] at Wt
  change threshold ≤ ((t-u:ℕ):ℝ) * Real.log p at Wt
  have hC := T.trans (cost_energy_le hM hS hb hs)
  rw [Finset.sum_congr rfl en, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hC
  have hm : 0<(B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  apply (le_of_mul_le_mul_left (a := (B.card:ℝ)) _ hm)
  calc _ ≤ (B.card:ℝ) * ((B.card:ℝ) * (((t-u:ℕ):ℝ) * Real.log p)) := by gcongr
       _ = ((t-u:ℕ):ℝ) * (B.card:ℝ)^2 * Real.log p := by ring
       _ ≤ _ := by linarith

lemma exists_weight {n : ℕ} {S : Finset ℕ} (hne : S.Nonempty) (h : n.primeFactors ⊆ S) :
    ∃ p ∈ S, Real.log n ≤ (S.card : ℝ) * ((n.factorization p : ℝ) * Real.log p) := by
  obtain ⟨p,hp,hm⟩ := S.exists_max_image (fun q => (n.factorization q : ℝ) * Real.log q) hne
  refine ⟨p,hp,?_⟩
  rw [← wsum_eq S h]
  calc wsum S n ≤ ∑ _q ∈ S, (n.factorization p : ℝ) * Real.log p := Finset.sum_le_sum hm
       _ = _ := by simp

lemma val_log_gap {p a b : ℕ} (ha : 0<a) (hb : 0<b) (hp : ¬p ∣ a) :
    (b.factorization p : ℝ)*Real.log p ≤ Real.log (b:ℝ)-Real.log (a.gcd b : ℝ) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hd := Nat.gcd_dvd_right a b
  have hnd : ¬p ∣ a.gcd b := fun h => hp (h.trans (Nat.gcd_dvd_left ..))
  have h := wsum_le {p} (b/(a.gcd b))
  simp only [wsum, Finset.sum_singleton, Nat.factorization_div hd, Finsupp.tsub_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, Nat.sub_zero] at h
  rwa [Nat.cast_div hd (by positivity), Real.log_div (by positivity) (by positivity)] at h

/-- Take `M` as anchor if `gcd(M,b)` is small. Otherwise that gcd has a large
prime-power divisor at some `q ∈ S`; take as anchor an element not divisible by `q`.
In either case `W a b` is large, hence has a large prime-power divisor as well. -/
lemma find_anchor {S A : Finset ℕ} {M b : ℕ} (hM : 1<M) (hMA : M∈A)
    (hS : ∀ p ∈ S, p.Prime) (hne : S.Nonempty) (hpos : ∀a ∈ A, 0<a)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x≠y → (x+y).primeFactors ⊆ S)
    (pick : ℕ → ℕ) (hpick : ∀ p ∈ S, pick p ∈ A ∧ ¬p ∣ pick p)
    (hb : b∈A) (hbM : b≠M) :
    ∃ a ∈ insert M (S.image pick), ∃ p ∈ S,
      Real.log M ≤ 4*(S.card:ℝ)^2 * (((W a b).factorization p : ℝ)*Real.log p) := by
  have hm : 0<M := by omega
  have hlog : 0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast hM)
  have sc : 1 ≤ (S.card:ℝ) := by exact_mod_cast (show 1≤S.card from Finset.card_pos.mpr hne)
  have hb' := hpos b hb
  let g := M.gcd b
  have g0 : 0<g := Nat.gcd_pos_of_pos_left _ hm
  have hg : g.primeFactors ⊆ S := by
    exact (dvd_smooth (show M+b≠0 by omega) (dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))).trans (hs M hMA b hb hbM.symm)
  have hwsm (a : ℕ) (ha : a∈A) (hn : a≠b) : (W a b).primeFactors ⊆ S :=
    (dvd_smooth (show a+b≠0 by omega) (W_dvd a b)).trans (hs a ha b hb hn)
  by_cases hcase : 2*Real.log (g:ℝ) ≤ Real.log M
  · have hl := logW_height_aux (a := M) (b := b) (c := M) hm hm
      (by have := Nat.le_of_dvd hb' (Nat.gcd_dvd_right M b); omega)
    obtain ⟨p,hp,hwp⟩ := exists_weight hne (hwsm M hMA hbM.symm)
    refine ⟨M,Finset.mem_insert_self ..,p,hp,?_⟩
    change 2*Real.log (M.gcd b:ℝ) ≤ Real.log M at hcase
    have hterm : 0≤ ((W M b).factorization p : ℝ)*Real.log p := mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (hS p hp).one_le))
    calc Real.log M ≤ 4*((S.card:ℝ)*(((W M b).factorization p : ℝ)*Real.log p)) := by linarith
         _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr sc) (mul_nonneg (Nat.cast_nonneg S.card) hterm)]
  · obtain ⟨q,hq,hqv⟩ := exists_weight hne hg
    let a := pick q
    have ha := (hpick q hq).1
    have han := (hpick q hq).2
    have hqg : 0<g.factorization q := by
      by_contra! hz
      have hzero : g.factorization q=0 := by omega
      rw [hzero] at hqv; norm_num at hqv
      linarith
    have hqb : q∣b := ((hS q hq).dvd_iff_one_le_factorization g0.ne').mpr hqg |>.trans (Nat.gcd_dvd_right ..)
    have hab : a≠b := fun h => han (show q ∣ a by rw [h]; exact hqb)
    obtain ⟨p,hp,hwp⟩ := exists_weight hne (hwsm a ha hab)
    refine ⟨a,Finset.mem_insert_of_mem (Finset.mem_image_of_mem pick hq),p,hp,?_⟩
    have hv := (Nat.factorization_le_iff_dvd g0.ne' hb'.ne').2 (Nat.gcd_dvd_right M b) q
    have hv' := mul_le_mul_of_nonneg_right (show (g.factorization q:ℝ) ≤ b.factorization q by exact_mod_cast hv)
      (Real.log_nonneg (show 1≤(q:ℝ) by exact_mod_cast (hS q hq).one_le))
    have hl := logW_height_aux (a := a) (b := b) (c := b) (hpos a ha) hb'
      (by have := Nat.le_of_dvd (hpos a ha) (Nat.gcd_dvd_left a b); omega)
    have hgap := val_log_gap (hpos a ha) hb' han
    have hvw : (g.factorization q:ℝ)*Real.log q ≤ 2*((S.card:ℝ)*(((W a b).factorization p:ℝ)*Real.log p)) := by
      change _ ≤ Real.log b - Real.log (a.gcd b:ℝ) at hgap
      linarith
    have H := mul_le_mul_of_nonneg_left hvw (Nat.cast_nonneg (α := ℝ) S.card)
    nlinarith

lemma prim_bound (A S : Finset ℕ) (hg : A.gcd id=1) (hne : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime) (hpos : ∀a ∈ A, 0<a)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x≠y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 1+8*(S.card+1)*S.card^4 := by
  classical
  by_cases hsmall : A.card≤1
  · omega
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let M := A.max' hA
  have hMA : M∈A := A.max'_mem hA
  have hub (b) (hb : b∈A) : b ≤ M := A.le_max' b hb
  have hm : 1<M := by
    by_contra! h
    have hsub : A ⊆ {1} := by
      intro b hb; apply Finset.mem_singleton.mpr
      have := hpos b hb; have := hub b hb; omega
    have := Finset.card_le_card hsub; simp at this; omega
  have hl : 0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast hm)
  have h2log : Real.log (2*M:ℕ) ≤ 2* Real.log (M:ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by exact_mod_cast (show M≠0 by omega))]
    have := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤M by exact_mod_cast hm)
    linarith
  have ex (p : ℕ) (hp : p∈S) : ∃a∈A, ¬p∣a := by
    by_contra! h
    have d : p ∣ A.gcd id := Finset.dvd_gcd h
    rw [hg] at d
    exact (hS p hp).not_dvd_one d
  let pick (p : ℕ) := if hp : p∈S then (ex p hp).choose else 0
  have hpick (p : ℕ) (hp : p∈S) : pick p ∈ A ∧ ¬p∣pick p := by
    simpa [pick,hp] using (ex p hp).choose_spec
  let T := insert M (S.image pick)
  have hT : T ⊆ A := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hMA
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      exact (hpick p hp).1
  let J := T ×ˢ S
  let F (i : ℕ × ℕ) := A.filter fun b =>
    Real.log M ≤ 4*(S.card:ℝ)^2 * (((W i.1 b).factorization i.2 : ℝ)*Real.log i.2)
  have hcov : A.erase M ⊆ J.biUnion F := by
    intro b hb
    obtain ⟨a,ha,p,hp,hw⟩ := find_anchor hm hMA hS hne hpos hs pick hpick
      (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1
    exact Finset.mem_biUnion.mpr ⟨(a,p),Finset.mem_product.mpr ⟨ha,hp⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hb).2,hw⟩⟩
  have sc : 0<(S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hcap (i) (hi : i∈J) : (F i).card ≤ 8*S.card^3 := by
    obtain ⟨haT,hp⟩ := Finset.mem_product.mp hi
    have ha := hT haT
    have hsub : F i ⊆ A := Finset.filter_subset ..
    have H := cluster_capacity (a := i.1) (p := i.2) (B := F i) (threshold := Real.log M/(4*(S.card:ℝ)^2))
      (hpos i.1 ha) (hub i.1 ha) hp hS (fun b hb => hub b (hsub hb))
      (fun x hx y hy hne' => hs x (hsub hx) y (hsub hy) hne') (fun b hb => by
        apply (div_le_iff₀ (by positivity)).mpr
        simpa [mul_comm] using (Finset.mem_filter.mp hb).2)
    have hc : ((F i).card:ℝ)*Real.log M ≤ (8*(S.card:ℝ)^3)*Real.log M := by
      calc _ = (((F i).card:ℝ)*(Real.log M/(4*(S.card:ℝ)^2))) * (4*(S.card:ℝ)^2) := by field_simp
           _ ≤ ((S.card:ℝ) * Real.log (2*M:ℕ)) * (4*(S.card:ℝ)^2) := by gcongr
           _ ≤ ((S.card:ℝ) * (2*Real.log M)) * (4*(S.card:ℝ)^2) := by gcongr
           _ = _ := by ring
    exact_mod_cast (le_of_mul_le_mul_right hc hl)
  have H : (A.erase M).card ≤ 8*(S.card+1)*S.card^4 := by
    calc _ ≤ (J.biUnion F).card := Finset.card_le_card hcov
         _ ≤ ∑ i ∈ J, (F i).card := Finset.card_biUnion_le
         _ ≤ ∑ _i ∈ J, 8*S.card^3 := Finset.sum_le_sum hcap
         _ = T.card*S.card*(8*S.card^3) := by simp [J]
         _ ≤ (S.card+1)*S.card*(8*S.card^3) := by
            gcongr
            exact (Finset.card_insert_le M _).trans (Nat.add_le_add_right Finset.card_image_le 1)
         _ = _ := by ring
  have := Finset.card_erase_add_one hMA
  omega

/-- Removing zero and dividing by the gcd preserves the pair-sum support inclusion. -/
lemma finite_uniform (A S : Finset ℕ) (hS : ∀p∈S, p.Prime)
    (hs : ∀x∈A, ∀y∈A, x≠y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 18*(S.card+1)^5 := by
  classical
  let C := A.erase 0
  have hA : A.card ≤ C.card + 1 := by
    by_cases h : 0∈A
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [C,h]
  rcases C.eq_empty_or_nonempty with hC|hC
  · rw [hC] at hA; simp only [Finset.card_empty, zero_add] at hA
    have : 0<(S.card+1)^5 := by positivity
    omega
  obtain ⟨g,hg,hg1⟩ := C.extract_gcd id hC
  let B := C.image g
  have hcard : B.card=C.card := Finset.card_image_iff.mpr (by
    intro b hb c hc he
    exact (hg b hb).trans ((congrArg (C.gcd id * ·) he).trans (hg c hc).symm))
  have hg' : B.gcd id=1 := (Finset.gcd_eq_gcd_image (s:=C) (f:=g)).symm.trans hg1
  have hposC (x) (hx : x∈C) : 0<x := Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  have hpos (y) (hy : y∈B) : 0<y := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hx' := hposC x hx
    have he : x=C.gcd id * g x := hg x hx
    by_contra! h
    have : g x=0 := by omega
    simp [this] at he; omega
  let S' := insert 2 S
  have hS' : ∀p∈S',p.Prime := by
    intro p hp; rcases Finset.mem_insert.mp hp with rfl|hp
    · exact Nat.prime_two
    · exact hS p hp
  have hs' : ∀x∈B,∀y∈B,x≠y → (x+y).primeFactors ⊆ S' := by
    intro x hx y hy hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    have d : g u + g v ∣ u+v := by
      use C.gcd id
      have hgu : u = C.gcd id*g u := hg u hu
      have hgv : v = C.gcd id*g v := hg v hv
      nlinarith
    have h := hs u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2 (fun h => hn (congrArg g h))
    exact (dvd_smooth (show u+v≠0 by have := hposC u hu; omega) d).trans (h.trans (Finset.subset_insert ..))
  have hB := prim_bound B S' hg' (Finset.insert_nonempty ..) hS' hpos hs'
  rw [hcard] at hB
  have ht : S'.card ≤ S.card+1 := Finset.card_insert_le ..
  have H : A.card ≤ 2+8*(S'.card+1)*S'.card^4 := by omega
  calc A.card ≤ 2+8*((S.card+1)+1)*(S.card+1)^4 := by grw [H, ht]
       _ ≤ 2*(S.card+1)^5 + 8*(2*(S.card+1))*(S.card+1)^4 := by
            apply Nat.add_le_add
            · have := Nat.one_le_pow 5 (S.card+1) (by omega); omega
            · gcongr; omega
       _ = _ := by ring

def supp (A : Finset ℕ) : Finset ℕ := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors

lemma sums_supported (A : Finset ℕ) {a b : ℕ} (ha : a∈A) (hb : b∈A) (hne : a≠b) :
    (a+b).primeFactors ⊆ supp A := by
  have hpos : (∏ i ∈ A.offDiag, (i.1+i.2))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro i hi
    have := (Finset.mem_offDiag.mp hi).2.2
    omega
  have hd := Finset.dvd_prod_of_mem (a := (a,b)) (fun i : ℕ×ℕ => i.1+i.2)
    (Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩)
  intro p hp
  exact (Nat.mem_primeFactors_of_ne_zero hpos).mpr ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans hd⟩

/-- Bound for the precise product over ordered off-diagonal pairs. -/
theorem card_bound (A : Finset ℕ) : A.card ≤ 18 * ((supp A).card + 1)^5 :=
  finite_uniform A (supp A) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hx _ hy hne => sums_supported A hx hy hne)

open Filter Asymptotics

/-- A uniform polynomial estimate beats every fixed multiple of the logarithm. -/
lemma polynomial_implies_uniform (f : ℕ → ℕ) (h : ∀n, n ≤ 18*(f n + 1)^5) :
    Tendsto (fun n => (f n : ℝ)/Real.log n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨B,hB⟩ := exists_nat_ge b
  have little := (isLittleO_log_rpow_rpow_atTop 5 (show 0<(1:ℝ) by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ev := isLittleO_iff_nat_mul_le.mp little (19*(B+1)^5)
  have evl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [ev, evl] with n hn hl
  change 1 ≤ Real.log (n:ℝ) at hl
  change (↑(19*(B+1)^5:ℕ):ℝ) * ‖Real.log (n:ℝ) ^ (5:ℝ)‖ ≤ ‖(n:ℝ) ^ (1:ℝ)‖ at hn
  rw [show (5:ℝ) = (5:ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg (pow_nonneg (by linarith : 0≤Real.log (n:ℝ)) 5), Real.norm_of_nonneg (by positivity)] at hn
  push_cast at hn
  refine hB.trans ((le_div_iff₀ (show 0<Real.log (n:ℝ) by linarith)).mpr ?_)
  by_contra! hc
  have hc' : (f n:ℝ)+1 ≤ ((B:ℝ)+1)*Real.log n := by nlinarith
  have hpow := pow_le_pow_left₀ (show 0 ≤ (f n:ℝ)+1 by positivity) hc' 5
  rw [mul_pow] at hpow
  have hh : (n:ℝ) ≤ 18*((f n:ℝ)+1)^5 := by exact_mod_cast h n
  have hp : 0<((B:ℝ)+1)^5 * Real.log n^5 := mul_pos (by positivity) (pow_pos (by linarith) 5)
  linarith

end
end Erdos126.PairSums
