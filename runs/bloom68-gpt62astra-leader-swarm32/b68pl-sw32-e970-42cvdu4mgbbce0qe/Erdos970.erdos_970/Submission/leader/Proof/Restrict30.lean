import FormalConjecturesUtil
import Submission.Proof.BankSource28

/-!
# Restricted Möbius transfer in arithmetic progressions

An exact convolution with the complementary prime semigroup, removal of the
weight `n / φ(n)`, and quantitative two-way cuts in the resulting divisor sums.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Restrict30
open Nat Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical

/-- Every prime factor of `n` belongs to the mask `S`. -/
def All (S : Set ℕ) (n : ℕ) := ∀ p ∈ n.primeFactors, p ∈ S

private theorem all_mul {S : Set ℕ} {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    All S (x*y) ↔ All S x ∧ All S y := by
  simp only [All, primeFactors_mul hx hy, mem_union]
  grind

private theorem all_dvd {S : Set ℕ} {n d : ℕ} (h : All S n) (hn : n ≠ 0) (hd : d ∣ n) : All S d :=
  fun p hp => h p (primeFactors_mono hd hn hp)

noncomputable def cut (S : Set ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if All S n then f n else 0, by simp⟩

private lemma cut_apply (S : Set ℕ) (f : ArithmeticFunction ℤ) (n : ℕ) :
    cut S f n = if All S n then f n else 0 := rfl

private theorem mult_cut {f : ArithmeticFunction ℤ} (hf : f.IsMultiplicative) (S : Set ℕ) :
    (cut S f).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [cut_apply, All, hf.map_one],?_⟩
  intro m n hm hn hmn
  rw [cut_apply, all_mul hm hn, hf.map_mul_of_coprime hmn]
  simp only [cut_apply]; split_ifs <;> simp_all

/-- The real restricted Möbius coefficients. -/
noncomputable def mu (S : Set ℕ) (n : ℕ) : ℝ := ↑(cut S μ n)

/-- Indicator of the positive complementary semigroup. -/
noncomputable def comp (S : Set ℕ) (n : ℕ) : ℝ := ↑(cut Sᶜ (ζ : ArithmeticFunction ℤ) n)

private theorem all_pp {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) (S : Set ℕ) :
    All S (p^e) ↔ p ∈ S := by simp [All, primeFactors_prime_pow he hp]

/-- Exact: `μ_S = μ ★ 1_{Sᶜ-smooth}` as arithmetic functions, with no coprimality
requirements on the two convolution variables. -/
theorem convolution (S : Set ℕ) : μ * cut Sᶜ (ζ : ArithmeticFunction ℤ) = cut S μ := by
  let H := cut Sᶜ (ζ : ArithmeticFunction ℤ)
  have hleft : (μ*H).IsMultiplicative := isMultiplicative_moebius.mul (mult_cut isMultiplicative_zeta.natCast _)
  have hright := mult_cut isMultiplicative_moebius S
  ext n
  change (μ*H) n = cut S μ n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => rw [hleft.map_one, hright.map_one]
  | coprime x y _ _ h hx hy => rw [hleft.map_mul_of_coprime h, hright.map_mul_of_coprime h, hx, hy]
  | prime_pow p e hp he =>
    rw [cut_apply]
    have hn : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [all_pp hp he.ne']
    by_cases hs : p ∈ S
    · rw [if_pos hs, mul_apply]
      rw [sum_eq_single (p^e,1)]
      · simp [H,cut_apply,All]
      · rintro ⟨a,b⟩ hab hne
        have hab' := (mem_divisorsAntidiagonal.mp hab).1
        change a*b = p^e at hab'
        have hb : b ≠ 1 := by rintro rfl; simp_all
        obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hp).1 (show b ∣ p^e by rw [← hab']; exact dvd_mul_left ..)
        have ht0 : t ≠ 0 := by rintro rfl; simp_all
        have hf : ¬ All Sᶜ b := by simpa [ht, all_pp hp ht0] using hs
        simp [H,cut_apply,hf]
      · simp [mem_divisorsAntidiagonal, hp.ne_zero]
    · rw [if_neg hs]
      have hf : All Sᶜ (p^e) := (all_pp hp he.ne' _).2 hs
      have eq : (μ*H) (p^e) = (μ*(ζ : ArithmeticFunction ℤ)) (p^e) := by
        simp only [mul_apply]; apply sum_congr rfl; intro t ht
        have hb := (mem_divisorsAntidiagonal.mp ht).1
        have h := all_dvd hf hn (show t.2 ∣ p^e by rw [← hb]; exact dvd_mul_left ..)
        simp [H,cut_apply,h]
      rw [eq, moebius_mul_coe_zeta]; simp [one_apply,hp.ne_one,he.ne']

private lemma mu_eq {S : Set ℕ} {n : ℕ} (h : All S n) : mu S n = ((μ n:ℤ):ℝ) := by simp [mu,cut_apply,h]
private lemma mu_neq {S : Set ℕ} {n : ℕ} (h : ¬ All S n) : mu S n = 0 := by simp [mu,cut_apply,h]

theorem abs_mu_le_one (S : Set ℕ) (n : ℕ) : |mu S n| ≤ 1 := by
  by_cases h : All S n
  · rw [mu_eq h]; exact_mod_cast abs_moebius_le_one (n := n)
  · simp [mu_neq h]

/-- Extract a divisor and forbid its primes in the cofactor mask. This identity
also holds if `a,b` are not coprime, because in that case both sides vanish. -/
theorem mu_split (S : Set ℕ) (a b : ℕ) :
    mu S (a*b) = mu S a * mu (S \ (a.primeFactors : Set ℕ)) b := by
  by_cases ha : a=0
  · simp [ha,mu]
  by_cases hb : b=0
  · simp [hb,mu]
  have h : All (S \ (a.primeFactors : Set ℕ)) b ↔ All S b ∧ a.Coprime b := by
    rw [← Nat.disjoint_primeFactors ha hb]
    simp only [Finset.disjoint_left, All, Set.mem_sdiff, Finset.mem_coe]; grind
  by_cases hc : a.Coprime b
  · have hm := isMultiplicative_moebius.map_mul_of_coprime hc
    simp only [mu,cut_apply,all_mul ha hb,h,hm,Int.cast_ite,Int.cast_mul,Int.cast_zero]
    split_ifs <;> simp_all
  · have hsf : ¬Squarefree (a*b) := fun hsf => hc (coprime_of_squarefree_mul hsf)
    have hd : ¬ All (S \ (a.primeFactors : Set ℕ)) b := fun hh => hc (h.mp hh).2
    rw [mu_neq hd, mul_zero]
    simp [mu, cut_apply, moebius_eq_zero_of_not_squarefree hsf]

private theorem div_totient_sf {n : ℕ} (hn : Squarefree n) :
    (n:ℝ) / n.totient = ∑ d ∈ n.divisors, (d.totient:ℝ)⁻¹ := by
  have hne := hn.ne_zero
  have hphi : 0 < (n.totient:ℝ) := by exact_mod_cast totient_pos.mpr (Nat.pos_of_ne_zero hne)
  rw [div_eq_iff hphi.ne', sum_mul]
  have hs := congrArg (fun n : ℕ => (n:ℝ)) (sum_totient n)
  push_cast at hs
  rw [← hs, ← sum_div_divisors n (fun d => (d.totient:ℝ))]
  apply sum_congr rfl; intro d hd
  have he := Nat.mul_div_cancel' (dvd_of_mem_divisors hd)
  have hc := coprime_of_squarefree_mul (he.symm ▸ hn)
  have hh : (n.totient:ℝ) = d.totient*((n/d).totient:ℝ) := by exact_mod_cast (he ▸ totient_mul hc)
  have hd0 : (d.totient:ℝ) ≠ 0 := by exact_mod_cast (totient_pos.mpr (pos_of_mem_divisors hd)).ne'
  rw [hh, inv_mul_cancel_left₀ hd0]

/-- Totient weight transfer to further restricted Möbius coefficients. -/
theorem weighted_identity (S : Set ℕ) (n : ℕ) :
    mu S n * ((n:ℝ)/n.totient) = ∑ ab ∈ n.divisorsAntidiagonal,
      (mu S ab.1 / ab.1.totient) * mu (S \ (ab.1.primeFactors : Set ℕ)) ab.2 := by
  rw [sum_divisorsAntidiagonal (fun a b => (mu S a / a.totient) * mu (S \ (a.primeFactors : Set ℕ)) b)]
  calc
    _ = mu S n * ∑ d ∈ n.divisors, (d.totient:ℝ)⁻¹ := by
      by_cases hn : Squarefree n
      · rw [div_totient_sf hn]
      · simp [mu,cut_apply,moebius_eq_zero_of_not_squarefree hn]
    _ = _ := by
      rw [mul_sum]; apply sum_congr rfl; intro d hd
      have he := Nat.mul_div_cancel' (dvd_of_mem_divisors hd)
      have hm := mu_split S d (n/d)
      rw [he] at hm
      rw [hm]; ring

/-- A unit progression inside the positive interval `(x,y]`. -/
noncomputable def ap {q : ℕ} (x y : ℕ) (r : (ZMod q)ˣ) : Finset ℕ :=
  (Ioc x y).filter fun n => (n : ZMod q) = r

/-- The cofactor fiber at `b` in a positive set `z` of integers ≤`Y`. -/
noncomputable def fiber (z : Finset ℕ) (Y b : ℕ) : Finset ℕ :=
  (Ioc 0 Y).filter fun t => b*t ∈ z

private lemma ap_pos {q x y : ℕ} (a : (ZMod q)ˣ) : ap x y a ⊆ Ioc 0 y := by
  intro d hd
  obtain ⟨hd1,_⟩ := mem_filter.mp hd
  exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hd1).1, (mem_Ioc.mp hd1).2⟩

theorem fiber_eq {q x y b : ℕ} (r : (ZMod q)ˣ) (hb : 0<b) (hc : b.Coprime q) :
    fiber (ap x y r) y b = ap (x/b) (y/b) ((ZMod.unitOfCoprime b hc)⁻¹*r) := by
  ext d
  simp only [fiber,ap,mem_filter,mem_Ioc,Nat.cast_mul,Units.val_mul]
  rw [Nat.div_lt_iff_lt_mul hb, Nat.le_div_iff_mul_le hb, mul_comm d b]
  rw [Units.eq_inv_mul_iff_mul_eq, ZMod.coe_unitOfCoprime]
  constructor
  · tauto
  · intro ⟨⟨hpos,htop⟩,hh⟩
    refine ⟨⟨?_,?_⟩, ⟨hpos,htop⟩,hh⟩
    · by_contra! hz; simp_all
    · exact (Nat.le_mul_of_pos_left d hb).trans htop

theorem fiber_nonunit {q x y b : ℕ} (r : (ZMod q)ˣ) (hbad : ¬b.Coprime q) :
    fiber (ap x y r) y b = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro d hd
  have hh := (mem_filter.mp ((mem_filter.mp hd).2)).2
  change ((b*d:ℕ):ZMod q)=r at hh; rw [Nat.cast_mul] at hh
  exact hbad <| (ZMod.isUnit_iff_coprime ..).1 <| isUnit_of_mul_isUnit_left (hh ▸ r.isUnit)

/-- Open a divisor sum on an arbitrary positive window into cofactor fibers. -/
theorem sum_anti {z : Finset ℕ} {Y : ℕ} (hz : z ⊆ Ioc 0 Y) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ z, ∑ ab ∈ n.divisorsAntidiagonal, f ab.1 ab.2 =
      ∑ b ∈ Ioc 0 Y, ∑ t ∈ fiber z Y b, f b t := by
  classical
  trans ∑ n ∈ z, ∑ ab ∈ Ioc 0 Y ×ˢ Ioc 0 Y with ab.1*ab.2=n, f ab.1 ab.2
  · apply sum_congr rfl; intro n hn
    have hp := mem_Ioc.mp (hz hn)
    rw [divisorsAntidiagonal_eq_prod_filter_of_le hp.1.ne' hp.2]
  simp_rw [sum_filter]
  rw [sum_comm, sum_product]
  apply sum_congr rfl; intro b _
  simp only [fiber, sum_filter, sum_ite_eq]

private lemma flip_cut {z : Finset ℕ} (Y B : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ b ∈ Ioc 0 Y with ¬ b≤B, ∑ t ∈ fiber z Y b, f b t =
      ∑ t ∈ Ioc 0 Y, ∑ b ∈ fiber z Y t with ¬b≤B, f b t := by
  classical
  simp_rw [fiber,sum_filter,ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl; intro t _; apply sum_congr rfl; intro b _
  rw [mul_comm t b]
  split_ifs <;> rfl

private lemma inverse_harmonic (B : ℕ) : ∑ b ∈ Ioc 0 B, (b:ℝ)⁻¹ ≤ 1 + Real.log B := by
  rw [show Ioc 0 B = Icc 1 B by ext n; simp; omega]
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log B

private lemma comp_one {S : Set ℕ} {n : ℕ} (hn : n ≠ 0) (h : All Sᶜ n) : comp S n = 1 := by
  simp [comp,cut_apply,h, natCoe_apply,zeta_apply_ne hn]
private lemma comp_zero {S : Set ℕ} {n : ℕ} (h : ¬All Sᶜ n) : comp S n = 0 := by simp [comp,cut_apply,h]

private lemma mu_anti (S : Set ℕ) (n : ℕ) : mu S n =
    ∑ bt ∈ n.divisorsAntidiagonal, comp S bt.1 * ((μ bt.2 : ℤ):ℝ) := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => (f n:ℝ)) (convolution S)
  rw [mul_comm, mul_apply] at h
  simpa only [mu, comp, Int.cast_sum, Int.cast_mul] using h.symm

/-- Direct sparse-support alternative when `Sᶜ` contains many small test primes. -/
theorem direct (S : Set ℕ) {q x y : ℕ} (r : (ZMod q)ˣ) :
    |∑ n ∈ ap x y r, mu S n| ≤ ((ap x y r).filter (All S)).card := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [← sum_filter_add_sum_filter_not (ap x y r) (All S)]
  calc
    _ ≤ (∑ _n ∈ (ap x y r).filter (All S), (1:ℝ)) + ∑ n ∈ (ap x y r).filter (fun n => ¬All S n), (0:ℝ) := by
      apply _root_.add_le_add
      · exact sum_le_sum fun _ _ => abs_mu_le_one ..
      · apply sum_le_sum; intro n hn; simp [mu_neq (mem_filter.mp hn).2]
    _ = _ := by simp

/-- The two ranges of the restricted Möbius convolution in an actual unit
progression `(x,y]`. Small complementary-smooth `b` use signed full Möbius
bounds; large `b` are estimated after the hyperbola switch by positive sieves.
The constants `A,C` can incorporate interval length, modulus and desired savings. -/
theorem transfer (S : Set ℕ) {q x y B T : ℕ} (r : (ZMod q)ˣ) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hsplit : y < (B+1)*(T+1))
    (small : ∀ b ∈ Ioc 0 B, ∀ u : (ZMod q)ˣ,
      |∑ t ∈ ap (x/b) (y/b) u, ((μ t:ℤ):ℝ)| ≤ A/b)
    (rough : ∀ t ∈ Ioc 0 T, ∀ u : (ZMod q)ˣ,
      (((ap (x/t) (y/t) u).filter (All Sᶜ)).card : ℝ) ≤ C/t) :
    |∑ n ∈ ap x y r, mu S n| ≤ A*(1+Real.log B) + C*(1+Real.log T) := by
  classical
  let z := ap x y r
  let f (b t : ℕ) := comp S b * ((μ t:ℤ):ℝ)
  have ho : ∑ n ∈ z, mu S n = ∑ b ∈ Ioc 0 y, ∑ t ∈ fiber z y b, f b t := by
    simp_rw [mu_anti]; exact sum_anti (ap_pos (x:=x) (y:=y) r) f
  change |∑ n ∈ z, mu S n| ≤ _
  rw [ho, ← sum_filter_add_sum_filter_not (Ioc 0 y) (fun b => b≤B), flip_cut]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ∑ b ∈ (Ioc 0 y).filter (fun b => b≤B), |∑ t ∈ fiber z y b, f b t| := abs_sum_le_sum_abs ..
      _ ≤ ∑ b ∈ (Ioc 0 y).filter (fun b => b≤B), A*(b:ℝ)⁻¹ := by
        apply sum_le_sum; intro b hb
        obtain ⟨hy,hbB⟩ := mem_filter.mp hb; obtain ⟨hpos,_⟩ := mem_Ioc.mp hy
        by_cases hc : b.Coprime q
        · dsimp only [z,f]; rw [fiber_eq r hpos hc, ← mul_sum]
          by_cases ha : All Sᶜ b
          · rw [comp_one hpos.ne' ha, one_mul, ← div_eq_mul_inv]; exact small b (mem_Ioc.mpr ⟨hpos,hbB⟩) _
          · rw [comp_zero ha, zero_mul, abs_zero]; positivity
        · dsimp only [z]; rw [fiber_nonunit r hc, sum_empty, abs_zero]; positivity
      _ ≤ ∑ b ∈ Ioc 0 B, A*(b:ℝ)⁻¹ := by
        exact sum_le_sum_of_subset_of_nonneg (fun b hb => mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hb).1).1,(mem_filter.mp hb).2⟩) fun _ _ _ => by positivity
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (inverse_harmonic B) hA
  · calc
      _ ≤ ∑ t ∈ Ioc 0 y, |∑ b ∈ (fiber z y t).filter (fun b => ¬ b≤B), f b t| := abs_sum_le_sum_abs ..
      _ ≤ ∑ t ∈ Ioc 0 y with t≤T, C*(t:ℝ)⁻¹ := by
        rw [sum_filter]; apply sum_le_sum; intro t ht
        obtain ⟨hpos,_⟩ := mem_Ioc.mp ht
        by_cases hT : t≤T
        · rw [if_pos hT]
          by_cases hc : t.Coprime q
          · dsimp only [z]; rw [fiber_eq r hpos hc]
            refine (abs_sum_le_sum_abs ..).trans ?_
            simp only [f, abs_mul, ← sum_mul]
            let row := ap (x/t) (y/t) ((ZMod.unitOfCoprime t hc)⁻¹*r)
            have hcount : ∑ b ∈ row with ¬ b≤B, |comp S b| ≤ ((row.filter (All Sᶜ)).card : ℝ) := by
              rw [show ((row.filter (All Sᶜ)).card : ℝ) = (∑ _b ∈ row.filter (All Sᶜ), (1:ℝ)) by simp, sum_filter, sum_filter]
              apply sum_le_sum; intro b hb
              have hv := (mem_Ioc.mp (ap_pos _ hb)).1
              by_cases hs : All Sᶜ b
              · rw [if_pos hs]; by_cases hsmall : b≤B <;> simp [hsmall, comp_one hv.ne' hs]
              · simp [hs, comp_zero hs]
            refine (mul_le_mul hcount (show |((μ t:ℤ):ℝ)|≤1 by exact_mod_cast abs_moebius_le_one (n:=t))
              (abs_nonneg _) (Nat.cast_nonneg _)).trans ?_
            rw [mul_one, ← div_eq_mul_inv]; exact rough t (mem_Ioc.mpr ⟨hpos,hT⟩) _
          · dsimp only [z]; rw [fiber_nonunit r hc]; simp; positivity
        · rw [if_neg hT]
          have hf : (fiber z y t).filter (fun b => ¬ b≤B) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr; intro b hb
            obtain ⟨hb,hgt⟩ := mem_filter.mp hb
            have hu := (mem_Ioc.mp (ap_pos r (mem_filter.mp hb).2)).2
            have := Nat.mul_le_mul (show T+1≤t by omega) (show B+1≤b by omega)
            grind
          rw [hf, sum_empty, abs_zero]
      _ ≤ ∑ t ∈ Ioc 0 T, C*(t:ℝ)⁻¹ := by
        exact sum_le_sum_of_subset_of_nonneg (fun t ht => mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩) fun _ _ _ => by positivity
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (inverse_harmonic T) hC

private lemma phi_sq (n : ℕ) : n ≤ (if 2 ∣ n then 2 else 1) * n.totient^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p e hp he =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [totient_prime_pow_succ hp, pow_succ, mul_pow]
    have ha : 1 ≤ p^k := Nat.one_le_pow _ _ hp.pos
    have hA : p^k ≤ (p^k)^2 := by nlinarith
    by_cases h2 : p=2
    · subst p
      simp [dvd_mul_left]; nlinarith only [hA]
    · have h3 : 3 ≤ p := by have := hp.two_le; omega
      have hdiff : p-1+1=p := by omega
      have hpn : p ≤ (p-1)^2 := by nlinarith [show 2≤p-1 by omega]
      exact (Nat.mul_le_mul hA hpn).trans (by split_ifs <;> omega)
  | coprime a b _ _ hc ha hb =>
    simp only [totient_mul hc, mul_pow, prime_two.dvd_mul]
    have hbad : ¬(2∣a ∧ 2∣b) := fun h => Nat.not_coprime_of_dvd_of_dvd one_lt_two h.1 h.2 hc
    by_cases h : 2 ∣ a
    · have h' : ¬2 ∣ b := fun hp => hbad ⟨h,hp⟩
      simp only [h, h', if_pos, if_false, true_or, one_mul] at ha hb ⊢
      nlinarith only [Nat.mul_le_mul ha hb]
    · by_cases h' : 2 ∣ b
      · simp only [h, h', if_pos, if_false, or_true, one_mul] at ha hb ⊢
        nlinarith only [Nat.mul_le_mul ha hb]
      · simp only [h, h', if_false, or_false, one_mul] at ha hb ⊢
        exact Nat.mul_le_mul ha hb

theorem sqrt_le_two_phi (n : ℕ) : Real.sqrt n ≤ 2*(n.totient:ℝ) := by
  have h : n ≤ 2*n.totient^2 := (phi_sq n).trans (by split_ifs <;> omega)
  have h' : (n:ℝ) ≤ 2*(n.totient:ℝ)^2 := by exact_mod_cast h
  rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith [sq_nonneg (n.totient:ℝ)]⟩

private theorem shifted_cap (S : Set ℕ) {q x y : ℕ} (u : (ZMod q)ˣ) :
    |∑ n ∈ ap x y u, mu S n| ≤ y := by
  calc
    _ ≤ ∑ n ∈ ap x y u, |mu S n| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _n ∈ ap x y u, (1:ℝ) := sum_le_sum fun n _ => abs_mu_le_one S n
    _ ≤ ∑ _n ∈ Ioc 0 y, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (ap_pos u) fun _ _ _ => zero_le_one
    _ = _ := by simp

/-- Restore `n/φ(n)` using only the scaled unweighted unit progression estimates
through the small cutoff `D`. Taking `D` a sufficiently large fixed power of
`log y` makes the explicit tail negligible, losing only `O(log log y)` in front. -/
theorem weighted_transfer (S : Set ℕ) {q x y D : ℕ} (r : (ZMod q)ˣ) (hD : 0<D) {A : ℝ} (hA : 0 ≤ A)
    (small : ∀ d ∈ Ioc 0 D, ∀ u : (ZMod q)ˣ, |∑ t ∈ ap (x/d) (y/d) u, mu (S \ (d.primeFactors : Set ℕ)) t| ≤ A/d) :
    |∑ n ∈ ap x y r, mu S n * ((n:ℝ)/n.totient)| ≤
      A*(1+Real.log D) + (2*y/Real.sqrt D)*(1+Real.log y) := by
  classical
  let z := ap x y r
  let f (d : ℕ) := |mu S d| / (d.totient:ℝ)
  let T (d : ℕ) := |∑ t ∈ fiber z y d, mu (S \ (d.primeFactors : Set ℕ)) t|
  have ho : |∑ n ∈ z, mu S n*((n:ℝ)/n.totient)| ≤ ∑ d ∈ Ioc 0 y, f d * T d := by
    simp_rw [weighted_identity]
    rw [sum_anti (ap_pos (x:=x) (y:=y) r) (fun d t => (mu S d/d.totient) * mu (S \ (d.primeFactors : Set ℕ)) t)]
    simp_rw [← mul_sum]
    refine (abs_sum_le_sum_abs ..).trans ?_
    simp only [abs_mul, abs_div, Nat.abs_cast]; exact le_rfl
  change |∑ n ∈ z, mu S n*((n:ℝ)/n.totient)| ≤ _
  refine ho.trans ?_
  rw [← sum_filter_add_sum_filter_not (Ioc 0 y) (fun d => d≤D)]
  apply _root_.add_le_add
  · calc
      _ ≤ ∑ d ∈ (Ioc 0 y).filter (fun d => d≤D), A*(d:ℝ)⁻¹ := by
        apply sum_le_sum; intro d hd
        obtain ⟨hy,hD'⟩ := mem_filter.mp hd; have hpos := (mem_Ioc.mp hy).1
        have hphi : 1 ≤ (d.totient:ℝ) := by exact_mod_cast totient_pos.mpr hpos
        have hf : f d ≤ 1 := by
          dsimp only [f]; exact (div_le_one (by linarith)).mpr <| (abs_mu_le_one ..).trans hphi
        dsimp only [T,z]; by_cases hc : d.Coprime q
        · rw [fiber_eq r hpos hc, ← div_eq_mul_inv]
          exact (mul_le_mul hf (small d (mem_Ioc.mpr ⟨hpos,hD'⟩) _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [fiber_nonunit r hc,sum_empty,abs_zero,mul_zero]; positivity
      _ ≤ ∑ d ∈ Ioc 0 D, A*(d:ℝ)⁻¹ := by
        exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩) fun _ _ _ => by positivity
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (inverse_harmonic D) hA
  · calc
      _ ≤ ∑ d ∈ (Ioc 0 y).filter (fun d => ¬d≤D), (2*y/Real.sqrt D)*(d:ℝ)⁻¹ := by
        apply sum_le_sum; intro d hd
        obtain ⟨hy,hD'⟩ := mem_filter.mp hd; have hpos := (mem_Ioc.mp hy).1
        have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
        have hphi : 0 < (d.totient:ℝ) := by exact_mod_cast totient_pos.mpr hpos
        have hf : f d ≤ 2 / Real.sqrt D := by
          dsimp only [f]; rw [div_le_div_iff₀ hphi hsqrt]
          calc
            _ ≤ 1*Real.sqrt D := mul_le_mul_of_nonneg_right (abs_mu_le_one ..) hsqrt.le
            _ ≤ _ := by rw [one_mul]; exact (Real.sqrt_le_sqrt (by exact_mod_cast (Nat.lt_of_not_ge hD').le)).trans (sqrt_le_two_phi d)
        dsimp only [T,z]; by_cases hc : d.Coprime q
        · rw [fiber_eq r hpos hc]
          have hh : _ ≤ (y:ℝ)/d := (shifted_cap (S \ (d.primeFactors : Set ℕ)) (x := x/d) (y := y/d) ((ZMod.unitOfCoprime d hc)⁻¹*r)).trans Nat.cast_div_le
          refine (mul_le_mul hf hh (abs_nonneg _) (by positivity)).trans_eq ?_
          ring
        · rw [fiber_nonunit r hc, sum_empty, abs_zero, mul_zero]; positivity
      _ ≤ ∑ d ∈ Ioc 0 y, (2*y/Real.sqrt D)*(d:ℝ)⁻¹ := by
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (inverse_harmonic y) (by positivity)

end Erdos970.Restrict30
