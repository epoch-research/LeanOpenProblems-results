import Submission.Kernel
import Submission.Valuation
import Submission.SignedKernel

/-!
# Polynomial bound for smooth pair sums

Logarithmic prime factorization and rational valuations instantiate the signed
ultrametric kernel bound. A positive integer set has at most `16 * r ^ 3`
elements, where `r` is the number of primes dividing its distinct pair sums.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Erdos126Aux
open PolynomialValuationAudit PolynomialBoundAudit

lemma log_factorization_sum (S : Finset ℕ) (n : ℕ)
    (hs : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (Finsupp.sum_of_support_subset n.factorization hs
    (fun p t => (t : ℝ) * Real.log p) (by simp)).symm

lemma log_factorization_sum_le (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  rw [← log_factorization_sum (S ∪ n.primeFactors) n Finset.subset_union_right]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p _ _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

lemma log_padic_sum (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (n : ℕ)
    (hs : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (padicValNat p n : ℝ) * Real.log p = Real.log n := by
  convert log_factorization_sum S n hs using 1
  apply Finset.sum_congr rfl
  intro p h
  rw [Nat.factorization_def n (hp p h)]

lemma log_padic_sum_le (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (n : ℕ) :
    ∑ p ∈ S, (padicValNat p n : ℝ) * Real.log p ≤ Real.log n := by
  convert log_factorization_sum_le S n using 1
  apply Finset.sum_congr rfl
  intro p h
  rw [Nat.factorization_def n (hp p h)]

lemma small_num_lt_den (q : ℚ) (hq : |q| < 1) : q.num.natAbs < q.den := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [← q.num_div_den, abs_div, abs_of_pos hd, div_lt_one hd] at hq
  have h : (|q.num| : ℤ) < (q.den : ℤ) := by exact_mod_cast hq
  exact_mod_cast (show (q.num.natAbs : ℤ) < (q.den : ℤ) by
    simpa only [Int.natCast_natAbs] using h)

lemma padic_den_le_abs (p : ℕ) (hp : p.Prime) (q : ℚ) :
    (padicValNat p q.den : ℤ) ≤ |padicValRat p q| := by
  by_cases hd : p ∣ q.den
  · have hn : ¬ p ∣ q.num.natAbs := by
      intro hn
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes q.reduced hn hd)
    simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hn]
  · simp [padicValNat.eq_zero_of_not_dvd hd, abs_nonneg]

lemma padic_abs_log_le (p : ℕ) (hp : p.Prime) (q : ℚ)
    (hq : |q| < 1) :
    (|padicValRat p q| : ℝ) * Real.log p ≤ Real.log q.den := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have hn0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)
  have hnd : (q.num.natAbs : ℝ) ≤ (q.den : ℝ) := by
    exact_mod_cast (small_num_lt_den q hq).le
  have hnl : Real.log q.num.natAbs ≤ Real.log q.den :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hnd
  have hn := (log_padic_sum_le {p} (by simpa using hp) q.num.natAbs).trans hnl
  have hd := log_padic_sum_le {p} (by simpa using hp) q.den
  simp only [Finset.sum_singleton] at hn hd
  have hpn : 0 ≤ (padicValNat p q.num.natAbs : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hpd : 0 ≤ (padicValNat p q.den : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  calc
    _ = |(padicValRat p q : ℝ) * Real.log p| := by
      rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)]
    _ ≤ _ := by
      rw [abs_le]
      simp only [padicValRat, padicValInt, Int.cast_sub, Int.cast_natCast]
      constructor <;> nlinarith

lemma padic_log_sum_nonpos (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (q : ℚ) (hq : |q| < 1) (hden : q.den.primeFactors ⊆ S) :
    ∑ p ∈ S, (padicValRat p q : ℝ) * Real.log p ≤ 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have hn0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)
  have hnd : (q.num.natAbs : ℝ) ≤ (q.den : ℝ) := by
    exact_mod_cast (small_num_lt_den q hq).le
  have hnl : Real.log q.num.natAbs ≤ Real.log q.den :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hnd
  calc
    _ = (∑ p ∈ S, (padicValNat p q.num.natAbs : ℝ) * Real.log p) -
        ∑ p ∈ S, (padicValNat p q.den : ℝ) * Real.log p := by
      simp [padicValRat, padicValInt, sub_mul, Finset.sum_sub_distrib]
    _ ≤ 0 := by
      rw [log_padic_sum S hp q.den hden]
      linarith [log_padic_sum_le S hp q.num.natAbs]

lemma log_den_le_padic_abs_sum (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (q : ℚ) (hden : q.den.primeFactors ⊆ S) :
    Real.log q.den ≤ ∑ p ∈ S, (|padicValRat p q| : ℝ) * Real.log p := by
  rw [← log_padic_sum S hp q.den hden]
  apply Finset.sum_le_sum
  intro p h
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  have hc := (Int.cast_le (R := ℝ)).mpr (padic_den_le_abs p (hp p h) q)
  simpa only [Int.cast_natCast, Int.cast_abs] using hc

lemma rho_self (a : ℚ) : rho a a = 0 := by simp [rho]

lemma rho_swap (a b : ℚ) : rho b a = -rho a b := by
  unfold rho
  rw [add_comm a b, ← neg_div, neg_sub]

lemma rho_ne_zero {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    rho a b ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hab.symm) (ne_of_gt (add_pos hb ha))

lemma rho_signed_triangle (p : ℕ) (hp : p.Prime) {x a b : ℚ}
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hva : padicValRat p (rho x a) ≠ 0) (hvb : padicValRat p (rho x b) ≠ 0) :
    min |padicValRat p (rho x a)| |padicValRat p (rho x b)| ≤
        |padicValRat p (rho a b)| ∧
      (0 < padicValRat p (rho a b) ↔
        (0 < padicValRat p (rho x a) ↔ 0 < padicValRat p (rho x b))) := by
  let : Fact p.Prime := ⟨hp⟩
  have he := rho_subtraction hx ha hb
  have hn : rho x b - rho x a ≠ 0 := by
    intro h
    have hz : rho a b = 0 := by rw [he, h, zero_div]
    exact rho_ne_zero ha hb hab hz
  have hd : 1 - rho x a * rho x b ≠ 0 := by
    intro h
    have hz : rho a b = 0 := by rw [he, h, div_zero]
    exact rho_ne_zero ha hb hab hz
  rw [he]
  exact hyperbolic_valuation (rho_ne_zero hx ha hxa) (rho_ne_zero hx hb hxb)
    hn hd hva hvb


noncomputable def localHeight {V : Type*} [Fintype V] (a : V → ℚ) (p : ℕ) : ℕ :=
  Finset.univ.sup fun ij : V × V => (padicValRat p (rho (a ij.1) (a ij.2))).natAbs

noncomputable def localKernel {V : Type*} [Fintype V] (a : V → ℚ) (p : ℕ)
    (i j : V) : ℤ := by
  classical
  exact if i = j then (localHeight a p : ℤ) else padicValRat p (rho (a i) (a j))

lemma localKernel_diag {V : Type*} [Fintype V] (a : V → ℚ) (p : ℕ) (i : V) :
    localKernel a p i i = (localHeight a p : ℤ) := by
  classical
  simp [localKernel]

lemma localKernel_off {V : Type*} [Fintype V] (a : V → ℚ) (p : ℕ)
    {i j : V} (hij : i ≠ j) :
    localKernel a p i j = padicValRat p (rho (a i) (a j)) := by
  classical
  simp [localKernel, hij]

lemma localKernel_symm {V : Type*} [Fintype V] (a : V → ℚ) (p : ℕ) (i j : V) :
    localKernel a p i j = localKernel a p j i := by
  classical
  by_cases hij : i = j
  · subst j; rfl
  rw [localKernel_off a p hij, localKernel_off a p (Ne.symm hij), rho_swap, padicValRat.neg]

lemma localKernel_bound {V : Type*} [Fintype V] (a : V → ℚ) (p : ℕ) (i j : V) :
    |localKernel a p i j| ≤ (localHeight a p : ℤ) := by
  classical
  by_cases hij : i = j
  · subst j; simp [localKernel_diag]
  rw [localKernel_off a p hij]
  have hh : (padicValRat p (rho (a i) (a j))).natAbs ≤ localHeight a p :=
    by
      exact Finset.le_sup (f := fun ij : V × V =>
        (padicValRat p (rho (a ij.1) (a ij.2))).natAbs) (Finset.mem_univ (i,j))
  have hc := (Nat.cast_le (α := ℤ)).mpr hh
  simpa only [Int.natCast_natAbs] using hc

lemma localKernel_triangle {V : Type*} [Fintype V] (a : V → ℚ)
    (ha : ∀ i, 0 < a i) (hinj : Function.Injective a) (p : ℕ) (hp : p.Prime)
    (x i j : V) (hi : localKernel a p x i ≠ 0) (hj : localKernel a p x j ≠ 0) :
    min |localKernel a p x i| |localKernel a p x j| ≤ |localKernel a p i j| ∧
      (0 < localKernel a p i j ↔
        (0 < localKernel a p x i ↔ 0 < localKernel a p x j)) := by
  by_cases hxi : x = i
  · subst i
    have hh : 0 < (localHeight a p : ℤ) := by
      rw [localKernel_diag] at hi
      omega
    rw [localKernel_diag]
    exact ⟨min_le_right _ _, by simp only [hh, true_iff, iff_self]⟩
  by_cases hxj : x = j
  · subst j
    have hh : 0 < (localHeight a p : ℤ) := by
      rw [localKernel_diag] at hj
      omega
    rw [localKernel_diag, localKernel_symm a p i x]
    exact ⟨min_le_left _ _, by simp only [hh, iff_true, iff_self]⟩
  by_cases hij : i = j
  · subst j
    have hb := localKernel_bound a p x i
    have hh : 0 < (localHeight a p : ℤ) := (abs_pos.mpr hi).trans_le hb
    rw [localKernel_diag, abs_of_pos hh, min_self]
    exact ⟨hb, by simp only [hh, iff_self]⟩
  rw [localKernel_off a p hxi] at hi
  rw [localKernel_off a p hxj] at hj
  rw [localKernel_off a p hxi, localKernel_off a p hxj, localKernel_off a p hij]
  exact rho_signed_triangle p hp (ha x) (ha i) (ha j)
    (hinj.ne hxi) (hinj.ne hxj) (hinj.ne hij) hi hj

lemma localKernel_abs_triangle {V : Type*} [Fintype V] (a : V → ℚ)
    (ha : ∀ i, 0 < a i) (hinj : Function.Injective a) (p : ℕ) (hp : p.Prime)
    (x i j : V) :
    min |localKernel a p x i| |localKernel a p x j| ≤ |localKernel a p i j| := by
  by_cases hi : localKernel a p x i = 0
  · simp [hi, abs_nonneg]
  by_cases hj : localKernel a p x j = 0
  · simp [hj, abs_nonneg]
  exact (localKernel_triangle a ha hinj p hp x i j hi hj).1

lemma weighted_energy {V : Type*} [Fintype V] (K : V → V → ℝ) (w : ℝ) (u : V → ℝ) :
    energy (fun i j => K i j * w) u = energy K u * w := by
  simp only [energy, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


lemma rho_den_symm (a b : ℚ) : (rho a b).den = (rho b a).den := by
  rw [rho_swap b a, Rat.den_neg_eq_den]

/-- The arithmetic instantiation, with an arbitrary finite prime support for denominators. -/
theorem rational_card_bound {V : Type*} [Fintype V]
    (a : V → ℚ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (hcard : 2 ≤ Fintype.card V) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ i j, (rho (a i) (a j)).den.primeFactors ⊆ S) :
    Fintype.card V ≤ 16 * S.card ^ 3 := by
  classical
  obtain ⟨x₀, y₀, hxy₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hne : (Finset.univ : Finset (V × V)).Nonempty := ⟨(x₀,y₀), Finset.mem_univ _⟩
  let L : V → V → ℝ := fun i j => Real.log (rho (a i) (a j)).den
  have hLpos : 0 < L x₀ y₀ := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2)
      (small_rat_den_ge_two _ (rho_abs_lt_one (ha x₀) (ha y₀))
        (rho_ne_zero (ha x₀) (ha y₀) (hinj.ne hxy₀))))
  obtain ⟨xy, _, hmaximum⟩ := Finset.exists_max_image Finset.univ
    (fun ij : V × V => L ij.1 ij.2) hne
  let H := L xy.1 xy.2
  have hmax (i j : V) : L i j ≤ H := hmaximum (i,j) (Finset.mem_univ _)
  have hH : 0 < H := hLpos.trans_le (hmax x₀ y₀)
  have hxy : xy.1 ≠ xy.2 := by
    intro heq
    have hz : H = 0 := by simp [H, L, heq, rho_self]
    linarith
  have hS : S.Nonempty := by
    by_contra h
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hlog := log_padic_sum S hp (rho (a x₀) (a y₀)).den (hsupport x₀ y₀)
    rw [he, Finset.sum_empty] at hlog
    change 0 = L x₀ y₀ at hlog
    linarith
  have hs : 0 < Fintype.card S := by simpa using Finset.card_pos.mpr hS
  have hdata (p : S) := signed_ultrametric_data (localKernel a p) (localHeight a p)
    (localKernel_symm a p) (localKernel_diag a p) (localKernel_bound a p)
    (localKernel_triangle a ha hinj p (hp p p.2))
  choose d hd hsign hpsd using hdata
  let K : S → V → V → ℝ := fun p i j =>
    (|localKernel a p i j| : ℝ) * Real.log (p : ℕ)
  let W : ℝ := ∑ p : S, (localHeight a p : ℝ) * Real.log (p : ℕ)
  have hlogp (p : S) : 0 ≤ Real.log (p : ℕ) := Real.log_natCast_nonneg _
  have hK (p : S) (i j : V) : 0 ≤ K p i j :=
    mul_nonneg (abs_nonneg _) (hlogp p)
  have hentry (p : S) (i j : V) :
      signed (d p) (K p) i j = (localKernel a p i j : ℝ) * Real.log (p : ℕ) := by
    dsimp only [signed, K]
    rw [← mul_assoc, ← hsign p i j]
  have hW : 0 ≤ W := Finset.sum_nonneg fun p _ =>
    mul_nonneg (Nat.cast_nonneg _) (hlogp p)
  have henergy (p : S) (u : V → ℝ) : 0 ≤ energy (signed (d p) (K p)) u := by
    rw [energy_signed]
    dsimp only [K]
    rw [weighted_energy]
    exact mul_nonneg (hpsd p _) (hlogp p)
  have hdiag (i : V) : total d K i i = W := by
    simp only [total, hentry, localKernel_diag, Int.cast_natCast, W]
  have sum_coe (f : ℕ → ℝ) : (∑ p : S, f p) = ∑ p ∈ S, f p :=
    (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm
  have hoff (i j : V) (hij : i ≠ j) : total d K i j ≤ 0 := by
    calc
      total d K i j = ∑ p : S,
          (padicValRat p (rho (a i) (a j)) : ℝ) * Real.log (p : ℕ) := by
        unfold total
        apply Finset.sum_congr rfl
        intro p _
        rw [hentry, localKernel_off a p hij]
      _ = ∑ p ∈ S, (padicValRat p (rho (a i) (a j)) : ℝ) * Real.log p :=
        sum_coe (fun p => (padicValRat p (rho (a i) (a j)) : ℝ) * Real.log p)
      _ ≤ 0 := padic_log_sum_nonpos S hp _ (rho_abs_lt_one (ha i) (ha j)) (hsupport i j)
  have hheight (p : S) : (localHeight a p : ℝ) * Real.log (p : ℕ) ≤ H := by
    obtain ⟨ij, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun ij : V × V => (padicValRat p (rho (a ij.1) (a ij.2))).natAbs)
    change localHeight a p = _ at he
    rw [he]
    have hb := (padic_abs_log_le p (hp p p.2) _
      (rho_abs_lt_one (ha ij.1) (ha ij.2))).trans (hmax ij.1 ij.2)
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hb
  have hbudget : W ≤ (Fintype.card S : ℝ) * H := by
    calc
      W ≤ ∑ _p : S, H := Finset.sum_le_sum fun p _ => hheight p
      _ = _ := by simp
  have htrans (p : S) (x i j : V) : min (K p x i) (K p x j) ≤ K p i j := by
    dsimp only [K]
    rw [← min_mul_of_nonneg _ _ (hlogp p)]
    apply mul_le_mul_of_nonneg_right _ (hlogp p)
    have hc := (Int.cast_le (R := ℝ)).mpr
      (localKernel_abs_triangle a ha hinj p (hp p p.2) x i j)
    simpa only [Int.cast_min, Int.cast_abs] using hc
  have hdom (i j : V) : L i j ≤ ∑ p : S, K p i j := by
    by_cases hij : i = j
    · subst j
      have hz : L i i = 0 := by simp [L, rho_self]
      rw [hz]
      exact Finset.sum_nonneg fun p _ => hK p i i
    · calc
        L i j ≤ ∑ p ∈ S, (|padicValRat p (rho (a i) (a j))| : ℝ) * Real.log p :=
          log_den_le_padic_abs_sum S hp _ (hsupport i j)
        _ = ∑ p : S, K p i j := by
          rw [← sum_coe]
          apply Finset.sum_congr rfl
          intro p _
          dsimp only [K]
          rw [localKernel_off a p hij]
  have htri (z : V) : L xy.1 xy.2 ≤ 2 * (L xy.1 z + L xy.2 z) := by
    have ht := rho_log_den_quasitriangle (ha z) (ha xy.1) (ha xy.2) (hinj.ne hxy)
    simpa only [L, rho_den_symm (a z) (a xy.1), rho_den_symm (a z) (a xy.2)] using ht
  simpa only [Fintype.card_coe] using signed_laminar_cubic d K L W H hs hH hW hd
    henergy hdiag hoff hbudget htrans hdom xy.1 xy.2 rfl htri

lemma rho_nat_den_dvd (a b : ℕ) : (rho (a : ℚ) (b : ℚ)).den ∣ a + b := by
  have he : rho (a : ℚ) (b : ℚ) = Rat.divInt ((b : ℤ) - a) ((b : ℤ) + a) := by
    simp [rho, Rat.divInt_eq_div]
  have hd := Rat.den_dvd ((b : ℤ) - a) ((b : ℤ) + a)
  rw [← he] at hd
  have hc : (rho (a : ℚ) (b : ℚ)).den ∣ b + a := by exact_mod_cast hd
  simpa only [Nat.add_comm b a] using hc

/-- A positive smooth-sum clique has at most sixteen times the cube of its prime support. -/
theorem positive_card_bound (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hcard : 2 ≤ A.card) :
    A.card ≤ 16 * (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card ^ 3 := by
  classical
  let N : ℕ := ∏ ab ∈ A.offDiag, (ab.1 + ab.2)
  have hN : N ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ab hab
    obtain ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp hab
    exact ne_of_gt (add_pos (hpos ab.1 ha) (hpos ab.2 hb))
  let a : A → ℚ := fun i => (i.val : ℚ)
  have ha (i : A) : 0 < a i := by
    dsimp only [a]
    exact_mod_cast hpos i i.2
  have hinj : Function.Injective a := by
    intro i j hij
    apply Subtype.ext
    dsimp only [a] at hij
    exact_mod_cast hij
  have hsupp (i j : A) : (rho (a i) (a j)).den.primeFactors ⊆ N.primeFactors := by
    by_cases hij : i = j
    · subst j
      simp [rho_self]
    · have hij' : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      have hmem : (i.val, j.val) ∈ A.offDiag :=
        Finset.mem_offDiag.mpr ⟨i.2, j.2, hij'⟩
      apply Nat.primeFactors_mono _ hN
      exact (rho_nat_den_dvd i.val j.val).trans
        (Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2) hmem)
  have hc : 2 ≤ Fintype.card A := by simpa only [Fintype.card_coe] using hcard
  simpa only [Fintype.card_coe, N] using
    rational_card_bound a ha hinj hc N.primeFactors
      (fun _ hp => Nat.prime_of_mem_primeFactors hp) hsupp

end Erdos126Aux
