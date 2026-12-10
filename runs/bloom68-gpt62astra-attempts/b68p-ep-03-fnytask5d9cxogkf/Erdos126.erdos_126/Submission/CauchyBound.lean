import Mathlib

/-!
# A cubic bound for sets with prime-restricted pairwise sums

Write `S` for the primes dividing the off-diagonal sums and `k` for its cardinality.
For positive elements `x, y` use the rational label `t x y = (x-y)/(x+y)`. Its reduced
positive denominator divides `x+y`. If `M` is the largest label denominator, all label
denominators divide a single `Q ≤ M^k` (`dvd_common`, `common_le`).

Take anchors `a, b` attaining `M`. The composition identity `t_comp` implies that each
`x` has an anchor `c ∈ {a, b}` whose label denominator `d` satisfies `M ≤ d^3`. Assign
`x` to this `c` and a prime `p ∈ S` with `d ≤ (p^v_p(d))^k`.

In a nonempty class of size `m`, let `w` be the minimum chosen exponent. The labels to
the anchor have valuation at most `-w`; by `val_inside`, the labels *within* the class
between distinct elements have valuation at least `w`. The matrix with entries `1 + t x y`
has determinant `D` equal to the product of `t x y` squared over unordered pairs, by the
Schur recursion `ker_step`. Thus `0 < D ≤ 1` and `v_p(D) ≥ w*m*(m-1)`. Scaling the matrix
by `Q` gives an integer determinant `Q^m * D` divisible by `p^(w*m^2)`. In particular,
`(p^w)^m ≤ Q ≤ M^k`. As `M ≤ (p^w)^(3*k)`, this gives `m ≤ 3*k^2`.

There are at most `2*k` classes. Allowing also for zero and small sets gives the estimate
`A.card ≤ 6*k^3 + 2` (`uniform_bound`).
-/

/- Rational labels for the prime-support problem. The denominator of the label is
smooth, and its large prime powers turn edges to an anchor into positive valuations
on edges inside an anchor class. -/
namespace E126Cauchy

/-- A rational in `(-1,1)` for positive arguments. -/
def t (x y : ℕ) : ℚ := ((x : ℚ) - y) / (x + y)

@[simp] theorem t_self (x : ℕ) : t x x = 0 := by simp [t]
theorem t_swap (x y : ℕ) : t y x = -t x y := by simp [t, ← neg_div, neg_sub, add_comm]
theorem t_ne {x y : ℕ} (hx : 0 < x) (h : x ≠ y) : t x y ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) (by positivity)

theorem t_abs_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : |t x y| < 1 := by
  have hx' : 0 < (x : ℚ) := by exact_mod_cast hx
  have hy' : 0 < (y : ℚ) := by exact_mod_cast hy
  rw [t, abs_div, abs_of_pos (add_pos hx' hy'), div_lt_one (add_pos hx' hy'), abs_lt]
  constructor <;> linarith

theorem den_dvd_sum (x y : ℕ) : (t x y).den ∣ x+y := by
  have h : t x y = Rat.divInt ((x:ℤ)-y) ((x+y:ℕ):ℤ) := by simp [Rat.divInt_eq_div, t]
  rw [h]
  exact_mod_cast Rat.den_dvd ((x:ℤ)-y) ((x+y:ℕ):ℤ)

theorem two_le_den {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) : 2 ≤ (t x y).den := by
  let r := t x y
  have hh := (t_abs_lt hx hy)
  have hp := r.den_pos
  by_contra! hh'
  have hd : r.den = 1 := by change r.den < 2 at hh'; omega
  have he := Rat.coe_int_num_of_den_eq_one hd
  change |r| < 1 at hh
  rw [← he, abs_lt] at hh
  have hi : (-1:ℤ)<r.num ∧ r.num<1 := by exact_mod_cast hh
  exact (Rat.num_ne_zero.mpr (t_ne hx hxy)) (by change r.num=0; omega)

/-- Composition in the coordinates based at `c`. -/
theorem t_comp {x y c : ℕ} (hx : 0<x) (hy : 0<y) (hc : 0<c) :
    t x y * (1-t x c*t y c) = t x c-t y c := by
  simp only [t]
  field_simp; ring

theorem abs_mul_t_lt {x y c : ℕ} (hx : 0<x) (hy : 0<y) (hc : 0<c) : |t x c*t y c| < 1 := by
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_right (t_abs_lt hx hc).le (abs_nonneg (t y c))
  rw [one_mul] at h
  exact h.trans_lt (t_abs_lt hy hc)

theorem den_triangle {x y c : ℕ} (hx : 0<x) (hy : 0<y) (hc : 0<c) :
    (t x y).den ≤ 2*(t x c).den*(t y c).den := by
  let r := t x c
  let s := t y c
  let d : ℤ := (r.den:ℤ)*s.den-r.num*s.num
  let u : ℤ := r.num*s.den-s.num*r.den
  have hprod : -1 < r*s ∧ r*s < 1 := abs_lt.mp (abs_mul_t_lt hx hy hc)
  have hcast : (d:ℚ) = r.den*s.den*(1-r*s) := by
    dsimp [d]; push_cast; rw [← r.den_mul_eq_num, ← s.den_mul_eq_num]; ring
  have hdp : (0:ℚ) < (d:ℚ) := by rw [hcast]; exact mul_pos (by positivity) (by linarith)
  have hrep : t x y = Rat.divInt u d := by
    rw [Rat.divInt_eq_div, eq_div_iff hdp.ne', hcast]
    calc
      _ = (t x y*(1-r*s))*(r.den*s.den) := by ring
      _ = (r-s)*(r.den*s.den) := by rw [show t x y*(1-r*s) = r-s from t_comp hx hy hc]
      _ = (u:ℚ) := by dsimp [u]; push_cast; rw [← r.den_mul_eq_num, ← s.den_mul_eq_num]; ring
  have h1 : ((t x y).den:ℤ) ≤ d := by
    apply Int.le_of_dvd (by exact_mod_cast hdp); rw [hrep]; exact Rat.den_dvd u d
  have h2 : (d:ℚ) ≤ 2*r.den*s.den := by
    rw [hcast]; nlinarith [mul_nonneg (show 0 ≤ (r.den:ℚ)*s.den by positivity) (show 0≤1+r*s by linarith)]
  have h3 : d ≤ 2*(r.den:ℤ)*s.den := by exact_mod_cast h2
  exact_mod_cast h1.trans h3

/-- The valuation is negative when the reduced denominator has positive valuation. -/
theorem val_neg_den {p : ℕ} (hp : p.Prime) (r : ℚ) (h : 0 < r.den.factorization p) :
    padicValRat p r = -(r.den.factorization p:ℤ) := by
  have hd := (hp.dvd_iff_one_le_factorization r.den_ne_zero).mpr h
  have hn : ¬p ∣ r.num.natAbs := fun hh ↦ hp.ne_one <| Nat.dvd_one.mp <|
    r.reduced.gcd_eq_one ▸ Nat.dvd_gcd hh hd
  simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hn, Nat.factorization_def _ hp]

theorem val_inside {x y c p w : ℕ} [hp : Fact p.Prime] (hx : 0<x) (hy : 0<y) (hc : 0<c)
    (hxy : x≠y) (hw : 0<w) (hr : padicValRat p (t x c) ≤ -(w:ℤ))
    (hs : padicValRat p (t y c) ≤ -(w:ℤ)) : (w:ℤ) ≤ padicValRat p (t x y) := by
  let r := t x c
  let s := t y c
  change padicValRat p r ≤ -(w:ℤ) at hr
  change padicValRat p s ≤ -(w:ℤ) at hs
  have hr0 : r ≠ 0 := by rintro h; rw [h, padicValRat.zero] at hr; omega
  have hs0 : s ≠ 0 := by rintro h; rw [h, padicValRat.zero] at hs; omega
  have hden : 1-r*s ≠ 0 := sub_ne_zero.mpr (abs_lt.mp (abs_mul_t_lt hx hy hc)).2.ne'
  have ht := t_ne hx hxy
  have hrel : t x y * (1-r*s) = r-s := t_comp hx hy hc
  have hnum : r-s ≠ 0 := hrel ▸ mul_ne_zero ht hden
  have hv : padicValRat p (-(r*s)) = padicValRat p r + padicValRat p s := by
    rw [padicValRat.neg, padicValRat.mul hr0 hs0]
  have hdenv : padicValRat p (1-r*s) = padicValRat p r + padicValRat p s := by
    rw [sub_eq_add_neg, add_comm, padicValRat.add_eq_of_lt (by simpa [add_comm, sub_eq_add_neg] using hden)
      (neg_ne_zero.mpr (mul_ne_zero hr0 hs0)) one_ne_zero (by rw [hv,padicValRat.one]; omega), hv]
  have hm := padicValRat.min_le_padicValRat_add (p:=p) (q:=r) (r:=-s) (by rwa [←sub_eq_add_neg])
  rw [padicValRat.neg, ←sub_eq_add_neg, ←hrel, padicValRat.mul ht hden, hdenv] at hm
  omega

end E126Cauchy

/- Common denominators for small positive integers with fixed prime support. -/
namespace E126Cauchy
open Finset

lemma supported_prod {S : Finset ℕ} {d : ℕ} (hd : d≠0) (hS : d.primeFactors ⊆ S) :
    d = ∏ p ∈ S, p^(d.factorization p) := by
  calc
    d = ∏ p ∈ d.primeFactors, p^(d.factorization p) := (Nat.prod_factorization_pow_eq_self hd).symm
    _ = _ := Finset.prod_subset hS fun p _ hn ↦ by
      have he : d.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        exact hn
      rw [he, pow_zero]

/-- An explicit common multiple for all `S`-supported positive integers at most `M`. -/
def common (S : Finset ℕ) (M : ℕ) : ℕ := ∏ p ∈ S, p^(Nat.log p M)

lemma common_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (M : ℕ) : 0 < common S M :=
  Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _

lemma common_le {S : Finset ℕ} {M : ℕ} (hM : M≠0) : common S M ≤ M ^ S.card := by
  simpa [common] using Finset.prod_le_prod (s:=S) (f:=fun p ↦ p^Nat.log p M) (g:=fun _ ↦ M)
    (fun _ _ ↦ Nat.zero_le _) (fun p _ ↦ Nat.pow_log_le_self p hM)

lemma dvd_common {S : Finset ℕ} {M d : ℕ} (hP : ∀ p ∈ S, p.Prime)
    (hd : d≠0) (hS : d.primeFactors ⊆ S) (hM : d≤M) : d ∣ common S M := by
  nth_rw 1 [supported_prod hd hS]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact pow_dvd_pow _ <| Nat.le_log_of_pow_le (hP p hp).one_lt <|
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.ordProj_dvd d p)).trans hM

/-- Some maximal prime-power divisor accounts for at least a `1/#S` share on a log scale. -/
lemma exists_large_power {S : Finset ℕ} {d : ℕ} (hd : 1<d) (hS : d.primeFactors ⊆ S) :
    ∃ p ∈ S, d ≤ (p^(d.factorization p))^S.card := by
  have hn : S.Nonempty := by
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d≠1 by omega)
    exact ⟨p,hS (hp.mem_primeFactors hpd (by omega))⟩
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun p ↦ p^(d.factorization p)) hn
  refine ⟨p,hp,?_⟩
  calc
    d = _ := supported_prod (by omega) hS
    _ ≤ ∏ _ ∈ S, p^d.factorization p := Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) hmax
    _ = _ := by simp

end E126Cauchy

/- A normalized Cauchy determinant. Only its one-pivot Schur recursion is needed. -/
namespace E126Cauchy
open Finset Matrix

def ker {ι : Type*} (x : ι → ℕ) : Matrix ι ι ℚ := Matrix.of fun i j ↦ 1 + t (x i) (x j)

theorem ker_step {n : ℕ} (x : Fin (n+1) → ℕ) (hx : ∀ i, 0<x i) :
    (ker x).det = (∏ i : Fin n, t (x i.castSucc) (x (Fin.last n)) ^ 2) * (ker (fun i : Fin n ↦ x i.castSucc)).det := by
  let y : Fin n → ℕ := fun i ↦ x i.castSucc
  let c := x (Fin.last n)
  let d (i : Fin n) := t (y i) c
  let b : Matrix (Fin n) (Fin 1) ℚ := fun i _ ↦ 1+t (y i) c
  let a : Matrix (Fin 1) (Fin n) ℚ := fun _ j ↦ 1+t c (y j)
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  have hl (i : Fin n) : e (Sum.inl i) = i.castSucc := rfl
  have hr (j : Fin 1) : e (Sum.inr j) = Fin.last n := by
    obtain rfl := Subsingleton.elim j 0; exact Fin.ext (Nat.add_zero n)
  have hmat : (ker x).submatrix e e = Matrix.fromBlocks (ker y) b a 1 := by
    ext i j; cases i with
    | inl i => cases j with
      | inl j => simp [Matrix.submatrix_apply, ker, y, hl]
      | inr j => simp [Matrix.submatrix_apply, ker, y, c, b, hl, hr]; rfl
    | inr i => cases j with
      | inl j => simp [Matrix.submatrix_apply, ker, y, c, a, hl, hr]; rfl
      | inr j => simp [Matrix.submatrix_apply, ker, hr, Subsingleton.elim i j]
  have hsch : ker y - b*a = Matrix.diagonal d * ker y * Matrix.diagonal d := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_one]
    change (1+t (y i) (y j)) - (1+t (y i) c)*(1+t c (y j)) =
      t (y i) c*(1+t (y i) (y j))*t (y j) c
    rw [t_swap (y j) c]
    linear_combination (t_comp (hx i.castSucc) (hx j.castSucc) (hx (Fin.last n)))
  rw [←Matrix.det_submatrix_equiv_self e (ker x), hmat, Matrix.det_fromBlocks_one₂₂,
    hsch, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow]
  change (∏ i, d i)*(ker y).det*(∏ i,d i) = (∏ i,d i)^2*(ker y).det
  ring

theorem val_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) {p : ℕ} [Fact p.Prime]
    (h : ∀ i ∈ s, f i ≠ 0) : padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hh : ∀ j ∈ s, f j ≠ 0 := fun _ hj ↦ h _ (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
        padicValRat.mul (h i (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr hh), ih hh]

/-- A nonzero determinant at most 1, whose valuation grows quadratically on a class. -/
theorem ker_control {n p w : ℕ} [Fact p.Prime] (x : Fin n → ℕ) (hx : ∀ i, 0<x i)
    (hinj : Function.Injective x) (hv : ∀ i j, i≠j → (w:ℤ) ≤ padicValRat p (t (x i) (x j))) :
    0 < (ker x).det ∧ (ker x).det ≤ 1 ∧
    (w:ℤ)*n*((n:ℤ)-1) ≤ padicValRat p (ker x).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    let y : Fin n → ℕ := fun i ↦ x i.castSucc
    let d (i : Fin n) := t (y i) (x (Fin.last n))
    obtain ⟨hpos, hle, hval⟩ := ih y (fun i ↦ hx i.castSucc) (hinj.comp (Fin.castSucc_injective n))
      (fun i j ne ↦ hv _ _ ((Fin.castSucc_injective n).ne ne))
    have hd (i : Fin n) : d i ≠ 0 := t_ne (hx i.castSucc) (hinj.ne (Fin.castSucc_ne_last i))
    have hs (i : Fin n) : d i ^ 2 ≤ 1 := by
      obtain ⟨h1,h2⟩ := abs_lt.mp (t_abs_lt (hx i.castSucc) (hx (Fin.last n)))
      change -1<d i at h1; change d i<1 at h2
      nlinarith [mul_pos (by linarith : 0<1+d i) (by linarith : 0<1-d i)]
    have hP : 0 < ∏ i, d i^2 := Finset.prod_pos fun i _ ↦ sq_pos_of_ne_zero (hd i)
    have hL : ∏ i, d i^2 ≤ 1 := Finset.prod_le_one (fun i _ ↦ sq_nonneg (d i)) (fun i _ ↦ hs i)
    have hV : 2*(w:ℤ)*n ≤ padicValRat p (∏ i, d i^2) := by
      rw [val_prod _ _ (fun i _ ↦ pow_ne_zero _ (hd i))]
      calc
        2*(w:ℤ)*n = ∑ _ : Fin n, 2*(w:ℤ) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
          have h := hv i.castSucc (Fin.last n) (Fin.castSucc_ne_last i)
          rw [padicValRat.pow]; change (w:ℤ) ≤ padicValRat p (d i) at h; omega
    rw [ker_step x hx]
    change 0 < (∏ i, d i^2)*(ker y).det ∧ (∏ i, d i^2)*(ker y).det ≤ 1 ∧ _
    refine ⟨mul_pos hP hpos, mul_le_one₀ hL hpos.le hle, ?_⟩
    change _ ≤ padicValRat p ((∏ i, d i^2)*(ker y).det)
    rw [padicValRat.mul hP.ne' hpos.ne']; push_cast; nlinarith

end E126Cauchy

/- Clearing entry denominators in a rational matrix gives an integral scaled determinant. -/
namespace E126Cauchy
open Matrix

theorem scaled_integral {n Q : ℕ} (r : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ i j, (r i j).den ∣ Q) :
    ∃ z : ℤ, (z:ℚ) = (Q:ℚ)^n*(Matrix.of (fun i j ↦ 1+r i j)).det := by
  classical
  have hh (i j : Fin n) : ∃ v : ℤ, (v:ℚ) = (Q:ℚ)*(1+r i j) := by
    obtain ⟨m, hm⟩ := h i j
    refine ⟨(Q:ℤ)+m*(r i j).num,?_⟩
    push_cast; rw [mul_add, mul_one]; congr 1
    nth_rw 1 [←(r i j).den_mul_eq_num]
    rw [hm]; push_cast; ring
  choose v hv using hh
  let Z : Matrix (Fin n) (Fin n) ℤ := Matrix.of v
  let A := Matrix.of (fun i j ↦ 1+r i j)
  have he : (Int.castRingHom ℚ).mapMatrix Z = (Q:ℚ) • A := by
    ext i j; exact hv i j
  refine ⟨Z.det,?_⟩
  calc
    (Z.det:ℚ) = ((Int.castRingHom ℚ).mapMatrix Z).det := (Int.castRingHom ℚ).map_det Z
    _ = _ := by rw [he,Matrix.det_smul, Fintype.card_fin]

/-- If `Q^n` clears a `0 < D ≤ 1`, and `D` and `Q` have the indicated valuations,
then the prime power to degree `n` is at most `Q`. -/
theorem power_bound {n p w Q : ℕ} [hp : Fact p.Prime] (hn : n≠0) (hQ : 0<Q)
    (hQp : p^w ∣ Q) {D : ℚ} (hD : 0<D) (hD1 : D≤1)
    (hDv : (w:ℤ)*n*((n:ℤ)-1) ≤ padicValRat p D)
    (hi : ∃ z : ℤ, (z:ℚ)=(Q:ℚ)^n*D) : (p^w)^n ≤ Q := by
  obtain ⟨z,hz⟩ := hi
  have hpos : (0:ℚ) < (z:ℚ) := by rw [hz]; positivity
  have hz' : 0<z := by exact_mod_cast hpos
  let J := z.natAbs
  have hzcast : (J:ℤ) = z := Int.natAbs_of_nonneg hz'.le
  have he : (J:ℚ)=(Q:ℚ)^n*D := (show (J:ℚ)=(z:ℚ) by exact_mod_cast hzcast).trans hz
  have hJ : 0<J := Int.natAbs_pos.mpr hz'.ne'
  have hbound : J≤Q^n := by
    have : (J:ℚ) ≤ (Q:ℚ)^n := by rw [he]; exact mul_le_of_le_one_right (by positivity) hD1
    exact_mod_cast this
  have hwv : (w:ℤ) ≤ padicValRat p (Q:ℚ) := by
    rw [padicValRat.of_nat, ←Nat.factorization_def Q hp.out]; exact_mod_cast (hp.out.pow_dvd_iff_le_factorization hQ.ne').mp hQp
  have hv : (w:ℤ)*n*n ≤ padicValRat p (J:ℚ) := by
    rw [he,padicValRat.mul (pow_ne_zero n (by exact_mod_cast hQ.ne')) hD.ne',padicValRat.pow]
    nlinarith [mul_le_mul_of_nonneg_left hwv (show 0 ≤ (n:ℤ) by positivity)]
  rw [padicValRat.of_nat, ←Nat.factorization_def J hp.out] at hv
  have hd : p^(w*n*n) ∣ J := (hp.out.pow_dvd_iff_le_factorization hJ.ne').mpr (by exact_mod_cast hv)
  apply (Nat.pow_le_pow_iff_left hn).mp
  simpa [← pow_mul] using (Nat.le_of_dvd hJ hd).trans hbound

end E126Cauchy

/- Convert a uniform anchor/prime depth into a bound on the number of vertices in that class. -/
namespace E126Cauchy

/-- A class whose edges to `c` have denominator divisible by `p^w`. -/
lemma class_card {B : Finset ℕ} {c p w Q M k : ℕ} (hp : p.Prime) (hw : 0<w)
    (hM : 1<M) (hwM : M≤(p^w)^(3*k)) (hQ : 0<Q) (hQp : p^w ∣ Q) (hQM : Q≤M^k)
    (hpos : ∀ x∈B, 0<x) (hc : 0<c)
    (hdeep : ∀ x∈B, padicValRat p (t x c) ≤ -(w:ℤ))
    (hden : ∀ x∈B, ∀ y∈B, (t x y).den ∣ Q) : B.card ≤ 3*k^2 := by
  by_cases hn : B.card=0
  · simp [hn]
  let : Fact p.Prime := ⟨hp⟩
  let e := B.equivFin.symm
  let x (i : Fin B.card) : ℕ := (e i).val
  have xm (i : Fin B.card) : x i ∈ B := (e i).property
  have hx (i : Fin B.card) : 0<x i := hpos _ (xm i)
  have hinj : Function.Injective x := Subtype.val_injective.comp e.injective
  have hv (i j : Fin B.card) (ne : i≠j) : (w:ℤ) ≤ padicValRat p (t (x i) (x j)) :=
    val_inside (hx i) (hx j) hc (hinj.ne ne) hw (hdeep _ (xm i)) (hdeep _ (xm j))
  obtain ⟨hd,hd1,hdv⟩ := ker_control x hx hinj hv
  have hi := scaled_integral (Q:=Q) (Matrix.of fun i j ↦ t (x i) (x j)) (fun i j ↦ hden _ (xm i) _ (xm j))
  have hpow := power_bound hn hQ hQp hd hd1 hdv hi
  apply (Nat.pow_le_pow_iff_right (a:=M) hM).mp
  calc
    M^B.card ≤ ((p^w)^(3*k))^B.card := Nat.pow_le_pow_left hwM _
    _ = ((p^w)^B.card)^(3*k) := by simp only [←pow_mul]; congr 1; ring
    _ ≤ Q^(3*k) := Nat.pow_le_pow_left hpow _
    _ ≤ (M^k)^(3*k) := Nat.pow_le_pow_left hQM _
    _ = M^(3*k^2) := by rw [←pow_mul]; congr 1; ring

end E126Cauchy

/- Cover the positive vertices by two smooth-denominator stars and their prime classes. -/
namespace E126Cauchy
open Finset

lemma den_swap (x y : ℕ) : (t y x).den = (t x y).den := by rw [t_swap, Rat.den_neg_eq_den]

lemma anchor {a b x : ℕ} (ha : 0<a) (hb : 0<b) (hx : 0<x) (hab : a≠b) :
    ∃ c ∈ ({a,b} : Finset ℕ), 1 < (t x c).den ∧ (t a b).den ≤ (t x c).den ^ 3 := by
  let d := (t x a).den
  let f := (t x b).den
  have ht := den_triangle ha hb hx
  rw [den_swap x a, den_swap x b] at ht
  change (t a b).den ≤ 2*d*f at ht
  have h2 : 2 ≤ max d f := by
    by_cases h : x=a
    · exact le_trans (two_le_den hx hb (h ▸ hab)) (le_max_right ..)
    · exact le_trans (two_le_den hx ha h) (le_max_left ..)
  have hpow : 2*d*f ≤ (max d f)^3 := by
    calc 2*d*f ≤ max d f * max d f * max d f := Nat.mul_le_mul (Nat.mul_le_mul h2 (le_max_left ..)) (le_max_right ..)
         _ = _ := by ring
  rcases le_total d f with h|h
  · rw [max_eq_right h] at h2 hpow; exact ⟨b, by simp, h2, ht.trans hpow⟩
  · rw [max_eq_left h] at h2 hpow; exact ⟨a, by simp, h2, ht.trans hpow⟩

/-- There are at most `6*k^3` positive vertices as soon as there are at least two. -/
theorem many_positive {A S : Finset ℕ} (hn : 1<A.card) (hpos : ∀ a∈A, 0<a)
    (hpr : ∀ p∈S, p.Prime) (hS : ∀ x∈A, ∀ y∈A, (t x y).den.primeFactors ⊆ S) :
    A.card ≤ 6*S.card^3 := by
  classical
  obtain ⟨a₀,ha₀,b₀,hb₀,hne₀⟩ := Finset.one_lt_card.mp hn
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := A.offDiag.exists_max_image (fun v ↦ (t v.1 v.2).den)
    ⟨(a₀,b₀),Finset.mem_offDiag.mpr ⟨ha₀,hb₀,hne₀⟩⟩
  obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hab
  change a≠b at hne
  let M := (t a b).den
  let Q := common S M
  have hM : 1<M := two_le_den (hpos a ha) (hpos b hb) hne
  have hden (x) (hx : x ∈ A) (y) (hy : y ∈ A) : (t x y).den ∣ Q := by
    apply dvd_common hpr (Rat.den_ne_zero _) (hS _ hx _ hy)
    by_cases h : x=y
    · subst y; simpa using hM.le
    · exact hmax (x,y) (Finset.mem_offDiag.mpr ⟨hx,hy,h⟩)
  let C := ({a,b} : Finset ℕ) ×ˢ S
  have hca (c : ℕ) (hc : c∈({a,b} : Finset ℕ)) : c∈A := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl <;> assumption
  let P (x : ℕ) (v : ℕ×ℕ) := v∈C ∧ M≤(v.2^(t x v.1).den.factorization v.2)^(3*S.card)
  have hc (x : ℕ) (hx : x∈A) : ∃ v, P x v := by
    obtain ⟨c,hc,hd,hm⟩ := anchor (hpos _ ha) (hpos _ hb) (hpos _ hx) hne
    obtain ⟨p,hp,hh⟩ := exists_large_power hd (hS _ hx _ (hca c hc))
    refine ⟨(c,p), Finset.mem_product.mpr ⟨hc,hp⟩, hm.trans ?_⟩
    calc
      (t x c).den^3 ≤ ((p^(t x c).den.factorization p)^S.card)^3 := Nat.pow_le_pow_left hh 3
      _ = _ := by rw [← pow_mul, Nat.mul_comm S.card 3]
  let color (x : ℕ) : ℕ×ℕ := if hx : x∈A then (hc x hx).choose else (0,0)
  have hcolor (x) (hx : x∈A) : P x (color x) := by simpa only [color,dif_pos hx] using (hc x hx).choose_spec
  have hsize (v : ℕ×ℕ) (hv : v∈C) : (A.filter (fun x ↦ color x = v)).card ≤ 3*S.card^2 := by
    obtain ⟨c,p⟩ := v
    obtain ⟨hc, hp⟩ := Finset.mem_product.mp hv
    have hcA := hca c hc
    have hp' := hpr p hp
    let B := A.filter (fun x ↦ color x=(c,p))
    let e (x : ℕ) := (t x c).den.factorization p
    have hsub {x : ℕ} (hx : x∈B) : x∈A := (Finset.mem_filter.mp hx).1
    have hlarge (x : ℕ) (hx : x∈B) : M≤(p^e x)^(3*S.card) := by
      have h := (hcolor x (hsub hx)).2
      rw [(Finset.mem_filter.mp hx).2] at h
      exact h
    rcases B.eq_empty_or_nonempty with hz|hnB
    · change B.card ≤ _; simp [hz]
    obtain ⟨x₀,hx₀,hmin⟩ := B.exists_min_image e hnB
    let w := e x₀
    have hlarge₀ : M≤(p^w)^(3*S.card) := hlarge x₀ hx₀
    have hw : 0<w := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hlarge₀; omega
    have hwQ : p^w ∣ Q := (Nat.ordProj_dvd (t x₀ c).den p).trans (hden _ (hsub hx₀) _ hcA)
    apply class_card (B:=B) hp' hw hM hlarge₀ (common_pos hpr M) hwQ (common_le (by omega))
      (fun x hx ↦ hpos x (hsub hx)) (hpos c hcA)
    · intro x hx
      have hm : w ≤ e x := hmin x hx
      rw [val_neg_den hp' _ (show 0<e x from hw.trans_le hm)]
      change -(e x:ℤ) ≤ -(w:ℤ); omega
    · exact fun x hx y hy ↦ hden x (hsub hx) y (hsub hy)
  have hbound := Finset.card_le_mul_card_image_of_maps_to (f:=color) (s:=A) (t:=C)
    (fun x hx ↦ (hcolor x hx).1) (3*S.card^2) hsize
  calc A.card ≤ _ := hbound
       _ = 6*S.card^3 := by dsimp [C]; rw [Finset.card_product,Finset.card_pair hne]; ring

/-- Product in the problem, using ordered off-diagonal pairs. -/
def prodSum (A : Finset ℕ) : ℕ := ∏ v ∈ A.offDiag, (v.1+v.2)

lemma prodSum_ne_zero (A : Finset ℕ) : prodSum A≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨x,y⟩ h
  have hh : x ≠ y := (Finset.mem_offDiag.mp h).2.2
  change x+y≠0; omega

theorem uniform_bound (A : Finset ℕ) : A.card ≤ 6*(prodSum A).primeFactors.card^3+2 := by
  let B := A.erase 0
  let S := (prodSum A).primeFactors
  have hpos (x) (hx : x∈B) : 0<x := Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  have hsub {x : ℕ} (hx : x∈B) : x∈A := (Finset.mem_erase.mp hx).2
  have hle : A.card≤B.card+1 := by
    by_cases h0 : 0∈A
    · exact (Finset.card_erase_add_one h0).symm.le
    · simp [B,Finset.erase_eq_of_notMem h0]
  change A.card ≤ 6*S.card^3+2
  by_cases hn : 1<B.card
  · have h := many_positive (S:=S) hn hpos (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) ?_
    · omega
    · intro x hx y hy
      by_cases hxy : x=y
      · subst y; simp
      · have hm : (x,y)∈A.offDiag := Finset.mem_offDiag.mpr ⟨hsub hx,hsub hy,hxy⟩
        exact Nat.primeFactors_mono ((den_dvd_sum x y).trans (Finset.dvd_prod_of_mem (fun z : ℕ×ℕ ↦ z.1+z.2) hm)) (prodSum_ne_zero A)
  · omega

end E126Cauchy

namespace E126Cauchy
/-- The analytic endgame from the uniform cubic estimate. -/
lemma tendsto_of_cubic (f : ℕ → ℕ) (hf : ∀ n, n ≤ 6*(f n)^3+2) :
    Filter.Tendsto (fun n ↦ (f n : ℝ) / Real.log n) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  let B := max b 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have h4 : 0 < 4*B := by positivity
  have hlim := (isLittleO_log_rpow_atTop (r := (3:ℝ)⁻¹) (by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.def (inv_pos.mpr h4), Filter.eventually_ge_atTop 3] with n hn hn3
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hroot : 0 ≤ (n:ℝ) ^ (3:ℝ)⁻¹ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change ‖Real.log n‖ ≤ (4*B)⁻¹ * ‖(n:ℝ) ^ (3:ℝ)⁻¹‖ at hn
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hroot] at hn
  have hn2 := mul_le_mul_of_nonneg_left hn h4.le
  rw [← mul_assoc, mul_inv_cancel₀ h4.ne', one_mul] at hn2
  have hf0 : 0 < f n := by by_contra! hh; have := hf n; simp [Nat.eq_zero_of_le_zero hh] at this; omega
  have hfn : n ≤ (4*f n)^3 := by nlinarith [hf n, pow_pos hf0 3]
  have hfnR : (n:ℝ) ≤ (4*(f n:ℝ))^(3:ℝ) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hfn
  have hrle := (Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg n) (show 0 ≤ 4*(f n:ℝ) by positivity)
    (by norm_num : (0:ℝ)<3)).mpr hfnR
  exact (le_div_iff₀ hlog).mpr <| (mul_le_mul_of_nonneg_right (le_max_left b 1) hlog.le).trans <|
    (show B*Real.log n ≤ f n by linarith)


/-- Uniformly optimized natural costs are actually attained, even though the
family of all finsets of a given size is infinite. -/
lemma attained {f : ℕ → ℕ} (cost : Finset ℕ → ℕ)
    (hf : ∀ n, IsGreatest {m : ℕ | ∀ A : Finset ℕ, A.card = n → m≤cost A} (f n)) (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ cost A = f n := by
  classical
  let P (m : ℕ) := ∃ A : Finset ℕ, A.card=n ∧ cost A=m
  have h : ∃ m, P m := ⟨_, Finset.range n, Finset.card_range n, rfl⟩
  obtain ⟨A,hn,he⟩ := Nat.find_spec h
  refine ⟨A,hn,le_antisymm ((hf n).2 ?_) ((hf n).1 A hn)⟩
  exact fun B hB ↦ he ▸ Nat.find_min' h ⟨B,hB,rfl⟩

end E126Cauchy
