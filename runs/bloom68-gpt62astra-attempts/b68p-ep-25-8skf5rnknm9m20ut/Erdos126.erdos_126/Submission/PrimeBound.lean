import FormalConjecturesUtil

/-!
# A bound on sets with few primes in their restricted pair sums

For a set `A` of at least three natural numbers, let `s` be the number of primes dividing
some sum of two distinct elements. We prove `A.card ≤ 10 * s^3` (`card_le_ten_cubes`).

After removing zero, consider the ratios `rel a b = (a-b)/(a+b)`. Let `M` be the
largest reduced denominator of such a ratio. All the denominators divide a common
multiple `L ≤ M^s`. If a prime power `T` divides the denominator of `rel x z` for
each of `m` distinct points `x` and a fixed anchor `z`, the normalized Cauchy
determinant on these points shows that `T^(m-1) ≤ L` (`local_power_bound`).

Choose two anchors attaining `M`. The multiplicative denominator inequality
`rel_den_triangle` ensures that every point belongs to a cluster about one of these
anchors with `M ≤ T^(3*s)` for some power `T` of one of the `s` primes. Taking the
smallest such power within each cluster, we get `m ≤ 1 + 3*s^2`. There are at most
`2*s` clusters, giving the desired bound.

## The normalized Cauchy determinant
-/

namespace Erdos126.PrimeBound
open Matrix Finset

/-- The Möbius ratio; its denominator is also the denominator of `1 + rel a b`. -/
def rel (a b : ℚ) : ℚ := (a - b) / (a + b)
def kernel {ι} (x : ι → ℚ) : Matrix ι ι ℚ := fun i j => 2 * x i / (x i + x j)

lemma det_kernel_succ {n : ℕ} (x : Fin (n+1) → ℚ) (hx : ∀ i, 0 < x i) :
    (kernel x).det = (kernel (fun i : Fin n => x i.castSucc)).det *
    ∏ i : Fin n, (rel (x i.castSucc) (x (Fin.last n))) ^ 2 := by
  let y (i : Fin n) := x i.castSucc
  let z := x (Fin.last n)
  let D := Matrix.diagonal (fun i => rel (y i) z)
  let U : Matrix (Fin n) (Fin 1) ℚ := fun i _ => 2*y i/(y i+z)
  let V : Matrix (Fin 1) (Fin n) ℚ := fun _ j => 2*z/(z+y j)
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  have hl (i : Fin n) : e (.inl i) = i.castSucc := rfl
  have hr (i : Fin 1) : e (.inr i) = Fin.last n := by
    rw [show i = 0 from Subsingleton.elim _ _]; apply Fin.ext; simp [e]
  have hy (i) : 0 < y i := hx _
  have hz : 0 < z := hx _
  have hb : (kernel x).submatrix e e = Matrix.fromBlocks (kernel y) U V 1 := by
    ext a b; rcases a with i | i <;> rcases b with j | j
    · rfl
    · change 2 * x (e (.inl i)) / (x (e (.inl i)) + x (e (.inr j))) = _
      rw [hl,hr]; rfl
    · change 2 * x (e (.inr i)) / (x (e (.inr i)) + x (e (.inl j))) = _
      rw [hr,hl]; rfl
    · change 2 * x (e (.inr i)) / (x (e (.inr i)) + x (e (.inr j))) = (1 : Matrix (Fin 1) _ ℚ) i j
      rw [hr,hr,show j = i from Subsingleton.elim _ _, Matrix.one_apply_eq]
      change 2*z/(z+z) = 1; field_simp [ne_of_gt (add_pos hz hz)]; ring
  have hS : kernel y - U*V = D * kernel y * D := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, U, V, kernel, rel]
    field_simp [ne_of_gt (add_pos (hy i) (hy j)), ne_of_gt (add_pos (hy i) hz),
      ne_of_gt (add_pos hz (hy j)), ne_of_gt (add_pos (hy j) hz)]; ring
  rw [← Matrix.det_submatrix_equiv_self e (kernel x), hb, Matrix.det_fromBlocks_one₂₂, hS,
    Matrix.det_mul, Matrix.det_mul, show D.det = ∏ i, rel (y i) z from Matrix.det_diagonal,
    Finset.prod_pow]
  dsimp only [y,z]; ring

/-- Exact determinant, with one squared Möbius ratio for every unordered distinct pair. -/
theorem det_kernel {n : ℕ} (x : Fin n → ℚ) (hx : ∀ i, 0 < x i) :
    (kernel x).det = ∏ i, ∏ j, if i < j then (rel (x i) (x j))^2 else 1 := by
  induction n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    rw [det_kernel_succ x hx, ih (fun i => x i.castSucc) (fun _ => hx _)]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    simp_rw [Fin.prod_univ_castSucc (fun j => if _ < j then _ else _)]
    simp [Fin.castSucc_lt_last, not_lt_of_ge, Fin.le_last, Finset.prod_mul_distrib]

lemma rel_abs_lt_one {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : |rel a b| < 1 := by
  rw [rel, abs_div, abs_of_pos (add_pos ha hb), div_lt_one (add_pos ha hb), abs_lt]; constructor <;> linarith

theorem det_kernel_bounds {n : ℕ} (x : Fin n → ℚ) (hx : ∀ i, 0 < x i) (hinj : Function.Injective x) :
    0 < (kernel x).det ∧ (kernel x).det ≤ 1 := by
  rw [det_kernel x hx]
  have hp (i j : Fin n) (h : i < j) : 0 < (rel (x i) (x j))^2 := by
    apply sq_pos_of_ne_zero; exact div_ne_zero (sub_ne_zero.mpr (hinj.ne h.ne)) (add_pos (hx _) (hx _)).ne'
  have hbound (i j : Fin n) : (rel (x i) (x j))^2 ≤ 1 := by
    have h := rel_abs_lt_one (hx i) (hx j)
    rw [abs_lt] at h; nlinarith [mul_pos (sub_pos.mpr h.2) (by linarith : 0 < 1+rel (x i) (x j))]
  constructor
  · exact prod_pos fun i _ => prod_pos fun j _ => by split_ifs with h; exacts [hp _ _ h, one_pos]
  · apply prod_le_one (fun i _ => prod_nonneg fun j _ => by split_ifs <;> positivity)
    exact fun i _ => prod_le_one (fun j _ => by split_ifs <;> positivity) (fun j _ => by split_ifs; exacts [hbound _ _, le_rfl])

end Erdos126.PrimeBound

/- Denominators of the ratios -/
namespace Erdos126.PrimeBound
open Finset

lemma rel_self (a : ℚ) : rel a a = 0 := by simp [rel]
lemma rel_swap (a b : ℚ) : rel b a = -rel a b := by unfold rel; rw [add_comm b a, ← neg_sub a b, neg_div]
lemma rel_den_symm (a b : ℚ) : (rel a b).den = (rel b a).den := by rw [rel_swap, Rat.neg_den]

lemma rel_den_ge_two_of_ne {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) : 2 ≤ (rel a b).den := by
  let q := rel a b
  have hpos := q.den_pos
  change 2 ≤ q.den
  by_contra! h
  have h1 : q.den = 1 := by omega
  have hnum := q.mul_den_eq_num
  rw [h1] at hnum
  simp only [Nat.cast_one, mul_one] at hnum
  have hsmall := rel_abs_lt_one ha hb
  change |q| < 1 at hsmall; rw [hnum] at hsmall
  have hnum2 : |q.num| < (1:ℤ) := by exact_mod_cast hsmall
  rw [abs_lt] at hnum2
  have : q.num = 0 := by omega
  have hzero : q = 0 := by simpa [this] using hnum
  exact (div_ne_zero (sub_ne_zero.mpr hne) (add_pos ha hb).ne') hzero

/-- Multiplicative height triangle for reduced denominators of the ratios (a-b)/(a+b). -/
lemma rel_den_triangle {a b z : ℚ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    (rel a b).den ≤ 2 * (rel a z).den * (rel b z).den := by
  let u := rel a z
  let v := rel b z
  let N : ℤ := u.num * v.den - v.num * u.den
  let D : ℤ := (u.den:ℤ)*v.den - u.num*v.num
  have hNU : (N:ℚ) = (u-v)*u.den*v.den := by
    dsimp [N]; push_cast; rw [← u.mul_den_eq_num, ← v.mul_den_eq_num]; ring
  have hDU : (D:ℚ) = (1-u*v)*u.den*v.den := by
    dsimp [D]; push_cast; rw [← u.mul_den_eq_num, ← v.mul_den_eq_num]; ring
  have hu : |u| < 1 := rel_abs_lt_one ha hz
  have hv : |v| < 1 := rel_abs_lt_one hb hz
  have huv : |u*v| < 1 := calc
    _ = |u| * |v| := abs_mul _ _
    _ ≤ |u| *1 := mul_le_mul_of_nonneg_left hv.le (abs_nonneg _)
    _ < 1 := by simpa using hu
  have hdu : (0:ℚ) < u.den := by exact_mod_cast u.den_pos
  have hdv : (0:ℚ) < v.den := by exact_mod_cast v.den_pos
  have hDUpos : (0:ℚ) < D := by rw [hDU]; exact mul_pos (mul_pos (sub_pos.mpr (abs_lt.mp huv).2) hdu) hdv
  have hDpos : (0:ℤ) < D := by exact_mod_cast hDUpos
  have heq : rel a b = Rat.divInt N D := by
    rw [Rat.divInt_eq_div, eq_div_iff hDUpos.ne', hDU, hNU]
    have h : rel a b * (1-u*v) = (u-v) := by
      dsimp [rel,u,v]; field_simp [(add_pos ha hb).ne', (add_pos ha hz).ne', (add_pos hb hz).ne']; ring
    linear_combination (u.den*v.den : ℚ) * h
  have hle : (((rel a b).den:ℕ):ℤ) ≤ D := Int.le_of_dvd hDpos (heq ▸ Rat.den_dvd N D)
  have hle' : (D:ℚ) ≤ 2*u.den*v.den := by
    rw [hDU]; apply mul_le_mul_of_nonneg_right _ hdv.le
    apply mul_le_mul_of_nonneg_right _ hdu.le; linarith [(abs_lt.mp huv).1]
  exact_mod_cast hle.trans (by exact_mod_cast hle' : D ≤ 2*(u.den:ℤ)*v.den)

lemma rel_den_dvd_sum (a b : ℕ) : (rel (a:ℚ) b).den ∣ a+b := by
  have heq : rel (a:ℚ) b = Rat.divInt ((a:ℤ)-b) ((a:ℤ)+b) := by simp [rel,Rat.divInt_eq_div]
  rw [heq]; apply Int.natCast_dvd_natCast.mp
  simpa using Rat.den_dvd ((a:ℤ)-b) ((a:ℤ)+b)

end Erdos126.PrimeBound

/- A local cardinality bound from the determinant -/
namespace Erdos126.PrimeBound
open Matrix Finset

lemma rel_cross {a b z : ℚ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    rel a b = (rel a z - rel b z) / (1 - rel a z * rel b z) := by
  have hab : rel a z * rel b z < 1 := calc
    rel a z * rel b z ≤ |rel a z * rel b z| := le_abs_self _
    _ = |rel a z| * |rel b z| := abs_mul _ _
    _ ≤ |rel a z| * 1 := mul_le_mul_of_nonneg_left (rel_abs_lt_one hb hz).le (abs_nonneg _)
    _ < 1 := by simpa using rel_abs_lt_one ha hz
  apply (eq_div_iff (sub_pos.mpr hab).ne').mpr
  dsimp only [rel]
  field_simp [(add_pos ha hb).ne', (add_pos ha hz).ne', (add_pos hb hz).ne']; ring

/-- A p-adic pole at a common anchor forces p-adic closeness of a ratio. -/
lemma rel_cluster {p : ℕ} [Fact p.Prime] {a b z T : ℚ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (hT : 1 < T) (hA : T ≤ padicNorm p (rel a z)) (hB : T ≤ padicNorm p (rel b z)) :
    padicNorm p (rel a b) ≤ T⁻¹ := by
  set u := rel a z
  set v := rel b z
  have hu : 1 < padicNorm p u := hT.trans_le hA
  have hv : 1 < padicNorm p v := hT.trans_le hB
  have huv : 1 < padicNorm p (u*v) := by
    rw [padicNorm.mul]; nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)]
  have hden : padicNorm p (1-u*v) = padicNorm p u * padicNorm p v := by
    rw [sub_eq_add_neg, padicNorm.add_eq_max_of_ne, padicNorm.neg, padicNorm.one,
      max_eq_right huv.le, padicNorm.mul]
    simpa using huv.ne
  rw [rel_cross ha hb hz, ← show u = rel a z from rfl, ← show v = rel b z from rfl, padicNorm.div, hden]
  have hu' : 0 < padicNorm p u := zero_lt_one.trans hu
  have hv' : 0 < padicNorm p v := zero_lt_one.trans hv
  rw [div_le_iff₀ (mul_pos hu' hv'), ← div_eq_inv_mul, le_div_iff₀ (zero_lt_one.trans hT)]
  calc
    _ ≤ max (padicNorm p u) (padicNorm p v) * T := mul_le_mul_of_nonneg_right padicNorm.sub (zero_lt_one.trans hT).le
    _ ≤ _ := by rcases le_total (padicNorm p u) (padicNorm p v) with h|h
                · rw [max_eq_right h]; nlinarith [mul_nonneg hv'.le (sub_nonneg.mpr hA)]
                · rw [max_eq_left h]; exact mul_le_mul_of_nonneg_left hB hu'.le

/-- A p-power in the reduced denominator is a p-adic pole. -/
lemma norm_ge_of_pow_dvd_den {p h : ℕ} [hp : Fact p.Prime] (q : ℚ)
    (hh : h ≠ 0) (hd : p^h ∣ q.den) : (p:ℚ)^h ≤ padicNorm p q := by
  have hpd : p ∣ q.den := (dvd_pow_self p hh).trans hd
  have hn : ¬ (p:ℤ) ∣ q.num := by
    intro hnum
    have hnp : p ∣ q.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hnum)
    have := Nat.dvd_gcd hnp hpd
    rw [q.reduced.gcd_eq_one] at this
    exact hp.out.not_dvd_one this
  have hval := (padicNorm.dvd_iff_norm_le (p:=p) (z:=(q.den : ℤ)) (n:=h)).mp (Int.natCast_dvd_natCast.mpr hd)
  simp only [Int.cast_natCast, _root_.zpow_neg, zpow_natCast] at hval
  have hpos : 0 < padicNorm p (q.den:ℚ) := (padicNorm.nonneg _).lt_of_ne' (padicNorm.nonzero (Nat.cast_ne_zero.mpr q.den_nz))
  rw [← Rat.num_div_den q, padicNorm.div, (padicNorm.int_eq_one_iff _).mpr hn, le_div_iff₀ hpos]
  have hp' : (0:ℚ) < p := by exact_mod_cast hp.out.pos
  simpa [mul_comm, one_div] using (le_div_iff₀ (pow_pos hp' h)).mp (by simpa using hval : padicNorm p (q.den:ℚ) ≤ 1 / (p:ℚ)^h)

lemma det_kernel_norm_le {n p : ℕ} [Fact p.Prime] (x : Fin n → ℚ) (hx : ∀ i, 0 < x i)
    {t : ℚ} (ht : 0 ≤ t) (hbound : ∀ i j, i ≠ j → padicNorm p (rel (x i) (x j)) ≤ t) :
    padicNorm p (kernel x).det ≤ t ^ (n*(n-1)) := by
  induction n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    let y : Fin n → ℚ := fun i => x i.castSucc
    have hy : ∀ i, 0 < y i := fun _ => hx _
    have hB : ∀ i j, i ≠ j → padicNorm p (rel (y i) (y j)) ≤ t := fun i j h => hbound _ _ (Fin.castSucc_injective _ |>.ne h)
    have H : padicNorm p (∏ i : Fin n, (rel (y i) (x (Fin.last n))) ^ 2) ≤ (t^2)^n := by
      change (IsAbsoluteValue.toAbsoluteValue (padicNorm p)) _ ≤ _
      rw [AbsoluteValue.map_prod]
      calc
        _ ≤ ∏ _ : Fin n, t^2 := by
          apply prod_le_prod
          · exact fun _ _ => padicNorm.nonneg _
          · intro i _; change padicNorm p ((rel (y i) (x (Fin.last n)))^2) ≤ _
            rw [IsAbsoluteValue.abv_pow (padicNorm p)]
            exact pow_le_pow_left₀ (padicNorm.nonneg _) (hbound _ _ (Fin.castSucc_lt_last i).ne) _
        _ = _ := by simp
    rw [det_kernel_succ x hx, padicNorm.mul]
    calc
      _ ≤ t^(n*(n-1)) * (t^2)^n := mul_le_mul (ih y hy hB) H (padicNorm.nonneg _) (pow_nonneg ht _)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; cases n <;> simp; ring

lemma clear_kernel {n L : ℕ} (x : Fin n → ℚ) (hx : ∀ i, 0 < x i)
    (hL : ∀ i j, (rel (x i) (x j)).den ∣ L) : ∃ I : ℤ, (I:ℚ) = (L:ℚ)^n * (kernel x).det := by
  classical
  have entry (i j : Fin n) : ∃ b : ℤ, (b:ℚ) = L * kernel x i j := by
    let q := rel (x i) (x j)
    obtain ⟨d,hd⟩ := hL i j
    have hk : kernel x i j = 1 + q := by
      dsimp [kernel,q,rel]; field_simp [(add_pos (hx i) (hx j)).ne']; ring
    refine ⟨(L:ℤ) + (d:ℤ) * q.num, ?_⟩
    push_cast; rw [hk, ← q.mul_den_eq_num]; have hd' : (L:ℚ) = q.den*d := by exact_mod_cast hd
    rw [hd']; ring
  choose b hb using entry
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => b i j
  have hB : (B.map ((↑) : ℤ → ℚ)) = (L:ℚ) • kernel x := by
    ext i j; exact hb i j
  refine ⟨B.det, ?_⟩; rw [Int.cast_det, hB, Matrix.det_smul]; simp

/-- Class bound without any summation of valuations: the determinant is a small positive
integer after denominator clearing, yet contains a p-power of quadratic exponent in `n`. -/
theorem local_power_bound {n p h L : ℕ} [hp : Fact p.Prime] (x : Fin n → ℚ)
    (hn : n ≠ 0) (hh : 0 < h) (hLpos : 0 < L) (hx : ∀ i, 0 < x i) (hi : Function.Injective x)
    (hL : ∀ i j, (rel (x i) (x j)).den ∣ L) {z : ℚ} (hz : 0 < z)
    (hT : ∀ i, p^h ∣ (rel (x i) z).den) : (p^h)^(n-1) ≤ L := by
  obtain ⟨I,hI⟩ := clear_kernel x hx hL
  obtain ⟨hpos,hsmall⟩ := det_kernel_bounds x hx hi
  have hL' : 0 < (L:ℚ) := by exact_mod_cast hLpos
  have hpp : (1:ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hIp : 0 < I := by exact_mod_cast (hI ▸ mul_pos (pow_pos hL' n) hpos : 0 < (I:ℚ))
  have hIle : I ≤ (L:ℤ)^n := by
    have := mul_le_mul_of_nonneg_left hsmall (pow_nonneg hL'.le n)
    rw [← hI, mul_one] at this; exact_mod_cast this
  have hSM : padicNorm p (kernel x).det ≤ ((p:ℚ)^h)⁻¹ ^ (n*(n-1)) := by
    apply det_kernel_norm_le x hx (by positivity)
    exact fun i j _ => rel_cluster (hx _) (hx _) hz (one_lt_pow₀ hpp hh.ne')
      (norm_ge_of_pow_dvd_den _ hh.ne' (hT i)) (norm_ge_of_pow_dvd_den _ hh.ne' (hT j))
  have hIt : padicNorm p (I:ℚ) ≤ ((p:ℚ)^h)⁻¹ ^ (n*(n-1)) := by
    rw [hI, padicNorm.mul, IsAbsoluteValue.abv_pow (padicNorm p)]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (pow_le_one₀ (padicNorm.nonneg _) (padicNorm.of_nat L))).trans hSM
  have hDvd : ((p^(h*(n*(n-1))) : ℕ) : ℤ) ∣ I := by
    apply padicNorm.dvd_iff_norm_le.mpr
    rw [_root_.zpow_neg, zpow_natCast, pow_mul]; simpa [inv_pow] using hIt
  have hcmp := (Int.le_of_dvd hIp hDvd).trans hIle
  have hnat : ((p^h)^(n-1))^n ≤ L^n := by
    have : p^(h*(n*(n-1))) ≤ L^n := by exact_mod_cast hcmp
    simpa [← pow_mul, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using this
  exact le_of_pow_le_pow_left₀ hn (Nat.zero_le _) hnat

end Erdos126.PrimeBound

/- A common denominator and a dominant prime power -/
namespace Erdos126.PrimeBound
open Finset

def d (x y : ℕ) : ℕ := (rel (x:ℚ) y).den
lemma d_pos (x y : ℕ) : 0 < d x y := Rat.den_pos _
lemma d_self (x : ℕ) : d x x = 1 := by simp [d,rel_self]
lemma d_comm (x y : ℕ) : d x y = d y x := rel_den_symm _ _
lemma d_two {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) : 2 ≤ d x y :=
  rel_den_ge_two_of_ne (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hne)

def common (S : Finset ℕ) (M : ℕ) : ℕ := ∏ p ∈ S, p^(Nat.log p M)
lemma common_le (S : Finset ℕ) {M : ℕ} (hM : M ≠ 0) : common S M ≤ M^S.card := by
  unfold common; rw [← Finset.prod_const]; apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  exact fun _ _ => Nat.pow_log_le_self _ hM
lemma common_pos (S : Finset ℕ) (M : ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 < common S M :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
lemma dvd_common {D M : ℕ} (hD : 0 < D) (hDM : D ≤ M) (S : Finset ℕ) (hs : D.primeFactors ⊆ S) : D ∣ common S M := by
  calc
    D = ∏ p ∈ D.primeFactors, p ^ D.factorization p := Nat.prod_primeFactors_pow_factorization hD.ne'
    _ ∣ ∏ p ∈ D.primeFactors, p^(Nat.log p M) := by
      apply Finset.prod_dvd_prod_of_dvd
      exact fun p hp => pow_dvd_pow _ (Nat.le_log_of_pow_le (Nat.prime_of_mem_primeFactors hp).one_lt
        ((Nat.le_of_dvd hD (Nat.ordProj_dvd D p)).trans hDM))
    _ ∣ common S M := Finset.prod_dvd_prod_of_subset _ _ _ hs

lemma exists_dominant {D : ℕ} (hD : 1 < D) {S : Finset ℕ} (hS : D.primeFactors ⊆ S) :
    ∃ p ∈ S, D ≤ (p ^ D.factorization p)^S.card := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hD.ne'
  have hd : 0 < D := zero_lt_one.trans hD
  have hne : D.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors_of_ne_zero hd.ne' |>.mpr ⟨hp,hpd⟩⟩
  obtain ⟨q,hq,hmax⟩ := D.primeFactors.exists_max_image (fun p => p^D.factorization p) hne
  refine ⟨q,hS hq,?_⟩
  calc
    D = ∏ p ∈ D.primeFactors, p ^ D.factorization p := Nat.prod_primeFactors_pow_factorization hd.ne'
    _ ≤ ∏ _ ∈ D.primeFactors, q ^ D.factorization q := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hmax
    _ = _ := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _) (Finset.card_le_card hS)

end Erdos126.PrimeBound

/- Covering by clusters around two anchors -/
namespace Erdos126.PrimeBound
open Finset

def cluster (B S : Finset ℕ) (M z p : ℕ) : Finset ℕ :=
  B.filter fun x => M ≤ (p^((d x z).factorization p))^(3*S.card)

lemma cluster_card_bound {B S : Finset ℕ} {M z p : ℕ} (hB : ∀ x ∈ B, 0 < x)
    (hS : ∀ p ∈ S, Nat.Prime p) (hM : 1 < M) (hz : z ∈ B) (hp : p ∈ S)
    (hsupp : ∀ x ∈ B, ∀ y ∈ B, (d x y).primeFactors ⊆ S)
    (hmax : ∀ x ∈ B, ∀ y ∈ B, d x y ≤ M) :
    (cluster B S M z p).card ≤ 1 + 3*S.card*S.card := by
  classical
  let C := cluster B S M z p
  change C.card ≤ _
  by_cases hC : C.Nonempty
  · let : Fact p.Prime := ⟨hS _ hp⟩
    have Csub : C ⊆ B := Finset.filter_subset _ _
    obtain ⟨x0,h0,hmin⟩ := C.exists_min_image (fun x => (d x z).factorization p) hC
    let e := (d x0 z).factorization p
    have hME : M ≤ (p^e)^(3*S.card) := (Finset.mem_filter.mp h0).2
    have he : 0 < e := by
      by_contra! he; have : e=0 := by omega
      simp [this] at hME; omega
    let a (i : Fin C.card) := (C.equivFin.symm i).val
    have ha (i) : a i ∈ C := (C.equivFin.symm i).property
    have haB (i) := Csub (ha i)
    let X (i : Fin C.card) : ℚ := a i
    have hX (i) : 0 < X i := by dsimp only [X]; exact_mod_cast hB _ (haB i)
    have hXi : Function.Injective X := by
      intro i j h; dsimp only [X] at h
      have hn : a i = a j := by exact_mod_cast h
      exact C.equivFin.symm.injective (Subtype.ext hn)
    have hL (i j) : (rel (X i) (X j)).den ∣ common S M :=
      dvd_common (d_pos _ _) (hmax _ (haB i) _ (haB j)) S (hsupp _ (haB i) _ (haB j))
    have hT (i) : p^e ∣ (rel (X i) (z:ℚ)).den :=
      Nat.pow_dvd_of_le_of_pow_dvd (hmin _ (ha i)) (Nat.ordProj_dvd _ _)
    have hpow := local_power_bound X (card_pos.mpr hC).ne' he (common_pos S M hS)
      hX hXi hL (by exact_mod_cast hB _ hz : (0:ℚ) < z) hT
    have hle : (p^e)^(C.card-1) ≤ (p^e)^(3*S.card*S.card) := calc
      _ ≤ common S M := hpow
      _ ≤ M^S.card := common_le _ (zero_lt_one.trans hM).ne'
      _ ≤ ((p^e)^(3*S.card))^S.card := Nat.pow_le_pow_left hME _
      _ = _ := (pow_mul _ _ _).symm
    have hsz := (Nat.pow_le_pow_iff_right (one_lt_pow₀ (hS _ hp).one_lt he.ne')).mp hle
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hC]

/-- The finite quantitative estimate, for positive inputs. -/
theorem card_pos_input_le {B S : Finset ℕ} (hB : ∀ x ∈ B, 0 < x)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hsupp : ∀ x ∈ B, ∀ y ∈ B, (d x y).primeFactors ⊆ S) :
    B.card ≤ 1 + 2*S.card*(1 + 3*S.card*S.card) := by
  classical
  by_cases hsize : 1 < B.card
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hsize
    obtain ⟨⟨u,v⟩,huv,hmax⟩ := (B ×ˢ B).exists_max_image (fun xy => d xy.1 xy.2)
      (show (B ×ˢ B).Nonempty from ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩⟩)
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    let M := d u v
    have hMmax (x) (hx : x ∈ B) (y) (hy : y ∈ B) : d x y ≤ M := hmax (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
    have hM : 1 < M := (d_two (hB _ ha) (hB _ hb) hab).trans (hMmax _ ha _ hb)
    have hneq : u ≠ v := by
      rintro rfl; simp [M,d_self] at hM
    let Z := ({u,v} : Finset ℕ)
    have hZ (z) (hz : z ∈ Z) : z ∈ B := by
      rcases Finset.mem_insert.mp hz with rfl | h; exact hu
      simpa [Finset.mem_singleton.mp h] using hv
    have hZcard : Z.card = 2 := by simp [Z,hneq]
    have anchors (x) (hx : x ∈ B) : ∃ z ∈ Z, 2 ≤ d x z ∧ M ≤ (d x z)^3 := by
      let D := max (d x u) (d x v)
      have h2 : 2 ≤ D := by
        by_cases h : x = u
        · exact (d_two (hB _ hx) (hB _ hv) (h ▸ hneq)).trans (le_max_right _ _)
        · exact (d_two (hB _ hx) (hB _ hu) h).trans (le_max_left _ _)
      have hM' : M ≤ 2*(d x u)*(d x v) := by
        rw [d_comm x u, d_comm x v]
        exact rel_den_triangle (by exact_mod_cast hB _ hu) (by exact_mod_cast hB _ hv) (by exact_mod_cast hB _ hx)
      have hcube : M ≤ D^3 := calc
        M ≤ 2*(d x u)*(d x v) := hM'
        _ ≤ D*D*D := Nat.mul_le_mul (Nat.mul_le_mul h2 (le_max_left _ _)) (le_max_right _ _)
        _ = _ := by ring
      rcases le_total (d x u) (d x v) with h|h
      · refine ⟨v,by simp [Z],?_⟩; simpa [D,max_eq_right h] using And.intro h2 hcube
      · refine ⟨u,by simp [Z],?_⟩; simpa [D,max_eq_left h] using And.intro h2 hcube
    have cover : B ⊆ Z.biUnion (fun z => S.biUnion (cluster B S M z)) := by
      intro x hx
      obtain ⟨z,hz,h2,hcube⟩ := anchors x hx
      obtain ⟨p,hp,hdom⟩ := exists_dominant h2 (hsupp x hx z (hZ z hz))
      refine Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hx,?_⟩⟩⟩
      calc
        M ≤ (d x z)^3 := hcube
        _ ≤ ((p ^ (d x z).factorization p)^S.card)^3 := Nat.pow_le_pow_left hdom _
        _ = _ := by rw [← pow_mul, Nat.mul_comm]
    have group (z) (hz : z ∈ Z) : (S.biUnion (cluster B S M z)).card ≤ S.card*(1+3*S.card*S.card) := calc
      _ ≤ ∑ p ∈ S, (cluster B S M z p).card := Finset.card_biUnion_le
      _ ≤ _ := S.sum_le_card_nsmul _ _ (fun p hp => cluster_card_bound hB hS hM (hZ _ hz) hp hsupp hMmax)
    calc
      B.card ≤ (Z.biUnion (fun z => S.biUnion (cluster B S M z))).card := Finset.card_le_card cover
      _ ≤ ∑ z ∈ Z, (S.biUnion (cluster B S M z)).card := Finset.card_biUnion_le
      _ ≤ Z.card*(S.card*(1+3*S.card*S.card)) := Z.sum_le_card_nsmul _ _ group
      _ ≤ _ := by rw [hZcard, ← Nat.mul_assoc]; omega
  · omega

end Erdos126.PrimeBound

/- Prime factors of the off-diagonal product -/
namespace Erdos126.PrimeBound
open Finset
abbrev pairProd (A : Finset ℕ) : ℕ := ∏ ab ∈ A.offDiag, (ab.1+ab.2)
abbrev S (A : Finset ℕ) := (pairProd A).primeFactors
lemma pairProd_pos (A : Finset ℕ) : 0 < pairProd A := by
  apply Finset.prod_pos
  rintro ⟨a,b⟩ hab; have h := (Finset.mem_offDiag.mp hab).2.2
  dsimp at *; omega
lemma mem_S_iff (A : Finset ℕ) (p : ℕ) :
    p ∈ S A ↔ p.Prime ∧ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ p ∣ a+b := by
  rw [S, Nat.mem_primeFactors_of_ne_zero (pairProd_pos A).ne']
  apply and_congr_right
  intro hp; rw [pairProd, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨⟨a,b⟩,hab,hd⟩; obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hab
    exact ⟨a,ha,b,hb,hne,hd⟩
  · rintro ⟨a,ha,b,hb,hne,hd⟩; exact ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩,hd⟩
lemma supp_subset {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) : (d x y).primeFactors ⊆ S A := by
  by_cases hxy : x = y
  · simp [hxy,d_self]
  · intro p hp; exact (mem_S_iff A p).mpr ⟨Nat.prime_of_mem_primeFactors hp,
      x,hx,y,hy,hxy,(Nat.dvd_of_mem_primeFactors hp).trans (rel_den_dvd_sum x y)⟩
lemma card_remove_zero (A : Finset ℕ) : A.card ≤ (A.erase 0).card + 1 := by
  by_cases h : 0 ∈ A
  · exact (Finset.card_erase_add_one h).ge
  · simp [Finset.erase_eq_of_notMem h]
end Erdos126.PrimeBound

/- Cubic bound for the original finite set -/
namespace Erdos126.PrimeBound
open Finset

theorem card_le_ten_cubes (A : Finset ℕ) (hn : 3 ≤ A.card) : A.card ≤ 10*(S A).card^3 := by
  let B := A.erase 0
  have Bpos (a) (ha : a ∈ B) : 0 < a := Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have Bsub : B ⊆ A := Finset.erase_subset _ _
  have hB := card_pos_input_le (B:=B) (S:=S A) Bpos (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hx _ hy => supp_subset (Bsub hx) (Bsub hy))
  let s := (S A).card
  have hA : A.card ≤ 2+2*s*(1+3*s*s) := calc
    _ ≤ B.card + 1 := card_remove_zero A
    _ ≤ _ := by change B.card ≤ 1+2*s*(1+3*s*s) at hB; omega
  have hs : 1 ≤ s := by
    by_contra! h
    have hzero : s = 0 := by omega
    simp [hzero] at hA
    omega
  have hsq : s ≤ s*s := by simpa using Nat.mul_le_mul_left s hs
  have hcub : s*s ≤ s*s*s := by simpa using Nat.mul_le_mul_left (s*s) hs
  change A.card ≤ 10*s^3
  nlinarith

end Erdos126.PrimeBound

/- Asymptotic consequence -/
namespace Erdos126.PrimeBound
open Filter

theorem tendsto_of_cubic (f : ℕ → ℕ) (hf : ∀ n, 3 ≤ n → n ≤ 10*(f n)^3) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n:ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro K
  let c : ℝ := max K 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right K 1)
  have hC : 0 < 10*c^3 := by positivity
  have hlo := ((isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (inv_pos.mpr hC)
  filter_upwards [hlo, eventually_ge_atTop (3:ℕ)] with n hlog hn
  have h2 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hl := Real.log_pos h2
  change ‖Real.log (n:ℝ) ^ (3:ℝ)‖ ≤ (10*c^3)⁻¹ * ‖(n:ℝ)^(1:ℝ)‖ at hlog
  rw [show Real.log (n:ℝ)^(3:ℝ) = Real.log (n:ℝ)^(3:ℕ) from Real.rpow_natCast _ 3,
    Real.rpow_one, Real.norm_of_nonneg (pow_nonneg hl.le 3), Real.norm_of_nonneg (Nat.cast_nonneg n)] at hlog
  have hsmall := (le_inv_mul_iff₀ hC).mp hlog
  have hfR : (n:ℝ) ≤ 10*(f n:ℝ)^3 := by exact_mod_cast hf n hn
  have hcL : c * Real.log n ≤ (f n:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (Nat.cast_nonneg _)
    rw [mul_pow]; nlinarith
  exact (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_right (le_max_left K 1) hl.le).trans hcL)

end Erdos126.PrimeBound
