import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! Bounded convex splitting sets for residue maps from `ℤ^d` into a prime field. -/

namespace Erdos66.HueLift

open Finset Function
open scoped Pointwise
noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℤ

/-- Integer coefficient box with coordinate halfwidth `r`. -/
def box (d r : ℕ) : Finset (Vec d) := Fintype.piFinset fun _ => Icc (-(r:ℤ)) r

@[simp] theorem mem_box {d r : ℕ} {a : Vec d} : a ∈ box d r ↔ ∀ i, |a i| ≤ (r : ℤ) := by
  simp [box, Fintype.mem_piFinset, abs_le]

@[simp] theorem card_box (d r : ℕ) : (box d r).card = (2*r+1)^d := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

@[simp] theorem zero_mem_box (d r : ℕ) : (0 : Vec d) ∈ box d r := by simp

def resBox {p d : ℕ} (f : Vec d →+ ZMod p) (r : ℕ) : Finset (ZMod p) :=
  (box d r).image f

theorem zero_mem_resBox {p d : ℕ} (f : Vec d →+ ZMod p) (r : ℕ) : 0 ∈ resBox f r := by
  exact mem_image.mpr ⟨0, zero_mem_box _ _, f.map_zero⟩

theorem resBox_add_subset {p d : ℕ} (f : Vec d →+ ZMod p) (a b : ℕ) :
    resBox f a + resBox f b ⊆ resBox f (a+b) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨u+v, mem_box.mpr (fun i => ?_), f.map_add ..⟩
  simpa [Int.natCast_add] using (abs_add_le (u i) (v i)).trans (add_le_add (mem_box.mp hu i) (mem_box.mp hv i))

theorem card_resBox_mul_ge {p d : ℕ} (hp : p.Prime) (f : Vec d →+ ZMod p) (r j : ℕ) :
    min p (1+j*((resBox f r).card-1)) ≤ (resBox f (j*r)).card := by
  induction j with
  | zero =>
    simpa using (min_le_right p 1).trans (card_pos.mpr ⟨_, zero_mem_resBox f 0⟩)
  | succ j ih =>
    have h1 := ZMod.cauchy_davenport hp ⟨_, zero_mem_resBox f (j*r)⟩ ⟨_, zero_mem_resBox f r⟩
    have h2 := card_le_card (resBox_add_subset f (j*r) r)
    have h3 := (card_pos.mpr ⟨_, zero_mem_resBox f r⟩ : 0 < _)
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

theorem injOn_box_of_small_kernel {p d r : ℕ} {f : Vec d →+ ZMod p}
    (hk : ∀ z ∈ box d (2*r), f z = 0 → z = 0) : Set.InjOn f ↑(box d r) := by
  intro a ha b hb hab
  apply sub_eq_zero.mp
  apply hk
  · refine mem_box.mpr (fun i => ?_)
    have h₁ := mem_box.mp ha i
    have h₂ := mem_box.mp hb i
    simp only [Pi.sub_apply, Nat.cast_mul, Nat.cast_ofNat]
    exact (abs_sub _ _).trans (by omega)
  · simpa [map_sub, hab]

theorem resBox_full_of_mul {p d r j : ℕ} [NeZero p] (hp : p.Prime) {f : Vec d →+ ZMod p}
    (hk : ∀ z ∈ box d (2*r), f z = 0 → z = 0)
    (hcard : p ≤ 1+j*((2*r+1)^d-1)) : resBox f (j*r) = univ := by
  have H := card_resBox_mul_ge hp f r j
  have hh : (resBox f r).card = (2*r+1)^d := by
    rw [resBox, card_image_of_injOn (injOn_box_of_small_kernel hk), card_box]
  rw [hh, min_eq_left hcard] at H
  exact (card_eq_iff_eq_univ _).mp <| le_antisymm (card_le_univ _) (by simpa using H)

/-! The canonical lift minimizes squared norm, breaking ties lexicographically. -/

def sqN {d : ℕ} (x : Vec d) : ℤ := ∑ i, x i ^ 2

def key {d : ℕ} (x : Vec d) : Lex (ℤ × Lex (Vec d)) := toLex (sqN x, toLex x)

@[simp] theorem key_le_key {d} {x y : Vec d} : key x ≤ key y ↔
    sqN x ≤ sqN y ∧ (sqN x = sqN y → toLex x ≤ toLex y) :=
  Prod.Lex.toLex_le_toLex'

theorem key_injective {d} : Function.Injective (@key d) := by
  intro x y h
  exact toLex_inj.mp (congrArg Prod.snd (toLex_inj.mp h))

theorem sq_coord_le_sqN {d} (x : Vec d) (i : Fin d) : x i ^ 2 ≤ sqN x := by
  exact single_le_sum (s := univ) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem sqN_bound_of_mem {d r} {x : Vec d} (hx : x ∈ box d r) : sqN x ≤ (d:ℤ) * r^2 := by
  have hf (i : Fin d) : x i ^ 2 ≤ (r:ℤ)^2 := by
    have h := mem_box.mp hx i
    calc x i ^ 2 = |x i| ^ 2 := (sq_abs _).symm
         _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h _
  simpa [sqN] using sum_le_sum (s := univ) (fun i _ => hf i)

theorem mem_box_of_sqN_bound {d r : ℕ} {x : Vec d} (h : sqN x ≤ (d:ℤ) * r^2) :
    x ∈ box d ((d+1)*(r+1)) := by
  apply mem_box.mpr
  intro i
  have hu := (sq_coord_le_sqN x i).trans h
  have hd : (d:ℤ) ≤ (d+1 : ℤ)^2 := by nlinarith [sq_nonneg (d:ℤ)]
  have hr : (r:ℤ)^2 ≤ (r+1 : ℤ)^2 := by nlinarith [Int.natCast_nonneg r]
  have hb : (d:ℤ) * r^2 ≤ ((d+1:ℤ)*(r+1:ℤ))^2 := by
    rw [mul_pow]
    exact mul_le_mul hd hr (sq_nonneg _) (sq_nonneg _)
  push_cast
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  exact hu.trans hb

/-- Existence and midpoint compatibility of a small-norm representative for every coset. -/
theorem exists_min_lift {G : Type*} [AddGroup G] {d r : ℕ} (f : Vec d →+ G)
    (cover : ∀ z, ∃ x ∈ box d r, f x = z) :
    ∃ lift : G → Vec d, (∀ z, f (lift z) = z) ∧
      (∀ z, lift z ∈ box d ((d+1)*(r+1))) ∧
      (∀ z x, f x = z → key (lift z) ≤ key x) := by
  classical
  have aux (z : G) : ∃ x, f x = z ∧ x ∈ box d ((d+1)*(r+1)) ∧
      ∀ y, f y = z → key x ≤ key y := by
    obtain ⟨a, ha, hfa⟩ := cover z
    have ha' := mem_box_of_sqN_bound (sqN_bound_of_mem ha)
    let S := (box d ((d+1)*(r+1))).filter (fun y => f y = z)
    have haS : a ∈ S := mem_filter.mpr ⟨ha', hfa⟩
    obtain ⟨x, hx, hmin⟩ := exists_min_image S key ⟨a, haS⟩
    obtain ⟨hx', hfx⟩ := mem_filter.mp hx
    refine ⟨x, hfx, hx', fun y hy => ?_⟩
    by_cases h : y ∈ box d ((d+1)*(r+1))
    · exact hmin _ (mem_filter.mpr ⟨h,hy⟩)
    · have hsq : sqN a < sqN y := lt_of_not_ge (fun hh => h <| mem_box_of_sqN_bound (hh.trans (sqN_bound_of_mem ha)))
      exact (hmin _ haS).trans <| key_le_key.mpr ⟨hsq.le, fun he => (hsq.ne he).elim⟩
  choose L hL1 hL2 hL3 using aux
  exact ⟨L, hL1, hL2, hL3⟩

theorem sqN_midpoint_add_identity {d : ℕ} {x y m : Vec d} (h : x+y=m+m) (a : Vec d) :
    sqN (x+a) + sqN (y+a) - sqN x - sqN y = 2 * (sqN (m+a) - sqN m) := by
  simp only [sqN, Pi.add_apply, ←sum_add_distrib, ←sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  have hi := congrFun h i
  simp only [Pi.add_apply] at hi
  linear_combination 2 * a i * hi

/-- If two `key`-minimal lifts have an integral midpoint, the midpoint is the
`key`-minimal lift of its own residue. This also controls ties on the boundaries. -/
theorem min_lift_midpoint {G : Type*} [AddGroup G] {d : ℕ} (f : Vec d →+ G)
    (L : G → Vec d) (sec : ∀ z, f (L z) = z)
    (least : ∀ z x, f x = z → key (L z) ≤ key x)
    {s t : G} {m : Vec d} (hm : L s + L t = m+m) : L (f m) = m := by
  apply key_injective
  apply le_antisymm (least _ _ rfl)
  let a := L (f m) - m
  have ha : f a = 0 := by simp [a, map_sub, sec]
  have eqL : m+a = L (f m) := by simp [a]
  have aux (w : G) := key_le_key.mp (least w (L w+a) (by simp [map_add, ha, sec]))
  obtain ⟨h₁,hl₁⟩ := aux s
  obtain ⟨h₂,_⟩ := aux t
  have hsum := sqN_midpoint_add_identity hm a
  rw [←eqL]
  refine key_le_key.mpr ⟨by omega, fun he => ?_⟩
  have hlex := hl₁ (by omega)
  rw [toLex_add] at hlex ⊢
  simpa using show (0:Lex (Vec d)) ≤ toLex a by simpa using hlex

/-- Wrapper using the small-kernel criterion, with the canonical midpoint law. -/
theorem exists_prime_lift {p d r j : ℕ} [NeZero p] (hp : p.Prime) (f : Vec d →+ ZMod p)
    (hk : ∀ z ∈ box d (2*r), f z = 0 → z = 0)
    (hcard : p ≤ 1+j*((2*r+1)^d-1)) :
    ∃ L : ZMod p → Vec d, (∀ z, f (L z) = z) ∧
      (∀ z, L z ∈ box d ((d+1)*(j*r+1))) ∧
      (∀ s t m, L s + L t = m + m → L (f m) = m) := by
  obtain ⟨L,sec,hbox,least⟩ := exists_min_lift f (r := j*r) (fun z => by
    have h : z ∈ resBox f (j*r) := by simp [resBox_full_of_mul hp hk hcard]
    simpa only [resBox, mem_image] using h)
  exact ⟨L,sec,hbox,fun _ _ _ h => min_lift_midpoint f L sec least h⟩

/-- Quantitative canonical chart. The small-kernel norm bound is used in the
form `p ≤ C*H^d` for a nonzero residue-kernel point of coordinate height ≤`H`. -/
theorem exists_prime_lift_of_norm_bound {d C : ℕ} (hd : 0 < d) :
    ∃ K : ℕ, 0 < K ∧ ∀ p : ℕ, (4*(C+1))^d ≤ p → p.Prime →
    ∀ f : Vec d →+ ZMod p, (∀ H (v : Vec d), v ∈ box d H → v ≠ 0 → f v = 0 → p ≤ C*H^d) →
      ∃ L : ZMod p → Vec d, (∀ z, f (L z) = z) ∧
        (∀ z, L z ∈ box d (K * Nat.nthRoot d p)) ∧
        (∀ s t m, L s + L t = m+m → L (f m) = m) := by
  let A := 4 * (C+1)
  let j := (2*A)^d
  refine ⟨(d+1)*(j+1), by positivity, fun p hp_min hp f hs => ?_⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let N := Nat.nthRoot d p
  let r := N / A
  have hA : 0 < A := by dsimp [A]; positivity
  have hN : A ≤ N := (Nat.le_nthRoot_iff hd.ne').mpr hp_min
  have hr : 0 < r := Nat.div_pos hN hA
  have hrN : A*r ≤ N := Nat.mul_div_le N A
  have hNpow : N^d ≤ p := Nat.pow_nthRoot_le_iff.mpr <| Or.inl hd.ne'
  have hNa : N < A*(r+1) := by
    rw [Nat.mul_comm]
    apply (Nat.div_lt_iff_lt_mul hA).mp
    exact Nat.lt_succ_self _
  have hker : ∀ v ∈ box d (2*r), f v = 0 → v = 0 := by
    intro v hv hf; by_contra h
    have H := hs _ v hv h hf
    have hltC : C < (2*(C+1))^d := by
      have hle : 2*(C+1) ≤ (2*(C+1))^d := Nat.le_self_pow hd.ne' _
      omega
    have H' : C*(2*r)^d < N^d := calc
      C*(2*r)^d < (2*(C+1))^d * (2*r)^d := Nat.mul_lt_mul_of_pos_right hltC (by positivity)
      _ = (A*r)^d := by rw [←mul_pow]; congr 1; dsimp [A]; ring
      _ ≤ N^d := Nat.pow_le_pow_left hrN d
    omega
  have hy : p < (N+1)^d := Nat.lt_pow_nthRoot_add_one hd.ne' p
  have hNle : N+1 ≤ (2*A)*r := calc
    N+1 ≤ A*(r+1) := hNa
    _ ≤ A*(2*r) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*A)*r := by ring
  have hlt : r^d < (2*r+1)^d := Nat.pow_lt_pow_left (by omega) hd.ne'
  have hj : p ≤ 1+j*((2*r+1)^d-1) := by
    have h : p < j*r^d := hy.trans_le <| by
      simpa only [j,mul_pow] using Nat.pow_le_pow_left hNle d
    have := Nat.mul_le_mul_left j (show r^d ≤ (2*r+1)^d-1 by omega)
    omega
  obtain ⟨L,hsec,hbox,hmid⟩ := exists_prime_lift hp f hker hj
  refine ⟨L,hsec, fun z => mem_box.mpr (fun i => (mem_box.mp (hbox z) i).trans ?_),hmid⟩
  exact_mod_cast show (d+1)*(j*r+1) ≤ (d+1)*(j+1)*N by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, one_mul]
    have hrN' : r ≤ N := Nat.div_le_self N A
    have := Nat.mul_le_mul_left j hrN'
    omega

/-! Elementary injectivity facts for signed radix expansions (in particular after
clearing fixed number-field denominators). -/

def digitSum {n : ℕ} (b : ℤ) (v : Fin n → ℤ) : ℤ := ∑ i, v i * b^i.val

theorem digitSum_succ {n} (b : ℤ) (v : Fin (n+1) → ℤ) :
    digitSum b v = v 0 + b * digitSum b (v ∘ Fin.succ) := by
  rw [digitSum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, digitSum,
    Finset.mul_sum, Function.comp_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem eq_zero_of_digitSum_eq_zero {n : ℕ} {b : ℤ} (hb : 0 < b)
    {v : Fin n → ℤ} (hm : ∀ i, |v i| < b) (hs : digitSum b v = 0) : v = 0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [digitSum_succ] at hs
    have hdiv : b ∣ v 0 := ⟨-digitSum b (v ∘ Fin.succ), by linear_combination hs⟩
    have h₀ : v 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
      have HH : (v 0).natAbs < (b.natAbs : ℤ) := by simpa [Int.natCast_natAbs, abs_of_pos hb] using hm 0
      exact_mod_cast HH)
    have htail : v ∘ Fin.succ = 0 := ih (fun i => hm i.succ) (by
      rw [h₀, zero_add] at hs
      exact (mul_eq_zero.mp hs).resolve_left hb.ne')
    funext i
    exact Fin.cases h₀ (fun j => congrFun htail j) i

theorem eq_of_digitSum_eq {n : ℕ} {b : ℤ} (hb : 0 < b) {v w : Fin n → ℤ}
    (hm : ∀ i, |v i - w i| < b) (hs : digitSum b v = digitSum b w) : v = w := by
  apply sub_eq_zero.mp
  apply eq_zero_of_digitSum_eq_zero hb hm
  simpa [digitSum, sub_mul, sum_sub_distrib] using sub_eq_zero.mpr hs

theorem midpoint_digits_equal {n : ℕ} {b : ℤ} (hb : 0 < b) {a c e f : Fin n → ℤ}
    {m m' : Fin n → ℤ} (ha : ∀ i, a i+c i = 2*m i) (he : ∀ i, e i+f i = 2*m' i)
    (hm : ∀ i, 0 ≤ m i ∧ m i < b) (hm' : ∀ i, 0 ≤ m' i ∧ m' i < b)
    (hs : digitSum b a + digitSum b c = digitSum b e + digitSum b f) : m = m' := by
  have aux {u v z : Fin n → ℤ} (h : ∀ i, u i+v i=2*z i) :
      digitSum b u + digitSum b v = 2 * digitSum b z := by
    simp only [digitSum, ←sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [←add_mul, h, mul_assoc]
  rw [aux ha, aux he] at hs
  exact eq_of_digitSum_eq hb (fun i => by
    have := hm i; have := hm' i
    rw [abs_lt]; omega) (by omega)

end
end Erdos66.HueLift
