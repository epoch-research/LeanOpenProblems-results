import Mathlib

/-!
# Dense lifted polynomial values on an integer interval

Finite coefficient propagation for f64, line 11. `A` is a finset, so its
cardinality counts distinct ordinates. Clearing the Vandermonde determinant of
a short triple makes the interpolant of the three nearest integers an integer
polynomial. Its residual cannot wrap, and a second, separated triple controls
the leading coefficient. The linear case needs only `P*w` small, not `P^2*w`.
No exponential sum estimates are used.
-/

namespace P773PolarOsc

open Finset

/-- Definitionally the same lifted near-integer relation as `P773Osc1D.ZNear`. -/
def ZNear (x w : ℝ) : Prop := ∃ m : ℤ, |x - (m : ℝ)| ≤ w

/-- Pigeonhole into bins of width `8*K`. Some bin contains three hits. -/
theorem short_triple {P K : ℝ} (hK : 0 < K) (hP : 8*K ≤ P) (A : Finset ℤ)
    (hc : P/K ≤ A.card) (hb : ∀ y ∈ A, |(y:ℝ)| ≤ P) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a < b ∧ b < c ∧ (c:ℝ)-a ≤ 8*K := by
  classical
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hS : 0 < 8*K := by positivity
  let bin (y : ℤ) := ⌊((y:ℝ)+P)/(8*K)⌋
  let top := ⌊(2*P)/(8*K)⌋
  let T := Icc (0:ℤ) top
  have hm (y : ℤ) (hy : y ∈ A) : bin y ∈ T := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hb y hy)
    exact mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hS.le),
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hS.le)⟩
  have ht : 0 ≤ top := Int.floor_nonneg.mpr (by positivity)
  have hcard : (T.card:ℝ) = (top:ℝ) + 1 := by
    exact_mod_cast (by simpa [T] using Int.card_Icc_of_le 0 top (by omega))
  have hlt : T.card * 2 < A.card := by
    have he : (2*P)/(8*K) = (P/K)/4 := by ring
    have hf : (top:ℝ) ≤ (P/K)/4 := he ▸ Int.floor_le ((2*P)/(8*K))
    have h8 : 8 ≤ P/K := (le_div_iff₀ hK).mpr hP
    have h : (T.card:ℝ) * 2 < A.card := by linarith
    exact_mod_cast h
  obtain ⟨q,_,hq⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hlt
  let B := A.filter fun y => bin y = q
  change 2 < B.card at hq
  let f := B.orderEmbOfFin rfl
  let i : Fin B.card := ⟨0, by omega⟩
  let j : Fin B.card := ⟨1, by omega⟩
  let k : Fin B.card := ⟨2, hq⟩
  have hmem (s : Fin B.card) := mem_filter.mp (B.orderEmbOfFin_mem rfl s)
  refine ⟨f i, (hmem i).1, f j, (hmem j).1, f k, (hmem k).1,
    f.strictMono (show (0:ℕ) < 1 by decide),
    f.strictMono (show (1:ℕ) < 2 by decide), ?_⟩
  have hh : bin (f i) = bin (f k) := (hmem i).2.trans (hmem k).2.symm
  have h₀ : (bin (f i):ℝ) ≤ ((f i:ℝ)+P)/(8*K) := Int.floor_le _
  have h₂ : ((f k:ℝ)+P)/(8*K) < (bin (f k):ℝ)+1 := Int.lt_floor_add_one _
  rw [← hh] at h₂
  have h : ((f k:ℝ)+P)/(8*K) - ((f i:ℝ)+P)/(8*K) ≤ 1 := by linarith
  rw [← sub_div] at h
  linarith only [(div_le_iff₀ hS).mp h]

private lemma rank_gap {n : ℕ} (f : Fin n ↪o ℤ) (i k : ℕ) (h : i+k < n) :
    f ⟨i, by omega⟩ + k ≤ f ⟨i+k, h⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ih (by omega : i+k < n)
    have h₂ : f ⟨i+k, by omega⟩ < f ⟨i+(k+1), h⟩ := f.strictMono (by exact_mod_cast Nat.lt_succ_self (i+k))
    push_cast; omega

/-- Take ranks `0`, `⌊#A/3⌋`, `2⌊#A/3⌋`. Distinct integer values are at least
one apart per rank, giving two consecutive gaps of at least `P/(4*K)`. -/
theorem far_triple {P K : ℝ} (hK : 0 < K) (hP : 8*K ≤ P) (A : Finset ℤ)
    (hc : P/K ≤ A.card) : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      P/(4*K) ≤ (b:ℝ)-a ∧ P/(4*K) ≤ (c:ℝ)-b := by
  have h8 : (8:ℝ) ≤ A.card := ((le_div_iff₀ hK).mpr hP).trans hc
  have hn : 8 ≤ A.card := by exact_mod_cast h8
  let k := A.card / 3
  have h : k+k < A.card := by dsimp [k]; omega
  let f := A.orderEmbOfFin rfl
  let i₀ : Fin A.card := ⟨0, by omega⟩
  let i₁ : Fin A.card := ⟨k, by omega⟩
  let i₂ : Fin A.card := ⟨k+k, h⟩
  have h₁ : f i₀ + k ≤ f i₁ := by simpa [i₀,i₁] using rank_gap f 0 k (by omega)
  have h₂ : f i₁ + k ≤ f i₂ := rank_gap f k k h
  have hk : (A.card:ℝ) ≤ 4*(k:ℝ) := by exact_mod_cast (show A.card ≤ 4*k from by dsimp [k]; omega)
  have hk' : P/(4*K) ≤ (k:ℝ) := by rw [show P/(4*K) = (P/K)/4 by ring]; linarith
  have h₁' : (f i₀:ℝ) + k ≤ f i₁ := by exact_mod_cast h₁
  have h₂' : (f i₁:ℝ) + k ≤ f i₂ := by exact_mod_cast h₂
  exact ⟨_, A.orderEmbOfFin_mem rfl i₀, _, A.orderEmbOfFin_mem rfl i₁, _, A.orderEmbOfFin_mem rfl i₂,
    by change _ ≤ (f i₁:ℝ)-f i₀; linarith, by change _ ≤ (f i₂:ℝ)-f i₁; linarith⟩

private lemma box_gap {P : ℝ} {A : Finset ℤ} (hb : ∀ y ∈ A, |(y:ℝ)| ≤ P)
    {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) : |(x:ℝ)-y| ≤ 2*P :=
  (abs_sub _ _).trans (by linarith only [hb x hx, hb y hy])

/-- Two real lifts differing by an integer agree if their absolute sizes sum to `< 1`. -/
private lemma no_wrap {n : ℤ} {r s : ℝ} (he : (n:ℝ) = r-s) (hs : |r|+|s| < 1) : r = s := by
  have h : |(n:ℝ)| < 1 := by rw [he]; exact (abs_sub _ _).trans_lt hs
  have h' : |n| < (1:ℤ) := by exact_mod_cast h
  rw [abs_lt] at h'
  have hn : n = 0 := by omega
  rw [hn, Int.cast_zero] at he
  linarith

/-- Propagation for an affine phase. The intercept is arbitrary, and the only
small-window condition is `6*P*w < 1`. -/
theorem linear_propagation {P K w l β : ℝ} (hK : 0 < K) (hP : 8*K ≤ P)
    (hw : 0 ≤ w) (hsmall : 6*P*w < 1) (A : Finset ℤ) (hc : P/K ≤ A.card)
    (hb : ∀ y ∈ A, |(y:ℝ)| ≤ P) (hh : ∀ y ∈ A, ZNear (l*y+β) w) :
    ∃ D : ℤ, 1 ≤ D ∧ (D:ℝ) ≤ 8*K ∧ ZNear (D*l) (64*K^2*w/P) := by
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  let m (y : ℤ) := round (l*y+β)
  let E (y : ℤ) := l*y+β - (m y:ℝ)
  have hE (y : ℤ) (hy : y ∈ A) : |E y| ≤ w := by
    obtain ⟨n,hn⟩ := hh y hy
    exact (round_le _ n).trans hn
  obtain ⟨a,ha,_,_,b,hb',hab,hbc,hspan⟩ := short_triple hK hP A hc hb
  let D := b-a
  let N := m b-m a
  have hd : 1 ≤ D := by dsimp [D]; omega
  have hd0 : (0:ℝ) ≤ D := by exact_mod_cast (by omega : 0 ≤ D)
  have hd' : (D:ℝ) ≤ 8*K := by simpa [D] using hspan
  let R (y : ℤ) := ((b:ℝ)-y)*E a + ((y:ℝ)-a)*E b
  have term {i j k : ℤ} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) :
      |((i:ℝ)-j)*E k| ≤ (2*P)*w := by
    rw [abs_mul]; gcongr
    · exact box_gap hb hi hj
    · exact hE k hk
  have hR (y : ℤ) (hy : y ∈ A) : |R y| ≤ (D:ℝ)*w := by
    let n := D*m y - ((b-y)*m a + (y-a)*m b)
    have he : (n:ℝ) = R y - (D:ℝ)*E y := by simp only [n,R,D,E,Int.cast_sub,Int.cast_add,Int.cast_mul]; ring
    have h₁ : |R y| ≤ 2*P*w + 2*P*w := (abs_add_le _ _).trans (add_le_add (term hb' hy ha) (term hy ha hb'))
    have h₂ : |(D:ℝ)*E y| ≤ 2*P*w := by simpa only [D, Int.cast_sub] using term hb' ha hy
    rw [no_wrap he (by linarith only [h₁,h₂,hsmall]), abs_mul, abs_of_nonneg hd0]
    exact mul_le_mul_of_nonneg_left (hE y hy) hd0
  obtain ⟨x,hx,y,hy,_,_,hfar,_⟩ := far_triple hK hP A hc
  have hg : 0 ≤ (y:ℝ)-x := le_trans (by positivity : 0 ≤ P/(4*K)) hfar
  have hid : ((D:ℝ)*l-N)*((y:ℝ)-x) = R y - R x := by simp only [D,N,R,E,Int.cast_sub]; ring
  have hf : |(D:ℝ)*l-N| * (P/(4*K)) ≤ 2*((D:ℝ)*w) := calc
    _ ≤ |(D:ℝ)*l-N| * ((y:ℝ)-x) := mul_le_mul_of_nonneg_left hfar (abs_nonneg _)
    _ = |R y - R x| := by rw [← hid, abs_mul, abs_of_nonneg hg]
    _ ≤ _ := (abs_sub _ _).trans (by linarith only [hR y hy, hR x hx])
  refine ⟨D,hd,hd',N,(le_div_iff₀ hP0).mpr ?_⟩
  calc
    _ = (|(D:ℝ)*l-N| * (P/(4*K))) * (4*K) := by field_simp
    _ ≤ (2*((8*K)*w)) * (4*K) := mul_le_mul_of_nonneg_right (hf.trans (by gcongr)) (by positivity)
    _ = _ := by ring

private def lag {R : Type*} [CommRing R] (a b c u v t x : R) : R :=
  (c-b)*(x-b)*(x-c)*u - (c-a)*(x-a)*(x-c)*v + (b-a)*(x-a)*(x-b)*t

private lemma abs_three (r s t : ℝ) : |r-s+t| ≤ |r|+|s|+|t| :=
  (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)

/-- Divide a second-difference identity by the full span `z-x`. The other
two gaps remain on the left, each costing at most one inverse separation. -/
private lemma far_lead {x y z u v t q W L : ℝ} (hL : 0 < L) (h₁ : L ≤ y-x) (h₂ : L ≤ z-y)
    (hu : |u| ≤ W) (hv : |v| ≤ W) (ht : |t| ≤ W)
    (he : (y-x)*(z-y)*(z-x)*q = (z-y)*u - (z-x)*v + (y-x)*t) :
    |q| * L^2 ≤ 2*W := by
  have hxy : 0 ≤ y-x := hL.le.trans h₁
  have hyz : 0 ≤ z-y := hL.le.trans h₂
  have hxz : 0 < z-x := by linarith
  apply (mul_le_mul_iff_left₀ hxz).mp
  calc
    _ ≤ (|q| * ((y-x)*(z-y))) * (z-x) := by rw [sq]; gcongr
    _ = |(y-x)*(z-y)*(z-x)*q| := by simp only [abs_mul,abs_of_nonneg hxy,abs_of_nonneg hyz,abs_of_pos hxz]; ring
    _ = _ := congrArg abs he
    _ ≤ |(z-y)*u| + |(z-x)*v| + |(y-x)*t| := abs_three _ _ _
    _ ≤ (z-y)*W + (z-x)*W + (y-x)*W := by
      simp only [abs_mul,abs_of_nonneg hxy,abs_of_nonneg hyz,abs_of_pos hxz]; gcongr
    _ = _ := by ring

/-- Quadratic propagation: three short hits determine an integer polynomial
after clearing `D=(b-a)(c-a)(c-b)`. Its residual at every hit is bounded
by `D*w` without any reduction modulo one. Three far hits refine the leading
coefficient on the very same denominator. -/
theorem quadratic_propagation {P K w v s t : ℝ} (hK : 0 < K) (hP : 8*K ≤ P)
    (hw : 0 ≤ w) (hsmall : 128*K*P^2*w < 1) (A : Finset ℤ) (hc : P/K ≤ A.card)
    (hb : ∀ y ∈ A, |(y:ℝ)| ≤ P) (hh : ∀ y ∈ A, ZNear (v*y^2+s*y+t) w) :
    ∃ D : ℤ, 1 ≤ D ∧ (D:ℝ) ≤ (8*K)^3 ∧ ZNear (D*v) (16384*K^5*w/P^2) := by
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  let m (y : ℤ) := round (v*y^2+s*y+t)
  let E (y : ℤ) := v*y^2+s*y+t - (m y:ℝ)
  have hE (y : ℤ) (hy : y ∈ A) : |E y| ≤ w := by
    obtain ⟨n,hn⟩ := hh y hy
    exact (round_le _ n).trans hn
  obtain ⟨a,ha,b,hb',c,hc',hab,hbc,hspan⟩ := short_triple hK hP A hc hb
  let D := (b-a)*(c-a)*(c-b)
  let N := (c-b)*m a - (c-a)*m b + (b-a)*m c
  have hD : 0 < D := mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))) (sub_pos.mpr hbc)
  have hd0 : (0:ℝ) ≤ D := by exact_mod_cast hD.le
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  have hbc' : (b:ℝ) < c := by exact_mod_cast hbc
  have small {i j : ℤ} (h : (i:ℝ) ≤ j) (h' : (j:ℝ)-i ≤ (c:ℝ)-a) : |(j:ℝ)-i| ≤ 8*K := by
    rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact h'.trans hspan
  have h₀ := small hab'.le (by linarith)
  have h₁ := small (hab'.trans hbc').le le_rfl
  have h₂ := small hbc'.le (by linarith)
  have hd' : (D:ℝ) ≤ (8*K)^3 := by
    simp only [D, Int.cast_sub, Int.cast_mul, pow_succ, pow_zero, one_mul]
    gcongr <;> linarith
  let R (y : ℤ) : ℝ := lag a b c (E a) (E b) (E c) (y:ℝ)
  let B := (8*K)*(2*P)*(2*P)*w
  have term {g : ℝ} (hg : |g| ≤ 8*K) {i j k l r : ℤ}
      (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (hl : l ∈ A) (hr : r ∈ A) :
      |g*((i:ℝ)-j)*((k:ℝ)-l)*E r| ≤ B := by
    simp only [B, abs_mul]
    gcongr
    · exact box_gap hb hi hj
    · exact box_gap hb hk hl
    · exact hE r hr
  have hR (y : ℤ) (hy : y ∈ A) : |R y| ≤ (D:ℝ)*w := by
    let n := D*m y - lag a b c (m a) (m b) (m c) y
    have he : (n:ℝ) = R y - (D:ℝ)*E y := by
      simp only [n,R,D,E,lag,Int.cast_mul,Int.cast_add,Int.cast_sub]; ring
    have h₃ : |R y| ≤ B+B+B := (abs_three _ _ _).trans
      (add_le_add (add_le_add (term h₂ hy hb' hy hc' ha) (term h₁ hy ha hy hc' hb')) (term h₀ hy ha hy hb' hc'))
    have h₄ : |(D:ℝ)*E y| ≤ B := by simpa only [D,Int.cast_mul,Int.cast_sub] using term h₀ hc' ha hc' hb' hy
    have hB : B+B+B+B < 1 := by dsimp [B]; linarith only [hsmall]
    rw [no_wrap he (by linarith only [h₃,h₄,hB]), abs_mul, abs_of_nonneg hd0]
    exact mul_le_mul_of_nonneg_left (hE y hy) hd0
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := far_triple hK hP A hc
  have hf : |(D:ℝ)*v-N| * (P/(4*K))^2 ≤ 2*((D:ℝ)*w) := by
    apply far_lead (by positivity) hxy hyz (hR x hx) (hR y hy) (hR z hz)
    simp only [D,N,R,E,lag,Int.cast_sub,Int.cast_add,Int.cast_mul]; ring
  refine ⟨D,by omega,hd',N,(le_div_iff₀ (sq_pos_of_pos hP0)).mpr ?_⟩
  calc
    _ = (|(D:ℝ)*v-N| * (P/(4*K))^2) * (4*K)^2 := by field_simp
    _ ≤ (2*((8*K)^3*w)) * (4*K)^2 := mul_le_mul_of_nonneg_right (hf.trans (by gcongr)) (by positivity)
    _ = _ := by ring

private lemma absorb {K : ℝ} (hK : 2 ≤ K) (i j : ℕ) :
    (2:ℝ)^i * K^j ≤ K^(i+j) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hK i) (by positivity)

/-- Unabsorbed common denominator, with just powers of `K` in the conclusion.
The multiplier includes `d`; `1 ≤ d ≤ K` bounds its cost. Take `d=1` for the
ordinary unscaled phase. -/
theorem quadratic_propagation_common {P K w v s t : ℝ} {d : ℤ}
    (hK : 2 ≤ K) (hP : 8*K ≤ P) (hw : 0 ≤ w) (hsmall : 128*K*P^2*w < 1)
    (hd : 1 ≤ d) (hdK : (d:ℝ) ≤ K) (A : Finset ℤ) (hc : P/K ≤ A.card)
    (hb : ∀ y ∈ A, |(y:ℝ)| ≤ P) (hh : ∀ y ∈ A, ZNear (d*(v*y^2+s*y+t)) w) :
    ∃ D : ℤ, 1 ≤ D ∧ (D:ℝ) ≤ K^13 ∧ ZNear (D*v) (K^19*w/P^2) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨q,hq,hq',n,hn⟩ := quadratic_propagation (v := d*v) (s := d*s) (t := d*t)
    hK0 hP hw hsmall A hc hb (fun y hy => by simpa only [mul_add, mul_assoc] using hh y hy)
  have hqd : 0 < q*d := mul_pos (by omega) (by omega)
  refine ⟨q*d,by omega,?_,n,?_⟩
  · rw [Int.cast_mul]
    calc
      _ ≤ (8*K)^3*K := mul_le_mul hq' hdK (by exact_mod_cast (show 0 ≤ d by omega)) (by positivity)
      _ ≤ _ := by convert absorb hK 9 4 using 1; ring
  · have h : 16384*K^5 ≤ K^19 := by convert absorb hK 14 5 using 1; ring
    rw [Int.cast_mul, mul_assoc]; exact hn.trans (by gcongr)

/-- Affine counterpart of `quadratic_propagation_common`. -/
theorem linear_propagation_common {P K w l β : ℝ} {d : ℤ}
    (hK : 2 ≤ K) (hP : 8*K ≤ P) (hw : 0 ≤ w) (hsmall : 6*P*w < 1)
    (hd : 1 ≤ d) (hdK : (d:ℝ) ≤ K) (A : Finset ℤ) (hc : P/K ≤ A.card)
    (hb : ∀ y ∈ A, |(y:ℝ)| ≤ P) (hh : ∀ y ∈ A, ZNear (d*(l*y+β)) w) :
    ∃ D : ℤ, 1 ≤ D ∧ (D:ℝ) ≤ K^5 ∧ ZNear (D*l) (K^8*w/P) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨q,hq,hq',n,hn⟩ := linear_propagation (l := d*l) (β := d*β)
    hK0 hP hw hsmall A hc hb (fun y hy => by simpa only [mul_add, mul_assoc] using hh y hy)
  have hqd : 0 < q*d := mul_pos (by omega) (by omega)
  refine ⟨q*d,by omega,?_,n,?_⟩
  · rw [Int.cast_mul]
    calc
      _ ≤ (8*K)*K := mul_le_mul hq' hdK (by exact_mod_cast (show 0 ≤ d by omega)) (by positivity)
      _ ≤ _ := by convert absorb hK 3 2 using 1; ring
  · have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
    have h : 64*K^2 ≤ K^8 := by convert absorb hK 6 2 using 1; ring
    rw [Int.cast_mul, mul_assoc]; exact hn.trans (by gcongr)

/-- Interface to a pointwise inverse theorem such as `P773Osc1D.quadratic_inverse`:
freeze any choice of local denominators at a loss of at most `Q` in density. -/
theorem freeze_denominator {F : ℤ → ℝ} {Q w : ℝ} (hQ : 1 ≤ Q) (A : Finset ℤ)
    (hh : ∀ y ∈ A, ∃ d : ℤ, 1 ≤ d ∧ (d:ℝ) ≤ Q ∧ ZNear (d*F y) w) :
    ∃ d : ℤ, 1 ≤ d ∧ (d:ℝ) ≤ Q ∧ ∃ B ⊆ A, (A.card:ℝ)/Q ≤ B.card ∧
      ∀ y ∈ B, ZNear (d*F y) w := by
  classical
  choose f hf using (show ∀ y : ℤ, ∃ d : ℤ, y ∈ A → 1 ≤ d ∧ (d:ℝ) ≤ Q ∧ ZNear (d*F y) w by
    intro y
    by_cases hy : y ∈ A
    · obtain ⟨d,hd⟩ := hh y hy; exact ⟨d,fun _ => hd⟩
    · exact ⟨1,fun h => (hy h).elim⟩)
  let T := Icc (1:ℤ) ⌊Q⌋
  have ht : 1 ≤ ⌊Q⌋ := Int.le_floor.mpr (by simpa using hQ)
  have hc : (T.card:ℝ) = (⌊Q⌋:ℝ) := by
    exact_mod_cast (by simpa [T] using Int.card_Icc_of_le 1 ⌊Q⌋ (by omega))
  have maps (y : ℤ) (hy : y ∈ A) : f y ∈ T :=
    mem_Icc.mpr ⟨(hf y hy).1, Int.le_floor.mpr (hf y hy).2.1⟩
  have hQ0 : 0 < Q := by linarith
  have hc' : T.card • ((A.card:ℝ)/Q) ≤ (A.card:ℝ) := by
    rw [nsmul_eq_mul,hc]
    calc
      _ ≤ Q*((A.card:ℝ)/Q) := mul_le_mul_of_nonneg_right (Int.floor_le Q) (by positivity)
      _ = _ := by field_simp
  obtain ⟨d,hd,hB⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps ⟨1,mem_Icc.mpr ⟨le_rfl,ht⟩⟩ hc'
  refine ⟨d,(mem_Icc.mp hd).1,Int.le_floor.mp (mem_Icc.mp hd).2,_,filter_subset _ _,hB,?_⟩
  intro y hy
  obtain ⟨hy',he⟩ := mem_filter.mp hy
  exact he ▸ (hf y hy').2.2

end P773PolarOsc
