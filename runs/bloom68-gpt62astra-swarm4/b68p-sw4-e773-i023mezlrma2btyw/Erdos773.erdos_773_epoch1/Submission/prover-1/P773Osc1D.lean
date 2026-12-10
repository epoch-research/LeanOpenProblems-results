import Mathlib

/-!
# A finite inverse theorem for interval quadratic sums

`e x` is the real additive character of period one. The argument uses one exact
Weyl difference, the geometric-series bound, and a near-pair/far-pair argument
on the resulting set of integer hits. All scales and frequencies are real.
-/

namespace P773Osc1D

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Distance at most `w` from an integer, without choosing a fundamental domain. -/
def ZNear (x w : ℝ) : Prop := ∃ m : ℤ, |x - (m : ℝ)| ≤ w

/-- `exp(2 π i x)`. -/
def e (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp [e, mul_add, Complex.exp_add]

@[simp] lemma e_int (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I m using 2; ring

lemma e_sub_int (x : ℝ) (m : ℤ) : e (x - m) = e x := by
  simpa using (e_add (x - m) m).symm

lemma conj_e (x : ℝ) : conj (e x) = e (-x) := by
  simp [e, ← Complex.exp_conj, map_ofNat]

/-- A quantitative chord bound at the nearest integer. -/
lemma chord_lower (u : ℝ) : 4 * |u - (round u : ℝ)| ≤ ‖e u - 1‖ := by
  let v := u - (round u : ℝ)
  have hv : |v| ≤ 1 / 2 := abs_sub_round _
  have hπ := Real.pi_pos
  have hj := Real.mul_abs_le_abs_sin (x := Real.pi * v) (by
    rw [abs_mul, abs_of_pos hπ]; linarith [mul_le_mul_of_nonneg_left hv hπ.le])
  rw [abs_mul, abs_of_pos hπ] at hj
  have hc : 2 / Real.pi * (Real.pi * |v|) = 2 * |v| := by field_simp
  rw [hc] at hj
  rw [← e_sub_int u (round u)]
  change 4 * |v| ≤ ‖e v - 1‖
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * v / 2 = Real.pi * v by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

lemma chord_upper (u : ℝ) : ‖e u - 1‖ ≤ 8 * |u| := by
  calc
    _ ≤ ‖2 * Real.pi * u‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ ≤ _ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg u)]

/-- The telescoping identity behind the interval geometric series; works even
for reversed endpoints. -/
private lemma shift_one (a b : ℤ) (z : ℤ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖∑ x ∈ Icc a b, (z (x + 1) - z x)‖ ≤ 2 := by
  rw [Int.Icc_eq_finset_map, sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  let g (i : ℕ) := z (a + i)
  have he (i : ℕ) : z (a + i + 1) - z (a + i) = g (i + 1) - g i := by simp [g, add_assoc]
  simp_rw [he]
  rw [sum_range_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (hz _) (hz _)).trans_eq (by norm_num))

/-- Uniform geometric-series estimate. The product formulation includes integral slopes. -/
theorem linear_geometric (a b : ℤ) (u v : ℝ) :
    |u - (round u : ℝ)| * ‖∑ x ∈ Icc a b, e (u * x + v)‖ ≤ 1 := by
  let z (x : ℤ) := e (u * x + v)
  have he (x : ℤ) : z (x + 1) - z x = (e u - 1) * z x := by
    simp only [z, Int.cast_add, Int.cast_one]
    rw [show u * ((x:ℝ) + 1) + v = u + (u * x + v) by ring, e_add]; ring
  have h := shift_one a b z (fun x => (norm_e _).le)
  simp_rw [he] at h
  rw [← mul_sum, norm_mul] at h
  change |u - (round u : ℝ)| * ‖∑ x ∈ Icc a b, z x‖ ≤ 1
  linarith [mul_le_mul_of_nonneg_right (chord_lower u) (norm_nonneg (∑ x ∈ Icc a b, z x))]

/-- The integer overlap `J ∩ (J-h)`. -/
def overlap (a b h : ℤ) := Icc (max a (a - h)) (min b (b - h))

/-- The exact finite quadratic Weyl difference, followed by just one triangle inequality. -/
theorem weyl_difference (a b : ℤ) (t s : ℝ) :
    ‖∑ x ∈ Icc a b, e (t * x ^ 2 + s * x)‖ ^ 2 ≤
      ∑ h ∈ Icc (a-b) (b-a), ‖∑ x ∈ overlap a b h,
        e ((2*t*h) * x + (t * h ^ 2 + s * h))‖ := by
  let z (x : ℤ) := e (t * x ^ 2 + s * x)
  let J := Icc a b
  let D := Icc (a-b) (b-a)
  let S := ∑ x ∈ J, z x
  let f (h x : ℤ) := e ((2*t*h) * x + (t * h ^ 2 + s*h))
  have he : S * conj S = ∑ h ∈ D, ∑ x ∈ overlap a b h, f h x := by
    calc
      S * conj S = ∑ p ∈ J ×ˢ J, z p.1 * conj (z p.2) := by
        simp only [S, map_sum, sum_mul, mul_sum, sum_product]
        rw [sum_comm]
      _ = _ := by
        rw [sum_sigma']
        apply sum_nbij' (fun p => (⟨p.1 - p.2, p.2⟩ : Σ _ : ℤ, ℤ))
          (fun p => (p.1 + p.2, p.2))
        · rintro ⟨x,y⟩ hxy
          simp only [J, mem_product, mem_Icc] at hxy
          simp only [D, mem_sigma, overlap, mem_Icc, max_le_iff, le_min_iff]; omega
        · rintro ⟨h,x⟩ hx
          simp only [mem_sigma, overlap, mem_Icc, max_le_iff, le_min_iff] at hx
          simp only [J, mem_product, mem_Icc]; omega
        · rintro ⟨x,y⟩ _; simp
        · rintro ⟨h,x⟩ _; simp
        · rintro ⟨x,y⟩ _
          simp only [z, f, conj_e, ← e_add, Int.cast_sub]
          congr 1; ring
  calc
    ‖S‖ ^ 2 = ‖S * conj S‖ := by rw [norm_mul, Complex.norm_conj]; ring
    _ ≤ _ := by rw [he]; exact norm_sum_le _ _

private lemma card_box (A : Finset ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, |(x:ℝ)| ≤ R) : (A.card : ℝ) ≤ 2*R+1 := by
  have hf : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  have hs : A ⊆ Icc (-⌊R⌋) ⌊R⌋ := by
    intro x hx
    obtain ⟨hl,hu⟩ := abs_le.mp (hA x hx)
    exact mem_Icc.mpr ⟨by
      have hh : -x ≤ ⌊R⌋ := Int.le_floor.mpr (by push_cast; linarith)
      omega, Int.le_floor.mpr hu⟩
  have hc := Int.card_Icc_of_le (a := -⌊R⌋) (b := ⌊R⌋) (by omega)
  have hd : ((Icc (-⌊R⌋) ⌊R⌋).card : ℝ) = (⌊R⌋:ℝ) + 1 - (- (⌊R⌋:ℝ)) := by exact_mod_cast hc
  have he : (A.card:ℝ) ≤ ((Icc (-⌊R⌋) ⌊R⌋).card : ℝ) := by exact_mod_cast card_le_card hs
  linarith [Int.floor_le R]

/-- One Weyl difference produces `X/B` integer shifts in the `B/X` window.
There is no logarithm in either estimate. -/
theorem many_hits {X K B t s : ℝ} {a b : ℤ} (hX : 1 ≤ X) (hK : 0 < K)
    (hB : 8*K^2 ≤ B) (hJ : ∀ x ∈ Icc a b, |(x:ℝ)| ≤ X)
    (hS : X/K ≤ ‖∑ x ∈ Icc a b, e (t*x^2 + s*x)‖) :
    ∃ A : Finset ℤ, X/B ≤ A.card ∧
      ∀ h ∈ A, |(h:ℝ)| ≤ 2*X ∧ |2*t*h - (round (2*t*h) : ℝ)| ≤ B/X := by
  classical
  have hX0 : 0 < X := by linarith
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  let D := Icc (a-b) (b-a)
  let hit (h : ℤ) := |2*t*h - (round (2*t*h) : ℝ)| ≤ B/X
  let A := D.filter hit
  have hD (h : ℤ) (hh : h ∈ D) : |(h:ℝ)| ≤ 2*X := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hh
    have hab : a ≤ b := by omega
    have ha := abs_le.mp (hJ a (mem_Icc.mpr ⟨le_rfl,hab⟩))
    have hb := abs_le.mp (hJ b (mem_Icc.mpr ⟨hab,le_rfl⟩))
    have hl' : (a:ℝ) - b ≤ h := by exact_mod_cast hl
    have hu' : (h:ℝ) ≤ b - a := by exact_mod_cast hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcD : (D.card:ℝ) ≤ 5*X := (card_box D (by positivity) hD).trans (by linarith)
  refine ⟨A, ?_, fun h hh => ⟨hD h (mem_filter.mp hh).1, (mem_filter.mp hh).2⟩⟩
  let F (h : ℤ) := ‖∑ x ∈ overlap a b h, e ((2*t*h)*x + (t*h^2+s*h))‖
  have hF (h : ℤ) : F h ≤ (if hit h then 3*X else 0) + X/B := by
    have hxB : 0 ≤ X/B := by positivity
    by_cases hh : hit h
    · rw [if_pos hh]
      have hc := card_box (overlap a b h) hX0.le (fun x hx => hJ x (by
        simp only [overlap, mem_Icc, max_le_iff, le_min_iff] at hx; exact mem_Icc.mpr ⟨hx.1.1, hx.2.1⟩))
      have he := norm_sum_le (overlap a b h) (fun x : ℤ => e ((2*t*h)*x + (t*h^2+s*h)))
      simp only [norm_e, sum_const, nsmul_eq_mul, mul_one] at he
      change F h ≤ _ at he
      linarith
    · rw [if_neg hh, zero_add]
      have he := linear_geometric (max a (a-h)) (min b (b-h)) (2*t*h) (t*h^2+s*h)
      change |2*t*h - (round (2*t*h):ℝ)| * F h ≤ 1 at he
      have hd := (div_lt_iff₀ hX0).mp (lt_of_not_ge hh)
      apply (le_div_iff₀ hB0).mpr
      calc
        F h * B ≤ F h * (|2*t*h - (round (2*t*h):ℝ)| * X) :=
          mul_le_mul_of_nonneg_left hd.le (norm_nonneg _)
        _ = (|2*t*h - (round (2*t*h):ℝ)| * F h) * X := by ring
        _ ≤ 1 * X := mul_le_mul_of_nonneg_right he hX0.le
        _ = X := one_mul _
  have hsum := (pow_le_pow_left₀ (by positivity : 0 ≤ X/K) hS 2).trans (weyl_difference a b t s)
  change (X/K)^2 ≤ ∑ h ∈ D, F h at hsum
  have hu := sum_le_sum (s := D) (fun h _ => hF h)
  rw [sum_add_distrib, ← sum_filter] at hu
  simp only [sum_const, nsmul_eq_mul] at hu
  change ∑ h ∈ D, F h ≤ A.card * (3*X) + D.card * (X/B) at hu
  by_contra! hn
  have hlt : (X/K)^2 < (X/K)^2 := calc
    (X/K)^2 ≤ _ := hsum.trans hu
    _ < X/B * (3*X) + (5*X) * (X/B) := add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_right hn (by positivity)) (mul_le_mul_of_nonneg_right hcD (by positivity))
    _ = 8*X^2 / B := by ring
    _ ≤ (X/K)^2 := by
      rw [div_pow, div_le_div_iff₀ hB0 (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hB (sq_nonneg X)]
  exact hlt.false

private lemma near_pair {X B : ℝ} (hB : 32 ≤ B) (hX : B^4 ≤ X) (A : Finset ℤ)
    (hc : X/B ≤ A.card) (hs : ∀ x ∈ A, |(x:ℝ)| ≤ 2*X) :
    ∃ x ∈ A, ∃ y ∈ A, x < y ∧ (y:ℝ) - x ≤ B^2 := by
  classical
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hB2 : 0 < B^2 := by positivity
  have hM : 1 ≤ X/B^2 := (one_le_div hB2).mpr ((pow_le_pow_right₀ hB1 (by decide : 2 ≤ 4)).trans hX)
  let f (x : ℤ) := ⌊(x:ℝ)/B^2⌋
  have him : ((A.image f).card:ℝ) ≤ 2*(2*X/B^2+1)+1 := by
    apply card_box _ (by positivity)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hx' : |(x:ℝ)/B^2| ≤ 2*X/B^2 := by
      rw [abs_div, abs_of_pos hB2]; gcongr; exact hs x hx
    have hu := Int.floor_le ((x:ℝ)/B^2)
    have hl := Int.lt_floor_add_one ((x:ℝ)/B^2)
    dsimp [f]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hx').1], by linarith [(abs_le.mp hx').2]⟩
  have hlt : (A.image f).card < A.card := by
    have hh : 2*(2*X/B^2+1)+1 < X/B := by
      calc
        _ ≤ 7*(X/B^2) := by rw [mul_div_assoc]; linarith only [hM]
        _ < B*(X/B^2) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = X/B := by field_simp
    exact_mod_cast (him.trans_lt (hh.trans_le hc))
  obtain ⟨i,hi,j,hj,hne,hij⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := f)
    (fun _ h => mem_image_of_mem _ h)
  have hclose (u v : ℤ) (h : f u = f v) : (v:ℝ)-u ≤ B^2 := by
    have h1 : (f u:ℝ) ≤ (u:ℝ)/B^2 := Int.floor_le _
    have h2 : (v:ℝ)/B^2 < (f v:ℝ)+1 := Int.lt_floor_add_one _
    rw [← h] at h2
    have hh : ((v:ℝ)-u)/B^2 ≤ 1 := by rw [sub_div]; linarith
    simpa using (div_le_iff₀ hB2).mp hh
  rcases lt_or_gt_of_ne hne with hij' | hji'
  · exact ⟨i,hi,j,hj,hij',hclose i j hij⟩
  · exact ⟨j,hj,i,hi,hji',hclose j i hij.symm⟩

/-- The heaviest fiber has two endpoints spanning its cardinality minus one. -/
private lemma far_pair (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℤ) :
    ∃ x ∈ A, ∃ y ∈ A, f x = f y ∧ x ≤ y ∧
      (A.card : ℝ) ≤ (A.image f).card * ((y:ℝ)-x+1) := by
  classical
  let T := A.image f
  let U (z : ℤ) := A.filter (fun x => f x = z)
  obtain ⟨z,hz,hm⟩ := exists_max_image T (fun z => (U z).card) (hA.image f)
  have hc : A.card ≤ T.card * (U z).card := calc
    A.card = ∑ j ∈ T, (U j).card := card_eq_sum_card_fiberwise (f := f) (fun _ h => mem_image_of_mem _ h)
    _ ≤ _ := by simpa [nsmul_eq_mul] using sum_le_card_nsmul T _ (U z).card hm
  obtain ⟨k,hk,hk'⟩ := mem_image.mp hz
  have hU : (U z).Nonempty := ⟨k, mem_filter.mpr ⟨hk,hk'⟩⟩
  let x := (U z).min' hU
  let y := (U z).max' hU
  have hx := mem_filter.mp ((U z).min'_mem hU)
  have hy := mem_filter.mp ((U z).max'_mem hU)
  have hxy : x ≤ y := (U z).min'_le _ ((U z).max'_mem hU)
  refine ⟨x,hx.1,y,hy.1,hx.2.trans hy.2.symm,hxy,?_⟩
  have hsub : U z ⊆ Icc x y := fun j hj => mem_Icc.mpr ⟨(U z).min'_le _ hj, (U z).le_max' _ hj⟩
  have h1 : ((U z).card : ℤ) ≤ (Icc x y).card := by exact_mod_cast card_le_card hsub
  rw [Int.card_Icc_of_le x y (by omega : x ≤ y + 1)] at h1
  have h2 : ((U z).card:ℝ) ≤ (y:ℝ)+1-x := by exact_mod_cast h1
  have hc' : (A.card:ℝ) ≤ T.card * ((U z).card:ℝ) := by exact_mod_cast hc
  exact hc'.trans (mul_le_mul_of_nonneg_left (by linarith : ((U z).card:ℝ) ≤ (y:ℝ)-x+1) (by positivity))

/-- Near/far clustering for a linear rotation. Near hits give `d,n` with a
coarse lift `δ = d*α-n`. The integer label `d*round(α*x)-x*n` has small range;
two far hits with identical label refine the *same lift* to scale `1/X²`. -/
theorem cluster_hits {X B α : ℝ} (hB : 32 ≤ B) (hX : B^4 ≤ X) (A : Finset ℤ)
    (hc : X/B ≤ A.card) (hs : ∀ x ∈ A, |(x:ℝ)| ≤ 2*X ∧ ZNear (α*x) (B/X)) :
    ∃ d : ℤ, 1 ≤ d ∧ (d:ℝ) ≤ B^2 ∧ ZNear (d*α) (B^7/X^2) := by
  classical
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hw : 0 ≤ B/X := by positivity
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos.mp ((div_pos hX0 hB0).trans_le hc))
  let m (x : ℤ) := round (α*x)
  let err (x : ℤ) := α*x - (m x:ℝ)
  have herr (x : ℤ) (hx : x ∈ A) : |err x| ≤ B/X := by
    obtain ⟨k,hk⟩ := (hs x hx).2
    exact (round_le _ k).trans hk
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := near_pair hB hX A hc (fun j hj => (hs j hj).1)
  let d := y-x
  let n := m y - m x
  let δ := (d:ℝ)*α - n
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hd0 : (0:ℝ) ≤ d := by exact_mod_cast (by omega : 0 ≤ d)
  have hd2 : (d:ℝ) ≤ B^2 := by simpa [d] using hgap
  have hdX : (d:ℝ) ≤ X := hd2.trans ((pow_le_pow_right₀ hB1 (by decide : 2 ≤ 4)).trans hX)
  have hδ : |δ| ≤ 2*(B/X) := by
    rw [show δ = err y - err x by simp only [δ,d,n,err,Int.cast_sub]; ring]
    linarith [abs_sub (err y) (err x), herr y hy, herr x hx]
  let key (j : ℤ) := d*m j - j*n
  have hkey (j : ℤ) : (key j:ℝ) = j*δ - d*err j := by
    simp only [key, δ, err, Int.cast_sub, Int.cast_mul]; ring
  have hlabels : ((A.image key).card:ℝ) ≤ B^2 := by
    have hh : ((A.image key).card:ℝ) ≤ 2*(5*B)+1 := by
      apply card_box _ (by positivity)
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      rw [hkey]
      calc
        _ ≤ |(j:ℝ)*δ| + |(d:ℝ)*err j| := abs_sub _ _
        _ = |(j:ℝ)| * |δ| + (d:ℝ)*|err j| := by rw [abs_mul, abs_mul, abs_of_nonneg hd0]
        _ ≤ (2*X)*(2*(B/X)) + X*(B/X) := add_le_add
          (mul_le_mul (hs j hj).1 hδ (abs_nonneg _) (by positivity))
          (mul_le_mul hdX (herr j hj) (abs_nonneg _) hX0.le)
        _ = _ := by field_simp; ring
    exact hh.trans (by nlinarith [mul_nonneg (by linarith : 0 ≤ B-11) (by linarith : 0 ≤ B-1)])
  obtain ⟨l,hl,r,hr,he,hlr,hm⟩ := far_pair A hA key
  let L := (r:ℝ)-l
  have hL0 : 0 ≤ L := sub_nonneg.mpr (by exact_mod_cast hlr)
  have hcount : X/B ≤ B^2*(L+1) := (hc.trans hm).trans (mul_le_mul_of_nonneg_right hlabels (by linarith))
  have hcount' : X/B^3 ≤ L+1 := (div_le_iff₀ (by positivity)).mpr (by
    calc X ≤ (B^2*(L+1))*B := (div_le_iff₀ hB0).mp hcount
         _ = _ := by ring)
  have h2 : 2 ≤ X/B^3 := (le_div_iff₀ (by positivity)).mpr (calc
    2*B^3 ≤ B*B^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = B^4 := by ring
    _ ≤ X := hX)
  have hfar : X/(2*B^3) ≤ L := by
    rw [show X/(2*B^3) = (X/B^3)/2 by ring]; linarith
  have hid : L*δ = (d:ℝ)*(err r - err l) := by
    have hEq := congrArg (fun k : ℤ => (k:ℝ)) he
    change (key l:ℝ) = (key r:ℝ) at hEq
    rw [hkey,hkey] at hEq
    dsimp only [L]; linarith
  have hp : X/(2*B^3) * |δ| ≤ B^2*(2*(B/X)) := calc
    _ ≤ L * |δ| := mul_le_mul_of_nonneg_right hfar (abs_nonneg _)
    _ = |L*δ| := by rw [abs_mul, abs_of_nonneg hL0]
    _ = (d:ℝ)*|err r - err l| := by rw [hid, abs_mul, abs_of_nonneg hd0]
    _ ≤ _ := mul_le_mul hd2 (by linarith [abs_sub (err r) (err l), herr r hr, herr l hl])
      (abs_nonneg _) (by positivity)
  refine ⟨d,hd,hd2,n,?_⟩
  change |δ| ≤ B^7/X^2
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    |δ| * X^2 ≤ 4*B^6 := by field_simp at hp; linarith only [hp]
    _ ≤ B^7 := by linarith [mul_le_mul_of_nonneg_right (by linarith : (4:ℝ) ≤ B) (by positivity : 0 ≤ B^6)]

/-- The large-scale quadratic inverse bound with the constants before rounding
up the exponents. No restriction is imposed on the linear coefficient. -/
theorem quadratic_inverse_large {a b : ℤ} {X K t s : ℝ} (hK : 2 ≤ K) (hX : K^20 ≤ X)
    (hJ : ∀ x ∈ Icc a b, |(x:ℝ)| ≤ X)
    (hS : X/K ≤ ‖∑ x ∈ Icc a b, e (t*x^2 + s*x)‖) :
    ∃ d : ℤ, 1 ≤ d ∧ (d:ℝ) ≤ 2*K^10 ∧ ZNear (d*t) (K^35/X^2) := by
  have hK0 : 0 < K := by linarith
  have h1 : 1 ≤ K := by linarith
  have h32 : 32 ≤ K^5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 5
    norm_num at h; exact h
  have h8 : 8 ≤ K^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 3
    norm_num at h; exact h
  have hB : 8*K^2 ≤ K^5 := calc
    _ ≤ K^3*K^2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
    _ = _ := by ring
  obtain ⟨A,hc,hits⟩ := many_hits ((one_le_pow₀ h1).trans hX) hK0 hB hJ hS
  have hX' : (K^5)^4 ≤ X := by simpa only [← pow_mul] using hX
  obtain ⟨d,hd,hd',m,hm⟩ := cluster_hits (α := 2*t) h32 hX' A hc
    (fun x hx => ⟨(hits x hx).1, round _, (hits x hx).2⟩)
  simp only [← pow_mul] at hd' hm
  change (d:ℝ) ≤ K^10 at hd'
  refine ⟨2*d, by omega, ?_, m, ?_⟩
  · push_cast; linarith
  · push_cast; rwa [show 2 * (d:ℝ) * t = (d:ℝ)*(2*t) by ring]

private lemma shift_nat (a b : ℤ) (z : ℤ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) (k : ℕ) :
    ‖(∑ x ∈ Icc a b, z (x+k)) - ∑ x ∈ Icc a b, z x‖ ≤ 2*(k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let S (i : ℕ) := ∑ x ∈ Icc a b, z (x+i)
    have h : ‖S (k+1) - S k‖ ≤ 2 := by
      dsimp only [S]; rw [← sum_sub_distrib]
      simpa only [Nat.cast_succ, add_assoc, add_comm (1:ℤ) (k:ℤ)] using
        shift_one a b (fun j => z (j+k)) (fun j => hz (j+k))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (S k) _).trans
      ((add_le_add h ih).trans_eq (by push_cast; ring))

/-- Given any quadratic lift, shifting the interval by its denominator yields a
linear lift with the same denominator. This avoids residue-class partial summation. -/
theorem linear_split {a b d : ℤ} {X K W t s : ℝ} (hX : 1 ≤ X) (hK : 0 < K)
    (hW : 0 ≤ W) (hd : 0 ≤ d) (hdX : (d:ℝ) ≤ X)
    (hJ : ∀ x ∈ Icc a b, |(x:ℝ)| ≤ X)
    (hS : X/K ≤ ‖∑ x ∈ Icc a b, e (t*x^2 + s*x)‖)
    (ht : ZNear (d*t) (W/X^2)) : ZNear (d*s) ((2*d + 72*W)*K/X) := by
  obtain ⟨m,hm⟩ := ht
  have hX0 : 0 < X := by linarith
  have hd0 : (0:ℝ) ≤ d := by exact_mod_cast hd
  let J := Icc a b
  let p (x : ℤ) := t*x^2 + s*x
  let z (x : ℤ) := e (p x)
  let w := e (d*s)
  let δ := (d:ℝ)*t - m
  let S := ∑ x ∈ J, z x
  have hδ : |δ| ≤ W/X^2 := hm
  have factor (x : ℤ) : z (x+d) = (w*z x)*e (δ*(2*(x:ℝ)+d)) := by
    have hh : p (x+d) = ((d*s + p x) + δ*(2*(x:ℝ)+d)) + ((m*(2*x+d):ℤ):ℝ) := by
      dsimp only [p,δ]; push_cast; ring
    change e (p (x+d)) = _
    rw [hh, e_add, e_int, mul_one, e_add, e_add]
  have herr (x : ℤ) (hx : x ∈ J) : ‖w*z x - z (x+d)‖ ≤ 24*W/X := by
    have hh : z (x+d) - w*z x = (w*z x)*(e (δ*(2*(x:ℝ)+d))-1) := by rw [factor]; ring
    have harg : |2*(x:ℝ)+d| ≤ 3*X := calc
      _ ≤ |2*(x:ℝ)| + |(d:ℝ)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg hd0, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hJ x hx]
    rw [norm_sub_rev, hh, norm_mul, norm_mul, norm_e, norm_e, one_mul, one_mul]
    calc
      _ ≤ 8 * |δ*(2*(x:ℝ)+d)| := chord_upper _
      _ ≤ 8 * ((W/X^2)*(3*X)) := by rw [abs_mul]; gcongr
      _ = _ := by field_simp; ring
  have hc : (J.card:ℝ) ≤ 3*X := (card_box J hX0.le hJ).trans (by linarith)
  let T := ∑ x ∈ J, z (x+d)
  have he : ‖w*S - T‖ ≤ 72*W := by
    dsimp only [S,T]; rw [mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ (J.card:ℝ)*(24*W/X) := by simpa only [nsmul_eq_mul] using sum_le_card_nsmul J _ _ herr
      _ ≤ (3*X)*(24*W/X) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp; ring
  have hshift := shift_nat a b z (fun j => (norm_e _).le) d.toNat
  have hcast : (d.toNat:ℝ) = d := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hd]
  rw [Int.toNat_of_nonneg hd, hcast] at hshift
  have hu : ‖w-1‖ * ‖S‖ ≤ 2*d + 72*W := calc
    _ = ‖w*S - S‖ := by rw [← norm_mul, sub_mul, one_mul]
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ T _
    _ ≤ 72*W + 2*d := add_le_add he hshift
    _ = _ := add_comm _ _
  have hch : |d*s - (round (d*s):ℝ)| ≤ ‖w-1‖ := by
    dsimp [w]; linarith [chord_lower (d*s), abs_nonneg (d*s - (round (d*s):ℝ))]
  have hf := (mul_le_mul hch hS (by positivity) (norm_nonneg _)).trans hu
  refine ⟨round (d*s), (le_div_iff₀ hX0).mpr ?_⟩
  calc
    _ = (|d*s - (round (d*s):ℝ)| * (X/K)) * K := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hf hK.le

/-- Simultaneous polynomial inverse theorem, on every positive scale. -/
theorem quadratic_linear_inverse {a b : ℤ} {X K t s : ℝ} (hK : 2 ≤ K) (hX : 0 < X)
    (hJ : ∀ x ∈ Icc a b, |(x:ℝ)| ≤ X)
    (hS : X/K ≤ ‖∑ x ∈ Icc a b, e (t*x^2 + s*x)‖) :
    ∃ d : ℤ, 1 ≤ d ∧ (d:ℝ) ≤ K^11 ∧ ZNear (d*t) (K^40/X^2) ∧ ZNear (d*s) (K^43/X) := by
  have h1 : 1 ≤ K := by linarith
  have mono {i j : ℕ} (h : i ≤ j) := pow_le_pow_right₀ h1 h
  by_cases hbig : K^20 ≤ X
  · obtain ⟨d,hd,hd',m,hm⟩ := quadratic_inverse_large hK hbig hJ hS
    have hd11 : (d:ℝ) ≤ K^11 := hd'.trans (calc
      2*K^10 ≤ K*K^10 := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by ring)
    have hlin := linear_split ((one_le_pow₀ h1).trans hbig) (by linarith : 0 < K)
      (by positivity : 0 ≤ K^35) (by omega : 0 ≤ d) ((hd11.trans (mono (by decide : 11 ≤ 20))).trans hbig)
      hJ hS ⟨m,hm⟩
    obtain ⟨n,hn⟩ := hlin
    refine ⟨d,hd,hd11,⟨m,hm.trans (div_le_div_of_nonneg_right (mono (by decide : 35 ≤ 40)) (sq_nonneg X))⟩,n,hn.trans ?_⟩
    have h74 : 74 ≤ K^7 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 7
      norm_num at h; linarith
    apply div_le_div_of_nonneg_right _ hX.le
    calc
      _ ≤ (74*K^35)*K := by gcongr; linarith [hd11.trans (mono (by decide : 11 ≤ 35))]
      _ ≤ (K^7*K^35)*K := by gcongr
      _ = _ := by ring
  · have ht : X^2 ≤ K^40 := calc
      _ ≤ (K^20)^2 := pow_le_pow_left₀ hX.le (le_of_not_ge hbig) 2
      _ = _ := by ring
    have hs := (le_of_not_ge hbig).trans (mono (by decide : 20 ≤ 43))
    refine ⟨1,le_rfl,by simpa using (one_le_pow₀ h1 : 1 ≤ K^11), ?_, ?_⟩
    · simp only [Int.cast_one, one_mul]
      exact ⟨round t, (abs_sub_round t).trans (by linarith [(one_le_div (by positivity)).mpr ht])⟩
    · simp only [Int.cast_one, one_mul]
      exact ⟨round s, (abs_sub_round s).trans (by linarith [(one_le_div hX).mpr hs])⟩

/-- Single-exponent formulation of the quadratic conclusion: one can take `C = 40`. -/
theorem quadratic_inverse {a b : ℤ} {X K t s : ℝ} (hK : 2 ≤ K) (hX : 0 < X)
    (hJ : ∀ x ∈ Icc a b, |(x:ℝ)| ≤ X)
    (hS : X/K ≤ ‖∑ x ∈ Icc a b, e (t*x^2 + s*x)‖) :
    ∃ d : ℤ, 1 ≤ d ∧ (d:ℝ) ≤ K^40 ∧ ZNear (d*t) (K^40/X^2) := by
  obtain ⟨d,hd,hd',ht,_⟩ := quadratic_linear_inverse hK hX hJ hS
  exact ⟨d,hd,hd'.trans (pow_le_pow_right₀ (by linarith) (by decide)),ht⟩

end
end P773Osc1D
