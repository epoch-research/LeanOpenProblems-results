import Submission.Stage
import Submission.BSG

/-! # Compressing a dense selection of ambiguity coefficients

Snap to a fine grid in the frequency variable only. Correlations of modulated
translates give a lower bound on the mass counted with difference multiplicity,
whereas Parseval bounds the square mass on the *distinct* differences.
-/

noncomputable section
open Finset Filter
open scoped Pointwise
namespace E773

def graphOf (s : Finset ℤ) (f : ℤ → Tor) : Finset (ℤ × Tor) :=
  s.image fun x => (x, f x)

namespace AmbGraph
open Minimize

variable {n m p : ℕ} {f : Fn} {B : ℝ}

/-! ## A finite Parseval bound on a frequency grid -/

private lemma ortho (hp : 2*n < p) {x y : ℤ} (hx : x ∈ bs n) (hy : y ∈ bs n) :
    ∑ j ∈ range p, e ((j:ℝ) * (((y-x : ℤ) : ℝ) / p)) =
      if y = x then (p:ℂ) else 0 := by
  by_cases he : y = x
  · simp [he]
  rw [if_neg he]
  simp_rw [e_nat_mul]
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let t := ((y-x : ℤ) : ℝ) / p
  have hne : e t ≠ 1 := by
    intro h
    obtain ⟨z,hz⟩ := (e_eq_one_iff t).mp h
    have hlt : |(z:ℝ)| < 1 := by
      rw [← hz, abs_div, abs_of_pos hp', div_lt_one hp']
      rw [mem_bs_bounds] at hx hy
      exact_mod_cast (show |y-x| < (p:ℤ) by rw [abs_lt]; omega)
    have hz0 : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    have hh := (div_eq_iff hp'.ne').mp hz
    rw [hz0, Int.cast_zero, zero_mul] at hh
    exact he (sub_eq_zero.mp (by exact_mod_cast hh))
  have hpow : e t ^ p = 1 := by
    rw [← e_nat_mul, mul_div_cancel₀ _ hp'.ne', e_intCast]
  exact (mul_eq_zero.mp ((geom_sum_mul (e t) p).trans (sub_eq_zero.mpr hpow))).resolve_right
    (sub_ne_zero.mpr hne)

private lemma sq_cast (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma parseval (hp : 2*n < p) (f : Fn) :
    ∑ j ∈ range p, ‖ft n f (j / (p:ℝ))‖^2 =
    ((n:ℝ)⁻¹)^2 * (p * ∑ x ∈ bs n, ‖f x‖^2) := by
  let g (j : ℕ) (x : ℤ) := f x * e (-(j / (p:ℝ) * x))
  have pair (j : ℕ) (x y : ℤ) : g j x * star (g j y) =
      f x * star (f y) * e ((j:ℝ) * (((y-x : ℤ) : ℝ) / p)) := by
    unfold g
    rw [star_mul, mul_comm _ (star (f y)), mul_mul_mul_comm, ← e_sub]
    push_cast
    congr 2
    ring
  calc
    _ = ((n:ℝ)⁻¹)^2 * ∑ j ∈ range p, ‖∑ x ∈ bs n, g j x‖^2 := by
      simp only [ft, g, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum]
    _ = _ := by
      congr 1
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sum, sq_cast, Complex.ofReal_mul, Complex.ofReal_natCast,
        star_sum, sum_mul_sum, pair]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_comm, sum_eq_single_of_mem x hx]
      · rw [← mul_sum, ortho hp hx hx, if_pos rfl, mul_comm]
      · intro y hy he
        rw [← mul_sum, ortho hp hx hy, if_neg he, mul_zero]

private lemma grid_size (hn : 0 < n) (hm : 3 ≤ m) : 2*n < m*n :=
  Nat.mul_lt_mul_of_pos_right hm hn

private lemma ft_sq_le (hn : 0 < n) (hm : 3 ≤ m) (hf : Bounded B f) :
    ∑ j ∈ range (m*n), ‖ft n f (j / ((m*n:ℕ):ℝ))‖^2 ≤ 3 * (m:ℝ) * B^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [parseval (grid_size hn hm), sum_sq_eq _ hn'.ne', Nat.cast_mul]
  calc
    _ = (m:ℝ) * normSq (bs n) n f := by field_simp
    _ ≤ m * (3*B^2) := mul_le_mul_of_nonneg_left (hf.normSq_le n) (by positivity)
    _ = _ := by ring

private lemma ft_lip (hn : 0 < n) (hf : Bounded B f) (x y : ℝ) :
    ‖ft n f x - ft n f y‖ ≤ 3 * B * (2 * Real.pi * (|x-y| * n)) := by
  have hB := hf.nonneg
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [ft, ft, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ hn']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ bs n, B * (2 * Real.pi * (|x-y| * n)) := by
      refine sum_le_sum fun z hz => ?_
      rw [← mul_sub, norm_mul]
      refine mul_le_mul (hf _) ((norm_e_sub_le _ _).trans ?_) (norm_nonneg _) hB
      rw [show -(x * (z:ℝ)) - -(y*z) = -((x-y)*z) by ring, abs_neg, abs_mul]
      have : |(z:ℝ)| ≤ n := by exact_mod_cast mem_bs_abs.mp hz
      gcongr
    _ ≤ (3*(n:ℝ)) * (B * (2 * Real.pi * (|x-y| * n))) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_bs_le hn) (by positivity)
    _ = _ := by ring

private lemma diff_bdd (hf : Bounded B f) (h : ℤ) : Bounded (B^2) (diff f h) := by
  intro x
  rw [diff, norm_mul, norm_star, sq]
  exact mul_le_mul (hf _) (hf _) (norm_nonneg _) hf.nonneg

/-! ## Frequencies modulo one -/

private def rep (a : Tor) : ℝ := Classical.choose (QuotientAddGroup.mk_surjective a)

private lemma rep_cast (a : Tor) : (rep a : Tor) = a :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective a)

private def coeff (n : ℕ) (f : Fn) (a : ℤ × Tor) := amb n f a.1 (rep a.2)

private lemma coeff_eq (n : ℕ) (f : Fn) (h : ℤ) (a : ℝ) :
    coeff n f (h, (a:Tor)) = amb n f h a := by
  have hc : ((rep (a:Tor) - a : ℝ) : Tor) = 0 := by
    rw [AddCircle.coe_sub, rep_cast, sub_self]
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff _).mp hc
  rw [zsmul_eq_mul, mul_one] at hz
  unfold coeff amb ft
  dsimp only
  refine congrArg (_ * ·) (sum_congr rfl fun x _ => ?_)
  rw [show -(rep (a:Tor) * (x:ℝ)) = -(a*x) - ((z*x : ℤ) : ℝ) by
    rw [Int.cast_mul, hz]; ring, e_sub_intCast]

private def grid (p : ℕ) : Finset Tor :=
  (range p).image fun j : ℕ => ((j / (p:ℝ) : ℝ) : Tor)

private lemma grid_mem (hp : 0 < p) (a : ℤ) : ((a / (p:ℝ) : ℝ) : Tor) ∈ grid p := by
  let j := (a % (p:ℤ)).toNat
  have hpos : 0 < (p:ℤ) := by exact_mod_cast hp
  have hj : (j:ℤ) = a % (p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hlt := Int.emod_lt_of_pos a hpos
  refine mem_image.mpr ⟨j,mem_range.mpr (by omega),?_⟩
  symm
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨a / (p:ℤ), ?_⟩
  have he : (j:ℤ) + p * (a / (p:ℤ)) = a := hj.symm ▸ Int.emod_add_mul_ediv a p
  have he' : (j:ℝ) + p * ((a / (p:ℤ) : ℤ) : ℝ) = a := by exact_mod_cast he
  rw [zsmul_eq_mul, mul_one]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  field_simp
  linarith

private lemma grid_sq_le (hn : 0 < n) (hm : 3 ≤ m) (hf : Bounded B f) (h : ℤ) :
    ∑ a ∈ grid (m*n), ‖coeff n f (h,a)‖^2 ≤ 3 * (m:ℝ) * (B^2)^2 := by
  unfold grid
  refine (sum_image_le_of_nonneg fun a _ => sq_nonneg _).trans ?_
  simp only [coeff_eq, amb]
  exact ft_sq_le hn hm (diff_bdd hf h)

/-- The mesh size is `1/(mn)`; the mild oversampling `m` ensures that
snapping preserves the lower bound, up to a factor of two. -/
private def snap (p : ℕ) (x : ℝ) : ℝ := (⌊x*p⌋ : ℝ) / p

private lemma snap_err (hp : 0 < p) (x : ℝ) : |x - snap p x| ≤ 1 / (p:ℝ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h : snap p x ≤ x := (div_le_iff₀ hp').mpr (Int.floor_le _)
  rw [abs_of_nonneg (sub_nonneg.mpr h), sub_le_iff_le_add, snap, ← add_div, le_div_iff₀ hp',
    add_comm]
  exact (Int.lt_floor_add_one _).le

private lemma snap_amb (hn : 0 < n) (hm : 3 ≤ m) (hf : Bounded B f)
    {L : ℝ} (hL : 0 ≤ L) (hmesh : 12 * Real.pi * L * B^2 ≤ (m:ℝ))
    {h : ℤ} {x : ℝ} (hx : 1 ≤ L * ‖amb n f h x‖) :
    ‖(x:Tor) - (snap (m*n) x : Tor)‖ ≤ 1 / (n:ℝ) ∧
    1 ≤ 2 * L * ‖amb n f h (snap (m*n) x)‖ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hp := grid_size hn hm
  have he := snap_err (show 0 < m*n by omega) x
  constructor
  · rw [← AddCircle.coe_sub]
    refine (QuotientAddGroup.norm_mk_le_norm.trans ?_)
    rw [Real.norm_eq_abs]
    exact he.trans (one_div_le_one_div_of_le hn' (by exact_mod_cast (show n ≤ m*n by omega)))
  have herr : L * ‖amb n f h x - amb n f h (snap (m*n) x)‖ ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (ft_lip hn (diff_bdd hf h) x (snap (m*n) x)) hL).trans ?_
    calc
      _ ≤ L * (3 * B^2 * (2 * Real.pi * ((1 / ((m*n:ℕ):ℝ)) * n))) := by gcongr
      _ = (12 * Real.pi * L * B^2 / m) / 2 := by rw [Nat.cast_mul]; field_simp; ring
      _ ≤ _ := by gcongr; exact (div_le_one hm').mpr hmesh
  have htri : ‖amb n f h x‖ ≤ ‖amb n f h x - amb n f h (snap (m*n) x)‖ +
      ‖amb n f h (snap (m*n) x)‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (amb n f h x - amb n f h (snap (m*n) x)) (amb n f h (snap (m*n) x))
  linarith only [hx, herr, mul_le_mul_of_nonneg_left htri hL]

private lemma diff_mass (hn : 0 < n) (hm : 3 ≤ m) (hf : Bounded B f)
    (s : Finset (ℤ × Tor))
    (hs : ∀ u ∈ s, u.1 ∈ bs (2*n) ∧ ∃ z : ℤ, u.2 = ((z / ((m*n:ℕ):ℝ) : ℝ) : Tor)) :
    ∑ a ∈ s - s, ‖coeff n f a‖^2 ≤ 27 * (m:ℝ) * (B^2)^2 * n := by
  have hsub : s - s ⊆ bs (4*n) ×ˢ grid (m*n) := by
    intro a ha
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp ha
    obtain ⟨hu',z,hz⟩ := hs u hu
    obtain ⟨hv',w,hw⟩ := hs v hv
    apply mem_product.mpr
    constructor
    · rw [Prod.fst_sub, mem_bs_bounds]
      rw [mem_bs_bounds] at hu' hv'
      omega
    · rw [Prod.snd_sub, hz, hw, ← AddCircle.coe_sub, ← sub_div, ← Int.cast_sub]
      exact grid_mem (lt_of_le_of_lt (Nat.zero_le _) (grid_size hn hm)) _
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans ?_
  rw [sum_product]
  calc
    _ ≤ ∑ _ ∈ bs (4*n), 3 * (m:ℝ) * (B^2)^2 := sum_le_sum fun h _ => grid_sq_le hn hm hf h
    _ ≤ 9 * (n:ℝ) * (3 * m * (B^2)^2) := by
      rw [sum_const, nsmul_eq_mul]
      have : (bs (4*n)).card ≤ 9*n := by rw [card_bs]; omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
    _ = _ := by ring

/-! ## Correlating modulated translates -/

private lemma align (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c*z = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have h := (norm_pos_iff.mpr hz).ne'
  refine ⟨star z / (‖z‖:ℂ), ?_, ?_⟩
  · rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self h]
  · rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr h)]

private lemma inn_sum_left {ι : Type*} (d : Finset ℤ) (n : ℕ) (s : Finset ι) (g : ι → Fn)
    (y : Fn) : inn d n (∑ i ∈ s, g i) y = ∑ i ∈ s, inn d n (g i) y := by
  simp only [inn, Finset.sum_apply, sum_mul, ← Finset.mul_sum]
  rw [sum_comm]

private lemma inn_sum_right {ι : Type*} (d : Finset ℤ) (n : ℕ) (s : Finset ι) (g : ι → Fn)
    (y : Fn) : inn d n y (∑ i ∈ s, g i) = ∑ i ∈ s, inn d n y (g i) := by
  rw [← inn_conj, inn_sum_left, star_sum]
  simp only [inn_conj]

/-- Align the vectors against `f` before using Cauchy–Schwarz. -/
private lemma correlations {ι : Type*} (d : Finset ℤ) (n : ℕ) (s : Finset ι) (g : ι → Fn)
    (f : Fn) {L : ℝ} (hg : ∀ i ∈ s, 1 ≤ L * ‖inn d n (g i) f‖) :
    (s.card : ℝ)^2 ≤ L^2 * normSq d n f * ∑ i ∈ s, ∑ j ∈ s, ‖inn d n (g i) (g j)‖ := by
  choose c hc hcf using fun i => align (inn d n (g i) f)
  let v := ∑ i ∈ s, c i • g i
  have hl : (s.card:ℝ) ≤ L * ‖inn d n v f‖ := by
    unfold v
    rw [inn_sum_left]
    simp only [inn_smul_left, hcf, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
    rw [mul_sum]
    simpa using sum_le_sum hg
  have hu : normSq d n v ≤ ∑ i ∈ s, ∑ j ∈ s, ‖inn d n (g i) (g j)‖ := by
    have hv : normSq d n v = ‖inn d n v v‖ := by
      rw [inn_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (normSq_nat_nonneg _ _ _)]
    rw [hv]
    unfold v
    rw [inn_sum_left]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [inn_sum_right]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [inn_smul_left, inn_smul_right, norm_mul, norm_star, hc, one_mul]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans ?_
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (norm_inn_sq_le d n v f).trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu (normSq_nat_nonneg _ _ _))

private def wave (f : Fn) (a : ℤ × Tor) : Fn := fun x =>
  f (x+a.1) * e (-(rep a.2 * x))

private lemma enlarge (hf : Supported n f) (g : Fn) :
    inn (bs (3*n)) n g f = inn (bs n) n g f := by
  unfold inn
  congr 1
  symm
  exact sum_subset (bs_mono (by omega)) fun x _ hx => by rw [hf x hx, star_zero, mul_zero]

private lemma wave_coeff (hf : Supported n f) (a : ℤ × Tor) :
    inn (bs (3*n)) n (wave f a) f = coeff n f a := by
  rw [enlarge hf, inn, coeff, amb, ft, Complex.ofReal_natCast]
  exact congrArg (_ * ·) (sum_congr rfl fun x _ => by rw [wave, diff, mul_right_comm])

/-- Translating `x` by `b.1` changes the phase by a constant of modulus one. -/
private lemma wave_pair (hf : Supported n f) (a b : ℤ × Tor) (hb : b.1 ∈ bs (2*n)) :
    ‖inn (bs (3*n)) n (wave f a) (wave f b)‖ = ‖coeff n f (a-b)‖ := by
  let t := rep a.2 - rep b.2
  have he : a-b = (a.1-b.1, (t:Tor)) := by
    unfold t
    rw [AddCircle.coe_sub, rep_cast, rep_cast]
    rfl
  have hsub : (bs n).image (fun x => x-b.1) ⊆ bs (3*n) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [mem_bs_bounds] at hb hy ⊢
    omega
  have hshift : inn (bs (3*n)) n (wave f a) (wave f b) =
      e (t*b.1) * amb n f (a.1-b.1) t := by
    rw [inn, amb, ft, Complex.ofReal_natCast, mul_left_comm _ ((n:ℂ)⁻¹), mul_sum (bs n)]
    congr 1
    rw [← sum_subset hsub, sum_image]
    · refine sum_congr rfl fun y _ => ?_
      simp only [wave, diff, sub_add_cancel, show y-b.1+a.1 = y+(a.1-b.1) by abel]
      rw [star_mul, mul_comm _ (star (f y)), mul_mul_mul_comm, ← e_sub, Int.cast_sub]
      rw [show -(rep a.2 * ((y:ℝ)-b.1)) - -(rep b.2 * (y-b.1)) =
        t*b.1 + -(t*y) by unfold t; ring, e_add]
      ring
    · exact fun _ _ _ _ h => sub_left_injective h
    · intro x _ hx
      have ho : x+b.1 ∉ bs n := fun h => hx (mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)
      simp [wave, hf _ ho]
  rw [he, coeff_eq, hshift, norm_mul, norm_e, one_mul]

/-! ## Energy from the two bounds -/

/-- Cauchy–Schwarz grouped by differences. The second multiplicity moment
is the usual additive energy, by swapping the last two entries. -/
private lemma diff_cs {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) (q : G → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, q (a-b))^2 ≤ (addEnergy s s : ℝ) * ∑ d ∈ s-s, q d ^ 2 := by
  let δ (v : G × G) := v.1 - v.2
  let D := ((s ×ˢ s) ×ˢ s ×ˢ s).filter fun z => δ z.1 = δ z.2
  have hD : D.card = addEnergy s s := by
    refine card_equiv ((Equiv.refl (G × G)).prodCongr (Equiv.prodComm G G)) ?_
    rintro ⟨⟨a,b⟩,c,d⟩
    simp [D, δ, sub_eq_sub_iff_add_eq_add, add_comm c b, and_comm, and_assoc]
  have hmap : ∀ v ∈ s ×ˢ s, δ v ∈ s-s := fun _ hv =>
    sub_mem_sub (mem_product.mp hv).1 (mem_product.mp hv).2
  let r (d : G) := (((s ×ˢ s).filter fun v => δ v = d).card : ℝ)
  have en : (∑ d ∈ s-s, r d ^ 2) = (addEnergy s s : ℝ) := by
    have hd := card_eq_sum_card_fiberwise (s := D) (t := s-s) (f := fun z => δ z.1)
      fun z hz => hmap _ (mem_product.mp (mem_filter.mp hz).1).1
    rw [← hD, hd, Nat.cast_sum]
    refine sum_congr rfl fun d _ => ?_
    simp only [r, sq, ← Nat.cast_mul, ← card_product]
    apply congrArg (fun u : Finset ((G × G) × G × G) => (u.card:ℝ))
    ext ⟨v,w⟩
    simp only [D, mem_product, mem_filter]
    exact ⟨fun ⟨⟨hv,hv'⟩,hw,hw'⟩ => ⟨⟨⟨hv,hw⟩,hv'.trans hw'.symm⟩,hv'⟩,
      fun ⟨⟨⟨hv,hw⟩,he⟩,hv'⟩ => ⟨⟨hv,hv'⟩,hw,he.symm.trans hv'⟩⟩
  have total : (∑ a ∈ s, ∑ b ∈ s, q (a-b)) = ∑ d ∈ s-s, r d * q d := by
    calc
      _ = ∑ v ∈ s ×ˢ s, q (δ v) := by rw [sum_product]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to hmap]
        refine sum_congr rfl fun d _ => ?_
        calc
          _ = ∑ _ ∈ (s ×ˢ s).filter (fun v => δ v = d), q d :=
            sum_congr rfl fun v hv => congrArg q (mem_filter.mp hv).2
          _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [total, ← en]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

private def cost (m : ℕ) (B L A : ℝ) :=
  2 + (L^2 * (3*B^2))^2 * (27 * (m:ℝ) * (B^2)^2) * A

private lemma energy (hn : 0 < n) (hm : 3 ≤ m) (hf : Supported n f) (hb : Bounded B f)
    (s : Finset (ℤ × Tor)) {L A : ℝ} (hs0 : s.Nonempty)
    (hd : (n:ℝ) ≤ A * s.card)
    (hs : ∀ a ∈ s, a.1 ∈ bs (2*n) ∧ ∃ z : ℤ, a.2 = ((z / ((m*n:ℕ):ℝ) : ℝ) : Tor))
    (hl : ∀ a ∈ s, 1 ≤ L * ‖coeff n f a‖) :
    (s.card : ℝ)^3 ≤ cost m B L A * (addEnergy s s : ℝ) := by
  have hnorm : normSq (bs (3*n)) n f ≤ 3*B^2 := by
    have h := enlarge hf f
    rw [inn_self, inn_self] at h
    rw [Complex.ofReal_injective h]
    exact hb.normSq_le _
  let q (a : ℤ × Tor) := ‖coeff n f a‖
  have lower : (s.card:ℝ)^2 ≤ L^2 * (3*B^2) * ∑ a ∈ s, ∑ b ∈ s, q (a-b) := by
    refine (correlations (bs (3*n)) n s (wave f) f (L := L) fun a ha => by
      rw [wave_coeff hf]; exact hl a ha).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))
      (sum_le_sum fun a _ => sum_le_sum fun b hb => (wave_pair hf a b (hs b hb).1).le)
      (by positivity) (by positivity)
  have upper : ∑ d ∈ s-s, q d ^ 2 ≤ 27 * (m:ℝ) * (B^2)^2 * (A * s.card) :=
    (diff_mass hn hm hb s hs).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hs0.card_pos : (0:ℝ) < s.card)
  calc
    _ = ((s.card:ℝ)^2)^2 := by ring
    _ ≤ (L^2 * (3*B^2) * ∑ a ∈ s, ∑ b ∈ s, q (a-b))^2 :=
        pow_le_pow_left₀ (sq_nonneg _) lower _
    _ ≤ (L^2 * (3*B^2))^2 * ((addEnergy s s : ℝ) *
        (27 * m * (B^2)^2 * (A * s.card))) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ((diff_cs s q).trans
        (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))) (sq_nonneg _)
    _ ≤ _ := by
      unfold cost
      linarith only [show 0 ≤ (addEnergy s s : ℝ) * s.card by positivity]

private lemma graph_card (s : Finset ℤ) (F : ℤ → Tor) : (graphOf s F).card = s.card :=
  card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

/-- Apply BSG to the graph, then recover a subset of the original domain
without loss: projection is one-to-one on any subgraph. -/
private lemma extract (hn : 0 < n) (hm : 3 ≤ m) (hf : Supported n f) (hb : Bounded B f)
    {S : Finset ℤ} {L A : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hd : (n:ℝ) ≤ A * S.card)
    (hmesh : 12 * Real.pi * L * B^2 ≤ (m:ℝ)) {α : ℤ → ℝ}
    (hp : ∀ h ∈ S, h ∈ bs (2*n) ∧ 1 ≤ L * ‖amb n f h (α h)‖) :
    ∃ (T : Finset ℤ) (F : ℤ → Tor),
      (T ⊆ S ∧ ∀ h ∈ T, ‖(α h:Tor) - F h‖ ≤ 1 / (n:ℝ)) ∧
      (S.card:ℝ) ≤ (cost m B (2*L) A)^100 * T.card ∧
      ((graphOf T F - graphOf T F).card:ℝ) ≤ (cost m B (2*L) A)^100 * T.card := by
  let F (x : ℤ) := (snap (m*n) (α x) : Tor)
  let s := graphOf S F
  have hsize : s.card = S.card := graph_card _ _
  have hden : (n:ℝ) ≤ A * s.card := by rwa [hsize]
  have hs0 : s.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (pos_of_mul_pos_right ((Nat.cast_pos.mpr hn).trans_le hden) hA))
  have he : (s.card:ℝ)^3 ≤ cost m B (2*L) A * addEnergy s s := by
    apply energy hn hm hf hb s hs0 hden
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact ⟨(hp x hx).1, ⌊α x * ((m*n:ℕ):ℝ)⌋, rfl⟩
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      unfold F
      rw [coeff_eq]
      exact (snap_amb hn hm hb hL hmesh (hp x hx).2).2
  have hc : 2 ≤ cost m B (2*L) A := by
    unfold cost
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨t,hts,ht,htd⟩ := bsg s _ hc hs0 he
  let T := t.image Prod.fst
  have hT : T ⊆ S := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hts ha)
    exact hy
  have ht' : graphOf T F = t := by
    unfold graphOf T
    rw [image_image]
    refine (image_congr ?_).trans image_id'
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hts ha)
    rfl
  have htsize : t.card = T.card := ht' ▸ graph_card T F
  rw [hsize, htsize] at ht
  rw [htsize] at htd
  refine ⟨T,F,⟨hT,fun x hx => (snap_amb hn hm hb hL hmesh (hp x (hT hx)).2).1⟩,ht,?_⟩
  rwa [ht']

end AmbGraph

open AmbGraph in
/-- Every dense selection of large derivative coefficients contains a dense
subselection whose graph has small doubling after rounding the frequencies. -/
theorem amb_piece [Scale] {f : Fam} (hf : Bdd f) {S : Dom} (hd : nH ≪ₛ sz S)
    {α : ℕ → ℤ → ℝ} {K : ℕ → ℝ} (hk : Mild (val K))
    (hp : ∀ᶠ i in U, ∀ h ∈ S i, h ∈ bN i ∧ 1 ≤ K i * ‖amb (N i) (f i) h (α i h)‖) :
    ∃ (T : Dom) (F : TF) (b : ℕ → ℝ), nH ≪ₛ sz T ∧ Mild (val b) ∧
      (∀ᶠ i in U, T i ⊆ S i ∧ ∀ h ∈ T i, ‖(α i h:Tor) - F i h‖ ≤ b i / N i) ∧
      sz (fun i => graphOf (T i) (F i) - graphOf (T i) (F i)) ≪ₛ nH := by
  obtain ⟨hs,B,hB,hb⟩ := hf
  obtain ⟨a,ha,ha0,hden⟩ := hd.bound
  obtain ⟨A,rfl⟩ : ∃ A, val A = a := Quot.exists_rep _
  rw [abs_of_pos nH_pos, abs_of_nonneg (sz_nonneg _)] at hden
  let L (i : ℕ) := |K i|
  have hL : Mild (val L) := hk.abs
  let m (i : ℕ) := ⌈3 + 12 * Real.pi * L i * (B i)^2⌉₊
  have hm : Mild (vn m) := by
    apply Mild.ceil
    exact (mild_num 3).add ((((mild_num 12).mul (mild_const Real.pi)).mul hL).mul (hB.pow 2))
  let C (i : ℕ) := cost (m i) (B i) (2*L i) (A i)
  have hC : Mild (val C) := by
    have hcoef := (((mild_num 2).mul hL).pow 2).mul ((mild_num 3).mul (hB.pow 2))
    have hmass := ((mild_num 27).mul hm).mul ((hB.pow 2).pow 2)
    exact (mild_num 2).add (((hcoef.pow 2).mul hmass).mul ha)
  have pick : ∀ᶠ i in U, ∃ (T : Finset ℤ) (F : ℤ → Tor),
      (T ⊆ S i ∧ ∀ h ∈ T, ‖(α i h:Tor) - F h‖ ≤ 1 / (N i:ℝ)) ∧
      ((S i).card:ℝ) ≤ C i ^ 100 * T.card ∧
      ((graphOf T F - graphOf T F).card:ℝ) ≤ C i ^ 100 * T.card := by
    filter_upwards [N_pos,hs,hb,hp,vle.mp ha0,vle.mp hden] with i hn hs' hb' hp' hA hd'
    have hL' : 0 ≤ L i := abs_nonneg _
    have hc : 3 + 12 * Real.pi * L i * (B i)^2 ≤ m i := Nat.le_ceil _
    have hm' : 3 ≤ m i := by
      have h : (3:ℝ) ≤ m i := (le_add_of_nonneg_right (by positivity)).trans hc
      exact_mod_cast h
    refine extract hn hm' hs' hb' hL' hA hd' (by linarith only [hc]) ?_
    intro x hx
    exact ⟨(hp' x hx).1, (hp' x hx).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))⟩
  obtain ⟨T,hT⟩ := ev_ex.mp pick
  obtain ⟨F,hF⟩ := ev_ex.mp hT
  have hTN : sz T ≪ₛ nH := by
    apply SLe.intro (mild_num 5) (sz_nonneg _)
    to_ev
    filter_upwards [N_pos,hF,hp] with i hn hi hp'
    have hsub : T i ⊆ bs (2*N i) := fun x hx => (hp' x (hi.1.1 hx)).1
    have hsize : (bs (2*N i)).card ≤ 5*N i := by rw [card_bs]; omega
    exact_mod_cast (card_le_card hsub).trans hsize
  refine ⟨T,F,fun _ => 1,hd.trans ?_,mild_one,hF.mono fun _ hi => hi.1,SLe.trans ?_ hTN⟩
  · exact SLe.intro (hC.pow 100) (sz_nonneg _) (vle.mpr (hF.mono fun _ hi => hi.2.1))
  · exact SLe.intro (hC.pow 100) (sz_nonneg _) (vle.mpr (hF.mono fun _ hi => hi.2.2))

end E773
