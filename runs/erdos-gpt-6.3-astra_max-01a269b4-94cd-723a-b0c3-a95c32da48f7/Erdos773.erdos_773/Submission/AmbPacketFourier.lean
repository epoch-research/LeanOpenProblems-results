import Submission.Stage

/-! # Spectral concentration from a strip of large ambiguity coefficients -/

noncomputable section
open Finset
namespace E773.AmbPacket
open Minimize

variable {n m p J : ℕ} {g : Fn} {B K : ℝ}

def node (p k : ℕ) : ℝ := (k : ℝ) / p

def mass (n p J : ℕ) (g : Fn) (t : ℝ) : ℝ :=
  ∑ j ∈ range J, ‖ft n g (t + node p j)‖^2

private lemma mass_nonneg (n p J : ℕ) (g : Fn) (t : ℝ) : 0 ≤ mass n p J g t :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma sq_cast (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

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

private def tr (n : ℕ) (g : Fn) (t : ℝ) : ℂ :=
  ∑ x ∈ bs n, g x * e (-(t * (x:ℝ)))

private lemma parseval (hp : 2*n < p) (g : Fn) :
    ∑ k ∈ range p, ‖tr n g (node p k)‖^2 = (p:ℝ) * ∑ x ∈ bs n, ‖g x‖^2 := by
  let v (k : ℕ) (x : ℤ) := g x * e (-(node p k * x))
  have pair (k : ℕ) (x y : ℤ) : v k x * star (v k y) =
      g x * star (g y) * e ((k:ℝ) * (((y-x : ℤ) : ℝ) / p)) := by
    unfold v node
    rw [star_mul, mul_comm _ (star (g y)), mul_mul_mul_comm, ← e_sub]
    push_cast
    congr 2
    ring
  change ∑ k ∈ range p, ‖∑ x ∈ bs n, v k x‖^2 = _
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, sq_cast, Complex.ofReal_mul, Complex.ofReal_natCast,
    star_sum, sum_mul_sum, pair]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, sum_eq_single_of_mem x hx]
  · rw [← mul_sum, ortho hp hx hx, if_pos rfl, mul_comm]
  · intro y hy he
    rw [← mul_sum, ortho hp hx hy, if_neg he, mul_zero]

lemma ft_parseval (hn : 0 < n) (hm : 5 ≤ m) (g : Fn) :
    ∑ k ∈ range (m*n), ‖ft n g (node (m*n) k)‖^2 =
    (m:ℝ) * normSq (bs n) n g := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 2*n < m*n := Nat.mul_lt_mul_of_pos_right (by omega) hn
  change ∑ k ∈ range (m*n), ‖(n:ℂ)⁻¹ * tr n g (node (m*n) k)‖^2 = _
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum]
  rw [parseval hp, sum_sq_eq _ hn'.ne', Nat.cast_mul]
  field_simp

/-! Fourier transformation in the shift variable factors the ambiguity coefficients. -/

private lemma shift_transform (hn : 0 < n) (hg : Supported n g) (u t : ℝ) :
    tr (2*n) (fun h => amb n g h u) t = (n:ℂ) * ft n g t * star (ft n g (t-u)) := by
  have hsum (x : ℤ) (hx : x ∈ bs n) :
      ∑ h ∈ bs (2*n), g (x+h) * e (-(t * ((x+h : ℤ) : ℝ))) = tr n g t := by
    have hsub : bs n ⊆ (bs (2*n)).image (fun h => x+h) := by
      intro y hy
      refine mem_image.mpr ⟨y-x, ?_, by ring⟩
      rw [mem_bs_bounds] at hx hy ⊢
      omega
    unfold tr
    rw [sum_subset (f := fun y => g y * e (-(t * (y:ℝ)))) hsub
        (by intro y _ hy; rw [hg y hy, zero_mul]),
      sum_image (by intro a _ b _ h; exact add_left_cancel h)]
  have hterm (x h : ℤ) : diff g h x * e (-(u*x)) * e (-(t*h)) =
      g (x+h) * e (-(t * ((x+h : ℤ) : ℝ))) * star (g x * e (-((t-u)*x))) := by
    have he : e (-(u*x)) * e (-(t*h)) =
        e (-(t * ((x+h : ℤ) : ℝ))) * star (e (-((t-u)*x))) := by
      rw [← e_add, ← e_sub, Int.cast_add]; congr 1; ring
    rw [diff, mul_assoc, he, star_mul]; ring
  calc
    _ = (n:ℂ)⁻¹ * ∑ x ∈ bs n, ∑ h ∈ bs (2*n), diff g h x * e (-(u*x)) * e (-(t*h)) := by
      simp only [tr, amb, ft, mul_assoc (n:ℂ)⁻¹, sum_mul]
      rw [← mul_sum, sum_comm]
    _ = (n:ℂ)⁻¹ * ∑ x ∈ bs n, tr n g t * star (g x * e (-((t-u)*x))) := by
      refine congrArg (_ * ·) (sum_congr rfl fun x hx => ?_)
      simp only [hterm, ← sum_mul, hsum x hx]
    _ = _ := by
      have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [← mul_sum, ← star_sum]
      change (n:ℂ)⁻¹ * (tr n g t * star (tr n g (t-u))) =
        (n:ℂ) * ((n:ℂ)⁻¹ * tr n g t) * star ((n:ℂ)⁻¹ * tr n g (t-u))
      rw [star_mul, star_inv₀, show star (n:ℂ) = n by simp, mul_inv_cancel_left₀ hn']
      ring

private lemma shift_parseval (hn : 0 < n) (hp : 2*(2*n) < p) (hg : Supported n g) (u : ℝ) :
    (p:ℝ) * ∑ h ∈ bs (2*n), ‖amb n g h u‖^2 =
      (n:ℝ)^2 * ∑ k ∈ range p, ‖ft n g (node p k)‖^2 * ‖ft n g (node p k - u)‖^2 := by
  rw [← parseval hp (fun h => amb n g h u)]
  simp only [shift_transform hn hg, norm_mul, Complex.norm_natCast, norm_star, mul_pow,
    mul_assoc, mul_sum]

/-- The energy of ambiguity coefficients on a strip is controlled by the worst
Fourier mass in a translated window of the same width. -/
private lemma strip (hn : 0 < n) (hm : 5 ≤ m) (hg : Supported n g) (hb : Bounded B g)
    (a : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hmax : ∀ k ∈ range (m*n), mass n (m*n) J g (node (m*n) k - a) ≤ u) :
    ∑ j ∈ range J, ∑ h ∈ bs (2*n), ‖amb n g h (a - node (m*n) j)‖^2 ≤
      (n:ℝ) * (3 * B^2) * u := by
  let p := m*n
  have hp : 2*(2*n) < p := by
    rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (by omega) hn
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let w (k : ℕ) := ‖ft n g (node p k)‖^2
  apply le_of_mul_le_mul_left _ hp'
  calc
    _ = ∑ j ∈ range J, (n:ℝ)^2 * ∑ k ∈ range p,
        w k * ‖ft n g (node p k - (a - node p j))‖^2 := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => shift_parseval hn hp hg _
    _ = (n:ℝ)^2 * ∑ k ∈ range p, w k * mass n p J g (node p k - a) := by
      rw [← mul_sum, sum_comm]
      simp only [mass, sub_sub_eq_add_sub, add_sub_right_comm, mul_sum]
    _ ≤ (n:ℝ)^2 * ∑ k ∈ range p, w k * u :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hmax k hk) (sq_nonneg _)) (sq_nonneg _)
    _ = (n:ℝ)^2 * ((m:ℝ) * normSq (bs n) n g * u) := by
      rw [← sum_mul, ← ft_parseval hn hm]
    _ ≤ (n:ℝ)^2 * ((m:ℝ) * (3 * B^2) * u) := by gcongr; exact hb.normSq_le n
    _ = (p:ℝ) * (n * (3 * B^2) * u) := by dsimp [p]; push_cast; ring

/-- Each good shift need only furnish **one** sample in **one** strip. -/
private lemma concentrate {S : Finset ℤ} {A : Finset Tor} (a : Tor → ℝ)
    (hn : 0 < n) (hm : 5 ≤ m) (hg : Supported n g) (hb : Bounded B g) (hA : A.Nonempty)
    (hs : ∀ h ∈ S, h ∈ bs (2*n) ∧ ∃ b ∈ A, ∃ j ∈ range J,
      1 ≤ 2*K * ‖amb n g h (a b - node (m*n) j)‖) :
    ∃ t : ℝ, (S.card:ℝ) ≤ (2*K)^2 * A.card * (n * (3 * B^2) * mass n (m*n) J g t) := by
  let p := m*n
  have hp : 0 < p := Nat.mul_pos (by omega) hn
  let angle (q : Tor × ℕ) := node p q.2 - a q.1
  obtain ⟨q, _, hq⟩ := (A ×ˢ range p).exists_max_image (fun q => mass n p J g (angle q))
    (hA.product (nonempty_range_iff.mpr hp.ne'))
  let v (b : Tor) (j : ℕ) (h : ℤ) := ‖amb n g h (a b - node p j)‖^2
  have v0 (b j h) : 0 ≤ v b j h := sq_nonneg _
  have hl (h : ℤ) (hh : h ∈ S) : 1 ≤ (2*K)^2 * ∑ b ∈ A, ∑ j ∈ range J, v b j h := by
    obtain ⟨-, b, hb', j, hj, hj'⟩ := hs h hh
    have hsq := pow_le_pow_left₀ zero_le_one hj' 2
    rw [one_pow, mul_pow] at hsq
    refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact (single_le_sum (f := fun j => v b j h) (fun _ _ => v0 ..) hj).trans
      (single_le_sum (f := fun b => ∑ j ∈ range J, v b j h)
        (fun _ _ => sum_nonneg fun _ _ => v0 ..) hb')
  refine ⟨angle q, ?_⟩
  calc
    _ = ∑ _h ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ h ∈ S, (2*K)^2 * ∑ b ∈ A, ∑ j ∈ range J, v b j h := sum_le_sum hl
    _ ≤ ∑ h ∈ bs (2*n), (2*K)^2 * ∑ b ∈ A, ∑ j ∈ range J, v b j h :=
      sum_le_sum_of_subset_of_nonneg (fun h hh => (hs h hh).1)
        fun _ _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => v0 ..)
    _ = (2*K)^2 * ∑ b ∈ A, ∑ j ∈ range J, ∑ h ∈ bs (2*n), v b j h := by
      rw [← mul_sum, sum_comm]
      exact congrArg (_ * ·) (sum_congr rfl fun _ _ => sum_comm)
    _ ≤ (2*K)^2 * ∑ _b ∈ A, (n:ℝ) * (3*B^2) * mass n p J g (angle q) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sum_le_sum fun b hb' => strip hn hm hg hb (a b) (mass_nonneg ..) fun k hk =>
        hq (b,k) (mem_product.mpr ⟨hb',hk⟩)
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc]

/-! Strip discretization. We take the **right** endpoint as origin in a strip,
so the translated frequency window for the second Fourier factor runs forwards. -/

private lemma diff_bdd (hb : Bounded B g) (h : ℤ) : Bounded (B^2) (diff g h) := by
  intro x
  rw [diff, norm_mul, norm_star, sq]
  exact mul_le_mul (hb _) (hb _) (norm_nonneg _) hb.nonneg

private lemma ft_lip (hn : 0 < n) (hb : Bounded B g) (x y : ℝ) :
    ‖ft n g x - ft n g y‖ ≤ 3 * B * (2 * Real.pi * (|x-y| * n)) := by
  have hB := hb.nonneg
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [ft, ft, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ hn']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ bs n, B * (2 * Real.pi * (|x-y| * n)) := by
      refine sum_le_sum fun z hz => ?_
      rw [← mul_sub, norm_mul]
      refine mul_le_mul (hb _) ((norm_e_sub_le _ _).trans ?_) (norm_nonneg _) hB
      rw [show -(x * (z:ℝ)) - -(y*z) = -((x-y)*z) by ring, abs_neg, abs_mul]
      have : |(z:ℝ)| ≤ n := by exact_mod_cast mem_bs_abs.mp hz
      gcongr
    _ ≤ (3*(n:ℝ)) * (B * (2 * Real.pi * (|x-y| * n))) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_bs_le hn) (by positivity)
    _ = _ := by ring

variable {W : ℕ}

private lemma grid_point (hn : 0 < n) (hm : 5 ≤ m) (hW : 0 < W)
    {x b : ℝ} (hx : |x-b| ≤ (W:ℝ) / n) :
    ∃ j ∈ range (4*m*W), |x - (b + W / (n:ℝ) - node (m*n) j)| ≤ 1 / ((m*n:ℕ):ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let p := m*n
  have hp : (0:ℝ) < p := by dsimp [p]; positivity
  let y := b + W / (n:ℝ)
  have h0 : 0 ≤ y - x := by dsimp [y]; linarith [(abs_le.mp hx).2]
  have hi : y - x ≤ 2 * ((W:ℝ) / n) := by dsimp [y]; linarith [(abs_le.mp hx).1]
  let j := ⌊(y-x)*p⌋₊
  have hfloor : (j:ℝ) ≤ (y-x)*p := Nat.floor_le (mul_nonneg h0 hp.le)
  refine ⟨j, mem_range.mpr ?_, ?_⟩
  · have hlt : (j:ℝ) < ((4*m*W:ℕ):ℝ) := by
      calc
        _ ≤ (2 * ((W:ℝ) / n)) * p := hfloor.trans (mul_le_mul_of_nonneg_right hi hp.le)
        _ = 2 * (m:ℝ) * W := by dsimp [p]; push_cast; field_simp
        _ < _ := by push_cast; gcongr; norm_num
    exact_mod_cast hlt
  · change |x - (y - node p j)| ≤ 1 / (p:ℝ)
    rw [show x - (y - node p j) = -((y-x) - (j:ℝ)/p) by unfold node; ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr hfloor)),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ hp, add_comm]
    exact (Nat.lt_floor_add_one _).le

private lemma snap (hn : 0 < n) (hm : 5 ≤ m) (hW : 0 < W)
    (hb : Bounded B g) (hK : 0 ≤ K) (hmesh : 12 * Real.pi * K * B^2 ≤ (m:ℝ))
    {h : ℤ} {x b : ℝ} (hx : |x-b| ≤ (W:ℝ) / n) (hh : 1 ≤ K * ‖amb n g h x‖) :
    ∃ j ∈ range (4*m*W), 1 ≤ 2*K * ‖amb n g h (b + W / (n:ℝ) - node (m*n) j)‖ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨j, hj, hj'⟩ := grid_point hn hm hW hx
  let y := b + W / (n:ℝ) - node (m*n) j
  refine ⟨j, hj, ?_⟩
  have herr : K * ‖amb n g h x - amb n g h y‖ ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (ft_lip hn (diff_bdd hb h) x y) hK).trans ?_
    calc
      _ ≤ K * (3 * B^2 * (2 * Real.pi * ((1 / ((m*n:ℕ):ℝ)) * n))) := by gcongr
      _ = (12 * Real.pi * K * B^2 / m) / 2 := by rw [Nat.cast_mul]; field_simp; ring
      _ ≤ _ := by gcongr; exact (div_le_one hm').mpr hmesh
  have htri : ‖amb n g h x‖ ≤ ‖amb n g h x - amb n g h y‖ + ‖amb n g h y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (amb n g h x - amb n g h y) (amb n g h y)
  change 1 ≤ 2*K * ‖amb n g h y‖
  linarith only [hh, herr, mul_le_mul_of_nonneg_left htri hK]

/-! Removing a quadratic phase makes the frequency strips horizontal. -/

def peel (g : Fn) (a : ℝ) : Fn := fun x => g x * e (-(a/2 * (x:ℝ)^2))

lemma peel_bdd (hb : Bounded B g) (a : ℝ) : Bounded B (peel g a) := by
  intro x
  rw [peel, norm_mul, norm_e, mul_one]
  exact hb x

private lemma amb_peel (n : ℕ) (g : Fn) (a : ℝ) (h : ℤ) (x : ℝ) (z : ℤ) :
    ‖amb n (peel g a) h (x - h*a - z)‖ = ‖amb n g h x‖ := by
  have he : amb n (peel g a) h (x - h*a - z) = amb n g h x * e (-(a/2 * (h:ℝ)^2)) := by
    rw [amb, amb, ft, ft, mul_assoc, sum_mul]
    refine congrArg (_ * ·) (sum_congr rfl fun y _ => ?_)
    have hphase : e (-(a/2 * ((y+h:ℤ):ℝ)^2)) * star (e (-(a/2 * (y:ℝ)^2))) *
        e (-((x-h*a-z)*y)) = e (-(x*y)) * e (-(a/2 * (h:ℝ)^2)) := by
      rw [← e_sub, ← e_add, ← e_add, ← e_add_intCast (-(x*y) + -(a/2 * (h:ℝ)^2)) (z*y)]
      congr 1
      push_cast; ring
    simp only [diff, peel, star_mul]
    rw [mul_assoc (g (y+h) * star (g y)) (e _), ← hphase]
    ring
  rw [he, norm_mul, norm_e, mul_one]

private def rep (b : Tor) : ℝ := Classical.choose (QuotientAddGroup.mk_surjective b)

private lemma rep_cast (b : Tor) : (rep b : Tor) = b :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective b)

/-- From a finite list of near-linear strips, with tolerance `W / n`, obtain a
short Fourier window containing substantial squared mass after demodulation. -/
lemma mass_of_line {S : Finset ℤ} {A : Finset Tor} {F : ℤ → Tor} {c : ℝ} {γ : Tor}
    (hn : 0 < n) (hm : 5 ≤ m) (hW : 0 < W) (hg : Supported n g) (hb : Bounded B g)
    (hmesh : 12 * Real.pi * |K| * B^2 ≤ (m:ℝ)) (hwidth : |c| + |K|/n ≤ (W:ℝ)/n)
    (hs : ∀ h ∈ S, h ∈ bs (2*n) ∧ ∃ x : ℝ, 1 ≤ K * ‖amb n g h x‖ ∧
      ‖(x : Tor) - F h‖ ≤ K / n)
    (ha : ∀ h ∈ bs (2*n), ∃ b ∈ A, ‖F h - h • γ - b‖ ≤ c) :
    ∃ a t : ℝ, (S.card:ℝ) ≤ (2*|K|)^2 * A.card *
      (n * (3 * B^2) * mass n (m*n) (4*m*W) (peel g a) t) := by
  have hp : Supported n (peel g (rep γ)) := fun x hx => by rw [peel, hg x hx, zero_mul]
  obtain ⟨b₀, hb₀, -⟩ := ha 0 (zero_mem_bs _)
  refine ⟨rep γ, concentrate (fun b => rep b + W/(n:ℝ)) hn hm hp
    (peel_bdd hb _) ⟨b₀, hb₀⟩ ?_⟩
  intro h hh
  obtain ⟨hs', x, hx, hx'⟩ := hs h hh
  obtain ⟨b, hb', hb''⟩ := ha h hs'
  have he : ‖((x - (h:ℝ) * rep γ - rep b : ℝ) : Tor)‖ ≤ (W:ℝ)/n := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul,
      rep_cast, rep_cast, show (x:Tor) - h • γ - b = (F h - h • γ - b) + ((x:Tor) - F h) by abel]
    exact (norm_add_le _ _).trans ((add_le_add (hb''.trans (le_abs_self _))
      (hx'.trans (div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg n)))).trans hwidth)
  rw [UnitAddCircle.norm_eq] at he
  let z := round (x - (h:ℝ) * rep γ - rep b)
  refine ⟨hs', b, hb', snap hn hm hW (peel_bdd hb _) (abs_nonneg _) hmesh
    (x := x - (h:ℝ)*rep γ - z) ?_ ?_⟩
  · rw [sub_right_comm]; exact he
  · rw [amb_peel]
    exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

end E773.AmbPacket
