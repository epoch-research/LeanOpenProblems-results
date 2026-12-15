import Submission.FIInterfaces
import Submission.FICorr

/-! # Mass bounds on Fourier cosets

Orthogonality on a coset pairs points in the same residue class. Combining the
cosets gives a single long grid, also used to evaluate each frequency offset
in the second moment of the truncated mass.
-/

noncomputable section
open Finset
namespace E773.FI
namespace Mass

variable {n m L : ℕ} {f : Fn} {A s : ℝ}

/-- Bound the number of partners of `x` in residue Parseval. -/
private lemma partners (hL : 0 < L) {x : ℤ} (hx : x ∈ bs n) :
    ((bs n).filter fun y => (L:ℤ) ∣ y-x).card * L ≤ 4*n + L := by
  have hsub : (bs n).filter (fun y => (L:ℤ) ∣ y-x) ⊆
      (bs (2*n/L)).image (fun z : ℤ => x + L*z) := by
    intro y hy
    obtain ⟨hy, z, hz⟩ := mem_filter.mp hy
    refine mem_image.mpr ⟨z, mem_bs.mpr ?_, by omega⟩
    rw [Nat.le_div_iff_mul_le hL, Nat.mul_comm, ← Int.natAbs_natCast L,
      ← Int.natAbs_mul, ← hz]
    rw [mem_bs_bounds] at hx hy
    omega
  refine (Nat.mul_le_mul_right L ((card_le_card hsub).trans card_image_le)).trans ?_
  rw [card_bs, Nat.add_mul, Nat.mul_assoc, one_mul]
  have := Nat.div_mul_le_self (2*n) L
  omega

private lemma chars (hL : 0 < L) (hs : s = 1 ∨ s = -1) (a : ℝ) (d : ℤ) :
    ∑ k ∈ range L, e ((a+s*((k:ℝ)/L))*d) =
      if (L:ℤ) ∣ d then e (a*d) * L else 0 := by
  simp only [add_mul, e_add, ← mul_sum]
  rcases hs with rfl | rfl <;>
    simp only [one_mul, neg_mul, e_neg, ← star_sum, Corr.char_sum hL] <;>
    split_ifs <;> simp

/-- Residue Parseval, bounding the paired products by the uniform bound. -/
private lemma raw_le (hL : 0 < L) (hf : Bounded A f) (hs : s = 1 ∨ s = -1) (a : ℝ) :
    ∑ k ∈ range L, ‖Corr.tr n f (a+s*((k:ℝ)/L))‖^2 ≤
      ((bs n).card:ℝ) * ((4*n + L) * A^2) := by
  have sq_cast (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have term (t : ℝ) (x y : ℤ) :
      f x * e (-(t*x)) * star (f y * e (-(t*y))) =
        f x * star (f y) * e (t*((y-x:ℤ):ℝ)) := by
    rw [star_mul, mul_comm _ (star (f y)), mul_mul_mul_comm, ← e_sub, Int.cast_sub]
    congr 2; ring
  have expand : ((∑ k ∈ range L, ‖Corr.tr n f (a+s*((k:ℝ)/L))‖^2 : ℝ) : ℂ) =
      ∑ x ∈ bs n, ∑ y ∈ bs n, f x * star (f y) *
        (if (L:ℤ) ∣ y-x then e (a*((y-x:ℤ):ℝ)) * L else 0) := by
    simp only [Complex.ofReal_sum, sq_cast, Corr.tr, star_sum, sum_mul_sum, term]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← mul_sum, chars hL hs]
  have h := congrArg Complex.re expand
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ y ∈ bs n, if (L:ℤ) ∣ y-x then (L:ℝ)*A^2 else 0 := by
      refine sum_le_sum fun y _ => ?_
      split_ifs
      · rw [norm_mul, norm_mul, norm_mul, norm_e, one_mul, Complex.norm_natCast, norm_star,
          sq, mul_comm _ (L:ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hf x) (hf y) (norm_nonneg _) hf.nonneg)
          (by positivity)
      · simp
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast partners hL hx) (sq_nonneg _)

/-- The same estimate suffices for a single coset and for their union. -/
private lemma grid_le {b : ℕ} (hn : 0 < n) (hL : 0 < L) (hb : 4*n + L ≤ 21*n*b)
    (hf : Bounded A f) (hs : s = 1 ∨ s = -1) (a : ℝ) :
    ∑ k ∈ range L, ‖ft n f (a+s*((k:ℝ)/L))‖^2 ≤ 1000 * A^2 * b := by
  change ∑ k ∈ range L, ‖(n:ℂ)⁻¹ * Corr.tr n f (a+s*((k:ℝ)/L))‖^2 ≤ _
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum]
  calc
    _ ≤ ((n:ℝ)⁻¹)^2 * ((bs n).card * ((4*n + L) * A^2)) :=
      mul_le_mul_of_nonneg_left (raw_le hL hf hs a) (sq_nonneg _)
    _ ≤ ((n:ℝ)⁻¹)^2 * (3*n * (21*n*b * A^2)) := by
      have hc : ((bs n).card:ℝ) ≤ 3*n := by exact_mod_cast card_bs_le hn
      have hb' : 4*(n:ℝ)+L ≤ 21*n*b := by exact_mod_cast hb
      gcongr
    _ = 63 * A^2 * b := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

private lemma point (hm : 0 < m) (hmn : m ≤ n) (hf : Bounded A f)
    (hs : s = 1 ∨ s = -1) (a : ℝ) (j : ℕ) : mass n f m s a j ≤ 1000 * A^2 := by
  let c := a + s * (((j:ℝ)/grid n)/m)
  have h (k : ℕ) : site n m s a j k = c+s*((k:ℝ)/m) := by unfold site c; ring
  simp only [mass, h]
  simpa only [Nat.cast_one, mul_one] using
    grid_le (b := 1) (hm.trans_le hmn) hm (by omega) hf hs c

private lemma split_grid (F : ℕ → ℝ) (m J : ℕ) :
    ∑ i ∈ range (m*J), F i = ∑ j ∈ range J, ∑ k ∈ range m, F (k*J+j) := by
  rw [sum_comm]
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The cosets interlace to give a single grid of `m * grid n` samples. -/
private lemma flatten (n : ℕ) (hm : 0 < m) (s a : ℝ) (F : ℝ → ℝ) :
    ∑ j ∈ range (grid n), ∑ k ∈ range m, F (site n m s a j k) =
      ∑ i ∈ range (m*grid n), F (a+s*((i:ℝ)/(m*grid n:ℕ))) := by
  rw [split_grid]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => congrArg F ?_
  have hg : 0 < grid n := by unfold grid; omega
  simp only [site, Nat.cast_add, Nat.cast_mul]
  field_simp

private lemma total (hn : 0 < n) (hm : 0 < m) (hf : Bounded A f)
    (hs : s = 1 ∨ s = -1) (a : ℝ) :
    ∑ j ∈ range (grid n), mass n f m s a j ≤ 1000 * A^2 * m := by
  have hg : 0 < grid n := by unfold grid; omega
  have h : 4*n + m*grid n ≤ 21*n*m := by
    unfold grid
    nlinarith
  unfold mass
  rw [flatten n hm s a (fun t => ‖ft n f t‖^2)]
  exact grid_le hn (Nat.mul_pos hm hg) h hf hs a

/-- Writing the second index as `k+r` counts each pair once by periodicity. -/
private lemma periodic_pairs (g : ℕ → ℝ) (hg : Function.Periodic g m) :
    (∑ k ∈ range m, g k)^2 = ∑ r ∈ range m, ∑ k ∈ range m, g k * g (k+r) := by
  rw [sq, sum_mul, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum]
  refine congrArg (g k * ·) ?_
  apply add_left_cancel (a := ∑ r ∈ range k, g r)
  rw [← sum_range_add, Nat.add_comm k m, sum_range_add, add_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun r _ => ?_)
  rw [Nat.add_comm m r, hg]

private lemma ft_shift (n : ℕ) (f : Fn) (hs : s = 1 ∨ s = -1) (t : ℝ) :
    ft n f (t+s) = ft n f t := by
  unfold ft
  refine congrArg (_ * ·) (sum_congr rfl fun x _ => ?_)
  have h : e (s*x) = 1 := by
    rcases hs with rfl | rfl
    · rw [one_mul, e_intCast]
    · rw [neg_one_mul, e_neg, e_intCast, star_one]
  rw [show -((t+s)*(x:ℝ)) = -(t*x)-s*x by ring, e_sub, h, star_one, mul_one]

private def clip (η : ℝ) (z : ℂ) : ℝ := if ‖z‖ ≤ η then ‖z‖^2 else 0

private lemma clip_bounds (η : ℝ) (z : ℂ) :
    0 ≤ clip η z ∧ clip η z ≤ ‖z‖^2 ∧ clip η z ≤ η^2 := by
  unfold clip
  split_ifs with h
  · exact ⟨sq_nonneg _, le_rfl, pow_le_pow_left₀ (norm_nonneg _) h 2⟩
  · exact ⟨le_rfl, sq_nonneg _, sq_nonneg _⟩

private def offset (n : ℕ) (f : Fn) (m : ℕ) (s a η : ℝ) (r : ℕ) :=
  ∑ j ∈ range (grid n), ∑ k ∈ range m,
    clip η (ft n f (site n m s a j k)) * clip η (ft n f (site n m s a j (k+r)))

private lemma by_offset (n : ℕ) (f : Fn) (hm : 0 < m) (hs : s = 1 ∨ s = -1) (a η : ℝ) :
    ∑ j ∈ range (grid n), smallMass n f m s a η j ^ 2 =
      ∑ r ∈ range m, offset n f m s a η r := by
  unfold offset
  rw [sum_comm]
  refine sum_congr rfl fun j _ =>
    periodic_pairs (fun k => clip η (ft n f (site n m s a j k))) ?_
  intro k
  have h : site n m s a j (k+m) = site n m s a j k + s := by
    simp only [site, Nat.cast_add]
    field_simp
    ring
  simp only [h, ft_shift n f hs]

/-- A small-denominator offset costs at most `η²` times the total mass. -/
private lemma low_offset (hn : 0 < n) (hm : 0 < m) (hf : Bounded A f)
    (hs : s = 1 ∨ s = -1) (a η : ℝ) (r : ℕ) :
    offset n f m s a η r ≤ 1000 * m * A^2 * η^2 := by
  calc
    _ ≤ (∑ j ∈ range (grid n), mass n f m s a j) * η^2 := by
      simp only [offset, mass, sum_mul]
      exact sum_le_sum fun j _ => sum_le_sum fun k _ =>
        mul_le_mul (clip_bounds η _).2.1 (clip_bounds η _).2.2
          (clip_bounds η _).1 (sq_nonneg _)
    _ ≤ (1000 * A^2 * m) * η^2 := mul_le_mul_of_nonneg_right (total hn hm hf hs a) (sq_nonneg _)
    _ = _ := by ring

/-- Dropping both truncations leaves exactly a shifted fourth moment. -/
private lemma high_offset (hn : 0 < n) (hm : 0 < m) (f : Fn)
    (hs : s = 1 ∨ s = -1) (a η : ℝ) (r : ℕ) :
    offset n f m s a η r ≤ 1000 * m * corr n f ((r:ℝ)/m) := by
  let b := s*((r:ℝ)/m)
  have shift (j k : ℕ) : site n m s a j (k+r) = site n m s a j k + b := by
    simp only [site, b, Nat.cast_add]; ring
  have hc : corr n f b = corr n f ((r:ℝ)/m) := by
    unfold b
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul, corr_neg]
  have hL : 4*n < m*grid n := (Corr.long_grid n).trans_le (Nat.le_mul_of_pos_left _ hm)
  have hsize : ((m*grid n:ℕ):ℝ)/n ≤ 1000 * m := by
    apply (div_le_iff₀ (show (0:ℝ) < n by positivity)).mpr
    have h : m*grid n ≤ 1000*m*n := by unfold grid; nlinarith
    exact_mod_cast h
  calc
    _ ≤ ∑ j ∈ range (grid n), ∑ k ∈ range m,
          ‖ft n f (site n m s a j k)‖^2 * ‖ft n f (site n m s a j k + b)‖^2 := by
      simp only [offset, shift]
      exact sum_le_sum fun j _ => sum_le_sum fun k _ =>
        mul_le_mul (clip_bounds η _).2.1 (clip_bounds η _).2.1
          (clip_bounds η _).1 (sq_nonneg _)
    _ = ((m*grid n:ℕ):ℝ)/n * corr n f ((r:ℝ)/m) := by
      rw [flatten n hm s a (fun t => ‖ft n f t‖^2 * ‖ft n f (t+b)‖^2), corr_grid hL f hs, hc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by unfold corr; positivity)

/-- Encode the complementary offsets by their reduced numerator and denominator. -/
private lemma low_card (hm : 0 < m) (T : ℕ) :
    ((range m).filter fun r => ¬ T < m / r.gcd m).card ≤ (T+1)^2 := by
  rw [sq, ← card_range (T+1), ← card_product]
  apply card_le_card_of_injOn (fun r => (r / r.gcd m, m / r.gcd m))
  · intro r hr
    obtain ⟨hr, hd⟩ := mem_filter.mp hr
    have hlt := (Nat.div_lt_div_right (Nat.gcd_pos_of_pos_right r hm).ne'
      (Nat.gcd_dvd_left r m) (Nat.gcd_dvd_right r m)).mpr (mem_range.mp hr)
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr (by dsimp; omega)⟩
  · intro r _ q _ h
    have hn : r / r.gcd m = q / q.gcd m := congrArg Prod.fst h
    have hd : m / r.gcd m = m / q.gcd m := congrArg Prod.snd h
    have he : r.gcd m = q.gcd m := by
      rw [← Nat.div_div_self (Nat.gcd_dvd_right r m) hm.ne', hd,
        Nat.div_div_self (Nat.gcd_dvd_right q m) hm.ne']
    calc
      r = r / r.gcd m * r.gcd m := (Nat.div_mul_cancel (Nat.gcd_dvd_left r m)).symm
      _ = q := by rw [hn, he, Nat.div_mul_cancel (Nat.gcd_dvd_left q m)]

private lemma second (hn : 0 < n) (hm : 0 < m) (T : ℕ) (hf : Bounded A f)
    (hs : s = 1 ∨ s = -1) (a η : ℝ) :
    (∑ j ∈ range (grid n), smallMass n f m s a η j ^ 2) ≤
      1000 * m * (A^2 * ((T:ℝ)+1)^2 * η^2 + aliasTail n f m T) := by
  let S := (range m).filter fun r => ¬ T < m / r.gcd m
  have hc : (S.card:ℝ) ≤ ((T:ℝ)+1)^2 := by exact_mod_cast low_card hm T
  calc
    _ = (∑ r ∈ high m T, offset n f m s a η r) + ∑ r ∈ S, offset n f m s a η r := by
      rw [by_offset n f hm hs]
      exact (sum_filter_add_sum_filter_not (range m) (fun r => T < m / r.gcd m) _).symm
    _ ≤ (∑ r ∈ high m T, 1000 * m * corr n f ((r:ℝ)/m)) +
          ∑ _r ∈ S, 1000 * (m:ℝ) * A^2 * η^2 :=
      add_le_add (sum_le_sum fun r _ => high_offset hn hm f hs a η r)
        (sum_le_sum fun r _ => low_offset hn hm hf hs a η r)
    _ ≤ 1000 * m * aliasTail n f m T + ((T:ℝ)+1)^2 * (1000 * m * A^2 * η^2) := by
      rw [← mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = _ := by ring

end Mass

/-- Uniform coset mass, total mass and truncated second moment bounds. -/
theorem mass_bounds : MassBounds := by
  intro n m T f A s a η hm hmn hf _ hs _
  have hn := hm.trans_le hmn
  exact ⟨Mass.point hm hmn hf hs a, Mass.total hn hm hf hs a,
    Mass.second hn hm T hf hs a η⟩

end E773.FI
