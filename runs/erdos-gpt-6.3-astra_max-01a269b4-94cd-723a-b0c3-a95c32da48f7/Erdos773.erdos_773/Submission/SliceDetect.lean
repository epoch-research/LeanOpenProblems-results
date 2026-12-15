import Submission.WaveData

/-! # Packet detection from a slice with a major-arc mixed coefficient -/

noncomputable section
open Filter Finset
namespace E773.LS

variable {s : Slice} {r n m q : ℕ} {z a : ℤ} {K : ℝ}

/-! ## Interpolating a row within one residue class

In the real variable `u = j/n`, only the error in the rational approximation
of `μ` contributes to the slope. The `lam` and `ν` phases are left untouched.
-/

private def slope (s : Slice) (n q : ℕ) (z t : ℤ) : ℝ :=
  ((q:ℝ) * s.μ - z) / q * n * t

private def column (s : Slice) (n q : ℕ) (z a t : ℤ) (u : ℝ) : ℂ :=
  e (s.lam * (t:ℝ)^2 + ((z:ℝ)/q * a + s.ν) * t + slope s n q z t * u) *
    s.env u ((t:ℝ)/n)

private def profile (s : Slice) (n m q : ℕ) (z a : ℤ) (x : ℝ) : ℂ :=
  (m:ℂ)⁻¹ * ∑ t ∈ bs (1000*n), column s n q z a t (x/s.d)

private theorem profile_sample (hd : 0 < s.d) (hn : 0 < n) (hm : 0 < m)
    (hq : 0 < q) (z : ℤ) {j : ℤ} (hj : (q:ℤ) ∣ j-a) :
    (m:ℂ) * profile s n m q z a (((s.d:ℤ)*j:ℤ) / (n:ℝ)) = s.row n j := by
  have hdiv : (((s.d:ℤ)*j:ℤ) : ℝ) / n / s.d = (j:ℝ)/n := by
    push_cast
    field_simp
  rw [profile, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne' : (m:ℂ) ≠ 0), hdiv, Slice.row]
  obtain ⟨k,hk⟩ := hj
  have hj' : (j:ℝ) = (q:ℝ)*k + a := by exact_mod_cast sub_eq_iff_eq_add.mp hk
  refine sum_congr rfl fun t _ => ?_
  have he : s.lam * (t:ℝ)^2 + ((z:ℝ)/q * a + s.ν) * t + slope s n q z t * ((j:ℝ)/n) =
      s.lam * (t:ℝ)^2 + (s.μ*j + s.ν) * t - ((z*k*t:ℤ) : ℝ) := by
    rw [slope, hj']
    push_cast
    field_simp
    ring
  rw [column, he, e_sub_intCast]

private theorem slope_bound (hq : 0 < q)
    (hμ : |((q:ℝ) * s.μ - z) * (n:ℝ)^2| ≤ (r:ℝ)^181)
    {t : ℤ} (ht : t ∈ bs (1000*n)) : |slope s n q z t| ≤ 1000 * (r:ℝ)^181 := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ht' : |(t:ℝ)| ≤ 1000 * (n:ℝ) := by exact_mod_cast mem_bs_abs.mp ht
  rw [slope, abs_mul, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
  calc
    _ ≤ |(q:ℝ) * s.μ - z| * n * (1000 * (n:ℝ)) := by
      gcongr
      exact div_le_self (abs_nonneg _) hq'
    _ = 1000 * |((q:ℝ) * s.μ - z) * (n:ℝ)^2| := by
      rw [abs_mul, abs_pow, Nat.abs_cast]; ring
    _ ≤ _ := by gcongr

private theorem column_lip (hs : s.Ok r n m K) (hr : 0 < r) (hq : 0 < q)
    (hμ : |((q:ℝ) * s.μ - z) * (n:ℝ)^2| ≤ (r:ℝ)^181)
    (a : ℤ) {t : ℤ} (ht : t ∈ bs (1000*n)) (x y : ℝ) :
    ‖column s n q z a t x - column s n q z a t y‖ ≤
      (1 + 2*Real.pi*1000) * K * (r:ℝ)^181 * |x-y| := by
  let b := s.lam * (t:ℝ)^2 + ((z:ℝ)/q * a + s.ν) * t
  let c := slope s n q z t
  let F (u : ℝ) := s.env u ((t:ℝ)/n)
  have hK := zero_le_one.trans hs.1
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he : ‖e (b + c*x) - e (b + c*y)‖ ≤ 2*Real.pi * (1000 * (r:ℝ)^181 * |x-y|) := by
    refine (norm_e_sub_le _ _).trans ?_
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    gcongr
    exact slope_bound hq hμ ht
  have hf : ‖F x - F y‖ ≤ K * (r:ℝ)^181 * |x-y| := by
    have h := hs.2.2.2.2.1 x y ((t:ℝ)/n) ((t:ℝ)/n)
    rw [sub_self, abs_zero, add_zero] at h
    exact h.trans (by gcongr; norm_num)
  change ‖e (b+c*x) * F x - e (b+c*y) * F y‖ ≤ _
  calc
    _ = ‖e (b+c*x) * (F x - F y) + (e (b+c*x) - e (b+c*y)) * F y‖ := by
      congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ K * (r:ℝ)^181 * |x-y| + 2*Real.pi * (1000 * (r:ℝ)^181 * |x-y|) * K := by
      rw [norm_mul, norm_e, one_mul, norm_mul]
      exact add_le_add hf (mul_le_mul he (hs.2.2.2.1 _ _) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- A set of integers of diameter at most `L` fits in an interval of length `L+1`. -/
private theorem card_of_width {I : Finset ℤ} {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ t ∈ I, ∀ u ∈ I, |(t:ℝ) - u| ≤ L) : (I.card:ℝ) ≤ 2*L := by
  rcases I.eq_empty_or_nonempty with hI|hI
  · rw [hI, card_empty, Nat.cast_zero]; linarith
  let lo := I.min' hI
  let hi := I.max' hI
  have hsub : I ⊆ Icc lo hi := fun t ht => mem_Icc.mpr ⟨I.min'_le t ht, I.le_max' t ht⟩
  have hlo : lo ≤ hi := I.min'_le _ (I.max'_mem hI)
  have hc : (I.card:ℝ) ≤ ((Icc lo hi).card:ℝ) := by exact_mod_cast card_le_card hsub
  rw [Int.card_Icc, ← Int.cast_natCast (hi + 1 - lo).toNat, Int.toNat_of_nonneg (by omega)] at hc
  push_cast at hc
  linarith [le_abs_self ((hi:ℝ) - lo), h hi (I.max'_mem hI) lo (I.min'_mem hI)]

private theorem uniform_sum {α : Type*} {I : Finset α} {f : α → ℂ}
    (h : ∀ t ∈ I, ‖f t‖ ≤ K) : ‖∑ t ∈ I, f t‖ ≤ (I.card:ℝ)*K := by
  rw [← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ h)

/-- For the uniform bound only active columns count, even off the grid. -/
private theorem profile_bound (hs : s.Ok r n m K) (hm : 0 < m)
    (q : ℕ) (z a : ℤ) (x : ℝ) : ‖profile s n m q z a x‖ ≤ 2*K^2 := by
  let F := fun t => column s n q z a t (x/s.d)
  let I := (bs (1000*n)).filter fun t => F t ≠ 0
  have hK := zero_le_one.trans hs.1
  have hact (t : ℤ) (ht : t ∈ I) : s.env (x/s.d) ((t:ℝ)/n) ≠ 0 := by
    intro h
    exact (mem_filter.mp ht).2 (by simp [F, column, h])
  have hKm : (1:ℝ) ≤ K * m := one_le_mul_of_one_le_of_one_le hs.1 (by exact_mod_cast hm)
  have hc : (I.card:ℝ) ≤ 2*(K*m) := card_of_width hKm fun t ht u hu =>
    hs.2.2.2.2.2 _ _ _ (hact t ht) (hact u hu)
  rw [profile, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity),
    ← sum_filter_ne_zero]
  calc
    ‖∑ t ∈ I, F t‖ ≤ (I.card:ℝ)*K := uniform_sum fun t _ => by
      dsimp only [F]
      rw [column, norm_mul, norm_e, one_mul]
      exact hs.2.2.2.1 _ _
    _ ≤ 2*(K*m)*K := mul_le_mul_of_nonneg_right hc hK
    _ = _ := by ring

/-- For Lipschitz control we can pay for the full column range: its length
relative to `m` costs only two additional powers of `r`. -/
private theorem profile_lip (hs : s.Ok r n m K) (hr : 0 < r) (hn : 0 < n) (hm : 0 < m)
    (hnm : n = r^2 * m) (hq : 0 < q)
    (hμ : |((q:ℝ) * s.μ - z) * (n:ℝ)^2| ≤ (r:ℝ)^181) (a : ℤ) (x y : ℝ) :
    ‖profile s n m q z a x - profile s n m q z a y‖ ≤
      3000*(1 + 2*Real.pi*1000) * K * (r:ℝ)^183 * |x-y| := by
  have hK := zero_le_one.trans hs.1
  have hd : (1:ℝ) ≤ s.d := by exact_mod_cast hs.2.1
  have hxy : |x/s.d - y/s.d| ≤ |x-y| := by
    rw [← sub_div, abs_div, Nat.abs_cast]
    exact div_le_self (abs_nonneg _) hd
  have hc : ((bs (1000*n)).card:ℝ) ≤ 3000 * n := by
    exact_mod_cast (card_bs_le (by positivity : 0 < 1000*n)).trans_eq (by ring)
  rw [profile, profile, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  let B := (1 + 2*Real.pi*1000) * K * (r:ℝ)^181
  calc
    _ ≤ ((bs (1000*n)).card:ℝ) * (B * |x/s.d - y/s.d|) :=
      uniform_sum fun t ht => column_lip hs hr hq hμ a ht _ _
    _ ≤ (3000 * n) * (B * |x-y|) := by
      have : 0 ≤ B := by unfold B; positivity
      gcongr
    _ = _ := by rw [hnm, Nat.cast_mul, Nat.cast_pow]; unfold B; ring

/-! ## Selecting and removing a congruence -/

private theorem choose_summand {α : Type*} {I : Finset α} (hI : I.Nonempty) (F : α → ℂ) :
    ∃ i ∈ I, ‖∑ j ∈ I, F j‖ ≤ (I.card:ℝ)*‖F i‖ := by
  obtain ⟨i,hi,h⟩ := I.exists_max_image (fun j => ‖F j‖) hI
  exact ⟨i, hi, uniform_sum h⟩

private theorem choose_class (hq : 0 < q) (n : ℕ) (F : Fn) :
    ∃ a : ℤ, ‖∑ j ∈ bs n, F j‖ ≤ (q:ℝ) * ‖∑ j ∈ bs n with (q:ℤ) ∣ j-a, F j‖ := by
  have hq' : (0:ℤ) < q := by positivity
  have hmap (j : ℤ) (_ : j ∈ bs n) : j % q ∈ Ico (0:ℤ) q :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ hq'.ne', Int.emod_lt_of_pos _ hq'⟩
  obtain ⟨a,ha,h⟩ := choose_summand (nonempty_Ico.mpr hq') fun a =>
    ∑ j ∈ bs n with j % q = a, F j
  have ha' := Int.emod_eq_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
  rw [sum_fiberwise_of_maps_to hmap, Int.card_Ico, sub_zero, Int.toNat_natCast] at h
  refine ⟨a, ?_⟩
  simp_rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ha']
  exact h

/-- Dilation takes the selected class to a class modulo `d*q`. Terms that
land outside the target interval vanish by support. -/
private theorem dilate_class {d : ℕ} (hd : 0 < d) (q : ℕ) (a : ℤ) {F : Fn}
    (hF : Supported n F) :
    (∑ j ∈ bs n with (q:ℤ) ∣ j-a, F ((d:ℤ)*j)) =
      ∑ x ∈ bs n with ((d*q:ℕ):ℤ) ∣ x-(d:ℤ)*a, F x := by
  refine sum_bij_ne_zero (fun j _ _ => (d:ℤ)*j) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro j hj hne
    refine mem_filter.mpr ⟨by by_contra h; exact hne (hF _ h), ?_⟩
    rw [← mul_sub, Nat.cast_mul]
    exact mul_dvd_mul_left _ (mem_filter.mp hj).2
  · intro i _ _ j _ _ he
    exact mul_left_cancel₀ (by positivity : (d:ℤ) ≠ 0) he
  · intro x hx hne
    obtain ⟨hx,hdiv⟩ := mem_filter.mp hx
    rw [Nat.cast_mul] at hdiv
    obtain ⟨k,hk⟩ := hdiv
    let j := (q:ℤ)*k + a
    have hj : (d:ℤ)*j = x := by unfold j; rw [mul_add, ← mul_assoc, ← hk, sub_add_cancel]
    rw [← hj, mem_bs, Int.natAbs_mul, Int.natAbs_natCast] at hx
    have hjn := mem_bs.mpr ((Nat.le_mul_of_pos_left _ hd).trans hx)
    exact ⟨j, mem_filter.mpr ⟨hjn, k, add_sub_cancel_right _ _⟩, by rwa [hj], hj⟩

private theorem characters {L : ℕ} (hL : 0 < L) (b : ℤ) :
    ∑ k ∈ range L, e ((k:ℝ) / L * b) = if (L:ℤ) ∣ b then (L:ℂ) else 0 := by
  have hL' : (L:ℝ) ≠ 0 := by positivity
  have term (k : ℕ) : e ((k:ℝ) / L * b) = e ((b:ℝ) / L) ^ k := by
    rw [← e_nat_mul]; congr 1; ring
  simp_rw [term]
  by_cases h : e ((b:ℝ)/L) = 1
  · obtain ⟨z,hz⟩ := (e_eq_one_iff _).mp h
    have hd : (L:ℤ) ∣ b := ⟨z, by exact_mod_cast ((div_eq_iff hL').mp hz).trans (mul_comm _ _)⟩
    simp [hd, h]
  · have hd : ¬ (L:ℤ) ∣ b := by
      rintro ⟨z,rfl⟩
      rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hL', e_intCast] at h
      exact h rfl
    rw [if_neg hd, geom_sum_eq h, ← e_nat_mul, mul_div_cancel₀ _ hL', e_intCast, sub_self,
      zero_div]

/-- One linear shift has at least the correlation restricted to a residue class. -/
private theorem choose_shift {L : ℕ} (hL : 0 < L) (b : ℤ) (n : ℕ) (F : Fn) :
    ∃ θ : ℝ, ‖∑ x ∈ bs n with (L:ℤ) ∣ x-b, F x‖ ≤ ‖∑ x ∈ bs n, F x * e (θ*x)‖ := by
  let T (k : ℕ) := ∑ x ∈ bs n, e ((k:ℝ)/L * ((x-b:ℤ):ℝ)) * F x
  have hT : ∑ k ∈ range L, T k = (L:ℂ) * ∑ x ∈ bs n with (L:ℤ) ∣ x-b, F x := by
    unfold T
    rw [sum_comm, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, characters hL]
    split_ifs <;> simp
  obtain ⟨k,_,hk⟩ := choose_summand ⟨0, mem_range.mpr hL⟩ T
  let θ := (k:ℝ)/L
  have hlin : T k = star (e (θ*b)) * ∑ x ∈ bs n, F x * e (θ*x) := by
    unfold T
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Int.cast_sub, mul_sub, e_sub]
    unfold θ
    ring
  rw [hT, norm_mul, Complex.norm_natCast, card_range, hlin, norm_mul, norm_star,
    norm_e, one_mul] at hk
  exact ⟨θ, (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < L)).mp hk⟩

/-! ## Packet correlation -/

/-- The shift changes only the linear frequency. Negate both frequencies and
conjugate the envelope since `inn` is conjugate-linear in the packet. -/
private theorem capture {L : ℕ} (hL : 0 < L) (hn : 0 < n) (b : ℤ) (v : Fn)
    (α β : ℝ) (V : ℝ → ℂ) (hK : 1 ≤ K) (hV : ∀ x, ‖V x‖ ≤ K)
    (hLip : ∀ x y, ‖V x - V y‖ ≤ K * (r:ℝ)^183 * |x-y|) :
    ∃ p, Packet r n 183 K p ∧
      ‖∑ x ∈ bs n with (L:ℤ) ∣ x-b, v x * e (α*(x:ℝ)^2 + β*x) * V ((x:ℝ)/n)‖ ≤
        (n:ℝ) * ‖Minimize.inn (bs n) n v p‖ := by
  let F : Fn := fun x => v x * e (α*(x:ℝ)^2 + β*x) * V ((x:ℝ)/n)
  obtain ⟨θ,hθ⟩ := choose_shift hL b n F
  let p : Fn := fun x => e (-α*(x:ℝ)^2 + -(β+θ)*x) * star (V ((x:ℝ)/n))
  refine ⟨cut n p, ⟨hK, -α, -(β+θ), fun x => star (V x), ?_, ?_, rfl⟩, hθ.trans ?_⟩
  · intro x; rw [norm_star]; exact hV x
  · intro x y; rw [← star_sub, norm_star]; exact hLip x y
  have he : (∑ x ∈ bs n, F x * e (θ*x)) = (n:ℂ) * Minimize.inn (bs n) n v (cut n p) := by
    rw [Minimize.inn_cut_right, Minimize.inn, Complex.ofReal_natCast,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℂ) ≠ 0)]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [F, p]
    rw [star_mul, star_star, ← e_neg,
      show -(-α*(x:ℝ)^2 + -(β+θ)*x) = (α*(x:ℝ)^2 + β*x) + θ*x by ring,
      e_add _ (θ*x)]
    ring
  rw [he, norm_mul, Complex.norm_natCast]

private def budget (K : ℝ) := 2*K^2 + 3000*(1 + 2*Real.pi*1000)*K

private theorem detect_finite {v : Fn} (hv : Supported n v) (hs : s.Ok r n m K)
    (hr : 0 < r) (hn : 0 < n) (hm : 0 < m) (hnm : n = r^2 * m) (hq : 0 < q)
    (hμ : |((q:ℝ) * s.μ - z) * (n:ℝ)^2| ≤ (r:ℝ)^181) :
    ∃ p, Packet r n 500 (budget K) p ∧
      ‖s.trans n v‖ ≤ (q:ℝ) * (((n:ℝ)*m) * ‖Minimize.inn (bs n) n v p‖) := by
  let G : Fn := fun j => v ((s.d:ℤ)*j) * e (s.ρ * (j:ℝ)^2 + s.σ * j) * s.row n j
  obtain ⟨a,ha⟩ := choose_class hq n G
  let α := s.ρ / (s.d:ℝ)^2
  let β := s.σ / s.d
  let V := profile s n m q z a
  let F : Fn := fun x => v x * e (α*(x:ℝ)^2 + β*x) * V ((x:ℝ)/n)
  have hd := hs.2.1
  have hF : Supported n F := fun x hx => by simp [F, hv x hx]
  have heq : (∑ j ∈ bs n with (q:ℤ) ∣ j-a, G j) =
      (m:ℂ) * ∑ x ∈ bs n with ((s.d*q:ℕ):ℤ) ∣ x-(s.d:ℤ)*a, F x := by
    rw [← dilate_class hd q a hF, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hphase : α*(((s.d:ℤ)*j:ℤ):ℝ)^2 + β*((s.d:ℤ)*j:ℤ) = s.ρ*(j:ℝ)^2 + s.σ*j := by
      unfold α β
      push_cast
      field_simp
    dsimp only [G, F, V]
    rw [hphase, mul_left_comm (m:ℂ), profile_sample hd hn hm hq z (mem_filter.mp hj).2]
  rw [heq, norm_mul, Complex.norm_natCast] at ha
  have hK := zero_le_one.trans hs.1
  have hB : 2*K^2 ≤ budget K := le_add_of_nonneg_right (by positivity)
  have hB' : 3000*(1 + 2*Real.pi*1000)*K ≤ budget K := le_add_of_nonneg_left (by positivity)
  have hB1 : 1 ≤ budget K := le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ hs.1)) hB
  obtain ⟨p,hp,hcorr⟩ := capture (Nat.mul_pos hd hq) hn ((s.d:ℤ)*a) v α β V hB1
    (fun x => (profile_bound hs hm q z a x).trans hB)
    (fun x y => (profile_lip hs hr hn hm hnm hq hμ a x y).trans (by gcongr))
  refine ⟨p, hp.mono hr (by decide), ha.trans ?_⟩
  calc
    _ ≤ (q:ℝ) * (m * (n * ‖Minimize.inn (bs n) n v p‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcorr (by positivity)) (by positivity)
    _ = _ := by ring

/-- A large slice with a major-arc mixed coefficient detects a single packet. -/
theorem slice_detect [Scale] {s : ℕ → Slice} {v : Fam} (hv : Ltwo v) (hs : Nice s)
    (hl : Large v s) (hm : Mix s) : Detect 500 v := by
  obtain ⟨k,hk,hs⟩ := hs
  obtain ⟨q,z,hq,hq0,B,hB,hμ⟩ := hm
  -- Absorb the mild factor in the error with one extra power of R.
  rw [abs_of_nonneg (pow_nonneg rH_pos.le 180)] at hμ
  have hBr : B * rH^180 ≤ rH^181 := by
    rw [pow_succ' _ 180]
    exact mul_le_mul_of_nonneg_right hB.lt_rH.le (pow_nonneg rH_pos.le _)
  have hμev : ∀ᶠ i in U, |((q i:ℝ) * (s i).μ - z i) * (N i:ℝ)^2| ≤ (R i:ℝ)^181 := by
    simpa only [Function.comp_apply, ← abs_eq_max_neg] using vle.mp (hμ.trans hBr)
  have hev : ∀ᶠ i in U, ∃ p : Fn, Packet (R i) (N i) 500 (budget (k i)) p ∧
      ‖(s i).trans (N i) (v i)‖ ≤ (q i:ℝ) * (((N i:ℝ)*M i) *
        ‖Minimize.inn (bs (N i)) (N i) (v i) p‖) := by
    filter_upwards [hv.1, hs, R_pos, N_pos, M_pos, hq0, hμev] with i hvi hsi hr hn hm hqi hi
    exact detect_finite hvi hsi hr hn hm (N_eq i) hqi hi
  obtain ⟨p,hp⟩ := ev_ex.mp hev
  refine ⟨p, ⟨fun i => budget (k i), ?_, hp.mono fun _ h => h.1⟩, ?_⟩
  · change Mild (2 * val k ^ 2 + rc (3000 * (1 + 2*Real.pi*1000)) * val k)
    exact ((mild_num 2).mul (hk.pow 2)).add ((mild_const _).mul hk)
  · have ht : vc (fun i => (s i).trans (N i) (v i)) ≤ vn q * ((nH*mH) * vc (pair v p)) := by
      to_ev
      exact hp.mono fun _ h => h.2
    have h := hl.trans (SLe.intro hq (vc_nonneg _) ht)
    have hnm := (mul_pos nH_pos mH_pos).ne'
    have h' : 1 ≪ₛ vc (pair v p) := by
      simpa only [div_self hnm, mul_div_cancel_left₀ _ hnm] using h.div_right (nH*mH)
    exact h'.not_tiny not_tiny_one

end E773.LS
