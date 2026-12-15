import Submission.Data

/-! # Basic estimates for phases, packets and the normalized pairing -/

noncomputable section
open Filter Finset
namespace E773

/-! ## The character in cycles -/

theorem e_eq_exp (x : ℝ) : e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  rw [e, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; ring

@[simp] theorem e_zero : e 0 = 1 := by simp [e]

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq_exp, Complex.norm_exp_I_mul_ofReal]

@[simp] theorem e_ne_zero (x : ℝ) : e x ≠ 0 := Complex.exp_ne_zero _

theorem e_add (s t : ℝ) : e (s+t) = e s * e t := by
  rw [e, Complex.ofReal_add, mul_add, Complex.exp_add]; rfl

theorem e_neg (t : ℝ) : e (-t) = star (e t) := by
  simp [e, ← Complex.exp_conj, map_ofNat]

theorem e_sub (s t : ℝ) : e (s-t) = e s * star (e t) := by
  rw [sub_eq_add_neg, e_add, e_neg]

@[simp] theorem e_mul_star (x : ℝ) : e x * star (e x) = 1 := by
  rw [← e_sub, sub_self, e_zero]

@[simp] theorem star_e_mul (x : ℝ) : star (e x) * e x = 1 := by
  rw [mul_comm, e_mul_star]

@[simp] theorem e_intCast (n : ℤ) : e (n : ℝ) = 1 := by
  rw [e, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

@[simp] theorem e_natCast (n : ℕ) : e (n : ℝ) = 1 := by
  simpa only [Int.cast_natCast] using e_intCast (n : ℤ)

@[simp] theorem e_one : e 1 = 1 := by simpa using e_intCast 1

theorem e_int_mul (n : ℤ) (t : ℝ) : e ((n : ℝ) * t) = e t ^ n := by
  unfold e
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, mul_left_comm, Complex.exp_int_mul]

theorem e_nat_mul (n : ℕ) (t : ℝ) : e ((n : ℝ) * t) = e t ^ n := by
  unfold e
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm, Complex.exp_nat_mul]

theorem e_add_intCast (t : ℝ) (n : ℤ) : e (t + n) = e t := by
  rw [e_add, e_intCast, mul_one]

theorem e_sub_intCast (t : ℝ) (n : ℤ) : e (t - n) = e t := by
  rw [e_sub, e_intCast, star_one, mul_one]

theorem e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ n : ℤ, t = n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨n, Complex.ofReal_injective ?_⟩
    have hne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [Complex.ofReal_intCast]
    exact mul_left_cancel₀ hne (hn.trans (mul_comm _ _))
  · rintro ⟨n,rfl⟩; exact e_intCast n

theorem norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [e_eq_exp]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

theorem norm_e_sub_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x-y| := by
  have h : e x - e y = (e (x-y) - 1) * e y := by
    rw [sub_mul, ← e_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_e, mul_one]
  exact norm_e_sub_one_le _

/-! ## Intervals and boxes -/

section Boxes
variable {x : ℤ} {p : ZZ} {m n r : ℕ}

theorem mem_bs_bounds : x ∈ bs n ↔ -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := mem_Icc

theorem mem_bs_abs : x ∈ bs n ↔ |x| ≤ (n : ℤ) := by rw [mem_bs_bounds, abs_le]

theorem mem_bs : x ∈ bs n ↔ x.natAbs ≤ n := by rw [mem_bs_bounds]; omega

@[simp] theorem zero_mem_bs (n : ℕ) : (0 : ℤ) ∈ bs n := mem_bs.mpr (Nat.zero_le _)

theorem bs_mono (h : m ≤ n) : bs m ⊆ bs n := fun _ hx => mem_bs.mpr ((mem_bs.mp hx).trans h)

@[simp] theorem card_bs (n : ℕ) : (bs n).card = 2*n+1 := by
  rw [bs, Int.card_Icc]; omega

theorem card_bs_le (hn : 0 < n) : (bs n).card ≤ 3*n := by rw [card_bs]; omega

theorem mem_box : p ∈ box n ↔ p.1 ∈ bs n ∧ p.2 ∈ bs n := mem_product

theorem mem_box_max : p ∈ box n ↔ max p.1.natAbs p.2.natAbs ≤ n := by
  rw [mem_box, mem_bs, mem_bs, max_le_iff]

theorem mem_shell : p ∈ shell r ↔
    r ≤ max p.1.natAbs p.2.natAbs ∧ max p.1.natAbs p.2.natAbs < 2*r := by
  rw [shell, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_box_max.mpr h.2.le, h⟩⟩

theorem shell_subset_box (r : ℕ) : shell r ⊆ box (2*r) := filter_subset _ _

@[simp] theorem card_box (n : ℕ) : (box n).card = (2*n+1)^2 := by
  rw [box, card_product, card_bs, sq]

end Boxes

/-! ## Truncation and pointwise bounds -/

section Functions
variable {n r C C' : ℕ} {f g : Fn} {K K' : ℝ} {x : ℤ}

theorem cut_apply (n : ℕ) (f : Fn) (x : ℤ) : cut n f x = if x ∈ bs n then f x else 0 := rfl

@[simp] theorem cut_of_mem (hx : x ∈ bs n) (f : Fn) : cut n f x = f x := if_pos hx

@[simp] theorem cut_of_notMem (hx : x ∉ bs n) (f : Fn) : cut n f x = 0 := if_neg hx

theorem supported_cut (n : ℕ) (f : Fn) : Supported n (cut n f) :=
  fun _ hx => cut_of_notMem hx f

theorem Supported.cut_eq (hf : Supported n f) : cut n f = f := by
  funext x
  by_cases hx : x ∈ bs n
  · exact cut_of_mem hx f
  · rw [cut_of_notMem hx, hf x hx]

@[simp] theorem cut_cut (n : ℕ) (f : Fn) : cut n (cut n f) = cut n f :=
  (supported_cut n f).cut_eq

theorem norm_cut_le (n : ℕ) (f : Fn) (x : ℤ) : ‖cut n f x‖ ≤ ‖f x‖ := by
  by_cases hx : x ∈ bs n <;> simp [cut, hx]

theorem Supported.add (hf : Supported n f) (hg : Supported n g) : Supported n (f+g) := by
  intro x hx; simp [hf x hx, hg x hx]

theorem Supported.sub (hf : Supported n f) (hg : Supported n g) : Supported n (f-g) := by
  intro x hx; simp [hf x hx, hg x hx]

theorem Supported.smul (hf : Supported n f) (c : ℂ) : Supported n (c • f) := by
  intro x hx; simp [hf x hx]

theorem Supported.sum {ι : Type*} {s : Finset ι} {F : ι → Fn}
    (h : ∀ j ∈ s, Supported n (F j)) : Supported n (∑ j ∈ s, F j) := by
  intro x hx; rw [Finset.sum_apply]; exact sum_eq_zero fun j hj => h j hj x hx

theorem Bounded.nonneg (hf : Bounded K f) : 0 ≤ K := (norm_nonneg _).trans (hf 0)

theorem Bounded.mono (hf : Bounded K f) (h : K ≤ K') : Bounded K' f := fun x => (hf x).trans h

theorem Bounded.cut (hf : Bounded K f) (n : ℕ) : Bounded K (E773.cut n f) :=
  fun x => (norm_cut_le n f x).trans (hf x)

theorem Bounded.add (hf : Bounded K f) (hg : Bounded K' g) : Bounded (K+K') (f+g) :=
  fun x => (norm_add_le _ _).trans (add_le_add (hf x) (hg x))

theorem Bounded.sub (hf : Bounded K f) (hg : Bounded K' g) : Bounded (K+K') (f-g) :=
  fun x => (norm_sub_le _ _).trans (add_le_add (hf x) (hg x))

theorem Bounded.smul (hf : Bounded K f) (c : ℂ) : Bounded (‖c‖*K) (c • f) := by
  intro x; rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)

theorem Packet.supported (h : Packet r n C K f) : Supported n f := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact supported_cut _ _

theorem Packet.bounded (h : Packet r n C K f) : Bounded K f := by
  obtain ⟨_,α,β,F,hF,_,rfl⟩ := h
  apply Bounded.cut
  intro x
  rw [norm_mul, norm_e, one_mul]
  exact hF _

theorem Packet.mono_K (h : Packet r n C K f) (hK : K ≤ K') : Packet r n C K' f := by
  obtain ⟨h1,α,β,F,hF,hLip,he⟩ := h
  refine ⟨h1.trans hK,α,β,F,fun x => (hF x).trans hK,fun x y => (hLip x y).trans ?_,he⟩
  gcongr

theorem Packet.mono (h : Packet r n C K f) (hr : 0 < r) (hC : C ≤ C') : Packet r n C' K f := by
  obtain ⟨h1,α,β,F,hF,hLip,he⟩ := h
  refine ⟨h1,α,β,F,hF,fun x y => (hLip x y).trans ?_,he⟩
  have hK : 0 ≤ K := zero_le_one.trans h1
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  gcongr

theorem packet_one (r n C : ℕ) : Packet r n C 1 (cut n 1) := by
  refine ⟨le_rfl, 0, 0, fun _ => 1, fun _ => norm_one.le, ?_, ?_⟩
  · intro x y; rw [sub_self, norm_zero]; positivity
  · simp [Pi.one_def]

end Functions

/-! ## Estimates before passing to germs -/

namespace Minimize

theorem normSq_nat_nonneg (s : Finset ℤ) (n : ℕ) (f : Fn) : 0 ≤ normSq s n f := by
  unfold normSq; positivity

theorem sum_sq_eq (s : Finset ℤ) {n : ℝ} (hn : n ≠ 0) (f : Fn) :
    ∑ x ∈ s, ‖f x‖^2 = n * normSq s n f := by
  rw [normSq, mul_inv_cancel_left₀ hn]

theorem normSq_mono {s : Finset ℤ} {n : ℝ} (hn : 0 ≤ n) {f g : Fn}
    (h : ∀ x ∈ s, ‖f x‖ ≤ ‖g x‖) : normSq s n f ≤ normSq s n g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x hx =>
    pow_le_pow_left₀ (norm_nonneg _) (h x hx) _) (inv_nonneg.mpr hn)

theorem inn_conj (s : Finset ℤ) (n : ℝ) (f g : Fn) : star (inn s n f g) = inn s n g f := by
  unfold inn
  rw [star_mul, star_inv₀, star_sum, mul_comm]
  simp only [star_mul, star_star, show star (n : ℂ) = n from Complex.conj_ofReal n]

/-- Cauchy–Schwarz in squared form, with the same normalization on both sides. -/
theorem norm_inn_sq_le (s : Finset ℤ) (n : ℝ) (f g : Fn) :
    ‖inn s n f g‖ ^ 2 ≤ normSq s n f * normSq s n g := by
  rw [inn, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← abs_inv, mul_pow,
    sq_abs, normSq, normSq, mul_mul_mul_comm, sq (n⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (mul_self_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, norm_star]
  exact sum_mul_sq_le_sq_mul_sq s (fun x => ‖f x‖) (fun x => ‖g x‖)

private theorem normSq_le_of_le_add {s : Finset ℤ} {n : ℝ} (hn : 0 ≤ n) {f g h : Fn}
    (hu : ∀ x, ‖h x‖ ≤ ‖f x‖ + ‖g x‖) :
    normSq s n h ≤ 2 * (normSq s n f + normSq s n g) := by
  unfold normSq
  rw [← mul_add, mul_left_comm 2, ← sum_add_distrib, Finset.mul_sum _ _ 2]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn)
  exact sum_le_sum fun x _ => (pow_le_pow_left₀ (norm_nonneg _) (hu x) 2).trans add_sq_le

theorem normSq_add_le (s : Finset ℤ) {n : ℝ} (hn : 0 ≤ n) (f g : Fn) :
    normSq s n (f+g) ≤ 2 * (normSq s n f + normSq s n g) :=
  normSq_le_of_le_add hn fun x => norm_add_le (f x) (g x)

theorem normSq_sub_le (s : Finset ℤ) {n : ℝ} (hn : 0 ≤ n) (f g : Fn) :
    normSq s n (f-g) ≤ 2 * (normSq s n f + normSq s n g) :=
  normSq_le_of_le_add hn fun x => norm_sub_le (f x) (g x)

@[simp] theorem normSq_cut (n : ℕ) (f : Fn) : normSq (bs n) n (cut n f) = normSq (bs n) n f := by
  unfold normSq
  exact congrArg (_ * ·) (sum_congr rfl fun x hx => by rw [cut_of_mem hx])

@[simp] theorem inn_cut_left (n : ℕ) (f g : Fn) :
    inn (bs n) n (cut n f) g = inn (bs n) n f g := by
  unfold inn
  exact congrArg (_ * ·) (sum_congr rfl fun x hx => by rw [cut_of_mem hx])

@[simp] theorem inn_cut_right (n : ℕ) (f g : Fn) :
    inn (bs n) n f (cut n g) = inn (bs n) n f g := by
  rw [← inn_conj, inn_cut_left, inn_conj]

end Minimize

theorem Bounded.normSq_le {K : ℝ} {f : Fn} (hf : Bounded K f) (n : ℕ) :
    Minimize.normSq (bs n) n f ≤ 3*K^2 := by
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [Minimize.normSq, Nat.cast_zero, inv_zero, zero_mul]; positivity
  rw [Minimize.normSq, inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
  calc
    _ ≤ ∑ _x ∈ bs n, K^2 := sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) _
    _ = ((bs n).card : ℝ) * K^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3 * n : ℝ) * K^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_bs_le hn) (sq_nonneg _)
    _ = (n : ℝ) * (3*K^2) := by ring

theorem Packet.normSq_le {r n C : ℕ} {K : ℝ} {f : Fn} (hf : Packet r n C K f) :
    Minimize.normSq (bs n) n f ≤ 3*K^2 := hf.bounded.normSq_le n

/-! ## The normalized pairing on families -/

variable [Scale]

theorem pair_conj (f g : Fam) (i : ℕ) : star (pair f g i) = pair g f i :=
  Minimize.inn_conj _ _ _ _

theorem pair_self (f : Fam) (i : ℕ) :
    pair f f i = (Minimize.normSq (bs (N i)) (N i) (f i) : ℂ) := Minimize.inn_self _ _ _

theorem pair_add_left (f g h : Fam) : pair (f+g) h = pair f h + pair g h := by
  funext i; simp only [pair, Minimize.inn, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

theorem pair_sub_left (f g h : Fam) : pair (f-g) h = pair f h - pair g h := by
  funext i; simp only [pair, Minimize.inn, Pi.sub_apply, sub_mul, sum_sub_distrib, mul_sub]

theorem pair_add_right (f g h : Fam) : pair f (g+h) = pair f g + pair f h := by
  funext i; rw [← pair_conj, pair_add_left, Pi.add_apply, star_add, pair_conj, pair_conj]
  rfl

theorem pair_sub_right (f g h : Fam) : pair f (g-h) = pair f g - pair f h := by
  funext i; rw [← pair_conj, pair_sub_left, Pi.sub_apply, star_sub, pair_conj, pair_conj]
  rfl

theorem pair_one (f : Fam) : pair f 1 = mean f := by
  funext i; simp [pair, Minimize.inn, mean, avg]

theorem mean_add (f g : Fam) : mean (f+g) = mean f + mean g := by
  rw [← pair_one, pair_add_left, pair_one, pair_one]

theorem mean_sub (f g : Fam) : mean (f-g) = mean f - mean g := by
  rw [← pair_one, pair_sub_left, pair_one, pair_one]

@[simp] theorem pair_cut_left (f g : Fam) : pair (fun i => cut (N i) (f i)) g = pair f g :=
  funext fun i => Minimize.inn_cut_left (N i) (f i) (g i)

@[simp] theorem pair_cut_right (f g : Fam) : pair f (fun i => cut (N i) (g i)) = pair f g :=
  funext fun i => Minimize.inn_cut_right (N i) (f i) (g i)

@[simp] theorem mean_cut (f : Fam) : mean (fun i => cut (N i) (f i)) = mean f := by
  rw [← pair_one, pair_cut_left, pair_one]

@[simp] theorem sqH_cut (f : Fam) : sqH (fun i => cut (N i) (f i)) = sqH f :=
  veq.mpr (.of_forall fun i => Minimize.normSq_cut (N i) (f i))

theorem sqH_nonneg (f : Fam) : 0 ≤ sqH f :=
  val_nonneg fun i => Minimize.normSq_nat_nonneg (bs (N i)) (N i) (f i)

theorem sqH_le_of_bounded {f : Fam} {k : ℕ → ℝ} (h : ∀ᶠ i in U, Bounded (k i) (f i)) :
    sqH f ≤ 3 * val k ^ 2 := vle.mpr (h.mono fun i hi => hi.normSq_le (N i))

theorem sqH_add_le (f g : Fam) : sqH (f+g) ≤ 2 * (sqH f + sqH g) :=
  vle.mpr <| .of_forall fun i =>
    Minimize.normSq_add_le (bs (N i)) (Nat.cast_nonneg (N i)) (f i) (g i)

theorem sqH_sub_le (f g : Fam) : sqH (f-g) ≤ 2 * (sqH f + sqH g) :=
  vle.mpr <| .of_forall fun i =>
    Minimize.normSq_sub_le (bs (N i)) (Nat.cast_nonneg (N i)) (f i) (g i)

theorem sqH_smul (c : ℕ → ℂ) (f : Fam) : sqH (fun i => c i • f i) = vc c ^ 2 * sqH f :=
  veq.mpr <| .of_forall fun i => Minimize.normSq_smul (bs (N i)) (N i) (c i) (f i)

theorem vc_pair_comm (f g : Fam) : vc (pair f g) = vc (pair g f) := by
  to_ev; exact .of_forall fun i => by rw [← pair_conj, norm_star]

@[simp] theorem vc_pair_self (f : Fam) : vc (pair f f) = sqH f := by
  to_ev
  exact .of_forall fun i => by
    rw [pair_self, Complex.norm_of_nonneg (Minimize.normSq_nat_nonneg _ _ _)]

theorem vc_pair_sq_le (f g : Fam) : vc (pair f g) ^ 2 ≤ sqH f * sqH g :=
  vle.mpr <| .of_forall fun i => Minimize.norm_inn_sq_le (bs (N i)) (N i) (f i) (g i)

theorem vc_mean_sq_le (f : Fam) : vc (mean f) ^ 2 ≤ 3 * sqH f := by
  have h₁ : sqH 1 ≤ 3 := by
    have h : ∀ᶠ i in U, Bounded 1 ((1 : Fam) i) := .of_forall fun _ _ => norm_one.le
    simpa only [show val (fun _ => 1) = 1 from rfl, one_pow, mul_one] using
      sqH_le_of_bounded (k := fun _ => 1) h
  rw [← pair_one, mul_comm 3]
  exact (vc_pair_sq_le f 1).trans (mul_le_mul_of_nonneg_left h₁ (sqH_nonneg _))

/-! ## Closure properties and detection -/

variable {f g : Fam} {C C' : ℕ}

theorem supp_cut (f : Fam) : Supp (fun i => cut (N i) (f i)) :=
  .of_forall fun i => supported_cut (N i) (f i)

theorem Supp.add (hf : Supp f) (hg : Supp g) : Supp (f+g) :=
  (hf.and hg).mono fun _ h => h.1.add h.2

theorem Supp.sub (hf : Supp f) (hg : Supp g) : Supp (f-g) :=
  (hf.and hg).mono fun _ h => h.1.sub h.2

theorem Supp.smul (hf : Supp f) (c : ℕ → ℂ) : Supp (fun i => c i • f i) :=
  hf.mono fun i hi => hi.smul (c i)

theorem Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd (f+g) := by
  obtain ⟨hs,k,hk,hf⟩ := hf
  obtain ⟨ht,l,hl,hg⟩ := hg
  exact ⟨hs.add ht,fun i => k i + l i,hk.add hl,(hf.and hg).mono fun _ h => h.1.add h.2⟩

theorem Bdd.sub (hf : Bdd f) (hg : Bdd g) : Bdd (f-g) := by
  obtain ⟨hs,k,hk,hf⟩ := hf
  obtain ⟨ht,l,hl,hg⟩ := hg
  exact ⟨hs.sub ht,fun i => k i + l i,hk.add hl,(hf.and hg).mono fun _ h => h.1.sub h.2⟩

theorem Bdd.smul (hf : Bdd f) {c : ℕ → ℂ} (hc : Mild (vc c)) : Bdd (fun i => c i • f i) := by
  obtain ⟨hs,k,hk,hf⟩ := hf
  exact ⟨hs.smul c,fun i => ‖c i‖ * k i,hc.mul hk,hf.mono fun i hi => hi.smul (c i)⟩

theorem Bdd.ltwo (hf : Bdd f) : Ltwo f := by
  obtain ⟨hs,k,hk,hf⟩ := hf
  exact ⟨hs, ((mild_num 3).mul (hk.pow 2)).mono (sqH_nonneg _) (sqH_le_of_bounded hf)⟩

/-- Even for vectors given only on the averaging interval, we may use the `Ltwo` API. -/
theorem Ltwo.cut (h : Mild (sqH f)) : Ltwo (fun i => cut (N i) (f i)) :=
  ⟨supp_cut f, by rwa [sqH_cut]⟩

theorem Ltwo.add (hf : Ltwo f) (hg : Ltwo g) : Ltwo (f+g) :=
  ⟨hf.1.add hg.1, ((mild_num 2).mul (hf.2.add hg.2)).mono (sqH_nonneg _) (sqH_add_le f g)⟩

theorem Ltwo.sub (hf : Ltwo f) (hg : Ltwo g) : Ltwo (f-g) :=
  ⟨hf.1.sub hg.1, ((mild_num 2).mul (hf.2.add hg.2)).mono (sqH_nonneg _) (sqH_sub_le f g)⟩

theorem Ltwo.smul (hf : Ltwo f) {c : ℕ → ℂ} (hc : Mild (vc c)) : Ltwo (fun i => c i • f i) :=
  ⟨hf.1.smul c, by rw [sqH_smul]; exact (hc.pow _).mul hf.2⟩

theorem Ltwo.pair (hf : Ltwo f) (hg : Ltwo g) : Mild (vc (pair f g)) :=
  ((hf.2.mul hg.2).mono (sq_nonneg _) (vc_pair_sq_le f g)).of_pow (by decide)

theorem Ltwo.mean (hf : Ltwo f) : Mild (vc (mean f)) :=
  (((mild_num 3).mul hf.2).mono (sq_nonneg _) (vc_mean_sq_le f)).of_pow (by decide)

theorem tiny_pair_of_sqH (hf : Tiny (sqH f)) (hg : Mild (sqH g)) : Tiny (vc (pair f g)) :=
  ((hf.mul hg).mono (sq_nonneg _) (vc_pair_sq_le f g)).of_pow

theorem tiny_mean_of_sqH (hf : Tiny (sqH f)) : Tiny (vc (mean f)) :=
  (((mild_num 3).mul_tiny hf).mono (sq_nonneg _) (vc_mean_sq_le f)).of_pow

theorem Pack.bdd (h : Pack C f) : Bdd f := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨he.mono fun _ hi => hi.supported,k,hk,he.mono fun _ hi => hi.bounded⟩

theorem Pack.mono (h : Pack C f) (hC : C ≤ C') : Pack C' f := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,(he.and R_pos).mono fun _ hi => hi.1.mono hi.2 hC⟩

theorem Pack.structured (h : Pack C f) : Structured C f := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨fun _ => 1,k,fun i _ => f i,fun _ _ => 1,?_,hk,?_⟩
  · simpa [vn] using (mild_const 1)
  · filter_upwards [he] with i hi
    exact ⟨fun _ _ => ⟨hi, norm_one.le.trans hi.1⟩, by rw [sum_range_one, one_smul]⟩

theorem Structured.mono (h : Structured C f) (hC : C ≤ C') : Structured C' f := by
  obtain ⟨m,k,p,w,hm,hk,he⟩ := h
  refine ⟨m,k,p,w,hm,hk,?_⟩
  filter_upwards [he,R_pos] with i hi hr
  exact ⟨fun j hj => ⟨(hi.1 j hj).1.mono hr hC,(hi.1 j hj).2⟩, hi.2⟩

/-- A sum of `m` packets, each weighted and bounded by `k`, is bounded by `m * k²`. -/
theorem Structured.bdd (h : Structured C f) : Bdd f := by
  obtain ⟨m,k,p,w,hm,hk,he⟩ := h
  refine ⟨?_,fun i => m i * (k i)^2,hm.mul (hk.pow 2),?_⟩
  · filter_upwards [he] with i hi
    rw [hi.2]
    exact Supported.sum fun j hj => (hi.1 j hj).1.supported.smul (w i j)
  · filter_upwards [he] with i hi
    intro x
    rw [hi.2, Finset.sum_apply]
    calc
      _ ≤ ∑ _j ∈ range (m i), k i ^ 2 := norm_sum_le_of_le _ fun j hj => by
        obtain ⟨hp,hw⟩ := hi.1 j hj
        rw [Pi.smul_apply, norm_smul, sq]
        exact mul_le_mul hw (hp.bounded x) (norm_nonneg _) hp.bounded.nonneg
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem Detect.mono (h : Detect C f) (hC : C ≤ C') : Detect C' f := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp.mono hC,h⟩

theorem pack_one (C : ℕ) : Pack C (fun i => cut (N i) 1) :=
  ⟨fun _ => 1, mild_one, .of_forall fun i => packet_one (R i) (N i) C⟩

/-- The mean is the correlation with a packet at zero frequency. -/
theorem detect_of_mean (C : ℕ) (h : ¬ Tiny (vc (mean f))) : Detect C f := by
  refine ⟨_, pack_one C, ?_⟩
  have he : pair f (fun i => cut (N i) 1) = mean f := (pair_cut_right f 1).trans (pair_one f)
  rwa [he]

end E773
