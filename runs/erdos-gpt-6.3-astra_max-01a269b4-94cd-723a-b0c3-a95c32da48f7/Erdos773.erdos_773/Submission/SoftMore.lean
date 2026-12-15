import Submission.Soft

noncomputable section
open Filter
namespace E773

/-- Turn an equality or inequality of germ expressions into the ordinary pointwise problem. -/
macro "to_ev" : tactic => `(tactic| (
  first | apply E773.vle.mpr | apply E773.vlt.mpr | apply E773.veq.mpr
  try simp only [Function.comp_apply, Pi.natCast_apply, Pi.intCast_apply, Pi.zero_apply,
    Pi.one_apply, Nat.cast_ofNat, ← abs_eq_max_neg]))

macro "mild" : tactic => `(tactic| (repeat' first
  | assumption
  | apply E773.mild_zero | apply E773.mild_one | apply E773.mild_num
  | apply E773.mild_nat | apply E773.mild_int | apply E773.mild_const
  | apply E773.Mild.pow | apply E773.Mild.mul | apply E773.Mild.add | apply E773.Mild.neg
  | apply E773.Mild.max | apply E773.Mild.sub | apply E773.Mild.abs
  | (apply E773.mild_inv; assumption)
  | (apply E773.Mild.div; case hy => assumption)
  | (apply E773.Tiny.mild; assumption)))

theorem ev_imp {P Q : ℕ → Prop} :
    (∀ᶠ i in U, P i → Q i) ↔ ((∀ᶠ i in U, P i) → ∀ᶠ i in U, Q i) := by
  refine ⟨fun hp h => h.mp hp, fun h => ?_⟩
  rcases ev_cases P with p|p
  · exact (h p).mono fun i hi _ => hi
  · exact p.mono fun i hi e => (hi e).elim

theorem ev_false {P : ℕ → Prop} (h : ¬∀ᶠ i in U, P i) : ∀ᶠ i in U, ¬ P i := ev_not.mpr h

theorem val_nonneg {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ val f := vle.mpr (.of_forall h)

theorem vn_le {f g : ℕ → ℕ} : vn f ≤ vn g ↔ ∀ᶠ i in U, f i ≤ g i := by
  rw [vle]; simp

theorem vz_le {f g : ℕ → ℤ} : vz f ≤ vz g ↔ ∀ᶠ i in U, f i ≤ g i := by
  rw [vle]; simp

theorem vn_add (f g : ℕ → ℕ) : vn (fun i => f i + g i) = vn f + vn g := by to_ev; simp
theorem vn_mul (f g : ℕ → ℕ) : vn (fun i => f i * g i) = vn f * vn g := by to_ev; simp
theorem vn_pow (f : ℕ → ℕ) (k : ℕ) : vn (fun i => f i ^ k) = vn f ^ k := by to_ev; simp

theorem vc_mul (f g : ℕ → ℂ) : vc (fun i => f i * g i) = vc f * vc g := by to_ev; simp
theorem vc_add_le (f g : ℕ → ℂ) : vc (fun i => f i + g i) ≤ vc f + vc g := by
  to_ev; exact .of_forall fun _ => norm_add_le _ _
theorem vc_sub_le (f g : ℕ → ℂ) : vc (fun i => f i - g i) ≤ vc f + vc g := by
  to_ev; exact .of_forall fun _ => norm_sub_le _ _

theorem ev_max {α : ℕ → Type*} [∀ i, Nonempty (α i)] {β : Type*} [LinearOrder β]
    {s : ∀ i, Finset (α i)} (h : ∀ᶠ i in U, (s i).Nonempty) (f : ∀ i, α i → β) :
    ∃ x : ∀ i, α i, (∀ᶠ i in U, x i ∈ s i) ∧ ∀ᶠ i in U, ∀ y ∈ s i, f i y ≤ f i (x i) := by
  obtain ⟨x,hx⟩ := ev_choice (show ∀ᶠ i in U, ∃ a ∈ s i, ∀ y ∈ s i, f i y ≤ f i a from
    h.mono fun i hi => (s i).exists_max_image (f i) hi)
  exact ⟨x,hx.mono fun _ ht => ht.1,hx.mono fun _ ht => ht.2⟩

variable [Scale]

abbrev rpowH (s : ℝ) : H := val fun i => (R i : ℝ)^s

theorem rpowH_pos (s : ℝ) : 0 < rpowH s := vlt.mpr <| R_pos.mono fun _ hi =>
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _
theorem rpowH_add (s t : ℝ) : rpowH (s+t) = rpowH s * rpowH t := veq.mpr <|
  R_pos.mono fun _ hi => Real.rpow_add (Nat.cast_pos.mpr hi) s t
theorem rpowH_neg (s : ℝ) : rpowH (-s) = (rpowH s)⁻¹ := veq.mpr <|
  .of_forall fun _ => Real.rpow_neg (Nat.cast_nonneg _) s
theorem rpowH_mul_nat (s : ℝ) (n : ℕ) : rpowH (s*n) = (rpowH s)^n := veq.mpr <|
  .of_forall fun _ => Real.rpow_mul_natCast (Nat.cast_nonneg _) s n
theorem rpowH_nat (n : ℕ) : rpowH n = rH ^ n := veq.mpr <| .of_forall fun _ => Real.rpow_natCast _ n
@[simp] theorem rpowH_one : rpowH 1 = rH := veq.mpr <| .of_forall fun _ => Real.rpow_one _
@[simp] theorem rpowH_zero : rpowH 0 = 1 := veq.mpr <| .of_forall fun _ => Real.rpow_zero _
theorem rpowH_mono : StrictMono rpowH := by
  intro s t h
  exact vlt.mpr <| (R_atTop 2).mono fun i hi =>
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hi : (1 : ℝ) < R i) h

theorem not_mild_rpowH {s : ℝ} (hs : 0 < s) : ¬Mild (rpowH s) := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (1/s)
  have hx := h n
  rw [abs_of_pos (rpowH_pos _), ← rpowH_mul_nat] at hx
  have hl := rpowH_mono (show 1 < s*n by rw [mul_comm]; exact (div_lt_iff₀ hs).mp hn)
  rw [rpowH_one] at hl
  exact hl.not_ge hx

theorem tiny_rpowH {s : ℝ} (hs : s < 0) : Tiny (rpowH s) := by
  have h := Tiny.of_big (not_mild_rpowH (neg_pos.mpr hs))
  rwa [rpowH_neg, inv_inv] at h

theorem Mild.rpow_le {x : H} (h : Mild x) {s : ℝ} (hs : 0 < s) : |x| ≤ rpowH s := by
  simpa only [abs_of_pos (rpowH_pos s)] using (h.lt_of_big (not_mild_rpowH hs)).le

theorem mild_of_rpow {x : H} (h : ∀ s : ℝ, 0 < s → |x| ≤ rpowH s) : Mild x := by
  intro k
  cases k with
  | zero => simpa using rH_gt_one.le
  | succ k =>
    apply le_trans (pow_le_pow_left₀ (abs_nonneg x) (h (1/(k+1:ℝ)) (by positivity)) _)
    rw [← rpowH_mul_nat, Nat.cast_succ, div_mul_cancel₀ _ (by positivity), rpowH_one]

theorem mild_of_rpow' {x : H} (hx : 0 ≤ x) (h : ∀ s : ℝ, 0 < s → x ≤ rpowH s) : Mild x :=
  mild_of_rpow <| by rwa [abs_of_nonneg hx]

theorem Mild.le_rpow {x : H} (h : Mild x) {s : ℝ} (hs : 0 < s) : x ≤ rpowH s :=
  (le_abs_self _).trans (h.rpow_le hs)

theorem Mild.lt_rH {x : H} (h : Mild x) : x < rH := by
  have := not_mild_rpowH (by norm_num : (0:ℝ) < 1)
  rw [rpowH_one] at this
  exact (le_abs_self _).trans_lt <| (h.lt_of_big this).trans_eq (abs_of_pos rH_pos)

theorem Tiny.of_rpow {s : ℝ} {x : H} (hs : s < 0) (h : x ≪ₛ rpowH s) : Tiny x :=
  h.tiny (tiny_rpowH hs)

/-- A set of varying witnesses with pointwise moderate bounds has a uniform moderate bound.
Use `P i x n` for the assertion that witness `x` at index `i` can be handled at cost `n`. -/
theorem uniform_nat {α : ℕ → Type*} [∀ i, Nonempty (α i)] {P : ∀ i, α i → ℕ → Prop}
    (h : ∀ x : ∀ i, α i, ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, P i (x i) (k i)) :
    ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, ∀ x, ∃ n ≤ k i, P i x n := by
  classical
  let T (i : ℕ) (x : α i) := insert (R i) ((Finset.range (R i)).filter (P i x))
  have e (i : ℕ) (x : α i) : (T i x).Nonempty := ⟨R i, by simp [T]⟩
  let t (i : ℕ) (x : α i) := (T i x).min' (e i x)
  have ht i x : t i x ≤ R i := Finset.min'_le _ _ (by simp [T])
  have hb (i : ℕ) : ∃ x, ∀ y, t i y ≤ t i x := by
    let J := (Finset.range (R i + 1)).filter fun n => ∃ x, t i x = n
    have hm x : t i x ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (ht i x)),x,rfl⟩
    have hj : J.Nonempty := ⟨_, hm (Classical.arbitrary _)⟩
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp (J.max'_mem hj)).2
    exact ⟨x, fun y => hx.symm ▸ J.le_max' _ (hm y)⟩
  choose x hx using hb
  obtain ⟨k,hk,hp⟩ := h x
  refine ⟨k,hk,?_⟩
  have hl : ∀ᶠ i in U, k i < R i := by simpa using vlt.mp hk.lt_rH
  filter_upwards [hp,hl] with i hi hkr
  intro y
  have hle := (hx i y).trans (show t i (x i) ≤ k i from Finset.min'_le _ _ (by simp [T,hkr,hi]))
  refine ⟨_,hle,?_⟩
  have hmem : t i y ∈ T i y := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp ((Finset.mem_insert.mp hmem).resolve_left
    (ne_of_lt (hle.trans_lt hkr)))).2

theorem uniform_forall {α : Type*} [Nonempty α] {P : ℕ → α → ℕ → Prop}
    (h : ∀ x : ℕ → α, ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, P i (x i) (k i)) :
    ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, ∀ x, ∃ n ≤ k i, P i x n := uniform_nat h

theorem Mild.ceil {f : ℕ → ℝ} (h : Mild (val f)) : Mild (vn fun i => ⌈f i⌉₊) := by
  refine (h.abs.add mild_one).mono (vn_nonneg _) ?_
  to_ev
  exact .of_forall fun i => (Nat.cast_le (α := ℝ) |>.mpr (Nat.ceil_mono (le_abs_self (f i)))).trans
    (Nat.ceil_lt_add_one (abs_nonneg _)).le

theorem mild_majorant {x : H} (h : Mild x) : ∃ n : ℕ → ℕ, Mild (vn n) ∧ |x| ≤ vn n := by
  obtain ⟨f,hf⟩ : ∃ f, val f = |x| := Quot.exists_rep _
  refine ⟨fun i => ⌈f i⌉₊, Mild.ceil (hf.symm ▸ h.abs), ?_⟩
  rw [← hf]; exact vle.mpr (.of_forall fun _ => Nat.le_ceil _)

theorem SLe.uniform {α : Type*} [Nonempty α] {f : ℕ → α → ℝ} {y : H}
    (h : ∀ a : ℕ → α, (val fun i => f i (a i)) ≪ₛ y) :
    ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ a : ℕ → α, |val fun i => f i (a i)| ≤ vn k * |y| := by
  obtain ⟨g,rfl⟩ : ∃ g, val g = y := Quot.exists_rep _
  let P i x (n : ℕ) := |f i x| ≤ (n : ℝ) * |g i|
  obtain ⟨k,hk,hb⟩ : ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, ∀ x, ∃ n ≤ k i, P i x n := by
    apply uniform_forall
    intro a
    obtain ⟨b,hm,ha⟩ := h a
    obtain ⟨n,hn,hb⟩ := mild_majorant hm
    have hl := ha.trans <| mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (abs_nonneg (val g))
    exact ⟨n,hn,vle.mp hl⟩
  refine ⟨k,hk,fun a => ?_⟩
  to_ev
  filter_upwards [hb] with i hi
  obtain ⟨n,hn,hx⟩ := hi (a i)
  exact le_trans hx (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (abs_nonneg _))

theorem sum_sle {α : Type*} [Nonempty α] {s : ℕ → Finset α} {f : ℕ → α → ℝ} {y : H}
    (h : ∀ a : ℕ → α, (∀ᶠ i in U, a i ∈ s i) → val (fun i => f i (a i)) ≪ₛ y) :
    (val fun i => ∑ x ∈ s i, f i x) ≪ₛ sz s * y := by
  rcases ev_cases (fun i => (s i).Nonempty) with hs|hs
  · obtain ⟨a,ha,hm⟩ := ev_max hs fun i x => |f i x|
    apply SLe.trans _ ((h a ha).mul_left (sz s))
    apply SLe.of_abs_le
    rw [abs_mul, abs_of_nonneg (sz_nonneg s)]
    to_ev
    filter_upwards [hm] with i hi
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    simpa using (Finset.sum_le_sum hi)
  · apply SLe.of_abs_le
    obtain ⟨v,rfl⟩ : ∃ v, val v = y := Quot.exists_rep _
    to_ev
    filter_upwards [hs] with i hi
    simp [Finset.not_nonempty_iff_eq_empty.mp hi]

theorem sum_tiny {α : Type*} [Nonempty α] {s : ℕ → Finset α} {f : ℕ → α → ℝ}
    (hs : Mild (sz s)) (h : ∀ a : ℕ → α, (∀ᶠ i in U, a i ∈ s i) → Tiny (val (fun i => f i (a i)))) :
    Tiny (val fun i => ∑ x ∈ s i, f i x) := by
  rcases ev_cases (fun i => (s i).Nonempty) with he|he
  · obtain ⟨a,ha,hm⟩ := ev_max he fun i x => |f i x|
    apply (hs.mul_tiny (h a ha).abs).of_mono_abs
    rw [abs_of_nonneg (mul_nonneg (sz_nonneg _) (abs_nonneg _))]
    to_ev
    filter_upwards [hm] with i hi
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    simpa using (Finset.sum_le_sum hi)
  · convert tiny_zero using 1
    to_ev
    filter_upwards [he] with i hi
    simp [Finset.not_nonempty_iff_eq_empty.mp hi]

end E773
