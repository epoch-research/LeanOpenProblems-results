import Submission.Base

/-!
# Local signed p-adic kernel

The principal results are `kernel_sum_nonneg`, `min_cross_le_kernel`, and
`kernel_le_valuation`. The positivity proof uses positive-height equivalence
relations on signed nonzero rational inputs and a finite sum of squares. This
works uniformly at every prime, including 2, without a common-origin assumption.
-/

open scoped BigOperators
open Classical
namespace Erdos126Proof

lemma ratio_self (a : ℕ) : ratio a a = 0 := by simp [ratio]

lemma ratio_symm (a b : ℕ) : ratio b a = -ratio a b := by
  unfold ratio
  rw [add_comm (b : ℚ), ← neg_sub, neg_div]

lemma depth_self (p a : ℕ) : depth p a a = 0 := by simp [depth, ratio_self]

lemma depth_symm (p a b : ℕ) : depth p b a = depth p a b := by
  simp only [depth, ratio_symm a b, Rat.den_neg_eq_den]

lemma cross_self (p a : ℕ) : cross p a a = 0 := by simp [cross, depth_self]

lemma cross_symm (p a b : ℕ) : cross p b a = cross p a b := by
  simp only [cross, depth_symm p a b]

lemma log_prime_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

lemma cross_nonneg {p : ℕ} (hp : p.Prime) (a b : ℕ) : 0 ≤ cross p a b := by
  exact mul_nonneg (Nat.cast_nonneg _) (log_prime_pos hp).le

lemma kernel_self (p m a : ℕ) : kernel p m a a = (m : ℝ) * Real.log p := by
  simp [kernel]

lemma kernel_symm (p m a b : ℕ) : kernel p m b a = kernel p m a b := by
  simp only [kernel, ratio_symm a b, padicValRat.neg]
  by_cases h : a = b <;> simp [h, Ne.symm]

lemma kernel_zero (p a b : ℕ) : kernel p 0 a b = 0 := by
  simp [kernel]

lemma ratio_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ratio a b ≠ 0 := by
  apply div_ne_zero
  · exact sub_ne_zero.mpr (by exact_mod_cast hab)
  · positivity

lemma neg_depth_le_val (p a b : ℕ) :
    -(depth p a b : ℤ) ≤ padicValRat p (ratio a b) := by
  unfold depth padicValRat
  omega

lemma val_eq_neg_depth_of_depth_pos {p a b : ℕ} (hp : p.Prime)
    (hd : 0 < depth p a b) : padicValRat p (ratio a b) = -(depth p a b : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hden : p ∣ (ratio a b).den :=
    dvd_of_one_le_padicValNat (by change 0 < padicValNat p (ratio a b).den at hd; omega)
  have hnum : ¬ p ∣ (ratio a b).num.natAbs := by
    intro hn
    apply hp.not_dvd_one
    have := Nat.dvd_gcd hn hden
    simpa only [(ratio a b).reduced] using this
  have hnval := padicValNat.eq_zero_of_not_dvd hnum
  simp only [padicValRat, padicValInt, hnval, Nat.cast_zero, zero_sub, depth]

lemma depth_pos_of_cross_pos {p a b : ℕ} (h : 0 < cross p a b) :
    0 < depth p a b := by
  by_contra hn
  have hz : depth p a b = 0 := by omega
  simp [cross, hz] at h

lemma kernel_le_valuation {p m a b : ℕ} (hp : p.Prime) (hab : a ≠ b)
    (hd : depth p a b ≤ m) :
    kernel p m a b ≤ (padicValRat p (ratio a b) : ℝ) * Real.log p := by
  rw [kernel, if_neg hab]
  apply mul_le_mul_of_nonneg_right _ (log_prime_pos hp).le
  exact_mod_cast (max_le (le_trans (neg_le_neg (show (depth p a b : ℤ) ≤ (m : ℤ) by exact_mod_cast hd))
    (neg_depth_le_val p a b)) (min_le_right (m : ℤ) _))

lemma kernel_le_diag {p m a b : ℕ} (hp : p.Prime) :
    kernel p m a b ≤ (m : ℝ) * Real.log p := by
  by_cases hab : a = b
  · simp [hab, kernel_self]
  rw [kernel, if_neg hab]
  apply mul_le_mul_of_nonneg_right _ (log_prime_pos hp).le
  exact_mod_cast (max_le (by omega : -(m : ℤ) ≤ (m : ℤ)) (min_le_left (m : ℤ) _))

lemma ratio_composition_den_ne_zero {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 - ratio a b * ratio a c ≠ 0 := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have hab : (a : ℚ) + b ≠ 0 := by positivity
  have hac : (a : ℚ) + c ≠ 0 := by positivity
  intro h
  unfold ratio at h
  field_simp at h
  nlinarith [mul_pos ha' (add_pos hb' hc')]

lemma ratio_composition {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ratio b c = (ratio a c - ratio a b) / (1 - ratio a b * ratio a c) := by
  apply (eq_div_iff (ratio_composition_den_ne_zero ha hb hc)).2
  unfold ratio
  have hab : (a : ℚ) + b ≠ 0 := by positivity
  have hac : (a : ℚ) + c ≠ 0 := by positivity
  have hbc : (b : ℚ) + c ≠ 0 := by positivity
  field_simp
  ring

lemma val_composition_lower_bound {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : padicValRat p x < 0) (hy : padicValRat p y < 0)
    (hnum : y - x ≠ 0) (hden : 1 - x * y ≠ 0) :
    min (-padicValRat p x) (-padicValRat p y) ≤
      padicValRat p ((y - x) / (1 - x * y)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  have hmul := padicValRat.mul hx0 hy0 (p := p)
  have hdenval : padicValRat p (1 - x * y) = padicValRat p x + padicValRat p y := by
    have ht := padicValRat.add_eq_of_lt (p := p)
      (q := -(x * y)) (r := 1) (by simpa [sub_eq_add_neg, add_comm] using hden)
      (neg_ne_zero.mpr (mul_ne_zero hx0 hy0)) one_ne_zero
      (by simp only [padicValRat.neg, padicValRat.one, hmul]; omega)
    simpa only [padicValRat.neg, hmul, add_comm (-(x * y)), ← sub_eq_add_neg] using ht
  have hn := padicValRat.min_le_padicValRat_add (p := p)
    (q := y) (r := -x) (by simpa only [← sub_eq_add_neg] using hnum)
  simp only [padicValRat.neg, ← sub_eq_add_neg] at hn
  rw [padicValRat.div hnum hden, hdenval]
  omega

lemma min_depth_le_val {p a b c : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c)
    (hab : 0 < depth p a b) (hac : 0 < depth p a c) :
    min (depth p a b : ℤ) (depth p a c : ℤ) ≤ padicValRat p (ratio b c) := by
  have hcomp := ratio_composition ha hb hc
  have hnum : ratio a c - ratio a b ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hcomp
    exact ratio_ne_zero hb hc hbc hcomp
  have hvab := val_eq_neg_depth_of_depth_pos hp hab
  have hvac := val_eq_neg_depth_of_depth_pos hp hac
  rw [hcomp]
  have h := val_composition_lower_bound hp
    (x := ratio a b) (y := ratio a c) (by rw [hvab]; omega) (by rw [hvac]; omega)
    hnum (ratio_composition_den_ne_zero ha hb hc)
  simpa only [hvab, hvac, neg_neg] using h

lemma min_cross_le_kernel {p m a b c : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : 0 < cross p a b) (hac : 0 < cross p a c)
    (hdab : depth p a b ≤ m) (hdac : depth p a c ≤ m) :
    min (cross p a b) (cross p a c) ≤ kernel p m b c := by
  have hlog := (log_prime_pos hp).le
  rw [cross, cross, ← min_mul_of_nonneg _ _ hlog]
  by_cases hbc : b = c
  · subst c
    rw [kernel_self]
    apply mul_le_mul_of_nonneg_right _ hlog
    simpa using (show (depth p a b : ℝ) ≤ (m : ℝ) by exact_mod_cast hdab)
  rw [kernel, if_neg hbc]
  apply mul_le_mul_of_nonneg_right _ hlog
  have hv := min_depth_le_val hp ha hb hc hbc
    (depth_pos_of_cross_pos hab) (depth_pos_of_cross_pos hac)
  have hi : min (depth p a b : ℤ) (depth p a c : ℤ) ≤
      max (-(m : ℤ)) (min (m : ℤ) (padicValRat p (ratio b c))) := by
    apply le_trans _ (le_max_right _ _)
    exact le_min (le_trans (min_le_left _ _) (by exact_mod_cast hdab)) hv
  exact_mod_cast hi


/-- A positive-height projective congruence on nonzero signed rational inputs. -/
def SignedRel (p h : ℕ) (x y : ℚ) : Prop :=
  x + y ≠ 0 ∧ (x = y ∨ (h : ℤ) ≤ padicValRat p ((x - y) / (x + y)))

lemma signedRel_refl (p h : ℕ) {x : ℚ} (hx : x ≠ 0) : SignedRel p h x x := by
  exact ⟨by simpa [two_mul] using mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hx,
    Or.inl rfl⟩

lemma signedRel_symm {p h : ℕ} {x y : ℚ} (hr : SignedRel p h x y) :
    SignedRel p h y x := by
  rcases hr with ⟨hs, hxy | hv⟩
  · subst y; exact ⟨hs, Or.inl rfl⟩
  refine ⟨by simpa [add_comm] using hs, Or.inr ?_⟩
  have he : (y - x) / (y + x) = -((x - y) / (x + y)) := by
    rw [add_comm y x, ← neg_sub, neg_div]
  simpa only [he, padicValRat.neg] using hv

lemma signedRel_neg_iff (p h : ℕ) (x y : ℚ) :
    SignedRel p h (-x) (-y) ↔ SignedRel p h x y := by
  have he : (-x - -y) / (-x + -y) = (x - y) / (x + y) := by
    rw [show -x - -y = -(x - y) by ring, ← neg_add, neg_div_neg_eq]
  unfold SignedRel
  rw [he]
  simp only [← neg_add, neg_ne_zero, neg_inj]

lemma signedRel_trans {p h : ℕ} (hp : p.Prime) (hh : 0 < h) {x y z : ℚ}
    (hy : y ≠ 0) (hxy : SignedRel p h x y) (hyz : SignedRel p h y z) :
    SignedRel p h x z := by
  let : Fact p.Prime := ⟨hp⟩
  rcases hxy with ⟨hsxy, rfl | hvxy⟩
  · exact hyz
  rcases hyz with ⟨hsyz, rfl | hvyz⟩
  · exact ⟨hsxy, Or.inr hvxy⟩
  let u := (x - y) / (x + y)
  let v := (y - z) / (y + z)
  have hu : (h : ℤ) ≤ padicValRat p u := hvxy
  have hv : (h : ℤ) ≤ padicValRat p v := hvyz
  have hu0 : u ≠ 0 := by intro hz; simp [hz] at hu; omega
  have hv0 : v ≠ 0 := by intro hz; simp [hz] at hv; omega
  have hmul : padicValRat p (u * v) = padicValRat p u + padicValRat p v :=
    padicValRat.mul hu0 hv0
  have hden : 1 + u * v ≠ 0 := by
    intro hz
    have he : u * v = -1 := by linarith
    rw [he] at hmul
    simp only [padicValRat.neg, padicValRat.one] at hmul
    omega
  have hdenval : padicValRat p (1 + u * v) = 0 := by
    apply (padicValRat.add_eq_of_lt hden one_ne_zero (mul_ne_zero hu0 hv0) ?_).trans
      (padicValRat.one)
    rw [padicValRat.one, hmul]
    omega
  have hid : (x + y) * (y + z) * (1 + u * v) = 2 * y * (x + z) := by
    dsimp [u, v]
    field_simp
    ring
  have hsxz : x + z ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hid
    exact mul_ne_zero (mul_ne_zero hsxy hsyz) hden hid
  refine ⟨hsxz, ?_⟩
  by_cases hxz : x = z
  · exact Or.inl hxz
  right
  have he : (x - z) / (x + z) = (u + v) / (1 + u * v) := by
    apply (eq_div_iff hden).2
    dsimp [u, v]
    field_simp
    ring
  have hnum : u + v ≠ 0 := by
    intro hz
    rw [hz, zero_div] at he
    exact div_ne_zero (sub_ne_zero.mpr hxz) hsxz he
  rw [he, padicValRat.div hnum hden, hdenval, sub_zero]
  exact le_trans (le_min hu hv) (padicValRat.min_le_padicValRat_add hnum)

/-- The signed difference of two equality matrices is nonnegative when the
second labeling is obtained by a symmetric involution on the labels. -/
lemma signed_eq_sum_nonneg {α β : Type*} [DecidableEq β] (B : Finset α) (f g : α → β)
    (hpos : ∀ a b, f a = f b ↔ g a = g b)
    (hneg : ∀ a b, f a = g b ↔ g a = f b) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B,
      ((if f a = f b then 1 else 0 : ℝ) - (if f a = g b then 1 else 0 : ℝ)) := by
  classical
  let U := B.image f ∪ B.image g
  let d : β → β → ℝ := fun x y => if x = y then 1 else 0
  have hd (x y : β) (hx : x ∈ U) : ∑ c ∈ U, d x c * d y c = d x y := by
    simp only [d, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [hx, eq_comm]
  have hf a (ha : a ∈ B) : f a ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem f ha)
  have hg a (ha : a ∈ B) : g a ∈ U := Finset.mem_union_right _ (Finset.mem_image_of_mem g ha)
  have hgram a (ha : a ∈ B) b (_hb : b ∈ B) :
      ∑ c ∈ U, (d (f a) c - d (g a) c) * (d (f b) c - d (g b) c) =
        2 * (d (f a) (f b) - d (f a) (g b)) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hd _ _ (hf a ha), hd _ _ (hf a ha), hd _ _ (hg a ha), hd _ _ (hg a ha)]
    simp only [d, ← hpos a b, ← hneg a b]
    ring
  have hn : 0 ≤ ∑ c ∈ U, (∑ a ∈ B, (d (f a) c - d (g a) c)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (∑ c ∈ U, (∑ a ∈ B, (d (f a) c - d (g a) c)) ^ 2) =
      2 * ∑ a ∈ B, ∑ b ∈ B, (d (f a) (f b) - d (f a) (g b)) := by
    simp_rw [pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ a ∈ B, ∑ b ∈ B, ∑ c ∈ U,
          (d (f a) c - d (g a) c) * (d (f b) c - d (g b) c) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = ∑ a ∈ B, ∑ b ∈ B, 2 * (d (f a) (f b) - d (f a) (g b)) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hgram a ha b hb
      _ = _ := by simp only [Finset.mul_sum]
  rw [he] at hn
  dsimp [d] at hn
  linarith


def signedSetoid (p h : ℕ) (hp : p.Prime) (hh : 0 < h) : Setoid {x : ℚ // x ≠ 0} where
  r x y := SignedRel p h x.val y.val
  iseqv := ⟨fun x => signedRel_refl p h x.property,
    fun hr => signedRel_symm hr,
    fun {_x y _z} hxy hyz => signedRel_trans hp hh y.property hxy hyz⟩

lemma signedRel_sum_nonneg {p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    (B : Finset ℕ) (hB : ∀ a ∈ B, 0 < a) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B,
      ((if SignedRel p h (a : ℚ) b then 1 else 0 : ℝ) -
        (if SignedRel p h (a : ℚ) (-b) then 1 else 0 : ℝ)) := by
  classical
  let s := signedSetoid p h hp hh
  let x (a : {n // n ∈ B}) : {q : ℚ // q ≠ 0} :=
    ⟨a.val, by exact_mod_cast (hB a.val a.property).ne'⟩
  let nx (a : {n // n ∈ B}) : {q : ℚ // q ≠ 0} :=
    ⟨-(x a).val, neg_ne_zero.mpr (x a).property⟩
  let f (a : {n // n ∈ B}) : Quotient s := Quotient.mk s (x a)
  let g (a : {n // n ∈ B}) : Quotient s := Quotient.mk s (nx a)
  have hf a b : f a = f b ↔ SignedRel p h (a.val : ℚ) b.val := Quotient.eq
  have hg a b : g a = g b ↔ SignedRel p h (-(a.val : ℚ)) (-b.val) := Quotient.eq
  have hfg a b : f a = g b ↔ SignedRel p h (a.val : ℚ) (-b.val) := Quotient.eq
  have hgf a b : g a = f b ↔ SignedRel p h (-(a.val : ℚ)) b.val := Quotient.eq
  have hpos a b : f a = f b ↔ g a = g b := by
    rw [hf, hg]
    exact (signedRel_neg_iff _ _ _ _).symm
  have hneg a b : f a = g b ↔ g a = f b := by
    rw [hfg, hgf]
    simpa only [neg_neg] using (signedRel_neg_iff p h (a.val : ℚ) (-b.val)).symm
  have hn := signed_eq_sum_nonneg B.attach f g hpos hneg
  simp_rw [hf, hfg] at hn
  let F : ℕ → ℕ → ℝ := fun a b =>
    (if SignedRel p h (a : ℚ) b then 1 else 0) -
      (if SignedRel p h (a : ℚ) (-b) then 1 else 0)
  change 0 ≤ ∑ a ∈ B.attach, ∑ b ∈ B.attach, F a.val b.val at hn
  simp_rw [Finset.sum_attach B (F _)] at hn
  rw [Finset.sum_attach B (fun a => ∑ b ∈ B, F a b)] at hn
  exact hn


lemma signedRel_nat_iff {p h a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    SignedRel p h (a : ℚ) b ↔ a = b ∨ (h : ℤ) ≤ padicValRat p (ratio a b) := by
  have hs : (a : ℚ) + b ≠ 0 := by positivity
  constructor
  · intro hr
    rcases hr.2 with he | hv
    · exact Or.inl (by exact_mod_cast he)
    · exact Or.inr hv
  · intro hr
    refine ⟨hs, ?_⟩
    rcases hr with he | hv
    · exact Or.inl (by exact_mod_cast he)
    · exact Or.inr hv

lemma signedRel_neg_nat_iff {p h a b : ℕ} (hp : p.Prime) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    SignedRel p h (a : ℚ) (-b) ↔ padicValRat p (ratio a b) ≤ -(h : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hab : a = b
  · subst b
    constructor
    · intro hr
      exact False.elim (hr.1 (add_neg_cancel _))
    · intro hv
      rw [ratio_self, padicValRat.zero] at hv
      omega
  have hs : (a : ℚ) + -(b : ℚ) ≠ 0 := by
    have hab' : (a : ℚ) ≠ (b : ℚ) := by exact_mod_cast hab
    simpa only [sub_eq_add_neg] using sub_ne_zero.mpr hab'
  have hne : (a : ℚ) ≠ -(b : ℚ) := by
    have ha' : (0 : ℚ) < a := by exact_mod_cast ha
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    linarith
  have he : ((a : ℚ) - -b) / ((a : ℚ) + -b) = (ratio a b)⁻¹ := by
    simp only [ratio, inv_div, sub_neg_eq_add, ← sub_eq_add_neg]
  constructor
  · intro hr
    rcases hr.2 with hxy | hv
    · exact False.elim (hne hxy)
    · rw [he, padicValRat.inv] at hv
      omega
  · intro hv
    refine ⟨hs, Or.inr ?_⟩
    rw [he, padicValRat.inv]
    omega

lemma clamp_eq_sum (m : ℕ) (v : ℤ) :
    max (-(m : ℤ)) (min (m : ℤ) v) =
      ∑ h ∈ Finset.range m,
        ((if ((h + 1 : ℕ) : ℤ) ≤ v then 1 else 0) -
          (if v ≤ -((h + 1 : ℕ) : ℤ) then 1 else 0) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    push_cast
    split_ifs <;> omega

lemma kernel_eq_signedRel_sum {p m a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) :
    kernel p m a b =
      (∑ h ∈ Finset.range m,
        ((if SignedRel p (h + 1) (a : ℚ) b then 1 else 0 : ℝ) -
          (if SignedRel p (h + 1) (a : ℚ) (-b) then 1 else 0 : ℝ))) * Real.log p := by
  by_cases hab : a = b
  · subst b
    rw [kernel_self]
    have hr (h : ℕ) : SignedRel p (h + 1) (a : ℚ) a :=
      signedRel_refl _ _ (by exact_mod_cast ha.ne')
    have hn (h : ℕ) : ¬ SignedRel p (h + 1) (a : ℚ) (-a) := by
      simp [SignedRel]
    simp only [hr, hn, if_true, if_false, sub_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  rw [kernel, if_neg hab]
  congr 1
  simp_rw [signedRel_nat_iff ha hb,
    signedRel_neg_nat_iff hp (Nat.succ_pos _) ha hb, hab, false_or]
  exact_mod_cast clamp_eq_sum m (padicValRat p (ratio a b))

/-- The finite truncation has nonnegative total mass on every positive finite set. -/
lemma kernel_sum_nonneg {p : ℕ} (hp : p.Prime) (m : ℕ)
    (B : Finset ℕ) (hB : ∀ a ∈ B, 0 < a) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, kernel p m a b := by
  let F : ℕ → ℕ → ℕ → ℝ := fun h a b =>
    (if SignedRel p (h + 1) (a : ℚ) b then 1 else 0) -
      (if SignedRel p (h + 1) (a : ℚ) (-b) then 1 else 0)
  have hn : 0 ≤ ∑ h ∈ Finset.range m, ∑ a ∈ B, ∑ b ∈ B, F h a b := by
    exact Finset.sum_nonneg (fun h _ => signedRel_sum_nonneg hp (Nat.succ_pos h) B hB)
  have he : (∑ h ∈ Finset.range m, ∑ a ∈ B, ∑ b ∈ B, F h a b) =
      ∑ a ∈ B, ∑ b ∈ B, ∑ h ∈ Finset.range m, F h a b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
  have ht := mul_nonneg hn (log_prime_pos hp).le
  rw [he, Finset.sum_mul] at ht
  simp_rw [Finset.sum_mul] at ht
  have hk : (∑ a ∈ B, ∑ b ∈ B, kernel p m a b) =
      ∑ a ∈ B, ∑ b ∈ B, ∑ h ∈ Finset.range m, F h a b * Real.log p := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    simpa only [Finset.sum_mul] using kernel_eq_signedRel_sum (m := m) hp (hB a ha) (hB b hb)
  rw [hk]
  exact ht

end Erdos126Proof
