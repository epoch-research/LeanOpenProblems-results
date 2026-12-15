import Submission.Frame

/-! Projection onto the reduced frequencies whose denominators divide the modulus. -/
noncomputable section
namespace E821.Frame
open Finset Real
open scoped Classical ComplexConjugate

def hat (I : Finset ℕ) (α : ℕ → ℝ) (z : ℕ × ℕ) : ℂ :=
  ∑ n ∈ I, (α n : ℂ) * e ((n : ℝ) * ratf z)

def modesQ (r D : ℕ) := (freq D).filter (fun z => z.1 ∣ r)

def power (r D : ℕ) (I : Finset ℕ) (α : ℕ → ℝ) :=
  ∑ z ∈ modesQ r D, ‖hat I α z‖^2

private def revPerm (r : ℕ) : Equiv.Perm (ZMod r) :=
  Function.Involutive.toPerm (fun x => if IsUnit x then x⁻¹ else x) (by
    intro x
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      simp [ZMod.inv_coe_unit]
    · simp [hx])

/-- Invert unit residues and fix all other residues. -/
def revMod (r m : ℕ) := (revPerm r m).val

def project (D : ℕ) (I : Finset ℕ) (α : ℕ → ℝ) (r m : ℕ) :=
  (∑ z ∈ modesQ r D, (ph z (revMod r m) * hat I α z).re) / (r : ℝ)

private lemma ph_cast {r D u v : ℕ} {z : ℕ × ℕ} (hz : z ∈ modesQ r D)
    (h : (u : ZMod r) = v) : ph z u = ph z v := by
  have he := ((ZMod.natCast_eq_natCast_iff u v r).mp h).of_dvd (mem_filter.mp hz).2
  rw [ph, ph, neg_mul, neg_mul, e_neg, e_neg, e_rat_mod z u v he]

theorem project_on (r D m n : ℕ) (hr : 0 < r) (I : Finset ℕ) (α : ℕ → ℝ)
    (h : r ∣ n*m-1) (hn : 0 < n) (hm : 0 < m) :
    project D I α r m = (∑ z ∈ modesQ r D, (ph z n * hat I α z).re) / (r : ℝ) := by
  have : NeZero r := ⟨hr.ne'⟩
  have hinv : (m : ZMod r) * n = 1 := by
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rwa [Nat.cast_sub (Nat.mul_pos hn hm), Nat.cast_mul, Nat.cast_one, mul_comm,
      sub_eq_zero] at he
  have he : (revMod r m : ZMod r) = n := by
    rw [revMod, ZMod.natCast_zmod_val]
    simp [revPerm, Function.Involutive.toPerm, IsUnit.of_mul_eq_one _ hinv,
      ZMod.inv_eq_of_mul_eq_one _ _ _ hinv]
  unfold project
  congr 1
  refine sum_congr rfl fun z hz => ?_
  rw [ph_cast hz he]

theorem project_large (r D : ℕ) (hd : 1 ≤ D) (I : Finset ℕ) (α : ℕ → ℝ)
    (h : rough D r) (m : ℕ) : project D I α r m = (∑ n ∈ I, α n) / (r : ℝ) := by
  have hQ : modesQ r D = {(1, 0)} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨by simp [modesQ, freq, hd, show 0 < D from hd], fun z hz => ?_⟩
    obtain ⟨hz, hdvd⟩ := mem_filter.mp hz
    obtain ⟨hpos, hle⟩ := freq_pos hz
    have he : z.1 = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      exact h.2 p hp ((Nat.le_of_dvd hpos hpd).trans hle) (hpd.trans hdvd)
    have hlt := (mem_filter.mp hz).2.1
    exact Prod.ext he (by change z.2 = 0; omega)
  simp [project, hQ, ph, ratf, hat, Complex.re_sum]

/-- The belt contains exactly `3*c` complete residue systems. -/
private lemma sum_belt_cast (r c : ℕ) [NeZero r] (f : ZMod r → ℝ) :
    ∑ m ∈ belt c r, f m = 3 * (c : ℝ) * ∑ x, f x := by
  have cycle (a : ℕ) : ∑ m ∈ Ioc a (a+r), f m = ∑ x, f x := by
    have hi : Ioc a (a+r) = Ico (a+1) (a+1+r) := by
      ext i; simp only [mem_Ioc, mem_Ico]; omega
    rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft ((a+1 : ℕ) : ZMod r)) f)
    refine sum_bij' (fun i _ => (i : ZMod r)) (fun x _ => x.val) (fun _ _ => mem_univ _)
      (fun x _ => mem_range.mpr x.val_lt) (fun _ hi => ZMod.val_natCast_of_lt (mem_range.mp hi))
      (fun x _ => ZMod.natCast_zmod_val x) (fun i _ => ?_)
    rw [Nat.cast_add]; rfl
  have blocks (k : ℕ) : ∑ m ∈ Ioc (c*r) (c*r+k*r), f m = (k : ℝ) * ∑ x, f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, ← sum_Ioc_consecutive _ (Nat.le_add_right (c*r) (k*r))
        (Nat.le_add_right _ _), ih, cycle, Nat.cast_succ, add_mul, one_mul]
  rw [belt, show 4*c*r = c*r + 3*c*r by ring, blocks, Nat.cast_mul, Nat.cast_ofNat]

private lemma ph_one_inj {D : ℕ} {z w : ℕ × ℕ} (hz : z ∈ freq D) (hw : w ∈ freq D)
    (h : ph z 1 = ph w 1) : z = w := by
  have harg (u : ℕ × ℕ) (hu : u ∈ freq D) : 2 * π * ratf u ∈ Set.Ico 0 (2 * π) := by
    have hp : 0 < (u.1 : ℝ) := by exact_mod_cast (freq_pos hu).1
    refine ⟨by unfold ratf; positivity, mul_lt_of_lt_one_right (by positivity) ?_⟩
    exact (div_lt_one hp).mpr (by exact_mod_cast (mem_filter.mp hu).2.1)
  simp only [ph, Nat.cast_one, neg_mul, one_mul, e_neg] at h
  have he : e (ratf z) = e (ratf w) := (starRingEnd ℂ).injective h
  have hr : ratf z = ratf w := by
    apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
    exact Circle.exp_injOn_Ico (by simp) (harg z hz) (harg w hw) (Subtype.ext he)
  have hq : (↑(z.2 : ℤ) : ℚ) / ↑(z.1 : ℤ) = ↑(w.2 : ℤ) / ↑(w.1 : ℤ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hr
  obtain ⟨h₂, h₁⟩ := Rat.div_int_inj (by exact_mod_cast (freq_pos hz).1)
    (by exact_mod_cast (freq_pos hw).1) (by simpa using (mem_filter.mp hz).2.2)
    (by simpa using (mem_filter.mp hw).2.2) hq
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

/-- Translating a complete sum by one forces every off-diagonal term to vanish. -/
private lemma ph_orthog {r D : ℕ} [NeZero r] {z w : ℕ × ℕ}
    (hz : z ∈ modesQ r D) (hw : w ∈ modesQ r D) (hne : z ≠ w) :
    ∑ x : ZMod r, ph z x.val * conj (ph w x.val) = 0 := by
  let f (x : ZMod r) := ph z x.val * conj (ph w x.val)
  have shift (x : ZMod r) : f x * (ph z 1 * conj (ph w 1)) = f (x+1) := by
    have hx : ((x+1).val : ZMod r) = ↑(x.val+1) := by simp
    dsimp [f]
    rw [ph_cast hz hx, ph_cast hw hx, ph_add, ph_add, map_mul, mul_mul_mul_comm]
  have he : (∑ x, f x) * (ph z 1 * conj (ph w 1)) = ∑ x, f x := by
    rw [sum_mul]
    simp_rw [shift]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod r)) f
  by_contra h0
  have hc : ph z 1 * conj (ph w 1) = 1 := (mul_eq_left₀ h0).mp he
  have hww : ph w 1 * conj (ph w 1) = 1 := by rw [Complex.mul_conj']; simp [ph]
  exact hne (ph_one_inj (mem_filter.mp hz).1 (mem_filter.mp hw).1
    (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hww) (hc.trans hww.symm)))

private lemma cycle_norm (r D : ℕ) [NeZero r] (v : ℕ × ℕ → ℂ) :
    ∑ x : ZMod r, ‖∑ z ∈ modesQ r D, ph z x.val * v z‖^2 =
      (r : ℝ) * ∑ z ∈ modesQ r D, ‖v z‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, ← Complex.mul_conj', map_sum]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_comm, sum_eq_single_of_mem z hz]
  · simp_rw [Complex.mul_conj', norm_mul, ph, norm_e, one_mul]
    simp [ZMod.card]
  · intro w hw hne
    simp_rw [map_mul, mul_mul_mul_comm _ (v z) _ (conj (v w))]
    rw [← sum_mul, ph_orthog hz hw hne.symm, zero_mul]

theorem project_power (r D c : ℕ) (hr : 0 < r) (I : Finset ℕ) (α : ℕ → ℝ) :
    (r : ℝ) * ∑ m ∈ belt c r, (project D I α r m)^2 ≤ 3 * (c : ℝ) * power r D I α := by
  have : NeZero r := ⟨hr.ne'⟩
  let f (x : ZMod r) := ∑ z ∈ modesQ r D, ph z x.val * hat I α z
  have hs : ∑ x, (f x).re^2 ≤ (r : ℝ) * power r D I α := by
    refine le_trans ?_ (cycle_norm r D (hat I α)).le
    refine sum_le_sum fun x _ => sq_le_sq.mpr ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    exact Complex.abs_re_le_norm (f x)
  have hb : ∑ m ∈ belt c r, (project D I α r m)^2 =
      3 * (c : ℝ) * (∑ x, (f x).re^2) / (r : ℝ)^2 := by
    simp only [project, revMod, ← Complex.re_sum, div_pow, ← sum_div]
    rw [sum_belt_cast r c (fun x => (f (revPerm r x)).re^2),
      Equiv.sum_comp (revPerm r) (fun x => (f x).re^2)]
  rw [hb]
  calc
    _ ≤ (r : ℝ) * (3 * (c : ℝ) * (r * power r D I α) / (r : ℝ)^2) := by gcongr
    _ = _ := by field_simp

end E821.Frame
