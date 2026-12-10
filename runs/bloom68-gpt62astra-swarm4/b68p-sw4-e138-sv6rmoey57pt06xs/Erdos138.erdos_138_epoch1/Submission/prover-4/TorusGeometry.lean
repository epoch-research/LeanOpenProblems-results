import Submission.TorusGap
import Submission.TorusLift
import Submission.TorusQuad
import Submission.TorusSpaced
import Submission.TorusWrap

/-! # Classification and key multiplicities for sampled torus tracks -/

namespace Torus138

/-- The accuracy needed for the fine squared-norm key. -/
noncomputable def trWidth (R k : ℕ) : ℝ := 1 / (32 * (R : ℝ) ^ 2 * (k : ℝ) ^ 4)

/-- An integral upper bound for the fine key. -/
def trBinMax (D R k : ℕ) : ℕ := 32 * D * R ^ 2 * k ^ 4

/-- The slope does not have a simultaneous return closer than `1/R` during the sampled run. -/
def StepSeparated {D : ℕ} (k R : ℕ) (β : Fin D → ℝ) : Prop :=
  ∀ g : ℕ, 0 < g → g < k → ∃ i : Fin D, ∀ z : ℤ, 1 / (R : ℝ) ≤ |(g : ℝ) * β i - (z : ℝ)|

/-- Data counted by the conditional coarse-word catalog. -/
def NearSlope {D : ℕ} (k Q : ℕ) (β : Fin D → ℝ) : Prop :=
  ∃ h : ℕ, h < k ∧ ∃ z : Fin D → ℤ, ∀ i,
    0 ≤ z i ∧ z i ≤ (h : ℤ) ∧ |(Q : ℝ) * (β i - (z i : ℝ) / h)| ≤ 1

/-- Transfer a bound on integer multiples of the clock frequencies to the lifted step. -/
theorem separated_of_fractScale {D k R d : ℕ} (θ : Fin D → ℝ)
    (hs : ∀ g : ℕ, 0 < g → g < k → ∃ i : Fin D, ∀ z : ℤ,
      1 / (R : ℝ) ≤ |((g * d : ℕ) : ℝ) * θ i - (z : ℝ)|) :
    StepSeparated k R (fun i => Int.fract ((d : ℝ) * θ i)) := by
  intro g hg hlt
  obtain ⟨i, hi⟩ := hs g hg hlt
  use i
  intro z
  convert! hi ((g : ℤ) * ⌊(d : ℝ) * θ i⌋ + z) using 2
  simp only [Int.fract, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

variable {D k Q q : ℕ} {u β : Fin D → ℝ}

private theorem GapCert.err_bound (c : GapCert (k := k) Q u β) (_hQ : 0 < Q) (i : Fin D) :
    |β i - (c.z i : ℝ) / c.h| < 1 / (Q : ℝ) := by
  have hh : 0 < (c.h : ℝ) := by exact_mod_cast c.h_pos
  have hh1 : 1 ≤ (c.h : ℝ) := by exact_mod_cast c.h_pos
  have ha := c.approx i
  rw [show (c.h : ℝ) * β i - (c.z i : ℝ) = c.h * (β i - (c.z i : ℝ) / c.h) by
    field_simp, abs_mul, abs_of_pos hh] at ha
  exact (le_mul_of_one_le_left (abs_nonneg _) hh1).trans_lt ha

theorem GapCert.nearSlope (c : GapCert (k := k) Q u β) (hQ : 0 < Q) : NearSlope k Q β := by
  refine ⟨c.h, c.h_lt, c.z, fun i => ⟨c.z_nonneg i, c.z_le i, ?_⟩⟩
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  rw [abs_mul, abs_of_pos hQr, mul_comm]
  exact ((lt_div_iff₀ hQr).mp (c.err_bound hQ i)).le

private theorem GapCert.shortGamma (c : GapCert (k := k) Q u β)
    (hQ : 4*k*q < Q) (i : Fin D) : (k : ℝ) * |c.gamma q i| < 1/4 := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hbig : 4*(k : ℝ)*q < Q := by exact_mod_cast hQ
  have ha := (c.err_bound (by omega : 0 < Q) i).le
  rw [GapCert.gamma, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← mul_assoc]
  calc _ ≤ ((k : ℝ) * q) * (1 / (Q : ℝ)) := mul_le_mul_of_nonneg_left ha (by positivity)
       _ < _ := by field_simp; linarith

private theorem GapCert.width_lt_energy (c : GapCert (k := k) Q u β) {R : ℕ}
    (hR : 0 < R) (hq : 0 < q) (hsep : StepSeparated k R β) :
    trWidth R k < ∑ i, c.gamma q i ^ 2 := by
  have hh : 0 < (c.h : ℝ) := by exact_mod_cast c.h_pos
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast (c.h_pos.trans c.h_lt)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  obtain ⟨i, hi⟩ := hsep c.h c.h_pos c.h_lt
  have hl := hi (c.z i)
  have hx : (c.h : ℝ) * β i - (c.z i : ℝ) = c.h * (β i - (c.z i : ℝ) / c.h) := by
    field_simp
  rw [hx, abs_mul, abs_of_pos hh] at hl
  have hab : |β i - (c.z i : ℝ) / c.h| ≤ |c.gamma q i| := by
    simp only [GapCert.gamma, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) hq'
  have hhk : (c.h : ℝ) ≤ k := by exact_mod_cast c.h_lt.le
  have hmin : 1 / ((R : ℝ) * k) ≤ |c.gamma q i| := by
    rw [← div_div, div_le_iff₀ (by linarith : 0 < (k : ℝ)), mul_comm]
    exact hl.trans (mul_le_mul hhk hab (abs_nonneg _) (by positivity))
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / ((R : ℝ) * k)) hmin 2
  rw [sq_abs] at hsquare
  have he : trWidth R k < (1 / ((R : ℝ) * k)) ^ 2 := by
    rw [trWidth, one_div_pow, mul_pow]
    apply one_div_lt_one_div_of_lt (by positivity)
    have h2 : 1 ≤ (k : ℝ)^2 := one_le_pow₀ hk
    calc (R : ℝ)^2*(k:ℝ)^2 ≤ ((R : ℝ)^2*k^2) * k^2 := le_mul_of_one_le_right (by positivity) h2
         _ < _ := by nlinarith [show 0 < (R:ℝ)^2*(k:ℝ)^4 by positivity]
  exact (he.trans_le hsquare).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (c.gamma q j))
    (Finset.mem_univ i))

/-- Range of the fine key on actual sample points. -/
theorem tr_quad_bounds (R q : ℕ) (u β : Fin D → ℝ) (t : Fin k) :
    0 ≤ quadBin (trWidth R k) (trY q u β t) ∧
    quadBin (trWidth R k) (trY q u β t) ≤ (trBinMax D R k : ℤ) := by
  have hy (i : Fin D) : trY q u β t i ^ 2 ≤ 1 := by
    have h0 : 0 ≤ trY q u β t i := Int.fract_nonneg _
    have h1 : trY q u β t i < 1 := Int.fract_lt_one _
    nlinarith
  have he : (∑ i, trY q u β t i ^ 2) ≤ D := by simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy i))
  rw [quadBin, trWidth, div_div_eq_mul_div, div_one]
  constructor
  · exact Int.floor_nonneg.mpr (by positivity)
  · rw [Int.floor_le_iff]
    apply lt_of_le_of_lt _ (lt_add_one _)
    push_cast [trBinMax]
    calc _ ≤ (D : ℝ) * (32 * (R:ℝ)^2 * (k:ℝ)^4) := mul_le_mul_of_nonneg_right he (by positivity)
         _ = _ := by ring

/-- Bound a fiber of a product-valued key by the corresponding fiber of a projection. -/
theorem key_multiplicity_of_fst {M L : Type*} [DecidableEq M] [DecidableEq L]
    (m : Fin k → M) (s : Fin k → L) (B : ℕ)
    (hs : ∀ v, (Finset.univ.filter fun t => m t = v).card ≤ B) (v : M × L) :
    (Finset.univ.filter fun t => (m t, s t) = v).card ≤ B := by
  apply le_trans _ (hs v.1)
  apply Finset.card_le_card
  simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  intro t ht
  exact congrArg Prod.fst ht

/-- Fine keys have multiplicity at most two on *all* tracks. For the coarse key, either
its first projection is injective, or the near-rational slope has a bounded-multiplicity
coarse joint key, or the near-rational slope has a single global fine quadratic. -/
theorem track_geometry {H R : ℕ} {L : Type*} [DecidableEq L] (s : Fin k → L)
    (hH : 0 < H) (hR : 0 < R) (hq : 0 < q) (hQ : 4*k*q < Q) (hdQ : q ∣ Q)
    (hdq : ∀ h : ℕ, 0 < h → h ≤ H → h ∣ q)
    (hb0 : ∀ i, 0 ≤ β i) (hb1 : ∀ i, β i < 1) (hsep : StepSeparated k R β)
    (hrel : ∀ a b, s a = s b → ∀ i,
      |trY q u β a i - trY q u β b i| ≤ min (trY q u β a i) (1 - trY q u β a i) / (2*k)) :
    (∀ v : (Fin D → ℤ) × ℤ, (Finset.univ.filter fun t : Fin k =>
      (trM Q u β t, quadBin (trWidth R k) (trY q u β t)) = v).card ≤ 2) ∧
    (Function.Injective (trM (k := k) Q u β) ∨ NearSlope k Q β ∧
      ((∀ v : (Fin D → ℤ) × L, (Finset.univ.filter fun t : Fin k =>
        (trM Q u β t, s t) = v).card ≤ k/H+1) ∨
        (∃ A B C : ℝ, ∀ t : Fin k, quadBin (trWidth R k) (trY q u β t) =
          ⌊(A + B * (t.val : ℝ) + C * (t.val : ℝ)^2) / trWidth R k⌋))) := by
  classical
  by_cases hinj : Function.Injective (trM (k := k) Q u β)
  · refine ⟨?_, Or.inl hinj⟩
    intro v
    apply le_trans _ (show 1 ≤ 2 by decide)
    apply key_multiplicity_of_fst
    exact injective_fiber_bound _ hinj
  have hQ' : 2*k < Q := by
    calc 2*k ≤ (4*k) * q := by nlinarith [Nat.le_mul_of_pos_right (4*k) hq]
         _ < _ := hQ
  have hQpos : 0 < Q := by omega
  obtain ⟨c⟩ := exists_gapCert hQ' hb0 hb1 hinj
  have hk : 0 < k := c.h_pos.trans c.h_lt
  have he : 0 < trWidth R k := by dsimp [trWidth]; positivity
  refine ⟨?_, Or.inr ⟨c.nearSlope hQpos, ?_⟩⟩
  · rintro ⟨x, z⟩
    simpa only [Prod.mk.injEq] using (quad_key_mult_le_two _ _ _ _ he
      (c.width_lt_energy hR hq hsep) (c.affineY hdQ hQpos) x z)
  by_cases hh : H ≤ c.h
  · left
    exact key_multiplicity_of_fst _ _ _
      (spaced_fiber_bound_of_le (trM Q u β) hH hh c.spaced)
  have hcurve := c.fractY (hdq c.h c.h_pos (by omega))
  let y0 := trY0 q u
  let γ := c.gamma q
  by_cases hw : ∃ (i : Fin D) (t : Fin k), ⌊y0 i + (t.val : ℝ) * γ i⌋ ≠ 0
  · left
    have hsi : Function.Injective s := wrapped_label_injective (trY q u β) y0 γ s
      (fun _ => Int.fract_nonneg _) (fun _ => Int.fract_lt_one _) (c.shortGamma hQ)
      hcurve hw hrel
    have hin : Function.Injective (fun t => (trM Q u β t, s t)) :=
      fun _ _ h => hsi (congrArg Prod.snd h)
    exact fun v => (injective_fiber_bound _ hin v).trans (Nat.le_add_left 1 _)
  · right
    apply exists_quad_coeffs _ y0 γ
    intro t i
    have hn : ⌊y0 i + (t.val : ℝ) * γ i⌋ = 0 := by by_contra h; exact hw ⟨i, t, h⟩
    rw [hcurve, ← show y0 i = trY0 q u i from rfl, ← show γ i = c.gamma q i from rfl]
    simp [Int.fract, hn]

end Torus138
