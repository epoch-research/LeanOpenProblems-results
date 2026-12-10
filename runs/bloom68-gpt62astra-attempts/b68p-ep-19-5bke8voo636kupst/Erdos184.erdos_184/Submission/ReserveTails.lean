import Submission.ReserveSampling
import Submission.ClusterAux

/-! Single-set failure probabilities for the two properties of the edge reserve. -/

namespace EG.EdgeReserve
open Finset ReserveSampling

/-- Sampling rate and the cut density required after sampling. -/
noncomputable def rate (n : ℕ) := (n : ℝ)^(-0.001 : ℝ)
noncomputable def density (n : ℕ) := 2*(n : ℝ)^(-0.005 : ℝ)

def heavy (X : Vert) (J : Edges) : Prop :=
  6000*(X.card : ℝ)^(1.9995 : ℝ) < ((inside J X).card : ℝ)

def lightCut (n : ℕ) (A X : Vert) (J : Edges) : Prop :=
  X.card ≤ (A \ X).card ∧ (ec J X (A \ X) : ℝ) < density n * X.card * (A \ X).card

private theorem inside_size (E : Edges) (X : Vert) : (inside E X).card ≤ X.card ^ 2 := by
  classical
  have sub : inside E X ⊆ X.sym2 := fun _ he => mem_sym2_iff.mpr (mem_filter.mp he).2
  apply (card_le_card sub).trans
  rw [sym2_eq_image, sq, ← card_product]
  exact card_image_le

private theorem inside_restriction {E J : Edges} (hJ : J ⊆ E) (X : Vert) :
    J ∩ inside E X = inside J X := by
  classical
  ext e
  simp only [inside, mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hJ h.1, h.2⟩⟩

theorem not_heavy_empty (J : Edges) : ¬ heavy ∅ J := by
  have h := inside_size J ∅
  simp only [card_empty, zero_pow (by decide : 2 ≠ 0), Nat.le_zero] at h
  simp [heavy, h, Real.zero_rpow (by norm_num : (1.9995:ℝ) ≠ 0)]

theorem rate_bounds {n : ℕ} (hn : 1 ≤ (n:ℝ)) : 0 < rate n ∧ rate n ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _,
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)⟩

/-- For a fixed nonempty vertex set the upper tail costs at most `n^(-3 |X|)`. -/
theorem heavy_prob (E : Edges) {X : Vert} {n : ℕ} (hu : 0 < X.card) (hun : X.card ≤ n) :
    mass E (rate n) (heavy X) ≤ ((n:ℝ)^3)⁻¹ ^ X.card := by
  classical
  let u : ℝ := X.card
  let z : ℕ := ⌈6000*u^(1.9995:ℝ)⌉₊
  let m := rate n * u^2
  have hu1 : 1 ≤ u := by dsimp [u]; exact_mod_cast hu
  have hu0 := zero_lt_one.trans_le hu1
  have hun' : u ≤ n := by dsimp [u]; exact_mod_cast hun
  have hn1 := hu1.trans hun'
  have hn0 := hu0.trans_le hun'
  obtain ⟨hp, h1⟩ := rate_bounds hn1
  have hm0 : 0 < m := mul_pos hp (pow_pos hu0 _)
  have hsp : 0 ≤ u^(1.9995:ℝ) := Real.rpow_nonneg hu0.le _
  have hz : 6000*u^(1.9995:ℝ) ≤ (z:ℝ) := Nat.le_ceil _
  have hu' : u ≤ u^(1.9995:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num : (1:ℝ) ≤ 1.9995)
  have hz0 : (0:ℝ) < z := by linarith only [hu', hu0, hz]
  have scale : m ≤ (n:ℝ)^(-0.0005:ℝ)*u^(1.9995:ℝ) := calc
    _ = (rate n * u^(0.0005:ℝ)) * u^(1.9995:ℝ) := by
      dsimp only [m]; rw [mul_assoc, ← Real.rpow_add hu0]; norm_num
    _ ≤ (rate n * (n:ℝ)^(0.0005:ℝ))*u^(1.9995:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le hun' (by norm_num)) hp.le) hsp
    _ = _ := by rw [rate, ← Real.rpow_add hn0]; norm_num
  have hmz : m ≤ (z:ℝ) := scale.trans ((mul_le_mul_of_nonneg_right
    (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num : (-0.0005:ℝ) ≤ 0)) hsp).trans (by linarith only [hz,hsp]))
  have ratio : Real.exp 1 * m / z ≤ (n:ℝ)^(-0.0005:ℝ) := by
    apply (div_le_iff₀ hz0).mpr
    calc
      _ ≤ 6000 * ((n:ℝ)^(-0.0005:ℝ)*u^(1.9995:ℝ)) :=
        mul_le_mul (Real.exp_one_lt_three.le.trans (by norm_num)) scale hm0.le (by norm_num)
      _ = (n:ℝ)^(-0.0005:ℝ)*(6000*u^(1.9995:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hn0.le _)
  have mean : rate n * (inside E X).card ≤ m :=
    mul_le_mul_of_nonneg_left (by dsimp [u]; exact_mod_cast inside_size E X) hp.le
  apply (upper_tail hp.le h1 (show inside E X ⊆ E from filter_subset ..) mean hm0 hmz (heavy X) ?_).trans
  · calc
      _ ≤ ((n:ℝ)^(-0.0005:ℝ))^(z:ℝ) := Real.rpow_le_rpow (div_nonneg (mul_nonneg (Real.exp_nonneg _) hm0.le) hz0.le) ratio hz0.le
      _ = (n:ℝ)^((-0.0005:ℝ)*z) := (Real.rpow_mul hn0.le ..).symm
      _ ≤ (n:ℝ)^((-3:ℝ)*u) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hz, hu'])
      _ = _ := by dsimp only [u]; rw [Real.rpow_mul hn0.le, Real.rpow_natCast, Real.rpow_neg hn0.le]; norm_num
  · intro J hJ hb
    rw [inside_restriction hJ]
    exact_mod_cast (Nat.ceil_le.mpr (le_of_lt hb) : z ≤ (inside J X).card)

private theorem cut_card (E : Edges) {X Y : Vert} (hd : Disjoint X Y) :
    (boundary E X Y).card = ec E X Y := by
  let f (a : ℕ × ℕ) := s(a.1,a.2)
  let K := (X ×ˢ Y).filter fun a => f a ∈ E
  have heq : boundary E X Y = K.image f := by
    change ((X ×ˢ Y).image f) ∩ E = _
    rw [← filter_mem_eq_inter, filter_image]
  have hinj : Set.InjOn f K := by
    rintro ⟨x,y⟩ ha ⟨x',y'⟩ hb h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact ((Finset.disjoint_left.mp hd) (mem_product.mp (mem_filter.mp ha).1).1
        (mem_product.mp (mem_filter.mp hb).1).2).elim
  rw [heq, card_image_of_injOn hinj]
  simp only [K, f, card_filter, sum_product, ec, nb]

private theorem cut_restriction {E J : Edges} (hJ : J ⊆ E) (X Y : Vert) :
    J ∩ boundary E X Y = boundary J X Y := by
  ext e
  simp only [boundary, mem_inter]
  exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,hJ h.2⟩⟩

theorem not_light_empty (n : ℕ) (A : Vert) (J : Edges) : ¬ lightCut n A ∅ J := by
  simp [lightCut, ec]

/-- It suffices to test the two-sided cut inequality in the small-side orientation. -/
theorem dense_of_no_light {n : ℕ} {A : Vert} {J : Edges}
    (good : ∀ X ⊆ A, ¬ lightCut n A X J) : CutDense J A (density n) := by
  have small (X : Vert) (hs : X ⊆ A) (hc : X.card ≤ (A \ X).card) :
      density n * X.card * (A \ X).card ≤ (ec J X (A \ X) : ℝ) :=
    le_of_not_gt fun h => good X hs ⟨hc,h⟩
  intro X hX
  rcases le_total X.card (A \ X).card with h | h
  · exact small X hX h
  · have hy := Finset.sdiff_sdiff_eq_self hX
    have h' := small (A \ X) sdiff_subset (by rwa [hy])
    rwa [hy, mul_right_comm (density n), ClusterAux.ec_comm J] at h'

/-- Eventually the target density costs at most half the mean density,
and the mean across a cut pays for a factor `n^4` per vertex of the small side. -/
theorem eventually_parameters : ∀ᶠ n : ℕ in Filter.atTop, 2 < n ∧
    density n ≤ rate n * rate n / 4 ∧ 256*Real.log n ≤ (n:ℝ)^(0.997:ℝ) := by
  have gain : ∀ᶠ x : ℝ in Filter.atTop, 8 ≤ x^(0.003:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.003)).eventually_ge_atTop 8
  have logs : ∀ᶠ x : ℝ in Filter.atTop, 256*Real.log x ≤ x^(0.997:ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ),
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.997)).bound (by norm_num : 0 < (1/256:ℝ))]
      with x hx h
    simp only [Real.norm_of_nonneg (Real.log_nonneg hx),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] at h
    linarith only [h]
  filter_upwards [Filter.eventually_gt_atTop (2:ℕ), gain.natCast_atTop, logs.natCast_atTop] with n hn hg hl
  refine ⟨hn, ?_, hl⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hn0.le (-0.005:ℝ))
  have he : (n:ℝ)^(0.003:ℝ)*(n:ℝ)^(-0.005:ℝ) = rate n * rate n := by
    rw [rate, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
  rw [he] at h
  dsimp only [density]
  linarith only [h]

/-- Failure for a fixed smaller side costs at most `n^(-4 |X|)`. -/
theorem light_prob (E : Edges) {n : ℕ} (hn : 1 ≤ (n:ℝ))
    (hden : density n ≤ rate n * rate n / 4) (hlog : 256*Real.log n ≤ (n:ℝ)^(0.997:ℝ))
    {A X : Vert} (hX : X ⊆ A) (hsize : (n:ℝ)^(0.999:ℝ)/2 ≤ A.card)
    (dense : CutDense E A (rate n/2)) :
    mass E (rate n) (lightCut n A X) ≤ ((n:ℝ)^4)⁻¹ ^ X.card := by
  by_cases hsmall : X.card ≤ (A \ X).card
  swap
  · rw [mass_impossible (fun J _ (h : lightCut n A X J) => hsmall h.1)]
    positivity
  let Y := A \ X
  let D := boundary E X Y
  have hd : Disjoint X Y := disjoint_sdiff
  have hn0 := zero_lt_one.trans_le hn
  obtain ⟨hp,h1⟩ := rate_bounds hn
  have big : (n:ℝ)^(0.999:ℝ)/4 ≤ Y.card := by
    have hc : ((A \ X).card:ℝ) + X.card = A.card := by exact_mod_cast card_sdiff_add_card_eq_card hX
    have hh : (X.card:ℝ) ≤ (A \ X).card := by exact_mod_cast hsmall
    dsimp only [Y]; linarith only [hh, hc, hsize]
  have orig : rate n/2 * X.card * Y.card ≤ (D.card:ℝ) := by
    rw [show D.card = ec E X Y from cut_card E hd]; exact dense X hX
  have mean := mul_le_mul_of_nonneg_left orig hp.le
  have target : density n * X.card * Y.card ≤ rate n * D.card / 2 := calc
    _ ≤ (rate n * rate n/4)*X.card*Y.card := by gcongr
    _ ≤ _ := by linarith only [mean]
  have scale : rate n * rate n * (n:ℝ)^(0.999:ℝ) = (n:ℝ)^(0.997:ℝ) := by
    rw [rate, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
  have volume : (n:ℝ)^(0.997:ℝ)*X.card/8 ≤ rate n * D.card := calc
    _ = rate n * (rate n/2 * X.card * ((n:ℝ)^(0.999:ℝ)/4)) := by rw [← scale]; ring
    _ ≤ rate n * (rate n/2 * X.card * Y.card) := by gcongr
    _ ≤ _ := mean
  have hD : D ⊆ E := inter_subset_right
  apply (lower_tail hp.le h1 hD (lightCut n A X) ?_).trans
  · calc
      _ ≤ Real.exp (-(4*Real.log n*X.card)) := by
        apply Real.exp_le_exp.mpr
        linarith only [volume, mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) X.card)]
      _ = Real.exp ((X.card:ℝ) * -((4:ℕ)*Real.log n)) := by congr 1; push_cast; ring
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn0]
  · intro J hJ hb
    change ((J ∩ boundary E X Y).card : ℝ) ≤ _
    rw [cut_restriction hJ, cut_card J hd]
    exact hb.2.le.trans target

end EG.EdgeReserve
