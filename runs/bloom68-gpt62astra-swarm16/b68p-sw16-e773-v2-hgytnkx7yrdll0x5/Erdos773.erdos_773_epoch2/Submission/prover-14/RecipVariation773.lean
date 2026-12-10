import Mathlib

/-!
# The macroscopic reciprocal pin (f116, §7)

`delta h f x = f (x+h) - f x`. Four applications of the ordinary real mean
value theorem locate the variation of the third difference of `x ↦ 1/x²`.
Comparing two equal cube phases modulo one then costs exactly sixteen vertex
errors. No coherent choice of lifts or distinctness of the offsets is assumed.
-/

namespace Erdos773.RecipVariation

/-- Forward difference; the shifted term has positive sign. -/
def delta {α β : Type*} [Add α] [Sub β] (h : α) (f : α → β) (x : α) : β :=
  f (x + h) - f x

/-- The signed sum on a forward three-dimensional cube, with multiplicities. -/
def thirdDiff {α β : Type*} [Add α] [Sub β] (f : α → β) (x a b c : α) : β :=
  delta a (delta b (delta c f)) x

theorem thirdDiff_eq {α β : Type*} [Add α] [AddCommGroup β] (f : α → β) (x a b c : α) :
    thirdDiff f x a b c = f (x+a+b+c) - f (x+a+b) - f (x+a+c) - f (x+b+c) +
      f (x+a) + f (x+b) + f (x+c) - f x := by
  unfold thirdDiff delta
  abel

/-- `F` of §7, with the three directions fixed before choosing the base. -/
noncomputable def recipCube (a b c x : ℝ) : ℝ := thirdDiff (fun t => 1 / t^2) x a b c

/-! ## Iterated mean values on the positive half-line -/

private def PosDeriv (f g : ℝ → ℝ) : Prop := ∀ x, 0 < x → HasDerivAt f (g x) x

private theorem PosDeriv.diff {f g : ℝ → ℝ} (hf : PosDeriv f g) {h : ℝ} (hh : 0 ≤ h) :
    PosDeriv (delta h f) (delta h g) := by
  intro x hx
  exact ((hf (x+h) (add_pos_of_pos_of_nonneg hx hh)).comp_add_const x h).sub (hf x hx)

private theorem PosDeriv.mvt {f g : ℝ → ℝ} (hf : PosDeriv f g) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    ∃ t ∈ Set.Ioo x y, f y - f x = (y-x) * g t := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun z hz => (hf z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hf z (hx.trans hz.1))
  exact ⟨t, ht, by rw [mul_comm]; exact ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he).symm⟩

private theorem PosDeriv.mvt_step {f g : ℝ → ℝ} (hf : PosDeriv f g) {x h : ℝ}
    (hx : 0 < x) (hh : 0 < h) :
    ∃ t ∈ Set.Ioo x (x+h), delta h f x = h * g t := by
  simpa only [delta, add_sub_cancel_left] using hf.mvt hx (lt_add_of_pos_right x hh)

private theorem posDeriv_div_pow (p : ℝ) (k : ℕ) :
    PosDeriv (fun x => p / x^k) (fun x => (p * -(k:ℝ)) / x^(k+1)) := by
  intro x hx
  have hd := (hasDerivAt_zpow (-(k:ℤ)) x (Or.inl hx.ne')).const_mul p
  rw [show -(k:ℤ) - 1 = -((k+1:ℕ):ℤ) by omega] at hd
  simpa only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, div_eq_mul_inv,
    mul_assoc] using hd

/-- Exact fourfold mean value. The sampling point is between the first and
last vertices; no differentiation at zero and no equal-step formula is used. -/
theorem recipCube_sub_eq_mvt {x y a b c : ℝ} (hx : 0 < x) (hxy : x < y)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ ξ ∈ Set.Ioo x (y+a+b+c), recipCube a b c y - recipCube a b c x =
      a*b*c*(y-x) * (120 / ξ^6) := by
  have g₀ : PosDeriv (fun t => 1 / t^2) (fun t => -2 / t^3) := by
    convert posDeriv_div_pow 1 2 using 1
    norm_num
  have g₁ : PosDeriv (fun t => -2 / t^3) (fun t => 6 / t^4) := by
    convert posDeriv_div_pow (-2) 3 using 1
    norm_num
  have g₂ : PosDeriv (fun t => 6 / t^4) (fun t => -24 / t^5) := by
    convert posDeriv_div_pow 6 4 using 1
    norm_num
  have g₃ : PosDeriv (fun t => -24 / t^5) (fun t => 120 / t^6) := by
    convert posDeriv_div_pow (-24) 5 using 1
    norm_num
  obtain ⟨u, hu, eu⟩ := (((g₀.diff hc.le).diff hb.le).diff ha.le).mvt hx hxy
  obtain ⟨v, hv, ev⟩ := ((g₁.diff hc.le).diff hb.le).mvt_step (hx.trans hu.1) ha
  obtain ⟨w, hw, ew⟩ := (g₂.diff hc.le).mvt_step ((hx.trans hu.1).trans hv.1) hb
  obtain ⟨ξ, hξ, eξ⟩ := g₃.mvt_step (((hx.trans hu.1).trans hv.1).trans hw.1) hc
  refine ⟨ξ, ⟨hu.1.trans (hv.1.trans (hw.1.trans hξ.1)), ?_⟩, ?_⟩
  · linarith only [hξ.2, hw.2, hv.2, hu.2]
  · unfold recipCube thirdDiff
    rw [eu, ev, ew, eξ]
    ring

/-- Quantitative variation, including equal bases `x = y`. -/
theorem recipCube_sub_lower {M x y a b c : ℝ} (hM : 0 < M) (hx : M ≤ x) (hxy : x ≤ y)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbox : y+a+b+c ≤ 2*M) :
    120*a*b*c*(y-x) / (2*M)^6 ≤ recipCube a b c y - recipCube a b c x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, he⟩ := recipCube_sub_eq_mvt (hM.trans_le hx) hlt ha hb hc
  have hξ₀ := (hM.trans_le hx).trans hξ.1
  have hpow := pow_le_pow_left₀ hξ₀.le (hξ.2.le.trans hbox) 6
  rw [he]
  calc
    _ = a*b*c*(y-x) * (120 / (2*M)^6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hξ₀ _) hpow) (by positivity)

private theorem abs_delta_le {f : ℝ → ℝ} {A M h : ℝ} (hf : ∀ t, M ≤ t → |f t| ≤ A)
    (hh : 0 ≤ h) (x : ℝ) (hx : M ≤ x) : |delta h f x| ≤ A + A :=
  (abs_sub _ _).trans (add_le_add (hf _ (hx.trans (le_add_of_nonneg_right hh))) (hf _ hx))

/-- An unsigned estimate, independent of the sizes of the positive shifts. -/
theorem abs_recipCube_le {M x a b c : ℝ} (hM : 0 < M) (hx : M ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : |recipCube a b c x| ≤ 8 / M^2 := by
  have h (t : ℝ) (ht : M ≤ t) : |1 / t^2| ≤ 1 / M^2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / t^2)]
    exact one_div_le_one_div_of_le (pow_pos hM _) (pow_le_pow_left₀ hM.le ht _)
  calc
    _ ≤ _ := abs_delta_le (abs_delta_le (abs_delta_le h hc) hb) ha x hx
    _ = 8 / M^2 := by ring

/-! ## Cube phases modulo one -/

/-- An explicit real lift lies within `e` of an integer. -/
def NearInt (z e : ℝ) : Prop := ∃ k : ℤ, |z - k| ≤ e

namespace NearInt

theorem nonneg {z e : ℝ} (hz : NearInt z e) : 0 ≤ e := by
  obtain ⟨k, hk⟩ := hz
  exact (abs_nonneg _).trans hk

theorem sub {u v e e' : ℝ} (hu : NearInt u e) (hv : NearInt v e') :
    NearInt (u-v) (e+e') := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨l, hl⟩ := hv
  refine ⟨k-l, ?_⟩
  rw [Int.cast_sub, show u-v-((k:ℝ)-l) = (u-k)-(v-l) by ring]
  exact (abs_sub _ _).trans (add_le_add hk hl)

/-- A strict gap below one forces the witness to be *zero*, not merely a
nearest integer. The conclusion is the original error `e`. -/
theorem no_wrap {z e : ℝ} (hz : NearInt z e) (hgap : |z| + e < 1) : |z| ≤ e := by
  obtain ⟨k, hk⟩ := hz
  have hlt : |(k:ℝ)| < 1 := calc
    |(k:ℝ)| = |z - (z-k)| := by rw [sub_sub_cancel]
    _ ≤ |z| + |z-k| := abs_sub _ _
    _ ≤ |z| + e := add_le_add le_rfl hk
    _ < 1 := hgap
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
  simpa [hk0] using hk

end NearInt

theorem nearInt_zero_iff {u : ℝ} : NearInt u 0 ↔ ∃ k : ℤ, u = k := by
  simp only [NearInt, abs_nonpos_iff, sub_eq_zero]

theorem nearInt_sub_zero_iff {u v : ℝ} :
    NearInt (u-v) 0 ↔ (u : UnitAddCircle) = (v : UnitAddCircle) := by
  rw [nearInt_zero_iff, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact exists_congr fun k => by simp only [zsmul_eq_mul, mul_one, eq_comm]

/-- Equality of the actual signed circle sums is independent of the chosen real lifts. -/
theorem same_cube_mod_one_iff {α : Type*} [Add α] (U : α → ℝ) (x y a b c : α) :
    NearInt (thirdDiff U y a b c - thirdDiff U x a b c) 0 ↔
      thirdDiff (fun n => (U n : UnitAddCircle)) y a b c =
      thirdDiff (fun n => (U n : UnitAddCircle)) x a b c := by
  rw [nearInt_sub_zero_iff]
  simp only [thirdDiff, delta, AddCircle.coe_sub]

/-- All eight vertices belong to `T`; repeated vertices are allowed. -/
def FullCube {α : Type*} [Add α] (T : Set α) (x a b c : α) : Prop :=
  x ∈ T ∧ x+a ∈ T ∧ x+b ∈ T ∧ x+c ∈ T ∧ x+a+b ∈ T ∧ x+a+c ∈ T ∧
    x+b+c ∈ T ∧ x+a+b+c ∈ T

/-- Each vertex costs its own error, with no assumption on its integer witness. -/
theorem nearInt_thirdDiff {α : Type*} [Add α] {T : Set α} {f : α → ℝ} {E : ℝ}
    {x a b c : α} (hf : ∀ n ∈ T, NearInt (f n) E) (hx : FullCube T x a b c) :
    NearInt (thirdDiff f x a b c) (8*E) := by
  obtain ⟨h0, ha, hb, hc, hab, hac, hbc, habc⟩ := hx
  have h := (((hf _ habc).sub (hf _ hab)).sub ((hf _ hac).sub (hf _ ha))).sub
    (((hf _ hbc).sub (hf _ hb)).sub ((hf _ hc).sub (hf _ h0)))
  rw [show 8*E = E+E+(E+E)+(E+E+(E+E)) by ring]
  exact h

private theorem cancel_integer_phase {u z E : ℝ} {d : ℤ} (hu : NearInt u 0)
    (h : NearInt ((d:ℝ)*u-z) E) : NearInt z E := by
  obtain ⟨k, rfl⟩ := nearInt_zero_iff.mp hu
  obtain ⟨l, hl⟩ := h
  refine ⟨d*k-l, ?_⟩
  rw [Int.cast_sub, Int.cast_mul, show z-((d:ℝ)*k-l) = -((d:ℝ)*k-z-l) by ring, abs_neg]
  exact hl

/-- Comparison *before* unwrapping. An additive root coordinate `r` lets the
same proof work for `ℤ` and `ℕ` without any truncated subtraction of roots.
Only the cube sums of `U` (not the vertex witnesses) must match modulo one. -/
theorem two_cubes_near {α : Type*} [AddMonoid α] (r : α →+ ℝ) {T : Set α} {U : α → ℝ}
    {d : ℤ} {η E : ℝ} {x y a b c : α}
    (hroot : ∀ n ∈ T, NearInt ((d:ℝ)*U n - η / (r n)^2) E)
    (hcx : FullCube T x a b c) (hcy : FullCube T y a b c)
    (hsame : NearInt (thirdDiff U y a b c - thirdDiff U x a b c) 0) :
    NearInt (η * (recipCube (r a) (r b) (r c) (r y) - recipCube (r a) (r b) (r c) (r x)))
      (16*E) := by
  let V (n : α) := (d:ℝ)*U n - η / (r n)^2
  have eval (z : α) : thirdDiff V z a b c =
      (d:ℝ)*thirdDiff U z a b c - η*recipCube (r a) (r b) (r c) (r z) := by
    simp only [V, recipCube, thirdDiff, delta, map_add, div_eq_mul_inv]
    ring
  have h := (nearInt_thirdDiff hroot hcy).sub (nearInt_thirdDiff hroot hcx)
  change NearInt (thirdDiff V y a b c - thirdDiff V x a b c) (8*E+8*E) at h
  rw [eval, eval, show 8*E+8*E = 16*E by ring] at h
  apply cancel_integer_phase (d := d) hsame
  convert h using 1
  ring

/-! ## Real unwrapping and division by the variation -/

/-- A simple sufficient condition for the strict no-wrap gap. -/
theorem no_wrap_gap {M η E : ℝ} (hM : 8 < M) (hη : |η| ≤ 1) (hE : E < 1/32) :
    |η| * (16/M^2) + 16*E < 1 := by
  have hM₀ : 0 < M := by linarith
  have hsmall : 16/M^2 < 1/4 := (div_lt_iff₀ (pow_pos hM₀ _)).mpr (by
    nlinarith only [hM, sq_nonneg (M-8)])
  have h := mul_le_mul_of_nonneg_right hη (show 0 ≤ 16/M^2 by positivity)
  rw [one_mul] at h
  linarith

/-- No wrap in the comparison: the modular `16E` bound is a real `16E` bound. -/
theorem recipCube_no_wrap {M η E x y a b c : ℝ} (hM : 0 < M) (hx : M ≤ x) (hxy : x ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hnear : NearInt (η*(recipCube a b c y - recipCube a b c x)) (16*E))
    (hgap : |η| * (16/M^2) + 16*E < 1) : |η*(recipCube a b c y - recipCube a b c x)| ≤ 16*E := by
  have hsize : |recipCube a b c y - recipCube a b c x| ≤ 16/M^2 := calc
    _ ≤ |recipCube a b c y| + |recipCube a b c x| := abs_sub _ _
    _ ≤ 8/M^2 + 8/M^2 := add_le_add (abs_recipCube_le hM (hx.trans hxy) ha hb hc)
      (abs_recipCube_le hM hx ha hb hc)
    _ = _ := by ring
  apply hnear.no_wrap
  rw [abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hsize (abs_nonneg η)) le_rfl).trans_lt hgap

/-- Analytic pin from the modular two-cube comparison. -/
theorem recipCube_pin {M η E x y a b c : ℝ} (hM : 0 < M) (hx : M ≤ x) (hxy : x < y)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbox : y+a+b+c ≤ 2*M)
    (hnear : NearInt (η*(recipCube a b c y - recipCube a b c x)) (16*E))
    (hgap : |η| * (16/M^2) + 16*E < 1) :
    |η| ≤ 16*E*(2*M)^6 / (120*a*b*c*(y-x)) := by
  have hup := recipCube_no_wrap hM hx hxy.le ha.le hb.le hc.le hnear hgap
  rw [abs_mul] at hup
  have hlo := (recipCube_sub_lower hM hx hxy.le ha hb hc hbox).trans (le_abs_self _)
  have h := (mul_le_mul_of_nonneg_left hlo (abs_nonneg η)).trans hup
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  exact (le_div_iff₀ (by positivity)).mpr h

/-- At macroscopic scale the four lengths cancel four of the six powers of
`M`; the constant is exactly `16 * 2^6 / 120 = 128/15`. -/
theorem macroscopic_of_pin {M B E η a b c t : ℝ} (hM : 0 < M) (hB : 0 < B) (hE : 0 ≤ E)
    (ha : M/B ≤ a) (hb : M/B ≤ b) (hc : M/B ≤ c) (ht : M/B ≤ t)
    (hpin : |η| ≤ 16*E*(2*M)^6 / (120*a*b*c*t)) : |η| ≤ (128/15)*E*B^4*M^2 := by
  have hpos := div_pos hM hB
  have ha₀ := hpos.trans_le ha
  have hb₀ := hpos.trans_le hb
  have hc₀ := hpos.trans_le hc
  calc
    |η| ≤ _ := hpin
    _ ≤ 16*E*(2*M)^6 / (120*(M/B)*(M/B)*(M/B)*(M/B)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ = _ := by field_simp; ring

/-! ## Two full cubes on integer roots -/

section IntegerRoots

variable {T : Set ℤ} {U : ℤ → ℝ} {d x y a b c : ℤ} {M η E : ℝ}
    (hM : 0 < M) (hx : M ≤ (x:ℝ)) (hxy : x < y) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbox : (y:ℝ)+a+b+c ≤ 2*M) (hroot : ∀ n ∈ T, NearInt ((d:ℝ)*U n - η / (n:ℝ)^2) E)
    (hcx : FullCube T x a b c) (hcy : FullCube T y a b c)
    (hsame : NearInt (thirdDiff U y a b c - thirdDiff U x a b c) 0)
    (hgap : |η| * (16/M^2) + 16*E < 1)

include hM hx hxy ha hb hc hbox hroot hcx hcy hsame hgap

/-- The final difference pin. `d` is integral, so equality of the original
cube sums modulo one survives multiplication by `d`. The strict gap alone
suffices; `|η| ≤ 1` is only needed if using `no_wrap_gap` to obtain it. -/
theorem reciprocal_pin : |η| ≤ 16*E*(2*M)^6 / (120*(a:ℝ)*b*c*((y:ℝ)-x)) :=
  recipCube_pin hM hx (by exact_mod_cast hxy) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) hbox (two_cubes_near (Int.castAddHom ℝ) hroot hcx hcy hsame) hgap

/-- Explicit macroscopic-shift corollary on the two full integer cubes. -/
theorem reciprocal_pin_macroscopic {B : ℝ} (hB : 0 < B) (h₁ : M/B ≤ (a:ℝ))
    (h₂ : M/B ≤ (b:ℝ)) (h₃ : M/B ≤ (c:ℝ)) (h₄ : M/B ≤ (y:ℝ) - x) :
    |η| ≤ (128/15)*E*B^4*M^2 :=
  macroscopic_of_pin hM hB (hroot x hcx.1).nonneg h₁ h₂ h₃ h₄
    (reciprocal_pin hM hx hxy ha hb hc hbox hroot hcx hcy hsame hgap)

end IntegerRoots

/-- Natural-root interface for a stripped phase with a natural multiplier.
The lower bounds on the four *real* lengths imply all required strict
positivities and do not involve natural division or truncated subtraction. -/
theorem reciprocal_pin_macroscopic_nat {T : Set ℕ} {U : ℕ → ℝ} {d x y a b c : ℕ}
    {M B η E : ℝ} (hM : 0 < M) (hB : 0 < B) (hx : M ≤ (x:ℝ))
    (hbox : (y:ℝ)+a+b+c ≤ 2*M) (h₁ : M/B ≤ (a:ℝ)) (h₂ : M/B ≤ (b:ℝ))
    (h₃ : M/B ≤ (c:ℝ)) (h₄ : M/B ≤ (y:ℝ)-x)
    (hroot : ∀ n ∈ T, NearInt ((d:ℝ)*U n - η / (n:ℝ)^2) E)
    (hcx : FullCube T x a b c) (hcy : FullCube T y a b c)
    (hsame : NearInt (thirdDiff U y a b c - thirdDiff U x a b c) 0)
    (hgap : |η| * (16/M^2) + 16*E < 1) : |η| ≤ (128/15)*E*B^4*M^2 := by
  have hp := div_pos hM hB
  apply macroscopic_of_pin hM hB (hroot x hcx.1).nonneg h₁ h₂ h₃ h₄
  apply recipCube_pin hM hx (sub_pos.mp (hp.trans_le h₄)) (hp.trans_le h₁) (hp.trans_le h₂)
    (hp.trans_le h₃) hbox _ hgap
  apply two_cubes_near (Nat.castAddMonoidHom ℝ) (d := (d:ℤ)) _ hcx hcy hsame
  simpa only [Int.cast_natCast, Nat.coe_castAddMonoidHom] using hroot

/-- Transfer the real numerator pin back to *each* root. This reuses the
original witness; in particular the new radius has no additive rounding term. -/
theorem nearInt_remove_recip {M C E η n u : ℝ} (hM : 0 < M) (hn : M ≤ n)
    (h : NearInt (u - η/n^2) E) (hpin : |η| ≤ C*M^2) : NearInt u (E+C) := by
  obtain ⟨k, hk⟩ := h
  have habs : |η/n^2| ≤ C := calc
    _ = |η| / n^2 := by rw [abs_div, abs_of_nonneg (sq_nonneg n)]
    _ ≤ |η| / M^2 := div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hM _)
      (pow_le_pow_left₀ hM.le hn _)
    _ ≤ C := (div_le_iff₀ (pow_pos hM _)).mpr hpin
  refine ⟨k, ?_⟩
  calc
    |u - (k:ℝ)| = |(u - η/n^2 - k) + η/n^2| := by congr 1; ring
    _ ≤ |u - η/n^2 - k| + |η/n^2| := abs_add_le ..
    _ ≤ E+C := add_le_add hk habs

/-- In §7 notation, a macroscopic pin gives an `O(B⁴ E)` error on `d U_n`
itself. For `E` proportional to `ε/M²` the same accuracy is preserved. -/
theorem nearInt_of_macroscopic {M B E η n u : ℝ} (hM : 0 < M) (hn : M ≤ n)
    (h : NearInt (u - η/n^2) E) (hpin : |η| ≤ (128/15)*E*B^4*M^2) :
    NearInt u ((1+(128/15)*B^4)*E) := by
  rw [show (1+(128/15)*B^4)*E = E+((128/15)*E*B^4) by ring]
  exact nearInt_remove_recip hM hn h hpin

end Erdos773.RecipVariation
