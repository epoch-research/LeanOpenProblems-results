import Submission.Proof.FollowLocalBar

/-!
# One site bit, and the opposite-pair bill at a clean follow

`p,q,r` are functions/positions and `h` is the very same site on the three bars.
Both axes may be used as `x`. The reciprocal chart identity needs `h.x ≠ 0`,
but the branch decision, order dichotomy, site pole and follow bill do not.
-/

namespace Audit104.FollowLocal
open Audit104.Height
noncomputable section
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {p q r h : Point F} (P : Place k F)

/-- The two readings, already centered at the pin clock. -/
def xRead (p h : Point F) : F := h.x⁻¹ - p.x⁻¹
def yRead (p h : Point F) : F := h.y - (p.y - p.x⁻¹)

theorem xRead_eq (hp0 : p.x ≠ 0) (hh0 : h.x ≠ 0) :
    xRead p h = spoke p h / (p.x * h.x) := by unfold xRead spoke; field_simp

theorem yRead_eq (hp : Bar p h) (hp0 : p.x ≠ 0) :
    yRead p h = -h.x / (p.x * spoke p h) := by
  rw [show yRead p h = p.x⁻¹ - (p.y - h.y) by unfold yRead; ring, hp.recip]
  field_simp [hp.spoke_ne]; unfold spoke; ring

/-- `(X_h-a_p)(Y_h-b_p) = -a_p²` on the reciprocal chart. -/
theorem chart_product (hp : Bar p h) (hp0 : p.x ≠ 0) (hh0 : h.x ≠ 0) :
    xRead p h * yRead p h = -(p.x⁻¹ ^ 2) := by
  rw [xRead_eq hp0 hh0, yRead_eq hp hp0]; field_simp [hp.spoke_ne]

theorem xRead_order (hp : Bar p h) (hp0 : p.x ≠ 0) (hh0 : h.x ≠ 0) :
    P.ord (xRead p h) = P.ord (spoke p h) - P.ord p.x - P.ord h.x := by
  rw [xRead_eq hp0 hh0, P.ord_div hp.spoke_ne (mul_ne_zero hp0 hh0), P.ord_mul hp0 hh0]; ring

theorem reading_sum (hp : Bar p h) (hp0 : p.x ≠ 0) (hh0 : h.x ≠ 0) :
    P.ord (xRead p h) + P.ord (yRead p h) = -2 * P.ord p.x := by
  have hx : xRead p h ≠ 0 := by rw [xRead_eq hp0 hh0]; exact div_ne_zero hp.spoke_ne (mul_ne_zero hp0 hh0)
  have hy : yRead p h ≠ 0 := by rw [yRead_eq hp hp0]; exact div_ne_zero (neg_ne_zero.mpr hh0) (mul_ne_zero hp0 hp.spoke_ne)
  rw [← P.ord_mul hx hy, chart_product hp hp0 hh0, P.ord_neg, pow_two,
    P.ord_mul (inv_ne_zero hp0) (inv_ne_zero hp0), P.ord_inv]; ring

/-- The bit is a function of this place, pin and marked site, *not* of a side.
At `h.x = 0` and a native pole this totalized test is false. -/
def Follows (P : Place k F) (p h : Point F) : Prop := (P.pole p.x : ℤ) < P.ord (xRead p h)

private theorem sub_spoke (p h : Point F) : p.x - spoke p h = h.x := by unfold spoke; ring

/-- Exact branch classification. For the classification itself `t < d` suffices.
The stricter `2t < d` is used for the canonical half-depth cut. -/
theorem clean_split {t : ℕ} (hp : Bar p h) (hq : Bar q h) (hc : Clean P t p q)
    (ht : t < P.pole p.x) :
    (¬ Follows P p h ∧ P.ord (spoke p h) = -(P.pole p.x : ℤ) ∧
      P.ord (spoke q h) = -P.ord (p.y - q.y) ∧ P.pole h.x ≤ t) ∨
    (Follows P p h ∧ P.ord (spoke p h) = -P.ord (p.y - q.y) ∧
      P.ord (spoke q h) = -(P.pole p.x : ℤ) ∧ P.pole h.x = P.pole p.x) := by
  have ho := ord_of_pole_pos P (f := p.x) (by omega)
  have hp0 : p.x ≠ 0 := fun he ↦ by simp [he] at ht
  have hb := hc.opposite
  rcases clean_spokes P hp hq hc ht with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hvp : P.pole (spoke q h) ≤ t := by unfold Place.pole; omega
    have hs := P.pole_sub_le_max q.x (spoke q h)
    rw [sub_spoke] at hs
    have hst := hs.trans (max_le hc.quietX hvp)
    refine Or.inl ⟨?_, hu, hv, hst⟩
    unfold Follows
    rcases eq_or_ne h.x 0 with hh | hh
    · simp [xRead, hh, ho]
    · rw [xRead_order P hp hp0 hh, hu, ho]
      have := neg_pole_le_ord P h.x; omega
  · have hup : P.pole (spoke p h) ≤ t := by unfold Place.pole; omega
    have hs := pole_sub_of_lt P (hup.trans_lt ht)
    rw [sub_spoke] at hs
    have hh0 : h.x ≠ 0 := fun he ↦ by simp [he] at hs; omega
    have hho := ord_of_pole_pos P (f := h.x) (by omega)
    refine Or.inr ⟨?_, hu, hv, hs⟩
    unfold Follows
    rw [xRead_order P hp hp0 hh0, hu, hho, ho, hs]; omega

theorem follow_orders {t : ℕ} (hp : Bar p h) (hq : Bar q h) (hc : Clean P t p q)
    (ht : t < P.pole p.x) (hf : Follows P p h) :
    P.ord (spoke p h) = -P.ord (p.y - q.y) ∧ P.ord (spoke q h) = -(P.pole p.x : ℤ) ∧
    P.pole h.x = P.pole p.x := by
  rcases clean_split P hp hq hc ht with hs | hs
  · exact (hs.1 hf).elim
  · exact hs.2

theorem stay_orders {t : ℕ} (hp : Bar p h) (hq : Bar q h) (hc : Clean P t p q)
    (ht : t < P.pole p.x) (hf : ¬ Follows P p h) :
    P.ord (spoke p h) = -(P.pole p.x : ℤ) ∧ P.ord (spoke q h) = -P.ord (p.y - q.y) ∧
    P.pole h.x ≤ t := by
  rcases clean_split P hp hq hc ht with hs | hs
  · exact hs.2
  · exact (hf hs.1).elim

/-- Exact high/low readings in the follow branch (site nonzero is automatic). -/
theorem follow_readings {t : ℕ} (hp : Bar p h) (hq : Bar q h) (hc : Clean P t p q)
    (ht : t < P.pole p.x) (hf : Follows P p h) :
    P.ord (xRead p h) = 2 * (P.pole p.x : ℤ) - P.ord (p.y - q.y) ∧
    P.ord (yRead p h) = P.ord (p.y - q.y) := by
  obtain ⟨hu, _, hs⟩ := follow_orders P hp hq hc ht hf
  have hp0 : p.x ≠ 0 := fun he ↦ by simp [he] at ht
  have hh0 : h.x ≠ 0 := fun he ↦ by simp [he] at hs; omega
  have ho := ord_of_pole_pos P (f := p.x) (by omega)
  have hho := ord_of_pole_pos P (f := h.x) (by omega)
  have hx := xRead_order P hp hp0 hh0
  have hy := reading_sum P hp hp0 hh0
  omega

/-- In the stay branch the inverse-site chart test requires a genuine chart.
When `h.x = 0`, `clean_split` still applies; neither totalized chart order is
silently used as an order of vanishing. -/
theorem stay_readings {t : ℕ} (hp : Bar p h) (hq : Bar q h) (hc : Clean P t p q)
    (ht : t < P.pole p.x) (hf : ¬ Follows P p h) (hh0 : h.x ≠ 0) :
    P.ord (xRead p h) ≤ (t : ℤ) ∧ 2 * (P.pole p.x : ℤ) - t ≤ P.ord (yRead p h) := by
  obtain ⟨hu, _, hs⟩ := stay_orders P hp hq hc ht hf
  have hp0 : p.x ≠ 0 := fun he ↦ by simp [he] at ht
  have ho := ord_of_pole_pos P (f := p.x) (by omega)
  have hx := xRead_order P hp hp0 hh0
  have hy := reading_sum P hp hp0 hh0
  have := neg_pole_le_ord P h.x
  omega

/-- The unique minority in the strict half-depth cut, simultaneously for the
*two* clean physical partners. Doubling avoids rounding even at depth one. -/
theorem common_cut {t : ℕ} (hp : Bar p h) (hq : Bar q h) (hr : Bar r h)
    (cq : Clean P t p q) (cr : Clean P t p r) (ht : 2*t < P.pole p.x) :
    let a := fun i ↦ 2 * P.ord (spoke i h)
    let cut := -(P.pole p.x : ℤ)
    (Follows P p h ∧ cut < a p ∧ a q < cut ∧ a r < cut) ∨
    (¬ Follows P p h ∧ a p < cut ∧ cut < a q ∧ cut < a r) := by
  dsimp only
  have hlt : t < P.pole p.x := by omega
  have := cq.opposite; have := cr.opposite
  by_cases hf : Follows P p h
  · obtain ⟨hu, hv, _⟩ := follow_orders P hp hq cq hlt hf
    obtain ⟨_, hw, _⟩ := follow_orders P hp hr cr hlt hf
    exact Or.inl ⟨hf, by omega, by omega, by omega⟩
  · obtain ⟨hu, hv, _⟩ := stay_orders P hp hq cq hlt hf
    obtain ⟨_, hw, _⟩ := stay_orders P hp hr cr hlt hf
    exact Or.inr ⟨hf, by omega, by omega, by omega⟩

/-- The ordinary (not doubled) local units consumed by pole layers and jet loss. -/
structure FollowBill (P : Place k F) (t : ℕ) (p q r h : Point F) : Prop where
  site_pole : P.pole h.x = P.pole p.x
  affine_eq : P.ord (q.y - r.y) = P.ord (q.x - r.x) + 2 * P.pole p.x
  affine_ge : 2 * (P.pole p.x : ℤ) - t ≤ P.ord (q.y - r.y)
  contact_ge : 2 * P.pole p.x - t ≤ P.contact q.y r.y
  multiple : P.pole p.x ≤ P.contact q.y r.y - 1

theorem follow_bill {t : ℕ} (hp : Bar p h) (hq : Bar q h) (hr : Bar r h)
    (cq : Clean P t p q) (cr : Clean P t p r) (ht : t < P.pole p.x)
    (hf : Follows P p h) (hqr : q.y ≠ r.y) : FollowBill P t p q r h := by
  obtain ⟨_, hv, hs⟩ := follow_orders P hp hq cq ht hf
  obtain ⟨_, hw, _⟩ := follow_orders P hp hr cr ht hf
  have hd := diff_order P hq hr ((hq.diff_ne_iff hr).mp hqr)
  have hl := neg_pole_le_ord P (q.x - r.x)
  have hm := (P.pole_sub_le_max q.x r.x).trans (max_le cq.quietX cr.quietX)
  have he := P.cast_contact hqr
  exact ⟨hs, by omega, by omega, by omega, by omega⟩

/-- Real-to-integer interface for exactly the clean tests in Branches §1, with
no additive unit per place. `a` is normally `β * ↑(P.pole p.x)`. -/
theorem clean_floor_iff {a : ℝ} (ha : 0 ≤ a) : Clean P ⌊a⌋₊ p q ↔
    (P.pole q.x : ℝ) ≤ a ∧ (P.pole q.y : ℝ) ≤ a ∧ (P.ord (p.y-q.y) : ℝ) ≤ a := by
  constructor
  · rintro ⟨hx, hy, hb⟩
    rw [Int.natCast_floor_eq_floor ha, Int.le_floor] at hb
    exact ⟨(Nat.le_floor_iff ha).mp hx, (Nat.le_floor_iff ha).mp hy, hb⟩
  · rintro ⟨hx, hy, hb⟩
    exact ⟨Nat.le_floor hx, Nat.le_floor hy, by rwa [Int.natCast_floor_eq_floor ha, Int.le_floor]⟩

theorem small_floor {β : ℝ} {d : ℕ} (hd : 0 < d) (hβ : 0 ≤ β) (hhalf : β < 1/2) :
    2 * ⌊β * (d : ℝ)⌋₊ < d := by
  have h := Nat.floor_le (mul_nonneg hβ (Nat.cast_nonneg d))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact_mod_cast (show 2 * (⌊β * (d : ℝ)⌋₊ : ℝ) < d by nlinarith [mul_lt_mul_of_pos_right hhalf hd'])

/-- Integer rounding at a positive native pole. In particular the multiple bill
is not obtained by discarding the `-1` at the smallest pole. -/
theorem pred_ge_of_contact_ge {β : ℝ} {d e : ℕ} (hd : 0 < d) (hhalf : β < 1/2)
    (he : (2-β) * (d : ℝ) ≤ e) : d ≤ e - 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hde : d < e := by
    exact_mod_cast (show (d : ℝ) < e by nlinarith [mul_lt_mul_of_pos_right hhalf hd'])
  omega

/-- In real scale, retaining the discrete `e - 1` bill even at `d = 1`. -/
theorem follow_contact_real {β : ℝ} (hβ : 0 ≤ β) (hhalf : β < 1/2) (hd : 0 < P.pole p.x)
    (hp : Bar p h) (hq : Bar q h) (hr : Bar r h)
    (cq : Clean P ⌊β * (P.pole p.x : ℝ)⌋₊ p q) (cr : Clean P ⌊β * (P.pole p.x : ℝ)⌋₊ p r)
    (hf : Follows P p h) (hqr : q.y ≠ r.y) :
    P.pole h.x = P.pole p.x ∧ (2-β) * (P.pole p.x : ℝ) ≤ P.contact q.y r.y ∧
    P.pole p.x ≤ P.contact q.y r.y - 1 := by
  have hs := small_floor hd hβ hhalf
  have bill := follow_bill P hp hq hr cq cr (by omega) hf hqr
  refine ⟨bill.site_pole, ?_, bill.multiple⟩
  have hg := bill.affine_ge
  have he := P.cast_contact hqr
  have hi : (2 * (P.pole p.x : ℤ) - ⌊β * (P.pole p.x : ℝ)⌋₊) ≤ (P.contact q.y r.y : ℤ) := by omega
  have hb : 2 * (P.pole p.x : ℝ) - ⌊β * (P.pole p.x : ℝ)⌋₊ ≤ P.contact q.y r.y := by exact_mod_cast hi
  have := Nat.floor_le (mul_nonneg hβ (Nat.cast_nonneg (P.pole p.x)))
  linarith

end
end Audit104.FollowLocal
