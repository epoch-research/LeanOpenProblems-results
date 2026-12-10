import Submission.FinalRows

/-! # Energy addresses on affine parametrizations of quantized rows -/

namespace Erdos138.Q.Shape9

open Finset
open Erdos138.Quantized

variable {I : Type*} {k R h C : ℕ}
variable {w : Fin k → I} {e : Fin k → Fin R}

/-- A common positive curvature after clearing one common affine denominator. -/
def Model {I : Type*} {k R : ℕ} (w : Fin k → I) (e : Fin k → Fin R) (h C : ℕ) : Prop :=
  ∀ i : I, ∃ A D : ℤ, ∀ t : Fin k, w t = i →
      (h : ℤ)^2 * (e t).val = A + D*t.val + (C : ℤ) * (t.val : ℤ)^2

private theorem scale_quad {F : Type*} [Field F]
    {a b c m x y : F} (hm : m ≠ 0) (he : m*y = a + b*x + c*x^2) :
    y = a/m + (b/m)*x + (c/m)*x^2 := by
  field_simp [hm]
  linear_combination he

/-- A rational quadratic in the ambient time on each fixed row. -/
theorem Model.rat (model : Model w e h C) (hh : 0 < h) (hC : 0 < C) (i : I) :
    ∃ A B D : ℚ, D ≠ 0 ∧ ∀ t : Fin k, w t = i →
      ((e t).val : ℚ) = A + B*t.val + D*(t.val : ℚ)^2 := by
  obtain ⟨A, B, hE⟩ := model i
  refine ⟨A/(h : ℚ)^2, B/(h : ℚ)^2, C/(h : ℚ)^2, ne_of_gt (by positivity), ?_⟩
  intro t ht
  apply scale_quad (ne_of_gt (by positivity : 0 < (h:ℚ)^2))
  exact_mod_cast hE t ht

/-- A quadratic over the prime field after excluding primes dividing the curvature. -/
theorem Model.zmod (model : Model w e h C) (hh : 0 < h) (hhk : h < k) {p : ℕ}
    [Fact p.Prime] (hkp : k ≤ p) (hC : ¬ p ∣ C) (i : I) :
    ∃ A B D : ZMod p, D ≠ 0 ∧ ∀ t : Fin k, w t = i →
      ((e t).val : ZMod p) = A + B*t.val + D*(t.val : ZMod p)^2 := by
  have hhn : ¬p ∣ h := fun hv ↦ (not_le.mpr (hhk.trans_le hkp)) (Nat.le_of_dvd hh hv)
  have hh' : (h : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hhn
  have hC' : (C : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hC
  obtain ⟨A, B, hE⟩ := model i
  refine ⟨A/(h : ZMod p)^2, B/(h : ZMod p)^2, C/(h : ZMod p)^2,
    div_ne_zero hC' (pow_ne_zero _ hh'), ?_⟩
  intro t ht
  apply scale_quad (pow_ne_zero 2 hh')
  simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast] using
    congrArg (fun z : ℤ ↦ (z : ZMod p)) (hE t ht)

/-- Full integer address fiber has at most two time samples. -/
theorem Model.card_int_le_two [DecidableEq I] (model : Model w e h C)
    (hh : 0 < h) (hC : 0 < C) (i : I) (z : ℕ) :
    (univ.filter (fun t : Fin k ↦ w t = i ∧ (e t).val = z)).card ≤ 2 := by
  classical
  obtain ⟨a,b,c,hc,hn⟩ := model.rat hh hC i
  let u : Fin k → ℚ := fun j ↦ j.val
  have hu : Function.Injective u := by
    intro a b hab
    change (a.val : ℚ) = (b.val : ℚ) at hab
    exact Fin.ext (by exact_mod_cast hab)
  refine (Finset.card_le_card ?_).trans (quad_fiber_card_le_two univ hu.injOn a b c hc (z : ℚ))
  intro t ht
  obtain ⟨_, ht₁, ht₂⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change a + b*t.val+c*(t.val : ℚ)^2 = (z:ℚ)
  rw [← hn t ht₁, ht₂]

/-- Full modular address fiber has at most two time samples in a good-prime row. -/
theorem Model.card_mod_le_two [DecidableEq I] (model : Model w e h C)
    (hh : 0 < h) (hhk : h < k) {p : ℕ} [Fact p.Prime] (hkp : k ≤ p)
    (hC : ¬ p ∣ C) (i : I) (z : ZMod p) :
    (univ.filter (fun t : Fin k ↦ w t = i ∧ ((e t).val : ZMod p) = z)).card ≤ 2 := by
  classical
  obtain ⟨a,b,c,hc,hn⟩ := model.zmod hh hhk hkp hC i
  refine (Finset.card_le_card ?_).trans (quad_fiber_card_le_two univ
    (fin_cast_zmod_injective hkp).injOn a b c hc z)
  intro t ht
  obtain ⟨_, ht₁, ht₂⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change a + b*t.val+c*(t.val : ZMod p)^2 = z
  rw [← hn t ht₁, ht₂]

private theorem reparam {F : Type*} [Field F] (a b c x s t : F) :
    a + b*(x+t*s) + c*(x+t*s)^2 =
    (a + b*x + c*x^2) + (b*s+2*c*x*s)*t + (c*s^2)*t^2 := by ring

/-- The ordered energy word inside any (sub)progression in a row is one
of the genuine quadratic test words. -/
theorem Model.quad_int (model : Model w e h C) (hh : 0 < h) (hC : 0 < C)
    {J x s : ℕ} (hs : 0 < s) (i : I) (u : Fin J → Fin k)
    (hu : ∀ j, w (u j) = i) (hv : ∀ j, (u j).val = x + j.val*s) :
    IsQuadWord (e ∘ u) := by
  obtain ⟨a,b,c,hc,he⟩ := model.rat hh hC i
  refine ⟨a+b*x+c*(x:ℚ)^2, b*s+2*c*x*s,c*(s:ℚ)^2,
    mul_ne_zero hc (by positivity), ?_⟩
  intro j
  change ((e (u j)).val : ℚ) = _
  rw [he _ (hu _), hv, Nat.cast_add, Nat.cast_mul]
  exact reparam _ _ _ _ _ _

/-- The modular energy word inside an individual row is quadratic in the local index. -/
theorem Model.quad_mod (model : Model w e h C) (hh : 0 < h) (hhk : h < k)
    {p : ℕ} [Fact p.Prime] (hkp : k ≤ p) (hC : ¬ p ∣ C)
    {J x s : ℕ} (hs : 0 < s) (hsk : s < k) (i : I) (u : Fin J → Fin k)
    (hu : ∀ j, w (u j) = i) (hv : ∀ j, (u j).val = x + j.val*s) :
    ∃ a b c : ZMod p, c ≠ 0 ∧ ∀j, ((e (u j)).val : ZMod p) =
        a + b*j.val + c*(j.val : ZMod p)^2 := by
  have hsn : ¬p ∣ s := fun hz ↦ (not_le.mpr (hsk.trans_le hkp)) (Nat.le_of_dvd hs hz)
  have hs' : (s : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hsn
  obtain ⟨a,b,c,hc,he⟩ := model.zmod hh hhk hkp hC i
  refine ⟨a+b*x+c*(x:ZMod p)^2, b*s+2*c*x*s,c*(s:ZMod p)^2,
    mul_ne_zero hc (pow_ne_zero _ hs'), ?_⟩
  intro j
  rw [he _ (hu _), hv, Nat.cast_add, Nat.cast_mul]
  exact reparam _ _ _ _ _ _

/-- Convert the arithmetic shape of a cell into an injective affine time parametrization.
A positive stride less than `k` can be read from two distinct samples. -/
theorem param_of_shape [DecidableEq I] (w : Fin k → I) (i : I) {x s : ℕ} (hs : 0 < s)
    (hrep : let T := univ.filter (fun t ↦ w t = i); ∀ t : Fin k, t ∈ T ↔ ∃ j < T.card, t.val = x+j*s)
    (hlt : let T := univ.filter (fun t ↦ w t = i); ∀ j < T.card, x+j*s < k) :
    let T := univ.filter (fun t ↦ w t = i)
    ∃ u : Fin T.card → Fin k, Function.Injective u ∧ (∀ j, w (u j) = i) ∧
      (∀ j, (u j).val = x+j.val*s) ∧ (2 ≤ T.card → s < k) := by
  let T := univ.filter (fun t ↦ w t = i)
  let u (j : Fin T.card) : Fin k := ⟨x+j.val*s,hlt _ j.isLt⟩
  refine ⟨u, ?_, ?_, fun _ ↦ rfl, ?_⟩
  · intro j l hj
    have hx := congrArg Fin.val hj
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel hx))
  · intro j
    exact (mem_filter.mp ((hrep (u j)).mpr ⟨j.val,j.isLt,rfl⟩)).2
  · intro h2
    have ht := hlt 1 (show 1 < T.card from h2)
    simpa using lt_of_le_of_lt (Nat.le_add_left (1*s) x) ht

/-- Transfer local sample counts back to global time-index counts on a row. -/
theorem card_of_param [DecidableEq I] {J : ℕ} (w : Fin k → I) (i : I)
    (u : Fin J → Fin k) (hinj : Function.Injective u) (hrow : ∀ j, w (u j) = i)
    (P : Fin k → Prop) [DecidablePred P] :
    (univ.filter (fun j : Fin J ↦ P (u j))).card ≤
      (univ.filter (fun t : Fin k ↦ w t = i ∧ P t)).card := by
  apply Finset.card_le_card_of_injOn u
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, hrow j, (mem_filter.mp hj).2⟩
  · exact hinj.injOn

end Erdos138.Q.Shape9
