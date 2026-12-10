import Submission.GaugeDiagram

/-!
# Pole-indicator discrepancies at a place

We use an integer order (with junk value zero at zero, as for a function-field place). On each
coordinate side of a marked split unit circle, the difference of the two binary spoke indicators
is modeled by light-layer site indicators. Discrepancies admit four explicit, countable causes.
-/

noncomputable section
namespace Erdos104.GaugeLayer
open Finset

/-- The part of the place API used below. `val 0 = 0` is a convention, not `+∞`. -/
structure Ord (F : Type*) [Field F] where
  val : F → ℤ
  zero : val 0 = 0
  neg : ∀ x, val (-x) = val x
  inv : ∀ x, val x⁻¹ = -val x
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y
  tri : ∀ {x y}, x-y ≠ 0 → min (val x) (val y) ≤ val (x-y)

namespace Ord
variable {F : Type*} [Field F] (o : Ord F)
/-- Pole multiplicity. -/
def pole (x : F) : ℕ := (-o.val x).toNat

lemma neg_pole_le (x : F) : -(o.pole x : ℤ) ≤ o.val x := by
  dsimp [pole]; omega

lemma val_eq_of_pole {x : F} {k : ℕ} (hx : k < o.pole x) : o.val x = -(o.pole x : ℤ) := by
  dsimp [pole] at *; omega

lemma pole_sub_le (x y : F) : o.pole (x-y) ≤ max (o.pole x) (o.pole y) := by
  by_cases he : x-y=0
  · simp [pole, he, o.zero]
  · have h := o.tri he
    dsimp [pole]; omega

lemma pole_neg (x : F) : o.pole (-x) = o.pole x := by simp [pole, o.neg]

lemma pole_sub_comm (x y : F) : o.pole (x-y) = o.pole (y-x) := by
  rw [← o.pole_neg (x-y), neg_sub]

lemma pole_sub_eq {x y : F} (h : o.pole y < o.pole x) : o.pole (x-y) = o.pole x := by
  have h₁ := o.pole_sub_le x y
  have h₂ := o.pole_sub_le (x-y) (-y)
  rw [o.pole_neg, sub_neg_eq_add, sub_add_cancel] at h₂
  omega

lemma small_center {x q : F} {t : ℕ} (hq : o.pole q ≤ t) :
    t < o.pole (x-q) ↔ t < o.pole x := by
  by_cases hx : t < o.pole x
  · rw [o.pole_sub_eq (by omega : o.pole q < o.pole x)]
  · have h := o.pole_sub_le x q
    omega

end Ord

namespace Diagram
variable {F I E : Type*} [Field F] (D : Diagram F I E)

lemma reciprocity (o : Ord F) (e : E) (a : Fin 3) :
    o.val (D.flip.u e a) = -o.val (D.u e a) := by
  rw [show D.flip.u e a = (D.u e a)⁻¹ from (inv_eq_of_mul_eq_one_right (D.inc e a)).symm, o.inv]

lemma coarse_agreement (o : Ord F) {e : E} {a b : Fin 3} {t : ℕ} (hab : a ≠ b)
    (ha : t < o.pole (D.u e a)) (hb : t < o.pole (D.u e b)) :
    (t : ℤ) + 1 ≤ o.val (D.w (D.site e a) - D.w (D.site e b)) := by
  have hz : D.w (D.site e a) ≠ D.w (D.site e b) := fun hh => hab (D.site_inj e (D.w_inj hh))
  have H : min (o.val (D.flip.u e a)) (o.val (D.flip.u e b)) ≤
      o.val (D.w (D.site e a)-D.w (D.site e b)) := by
    have := o.tri (x := D.w (D.site e a)-D.W e) (y := D.w (D.site e b)-D.W e)
      (by rwa [sub_sub_sub_cancel_right, sub_ne_zero])
    simpa only [flip, u, sub_sub_sub_cancel_right] using this
  rw [D.reciprocity, D.reciprocity, o.val_eq_of_pole ha, o.val_eq_of_pole hb] at H
  omega

/-- Exact improvement for two partners with shallow site poles at a heavy center. Here
`t` is a *zero-based* threshold: the whole reciprocal spoke is divisible by `π^(t+1)`. -/
lemma partner_agreement (o : Ord F) {e : E} {a b : Fin 3} {t : ℕ} (hab : a ≠ b)
    (ha : o.pole (D.z (D.site e a)) ≤ t / 2) (hb : o.pole (D.z (D.site e b)) ≤ t / 2)
    (hq : t < o.pole (D.Z e)) :
    2 * ((t / 2 + 1 : ℕ) : ℤ) ≤ o.val (D.w (D.site e a) - D.w (D.site e b)) := by
  let x := D.z (D.site e a) - D.z (D.site e b)
  let y := D.w (D.site e a) - D.w (D.site e b)
  have nx : x ≠ 0 := sub_ne_zero.mpr (fun h => hab (D.site_inj e <| D.z_inj h))
  have ny : y ≠ 0 := sub_ne_zero.mpr (fun h => hab (D.site_inj e <| D.w_inj h))
  have hxy : y * (D.u e a) * (D.u e b) = -x := by
    dsimp [u, x, y] at *
    linear_combination (D.z (D.site e b)-D.Z e) * (D.inc e a) -
      (D.z (D.site e a)-D.Z e) * (D.inc e b)
  have ha' : o.pole (D.u e a) = o.pole (D.Z e) := by
    rw [u, o.pole_sub_comm, o.pole_sub_eq (by omega)]
  have hb' : o.pole (D.u e b) = o.pole (D.Z e) := by
    rw [u, o.pole_sub_comm, o.pole_sub_eq (by omega)]
  have H := congrArg o.val hxy
  rw [o.mul (mul_ne_zero ny (D.u_ne e a)) (D.u_ne e b), o.mul ny (D.u_ne e a), o.neg,
    o.val_eq_of_pole (ha'.symm ▸ hq : t < o.pole (D.u e a)),
    o.val_eq_of_pole (hb'.symm ▸ hq : t < o.pole (D.u e b)), ha', hb'] at H
  have hup : o.pole x ≤ t/2 := (o.pole_sub_le ..).trans (max_le ha hb)
  have hlo := o.neg_pole_le x
  change _ ≤ o.val y
  omega

/-- Binary integer indicator. -/
private def bit (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

/-- A coordinate-side kernel: model a pole by a site pole in the light layers, and zero in the
macro layers. -/
def atom (o : Ord F) (t : ℕ) (light : Prop) [Decidable light] (e : E) (a : Fin 3) : ℤ :=
  bit (t < o.pole (D.u e a)) - bit (light ∧ t < o.pole (D.z (D.site e a)))

lemma atom_bounds (o : Ord F) (t : ℕ) (light : Prop) [Decidable light] (e : E) (a : Fin 3) :
    -1 ≤ D.atom o t light e a ∧ D.atom o t light e a ≤ 1 := by
  classical
  simp only [atom, bit]
  split <;> split <;> decide

lemma atom_eq (o : Ord F) (t : ℕ) (light : Prop) [Decidable light] (e : E) (a : Fin 3) :
    D.atom o t light e a =
      (if t < o.pole (D.u e a) then (1 : ℤ) else 0) -
      (if light ∧ t < o.pole (D.z (D.site e a)) then (1 : ℤ) else 0) := rfl

/-- True marks with nonidentical spoke orders at a place. -/
def Mixed (o : Ord F) (e : E) : Prop :=
  ∃ a b, o.val (D.u e a) ≠ o.val (D.u e b)

/-- A mark containing at least two sites of the broad owner pool. -/
def Multi (o : Ord F) (t : ℕ) (e : E) : Prop := ∃ a b, a ≠ b ∧
  t / 2 < o.pole (D.z (D.site e a)) ∧ t / 2 < o.pole (D.z (D.site e b))

/-- A light owner shares its own opposite-coordinate ball with both partners. -/
def Coarse (o : Ord F) (t : ℕ) (e : E) (a : Fin 3) : Prop :=
  t < o.pole (D.z (D.site e a)) ∧
  ∀ b, a ≠ b → (t : ℤ) + 1 ≤ o.val (D.w (D.site e a) - D.w (D.site e b))

/-- A private-alignment event. Both nonowners have the center's (strictly larger) spoke pole
and collide to order at least twice the half layer. -/
structure Private (o : Ord F) (t : ℕ) (e : E) (a : Fin 3) : Prop where
  owner : t < o.pole (D.z (D.site e a))
  others : ∀ b, a ≠ b → o.pole (D.z (D.site e b)) ≤ t / 2
  small : o.pole (D.u e a) ≤ t
  partner : ∀ b, a ≠ b → t < o.pole (D.u e b) ∧ o.pole (D.u e b) = o.pole (D.Z e)
  contact : ∀ b c, a ≠ b → a ≠ c → b ≠ c →
    2 * ((t / 2 + 1 : ℕ) : ℤ) ≤ o.val (D.w (D.site e b) - D.w (D.site e c))

lemma Private.mixed {o : Ord F} {t : ℕ} {e : E} {a : Fin 3} (h : D.Private o t e a) :
    D.Mixed o e := by
  obtain ⟨b,hba⟩ := exists_ne a
  exact ⟨a,b, fun he => by
    have hp := (h.partner b hba.symm).1
    have ha := h.small
    simp only [Ord.pole, he] at ha
    exact (not_lt_of_ge ha) hp⟩

/-- Exact classification of every discrepancy on a marked triple. This is per side, so macro
layers can be selected independently in the two coordinates. -/
theorem classify (o : Ord F) (t : ℕ) (light : Prop) [Decidable light] (e : E) :
    (∀ a b, D.atom o t light e a = D.atom o t light e b) ∨
    (¬ light ∧ D.Mixed o e) ∨ (light ∧ D.Multi o t e) ∨
    (light ∧ ∃ a, D.Coarse o t e a) ∨ (light ∧ ∃ a, D.Private o t e a) := by
  classical
  by_cases l : light
  swap
  · by_cases h : D.Mixed o e
    · exact Or.inr (Or.inl ⟨l,h⟩)
    · left
      intro a b
      have he : o.val (D.u e a) = o.val (D.u e b) := by_contra fun hn => h ⟨a,b,hn⟩
      simp [atom, bit, Ord.pole, he, l]
  by_cases hM : D.Multi o t e
  · exact Or.inr (Or.inr <| Or.inl ⟨l,hM⟩)
  by_cases hq : t < o.pole (D.Z e)
  swap
  · left
    have h a := o.small_center (x := D.z (D.site e a)) (le_of_not_gt hq)
    simp [atom, u, l, h, bit]
  by_cases ho : ∃ a, t < o.pole (D.z (D.site e a))
  swap
  · left
    intro a b
    have he k : ¬ t < o.pole (D.z (D.site e k)) := fun hn => ho ⟨k,hn⟩
    have hs k : t < o.pole (D.u e k) := by
      rw [u, o.pole_sub_comm, o.pole_sub_eq (lt_of_le_of_lt (le_of_not_gt (he k)) hq)]
      exact hq
    simp [atom, l, he, hs, bit]
  obtain ⟨a, ha⟩ := ho
  have hp b (hb : a ≠ b) : o.pole (D.z (D.site e b)) ≤ t / 2 := by
    by_contra! h
    exact hM ⟨a,b,hb,by omega,h⟩
  have hu b (hb : a ≠ b) : o.pole (D.u e b) = o.pole (D.Z e) := by
    rw [u, o.pole_sub_comm, o.pole_sub_eq (lt_of_le_of_lt ((hp b hb).trans (Nat.div_le_self ..)) hq)]
  by_cases hhigh : t < o.pole (D.u e a)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨l,a,ha, fun b hb =>
      D.coarse_agreement o hb hhigh (by simpa only [hu b hb] using hq)⟩
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨l,a,ha,hp,le_of_not_gt hhigh,
      fun b hb => ⟨(hu b hb).symm ▸ hq, hu b hb⟩,?_⟩
    exact fun b c hb hc hbc => D.partner_agreement o hbc (hp b hb) (hp c hc) hq

end Diagram
end Erdos104.GaugeLayer
