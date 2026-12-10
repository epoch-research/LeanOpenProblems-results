import Mathlib

/-! Exact signed CRT triangle. The edge labels use the actual integer coefficients,
including their signs. No regularity or asymptotic assumptions. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators
noncomputable section

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : a ≠ 0
  hb : b ≠ 0
  hc : c ≠ 0
  ab : a.Coprime b
  ac : a.Coprime c
  bc : b.Coprime c
  e₁ : ℤˣ
  e₂ : ℤˣ
  e₃ : ℤˣ

namespace Row
variable (R : Row)
instance : NeZero R.a := ⟨R.ha⟩
instance : NeZero R.b := ⟨R.hb⟩
instance : NeZero R.c := ⟨R.hc⟩
abbrev Q := R.a * (R.b * R.c)
abbrev s₁ := R.b * R.c
abbrev s₂ := R.a * R.c
abbrev s₃ := R.a * R.b
abbrev w₁ : ℤ := (R.e₁ : ℤ) * R.a
abbrev w₂ : ℤ := (R.e₂ : ℤ) * R.b
abbrev w₃ : ℤ := (R.e₃ : ℤ) * R.c
def form (x y z : ℤ) := R.w₁*x + R.w₂*y + R.w₃*z

private def weightedCRT {p q d : ℕ} (hpq : p.Coprime q) (hd : d.Coprime (p*q))
    (e : ℤˣ) : ZMod (p*q) ≃ ZMod p × ZMod q :=
  let h := (e.isUnit.map (Int.castRingHom (ZMod (p*q)))).mul ((ZMod.isUnit_iff_coprime d _).2 hd)
  h.unit.mulLeft.trans (ZMod.chineseRemainder hpq).toEquiv

private lemma weightedCRT_int {p q d : ℕ} (hpq : p.Coprime q) (hd : d.Coprime (p*q))
    (e : ℤˣ) (x : ℤ) : weightedCRT hpq hd e x =
    (↑((e : ℤ)*d*x : ℤ), ↑((e : ℤ)*d*x : ℤ)) := by
  simp only [weightedCRT, Equiv.trans_apply, Units.mulLeft_apply]
  rw [IsUnit.unit_spec]
  calc
    _ = (ZMod.chineseRemainder hpq) (↑((e:ℤ)*d*x) : ZMod (p*q)) := by push_cast; rfl
    _ = ↑((e:ℤ)*d*x) := map_intCast ..
    _ = _ := by ext <;> simp

def edge₁ := weightedCRT R.bc (R.ab.mul_right R.ac) R.e₁
def edge₂ := (weightedCRT R.ac (R.ab.symm.mul_right R.bc) R.e₂).trans
  ((Equiv.refl _).prodCongr (Equiv.neg _))
def edge₃ := (weightedCRT R.ab (R.ac.symm.mul_right R.bc.symm) R.e₃).trans
  ((Equiv.neg _).prodCongr (Equiv.neg _))

abbrev Box := ZMod R.s₁ × ZMod R.s₂ × ZMod R.s₃
abbrev Labels := ZMod R.a × ZMod R.b × ZMod R.c

def On (r : R.Box) : Prop :=
  (R.edge₂ r.2.1).1 = (R.edge₃ r.2.2).1 ∧
  (R.edge₁ r.1).1 = (R.edge₃ r.2.2).2 ∧ (R.edge₁ r.1).2 = (R.edge₂ r.2.1).2
instance (r : R.Box) : Decidable (R.On r) := by unfold On; infer_instance

lemma dvd_Q_iff (k : ℤ) : (R.Q:ℤ) ∣ k ↔ (R.a:ℤ) ∣ k ∧ (R.b:ℤ) ∣ k ∧ (R.c:ℤ) ∣ k := by
  push_cast
  constructor
  · intro h
    exact ⟨(dvd_mul_right ..).trans h, (dvd_mul_right ..).trans ((dvd_mul_left ..).trans h),
      (dvd_mul_left ..).trans ((dvd_mul_left ..).trans h)⟩
  · rintro ⟨ha,hb,hc⟩
    have h := ((R.ab.mul_right R.ac).isCoprime).mul_dvd ha (by exact_mod_cast R.bc.isCoprime.mul_dvd hb hc)
    exact_mod_cast h

/-- Membership tested on *any* integer representatives, not merely the least residues. -/
@[simp] theorem on_intCast (x y z : ℤ) : R.On (x,y,z) ↔ (R.Q:ℤ) ∣ R.form x y z := by
  rw [R.dvd_Q_iff]
  simp only [On, edge₁, edge₂, edge₃, Equiv.trans_apply, weightedCRT_int,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.neg_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    form, w₁, w₂, w₃, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, zero_mul, zero_add, add_zero, eq_neg_iff_add_eq_zero]

abbrev Kernel := {r : R.Box // R.On r}
/-- The inverse reads the three shared labels. Each individual coordinate of the forward
map is a bijective function of *two* labels. -/
def parametrization : R.Labels ≃ R.Kernel where
  toFun := fun ⟨i,j,k⟩ => ⟨(R.edge₁.symm (j,k), R.edge₂.symm (i,k), R.edge₃.symm (i,j)),
    by simp [On]⟩
  invFun := fun r => ((R.edge₂ r.1.2.1).1, (R.edge₁ r.1.1).1, (R.edge₁ r.1.1).2)
  left_inv := by rintro ⟨i,j,k⟩; simp
  right_inv := by
    rintro ⟨⟨x,y,z⟩, ⟨ha,hb,hc⟩⟩
    apply Subtype.ext
    simp only at ha hb hc ⊢
    congr 1
    · exact R.edge₁.symm_apply_apply x
    · apply Prod.ext
      · rw [hc]; exact R.edge₂.symm_apply_apply y
      · rw [ha, hb]; exact R.edge₃.symm_apply_apply z

@[simp] theorem card_kernel : Fintype.card R.Kernel = R.Q := by
  rw [← Fintype.card_congr R.parametrization]; simp [Labels,Q]

/-- Normalized triangle average. -/
def triangle (A : ZMod R.s₁ → ℂ) (B : ZMod R.s₂ → ℂ) (C : ZMod R.s₃ → ℂ) : ℂ :=
  𝔼 r : R.Kernel, A r.val.1 * B r.val.2.1 * C r.val.2.2

lemma triangle_labels (A : ZMod R.s₁ → ℂ) (B : ZMod R.s₂ → ℂ) (C : ZMod R.s₃ → ℂ) :
    R.triangle A B C = 𝔼 i : R.Labels, A (R.edge₁.symm (i.2.1,i.2.2)) *
      B (R.edge₂.symm (i.1,i.2.2)) * C (R.edge₃.symm (i.1,i.2.1)) :=
  (Fintype.expect_equiv R.parametrization _ _ fun _ => rfl).symm

end Row
end
end Erdos773.TriCRT
