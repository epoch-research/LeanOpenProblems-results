import Submission.ShadowPattern

/-! The affine chart of the binary polarity graph. All vertices are ordinary
labels, without a point/line coloring. A star projects to a line of slope
`σ b.x`. Perpendicularity of the ends of two consecutive edges supplies the
coordinate obstruction to an injective four-edge detour. -/

namespace Shadow713.HighPolarity

variable {K : Type*} [Field K]

abbrev Label (K : Type*) := K × K × K

abbrev x (a : Label K) := a.1
abbrev y (a : Label K) := a.2.1
abbrev t (a : Label K) := a.2.2
abbrev xy (a : Label K) := (x a, y a)

variable (σ : K →+* K)

/-- Affine flags, with the raw diagonal removed. -/
def host : SimpleGraph (Label K) where
  Adj a b := a ≠ b ∧ y a + t b = x a * σ (x b) ∧ t a + y b = x b * σ (x a)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (add_comm ..).trans h.2.2, (add_comm ..).trans h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

def z (a : Label K) := σ (t a) + x a * y a

/-- The alternating form in the chart `(1,x,y,z)`. -/
def Perp (a b : Label K) := z σ a - z σ b = x a * y b - x b * y a

variable {σ}

theorem perp_symm {a b : Label K} (h : Perp σ a b) : Perp σ b a := by
  unfold Perp at *; linear_combination -h

/-- The chart does not identify any two labels. -/
theorem eq_of_xyz {a b : Label K} (hx : x a = x b) (hy : y a = y b) (hz : z σ a = z σ b) : a = b := by
  apply Prod.ext hx ∘ Prod.ext hy
  apply σ.injective
  unfold z at hz
  rw [hx, hy] at hz
  exact add_right_cancel hz

/-- Projection to `xy` on the plane perpendicular to `p` is injective. -/
theorem eq_of_plane_xy {a b p : Label K} (ha : Perp σ a p) (hb : Perp σ b p)
    (hxy : xy a = xy b) : a = b := by
  have hx := congrArg Prod.fst hxy
  have hy := congrArg Prod.snd hxy
  change x a = x b at hx
  change y a = y b at hy
  apply eq_of_xyz hx hy (σ := σ)
  unfold Perp at ha hb
  rw [hx, hy] at ha
  linear_combination ha - hb

/-- A neighbor on a fixed star is uniquely determined by its first coordinate. -/
theorem eq_of_star_x {a c b : Label K} (ha : (host σ).Adj a b) (hc : (host σ).Adj c b)
    (hx : x a = x c) : a = c := by
  obtain ⟨_, h₁, h₂⟩ := ha
  rw [hx] at h₁ h₂
  exact Prod.ext hx (Prod.ext (add_right_cancel (h₁.trans hc.2.1.symm))
    (add_right_cancel (h₂.trans hc.2.2.symm)))

variable [CharP K 2] (hσ : ∀ a, σ (σ a) = a ^ 2)
include hσ

private theorem star_z {a b : Label K} (ha : (host σ).Adj a b) : z σ a = -σ (y b) - x a * t b := by
  obtain ⟨_, h₁, h₂⟩ := ha
  unfold z
  rw [eq_sub_of_add_eq h₁, eq_sub_of_add_eq h₂, map_sub, map_mul, hσ]
  linear_combination (x a ^ 2 * σ (x b)) * (CharTwo.two_eq_zero : (2 : K) = 0)

/-- Any pair with a common neighbor is perpendicular. -/
theorem common_perp {a c b : Label K} (ha : (host σ).Adj a b) (hc : (host σ).Adj c b) :
    Perp σ a c := by
  unfold Perp
  rw [star_z hσ ha, star_z hσ hc, eq_sub_of_add_eq ha.2.1, eq_sub_of_add_eq hc.2.1]
  ring

/-- An injective four-path cannot have perpendicular endpoints. Only the
within-star and between-middle distinctness conditions are needed. -/
theorem no_four_detour {a b c d e : Label K} (hab : (host σ).Adj a b) (hcb : (host σ).Adj c b)
    (hcd : (host σ).Adj c d) (hed : (host σ).Adj e d)
    (hac : a ≠ c) (hec : e ≠ c) (hbd : b ≠ d) : ¬ Perp σ a e := by
  intro hae
  have hp := common_perp hσ hab hcb
  have hq := common_perp hσ hcd hed
  have hax : x a - x c ≠ 0 := sub_ne_zero.mpr fun h ↦ hac (eq_of_star_x hab hcb h)
  have hex : x e - x c ≠ 0 := sub_ne_zero.mpr fun h ↦ hec (eq_of_star_x hed hcd h)
  unfold Perp at hp hq hae
  have harea : (x a - x c) * (y e - y c) - (x e - x c) * (y a - y c) = 0 := by
    linear_combination hp + hq - hae
  have hprod : (x a - x c) * (x e - x c) * (σ (x d) - σ (x b)) = 0 := by
    linear_combination harea - (x a - x c) * (hed.2.1 - hcd.2.1) + (x e - x c) * (hab.2.1 - hcb.2.1)
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hax hex))
  exact hbd (eq_of_star_x hcb.symm hcd.symm (σ.injective hs.symm))

end Shadow713.HighPolarity
