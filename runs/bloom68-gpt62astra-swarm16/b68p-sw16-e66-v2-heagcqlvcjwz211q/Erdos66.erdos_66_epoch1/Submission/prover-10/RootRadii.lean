import Submission.RootOrder

/-! # Fixed integral radii for parabolic chart pairs

At a fixed sum of labels the normalized abscissas occur in symmetric pairs
on a common affine line. We only need two classes of chart pairs: equal or
opposite quadratic characters. The radii in each class are reductions of a
fixed list of elements of a number-field order. This list does not depend on
the prime at which the prescribed characters are realized.
-/

namespace Erdos66.RootOrder

open Module Finset

variable {ι : Type*}

/-- The rational basis may have precisely the same indexing set as the order basis. -/
lemma Data.degree_eq {c : ι → ℤ} (d : Data c) : Module.finrank ℚ d.K = d.e := by
  apply le_antisymm d.degree_le
  have h : LinearIndependent ℤ (fun k : Fin d.e ↦ (d.basis k : d.K)) :=
    d.basis.linearIndependent.map' d.O.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  simpa using ((LinearIndependent.iff_fractionRing ℤ ℚ).1 h).fintype_card_le_finrank

noncomputable def Data.ratBasis {c : ι → ℤ} (d : Data c) : Basis (Fin d.e) ℚ d.K :=
  (Module.finBasis ℚ d.K).reindex (finCongr d.degree_eq)

/-- Square-class twist for a chart pair. -/
def twist (σ : ι → ℤ) (η : ℤ) (a : ι × ι) : ℤ := if σ a.1 = σ a.2 then 1 else η

def den (U σ : ι → ℤ) (η : ℤ) (a : ι × ι) : ℤ := twist σ η a * U a.1

def rad (U σ : ι → ℤ) (η : ℤ) (a : ι × ι) : ℤ := den U σ η a * U a.2

lemma rad_isSquare {p : ℕ} [Fact p.Prime] (U σ : ι → ℤ) (η : ℤ)
    (hσ : ∀ i, quadraticChar (ZMod p) (U i) = σ i)
    (hη : quadraticChar (ZMod p) η = -1) (hu : ∀ i, (U i : ZMod p) ≠ 0) (a : ι × ι) :
    IsSquare (rad U σ η a : ZMod p) := by
  have he : (η : ZMod p) ≠ 0 := by intro h; simp [h] at hη
  apply (quadraticChar_one_iff_isSquare ?_).mp
  · have h1 := sq_eq_one_iff.mp (quadraticChar_sq_one (hu a.1))
    have h2 := sq_eq_one_iff.mp (quadraticChar_sq_one (hu a.2))
    rw [hσ] at h1 h2
    simp only [rad, den, Int.cast_mul, map_mul,hσ]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [twist,h1,h2,hη]
  · by_cases ht : σ a.1=σ a.2 <;> simp [rad,den,twist,ht,hu,he]

variable [Fintype ι]

/-- A single common denominator, fixed when the chart parameters are chosen. -/
def common (U σ : ι → ℤ) (η : ℤ) : ℤ := ∏ a, den U σ η a

noncomputable def mult {U σ : ι → ℤ} {η : ℤ} (d : Data (rad U σ η)) (a : ι × ι) : d.O := by
  classical
  exact ((∏ b ∈ Finset.univ.erase a, den U σ η b : ℤ) : d.O) * d.θ a

lemma common_pos {U σ : ι → ℤ} {η : ℤ} (hu : ∀ i, 0 < U i) (he : 0 < η) : 0 < common U σ η := by
  unfold common
  apply prod_pos
  intro a _
  exact mul_pos (by unfold twist; split <;> first | exact he | norm_num : 0 < twist σ η a) (hu _)

lemma mult_equation {U σ : ι → ℤ} {η : ℤ} (d : Data (rad U σ η)) (a : ι × ι) :
    (den U σ η a : d.O) * (mult d a)^2 = (common U σ η : d.O)^2 * (U a.2 : d.O) := by
  classical
  let h := ∏ b ∈ Finset.univ.erase a, den U σ η b
  have : common U σ η = h*den U σ η a := (prod_erase_mul _ _ (mem_univ _)).symm
  rw [this, Int.cast_mul, show mult d a = (h:d.O)*d.θ a from rfl, mul_pow,d.square]
  simp only [rad,Int.cast_mul]
  ring

lemma red_mult_equation {U σ : ι → ℤ} {η : ℤ} (d : Data (rad U σ η))
    {F : Type*} [Field F] (ρ : d.O →+* F) (a : ι × ι) :
    (twist σ η a : F)*(U a.1 : F) * (ρ (mult d a))^2 = (common U σ η : F)^2*(U a.2:F) := by
  simpa [den] using congrArg ρ (mult_equation d a)

section Quadratic
variable {F : Type*} [Field F]

def rootAt (u v X Y x : F) : Prop := x^2/u+(X-x)^2/v=Y

lemma chart_sq {u v w X Y x : F} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : u+v=w) (hx : rootAt u v X Y x) :
    (x/u-X/w)^2 = v*(w*Y-X^2)/(u*w^2) := by
  subst w
  rw [← (show _ = Y from hx)]
  field_simp
  ring

lemma centered_root_sq {u v w X Y x h A l : F} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hh : h ≠ 0) (hs : u+v=w) (hA : l*u*A^2=h^2*v) (hx : rootAt u v X Y x) :
    ((x/u-X/w)/A)^2 = l*(w*Y-X^2)/(h^2*w^2) := by
  have hn : A ≠ 0 := by intro he; simp [he,hh,hv] at hA
  rw [div_pow,chart_sq hu hv hw hs hx]
  field_simp
  linear_combination (w*Y-X^2)*(-hA)

lemma radius_injective {u v u' v' w h l A A' : F} (hw : w ≠ 0) (hh : h ≠ 0)
    (h₁ : l*u*A^2=h^2*v) (h₂ : l*u'*A'^2=h^2*v')
    (hs : u+v=w) (hs' : u'+v'=w) (he : A = A') : u=u' := by
  subst A'
  have hc : (u-u') * w * h^2 = 0 := by
    linear_combination (u' * h₁ - u * h₂) + h^2 * (u' * hs - u * hs')
  exact sub_eq_zero.mp (((mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (pow_ne_zero 2 hh))).resolve_right hw))

/-- Reorder two distinct roots, both of which belong to the same two-point set. -/
lemma align_two {a b m q : F} (hne : a ≠ b) (ha : a=m+q ∨ a=m-q) (hb : b=m+q ∨ b=m-q) :
    (a=m+q ∧ b=m-q) ∨ (b=m+q ∧ a=m-q) := by grind

end Quadratic

/-- At a fixed label sum and twist, every normalized root lies at `m ± A R`
for one common `R` and the fixed order coefficient `A`. -/
theorem common_mirrors {U σ : ι → ℤ} {η : ℤ} (d : Data (rad U σ η))
    {F : Type*} [Field F] (ρ : d.O →+* F) (hu : ∀ i, (U i : F) ≠ 0)
    (hh : (common U σ η : F) ≠ 0) (X Y w l : F) (hw : w ≠ 0) :
    ∃ R : F, ∀ (a : ι × ι), (U a.1 : F)+(U a.2 : F)=w → (twist σ η a : F)=l →
      ∀ x, rootAt (U a.1 : F) (U a.2) X Y x →
      x/(U a.1 : F) = X/w + (ρ (mult d a))*R ∨ x/(U a.1 : F) = X/w - (ρ (mult d a))*R := by
  classical
  let f (a : ι×ι) (x : F) := (x/(U a.1 : F)-X/w) / (ρ (mult d a))
  have hval (a : ι×ι) (ha : (U a.1 : F)+(U a.2 : F)=w) (ht : (twist σ η a : F)=l) (x : F)
      (hx : rootAt (U a.1 : F) (U a.2) X Y x) : (f a x)^2=l*(w*Y-X^2)/((common U σ η : F)^2*w^2) :=
    centered_root_sq (hu _) (hu _) hw hh ha (ht ▸ red_mult_equation d ρ a) hx
  by_cases hex : ∃ a : ι×ι, (U a.1 : F)+(U a.2 : F)=w ∧ (twist σ η a : F)=l ∧
      ∃ x, rootAt (U a.1 : F) (U a.2) X Y x
  · obtain ⟨a,ha,ht,x,hx⟩ := hex
    refine ⟨f a x, fun b hb ht' y hy ↦ ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hval b hb ht' y hy).trans (hval a ha ht x hx).symm) with eq|eq
    all_goals
      have hne : ρ (mult d b) ≠ 0 := by
        intro hz
        have hd := red_mult_equation d ρ b
        simp [hz,hh,hu] at hd
      change (y/(U b.1 : F)-X/w) / _ = _ at eq
      have eq' := (div_eq_iff hne).mp eq
    · left; linear_combination eq'
    · right; linear_combination eq'
  · exact ⟨0, fun a ha ht x hx ↦ (hex ⟨a,ha,ht,x,hx⟩).elim⟩

end Erdos66.RootOrder
