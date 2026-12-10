import Submission.RRSwitch16
import Mathlib

/-! RRBlocks16. -/


namespace Erdos101.RRBlocks16

open TauCeti TauCeti.AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

noncomputable def poleDiv (hF : IsFunctionField k F) (f : F) : Divisor k F := by
  classical
  exact if h : f = 0 then 0 else Divisor.poles hF (Units.mk0 f h)

noncomputable def height (hF : IsFunctionField k F) (f : F) : ℕ :=
  (Divisor.degree (poleDiv hF f)).toNat

@[simp] theorem poleDiv_zero (hF : IsFunctionField k F) : poleDiv hF 0 = 0 := by simp [poleDiv]

@[simp] theorem poleDiv_unit (hF : IsFunctionField k F) (a : Fˣ) : poleDiv hF a = Divisor.poles hF a := by
  simp [poleDiv, Units.ne_zero]

theorem poleDiv_nonneg (hF : IsFunctionField k F) (f : F) : 0 ≤ poleDiv hF f := by
  classical
  by_cases h : f = 0
  · simp [h]
  · simpa [poleDiv, h] using WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF (Units.mk0 f h))

@[simp] theorem int_height (hF : IsFunctionField k F) (f : F) :
    (height hF f : ℤ) = Divisor.degree (poleDiv hF f) :=
  Int.toNat_of_nonneg (Divisor.degree_nonneg (poleDiv_nonneg hF f))

theorem poleDiv_le_iff_mem (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D) (f : F) :
    poleDiv hF f ≤ D ↔ f ∈ riemannRochSpace D := by
  classical
  by_cases hf : f = 0
  · simp [hf, hD]
  · let q := Units.mk0 f hf
    change poleDiv hF (q : F) ≤ D ↔ (q : F) ∈ _
    rw [poleDiv_unit, mem_riemannRochSpace_units_iff hF]
    change (Divisor.principal hF q)⁻ ≤ D ↔ 0 ≤ Divisor.principal hF q + D
    rw [negPart_def, sup_le_iff, and_iff_left hD, neg_le_iff_add_nonneg, add_comm D]

theorem mul_mem_rr_add {D E : Divisor k F} {f g : F} (hf : f ∈ riemannRochSpace D)
    (hg : g ∈ riemannRochSpace E) : f*g ∈ riemannRochSpace (D + E) := by
  intro P
  rw [map_mul, WeilDivisor.coeff_add, WithZero.exp_add]
  exact mul_le_mul' (hf P) (hg P)

@[simp] theorem height_zero (hF : IsFunctionField k F) : height hF 0 = 0 := by simp [height]

@[simp] theorem height_one (hF : IsFunctionField k F) : height hF 1 = 0 := by
  change height hF ((1 : Fˣ) : F) = 0
  have : (height hF ((1 : Fˣ) : F) : ℤ) = 0 := by
    rw [int_height, poleDiv_unit]
    simp [Divisor.poles]
  exact_mod_cast this

theorem height_algebraMap (hF : IsFunctionField k F) (x : k) : height hF (algebraMap k F x) = 0 := by
  have hmem : algebraMap k F x ∈ riemannRochSpace (0 : Divisor k F) := by
    by_cases hx : x = 0
    · simp [hx]
    · intro P; simp [P.isTrivialOn.eq_one x hx]
  have hz := (poleDiv_le_iff_mem hF (le_refl 0) _).mpr hmem
  have hp := le_antisymm hz (poleDiv_nonneg hF _)
  simp [height, hp]

theorem height_add (hF : IsFunctionField k F) (x y : F) :
    height hF (x+y) ≤ height hF x + height hF y := by
  have hx := poleDiv_nonneg hF x
  have hy := poleDiv_nonneg hF y
  have hm (z : F) := (poleDiv_le_iff_mem hF (poleDiv_nonneg hF z) z).mp le_rfl
  have hx' := riemannRochSpace_mono (le_add_of_nonneg_right hy : poleDiv hF x ≤ _) (hm x)
  have hy' := riemannRochSpace_mono (le_add_of_nonneg_left hx : poleDiv hF y ≤ _) (hm y)
  have h := (poleDiv_le_iff_mem hF (add_nonneg hx hy) (x+y)).mpr ((riemannRochSpace _).add_mem hx' hy')
  have hh := Divisor.degree_le_of_le h
  rw [map_add, ← int_height, ← int_height, ← int_height] at hh
  exact_mod_cast hh

theorem height_mul (hF : IsFunctionField k F) (x y : F) :
    height hF (x*y) ≤ height hF x + height hF y := by
  have hm (z : F) := (poleDiv_le_iff_mem hF (poleDiv_nonneg hF z) z).mp le_rfl
  have h := (poleDiv_le_iff_mem hF (add_nonneg (poleDiv_nonneg hF x) (poleDiv_nonneg hF y)) (x*y)).mpr
    (mul_mem_rr_add (hm x) (hm y))
  have hh := Divisor.degree_le_of_le h
  rw [map_add, ← int_height, ← int_height, ← int_height] at hh
  exact_mod_cast hh

@[simp] theorem height_inv (hF : IsFunctionField k F) (x : F) : height hF x⁻¹ = height hF x := by
  by_cases hx : x = 0
  · simp [hx]
  · let z := Units.mk0 x hx
    suffices hh : (height hF (↑(z⁻¹) : F) : ℤ) = height hF (↑z : F) by exact_mod_cast hh
    simp only [int_height, poleDiv_unit]
    rw [Divisor.poles_eq_zeros_inv, inv_inv]
    have hh := congrArg Divisor.degree (Divisor.zeros_sub_poles hF z)
    rw [map_sub, Divisor.degree_principal] at hh
    omega

theorem height_div (hF : IsFunctionField k F) (x y : F) :
    height hF (x/y) ≤ height hF x + height hF y := by simpa [div_eq_mul_inv] using height_mul hF x y⁻¹

@[simp] theorem height_neg (hF : IsFunctionField k F) (x : F) : height hF (-x) = height hF x := by
  have h₀ : height hF (-1) = 0 := by simpa using height_algebraMap hF (-1)
  have hh (z : F) := height_mul hF (-1) z
  have h₁ := hh x
  have h₂ := hh (-x)
  simp [h₀] at h₁ h₂
  omega

section Blocks

variable {V : Type*} [AddCommGroup V] [Module F V] [Module k V] [IsScalarTower k F V]

noncomputable def block (D : Divisor k F) (q : V) : Submodule k V :=
  (riemannRochSpace D).map ((LinearMap.toSpanSingleton F V q).restrictScalars k)

theorem mem_block_iff (D : Divisor k F) (q v : V) :
    v ∈ block D q ↔ ∃ x ∈ riemannRochSpace D, x • q = v := Iff.rfl

theorem block_finite (hF : IsFunctionField k F) (D : Divisor k F) (q : V) :
    FiniteDimensional k (block D q) := by
  have := finiteDimensional_riemannRochSpace hF D
  exact Module.Finite.map _ _

theorem finrank_block_le (hF : IsFunctionField k F) (D : Divisor k F) (q : V) :
    Module.finrank k (block D q) ≤ D.dim := by
  have := finiteDimensional_riemannRochSpace hF D
  exact Submodule.finrank_map_le _ _

theorem finrank_block (D : Divisor k F) {q : V} (hq : q ≠ 0) :
    Module.finrank k (block D q) = D.dim := by
  let f := (LinearMap.toSpanSingleton F V q).restrictScalars k
  have hf : Function.Injective f := by
    change Function.Injective (LinearMap.toSpanSingleton F V q)
    exact LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton F hq)
  exact (Submodule.equivMapOfInjective f hf (riemannRochSpace D)).finrank_eq.symm

theorem block_triple_le {D E : Divisor k F} {a c : F} {q : Fˣ}
    (hq : (q : F) ∈ riemannRochSpace E) (ha : (q : F) * a ∈ riemannRochSpace E)
    (hc : (q : F) * c ∈ riemannRochSpace E) {x y z : V} (hz : z = a • x + c • y) :
    block D x ⊔ block D y ⊔ block D z ≤
      block (D+E) ((q : F)⁻¹ • x) ⊔ block (D+E) ((q : F)⁻¹ • y) := by
  have single (t f : F) (h : (q : F) * t ∈ riemannRochSpace E) (hf : f ∈ riemannRochSpace D) (u : V) :
      (f*t) • u ∈ block (D+E) ((q : F)⁻¹ • u) := by
    refine (mem_block_iff _ _ _).mpr ⟨f*((q : F)*t), mul_mem_rr_add hf h, ?_⟩
    rw [smul_smul]
    have he : f * ((q : F)*t) * (q : F)⁻¹ = f*t := by field_simp
    rw [he]
  have orig (u : V) : block D u ≤ block (D+E) ((q : F)⁻¹ • u) := by
    rintro v ⟨f,hf,rfl⟩
    change f • u ∈ _
    simpa only [mul_one] using single 1 f (by simpa using hq) hf u
  apply sup_le (sup_le (le_sup_of_le_left (orig _)) (le_sup_of_le_right (orig _)))
  intro v hv
  obtain ⟨f, hf, rfl⟩ := (mem_block_iff _ _ _).mp hv
  rw [hz, smul_add, smul_smul, smul_smul]
  exact Submodule.add_mem_sup (single a f ha hf x) (single c f hc hf y)

theorem dim_onePole (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (P : Place k F) (hP : P.degree = 1) (n : ℤ) (hn : 0 ≤ n) :
    let D : Divisor k F := n • WeilDivisor.ofPoint P
    n + 1 - genus k F ≤ (D.dim : ℤ) ∧ (D.dim : ℤ) ≤ n+1 := by
  intro D
  have heff : 0 ≤ D := zsmul_nonneg (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint _)) hn
  have hd : Divisor.degree D = n := by simp [D,hP]
  exact ⟨by simpa only [hd] using Divisor.degree_add_one_sub_genus_le_dim hF D,
    by simpa only [posPart_eq_self.mpr heff,hd] using Divisor.dim_le_degree_posPart_add_one hF hex D⟩

theorem triple_spread (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (P : Place k F) (hP : P.degree = 1) (r s : ℕ)
    (hr : 9 * genus k F + 8 * s ≤ r) (a c : Fˣ)
    (ha : height hF (a : F) ≤ s) (hc : height hF (c : F) ≤ s)
    (x y z : V) (hz : z = (a : F) • x + (c : F) • y) :
    let D : Divisor k F := (r : ℤ) • WeilDivisor.ofPoint P
    2 * Module.finrank k (block D x ⊔ block D y ⊔ block D z : Submodule k V) ≤ 5 * D.dim := by
  intro D
  let u : Fin 2 → Fˣ := ![a,c]
  obtain ⟨q,hq,hu⟩ := RRSwitch16.one_pole_denominator hF P hP Finset.univ u
  let S := (genus k F : ℤ) + (height hF a + (height hF c : ℤ))
  let E : Divisor k F := S • WeilDivisor.ofPoint P
  have hq' : (q : F) ∈ riemannRochSpace E := by
    simpa [u,E,S,Fin.sum_univ_two,int_height] using hq
  have hab : (q : F) * a ∈ riemannRochSpace E := by
    simpa [u,E,S,Fin.sum_univ_two,int_height,mul_comm] using hu 0 (Finset.mem_univ _)
  have hcb : (q : F) * c ∈ riemannRochSpace E := by
    simpa [u,E,S,Fin.sum_univ_two,int_height,mul_comm] using hu 1 (Finset.mem_univ _)
  let U := block (D+E) ((q : F)⁻¹ • x)
  let W := block (D+E) ((q : F)⁻¹ • y)
  have : FiniteDimensional k U := block_finite hF _ _
  have : FiniteDimensional k W := block_finite hF _ _
  have hle : block D x ⊔ block D y ⊔ block D z ≤ U ⊔ W := block_triple_le hq' hab hcb hz
  have hdim := Submodule.finrank_mono hle
  have he := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hU : Module.finrank k U ≤ (D+E).dim := finrank_block_le hF _ _
  have hW : Module.finrank k W ≤ (D+E).dim := finrank_block_le hF _ _
  have hd : (r : ℤ) + 1 - genus k F ≤ D.dim := (dim_onePole hF hex P hP r (Int.natCast_nonneg _)).1
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hde := (dim_onePole hF hex P hP ((r : ℤ)+S) (add_nonneg (Int.natCast_nonneg _) hS)).2
  rw [add_zsmul] at hde
  change ((D+E).dim : ℤ) ≤ (r : ℤ) + S + 1 at hde
  dsimp only [S] at hde
  omega

theorem expansion_of_nondisjoint (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D)
    {ι : Type*} (A : Finset ι) (q : V) (x : ι → V)
    (h : ¬ Disjoint (block D q) (⨆ i ∈ A, block D (x i))) :
    ∃ c : ι → F, (∀ i, (height hF (c i) : ℤ) ≤ 2 * D.degree) ∧ q = ∑ i ∈ A, c i • x i := by
  classical
  rw [Submodule.disjoint_def] at h
  push Not at h
  obtain ⟨v,hv,hv',hv0⟩ := h
  obtain ⟨f,hf,rfl⟩ := (mem_block_iff ..).mp hv
  obtain ⟨μ,hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (fun i ↦ block D (x i)) _).mp hv'
  choose g hg hgv using fun i ↦ (mem_block_iff _ _ _).mp (μ i).property
  have hf0 : f ≠ 0 := fun hf' ↦ hv0 (by simp [hf'])
  have hht {z : F} (hz : z ∈ riemannRochSpace D) : (height hF z : ℤ) ≤ D.degree := by
    rw [int_height]; exact Divisor.degree_le_of_le ((poleDiv_le_iff_mem hF hD _).mpr hz)
  refine ⟨fun i ↦ g i/f, fun i ↦ ?_, ?_⟩
  · have ha := hht (hg i)
    have hb := hht hf
    have hc := height_div hF (g i) f
    change (height hF (g i / f) : ℤ) ≤ 2 * D.degree
    omega
  · calc q = f⁻¹ • f • q := (inv_smul_smul₀ hf0 _).symm
         _ = f⁻¹ • ∑ i ∈ A, (μ i : V) := by rw [hμ]
         _ = ∑ i ∈ A, (g i / f) • x i := by
           rw [Finset.smul_sum]
           exact Finset.sum_congr rfl (fun i _ ↦ by rw [← hgv i, smul_smul, div_eq_mul_inv, mul_comm])

end Blocks

end Erdos101.RRBlocks16

