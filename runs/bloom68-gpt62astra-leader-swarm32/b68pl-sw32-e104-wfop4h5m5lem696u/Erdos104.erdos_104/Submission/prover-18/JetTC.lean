import Submission.JetFinal
import Submission.FunctionHeight

/-! # Jet interpolation over actual places of one-variable function fields -/

open Finset TauCeti TauCeti.AlgebraicGeometry Erdos104.FunctionHeight
open scoped WithZero
namespace Erdos104.JetInterpolation.TC
noncomputable section
variable {k F I J : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)

/-- Cast an effective natural divisor to a signed divisor. -/
def intDiv {V : Type*} (D : V →₀ ℕ) : WeilDivisor V := D.mapRange (fun a : ℕ => (a:ℤ)) (by simp)
@[simp] theorem intDiv_coeff {V : Type*} (D : V →₀ ℕ) (v : V) : (intDiv D).coeff v = (D v:ℤ) := rfl

/-- Natural version of the pole multiplicities, effective even at zero. -/
def poles (f : F) : Place k F →₀ ℕ := (poleDiv hF f).mapRange Int.toNat (by decide)
@[simp] theorem pole_coeff (f : F) (v : Place k F) : poles hF f v = (-v.ord f).toNat := by
  change ((poleDiv hF f).coeff v).toNat = _; rw [coeff_poleDiv]; omega
@[simp] theorem intDiv_poles (f : F) : intDiv (poles hF f) = poleDiv hF f := by
  ext v; change (poles hF f v : ℤ) = (poleDiv hF f).coeff v; rw [pole_coeff,coeff_poleDiv]; omega

include hF in
theorem degree_intDiv [IsAlgClosed k] (D : Place k F →₀ ℕ) : Divisor.degree (intDiv D) = mass (Place k F) D := by
  classical
  rw [Divisor.degree_apply_of_isAlgClosed hF,mass,Finsupp.liftAddHom_apply]; dsimp only [Finsupp.sum,AddMonoidHom.id_apply]
  have hs : (intDiv D).support=D.support := Finsupp.support_mapRange_of_injective _ _ Nat.cast_injective
  rw [hs]; push_cast; rfl

theorem mass_poles [IsAlgClosed k] (f : F) : (mass (Place k F) (poles hF f) : ℤ) = height hF f := by
  rw [← degree_intDiv hF,intDiv_poles,height]

variable [IsAlgClosed k]
/-- Rational residue-field identification via the genuine map on constants. -/
def constants (v : Place k F) : k ≃ₐ[k] v.ResidueField := by
  let := v.finiteDimensional_residueField hF
  exact AlgEquiv.ofBijective (Algebra.ofId k v.ResidueField) IsAlgClosed.algebraMap_bijective_of_isIntegral

def reduce (v : Place k F) : v.integers →+* k := (constants hF v).symm.toRingHom.comp (IsLocalRing.residue _)
@[simp] theorem reduce_constant (v : Place k F) (a : k) : reduce hF v (algebraMap k v.integers a) = a := by
  change (constants hF v).symm ((algebraMap v.integers v.ResidueField) ((algebraMap k v.integers) a)) = a
  rw [← IsScalarTower.algebraMap_apply]; exact (constants hF v).symm_apply_apply _
theorem reduce_zero_iff (v : Place k F) (z : v.integers) : reduce hF v z = 0 ↔ v.valuation (z:F) < 1 := by
  rw [← v.residue_eq_zero_iff_valuation_lt_one]; change (constants hF v).symm _ = 0 ↔ _; simp

def residue (v : Place k F) (f : F) : k := by
  classical
  exact if h : f ∈ v.integers then reduce hF v ⟨f,h⟩ else 0

theorem residue_of_mem (v : Place k F) {f : F} (hf : f ∈ v.integers) : residue hF v f = reduce hF v ⟨f,hf⟩ := by
  simp [residue,hf]

omit [IsAlgClosed k] in
private theorem pole_int (v : Place k F) (f : F) : poles hF f v = 0 ↔ f ∈ v.integers := by
  rw [pole_coeff,v.mem_integers_iff_ord_nonneg]; omega

/-- Product-formula and residue data over all points of this concrete curve. -/
def system : PoleResidues k F (Place k F) where
  pole := poles hF
  residue := residue hF
  zero_pole := by ext v; simp
  one_pole := by ext v; simp
  add_pole := by
    intro f g v; rw [pole_coeff,pole_coeff,pole_coeff]; by_cases h : f+g=0
    · simp [h]
    · have := v.min_ord_le_ord_add h; omega
  mul_pole := by
    intro f g v; change poles hF (f*g) v ≤ poles hF f v+poles hF g v
    have hm := WeilDivisor.coeff_le_coeff (poleDiv_mul_le hF f g) v
    simp only [pole_coeff,coeff_poleDiv,WeilDivisor.coeff_add] at *; omega
  smul_pole := by
    intro c f v; rw [Algebra.smul_def,pole_coeff,pole_coeff]; rcases eq_or_ne c 0 with rfl|hc
    · simp
    rcases eq_or_ne f 0 with rfl|hf
    · simp
    rw [v.ord_mul ((map_ne_zero (algebraMap k F)).mpr hc) hf,v.ord_algebraMap,zero_add]
  res_add := by
    intro v f g hf hg; have h := (pole_int hF v f).1 hf; have h' := (pole_int hF v g).1 hg
    rw [residue_of_mem _ _ h,residue_of_mem _ _ h',residue_of_mem _ _ (add_mem h h')]
    exact map_add _ (⟨f,h⟩ : v.integers) ⟨g,h'⟩
  res_smul := by
    intro c v f hf; have h := (pole_int hF v f).1 hf
    rw [Algebra.smul_def,residue_of_mem _ _ h,residue_of_mem _ _ (mul_mem (v.algebraMap_mem_integers c) h)]
    have hh := map_mul (reduce hF v) (algebraMap k v.integers c) (⟨f,h⟩:v.integers)
    rw [reduce_constant] at hh; exact hh
  zeros := by
    intro f T hf hT
    have hh := sum_order_le hF f T (fun _ => 1) fun v hv => by
      obtain ⟨h,h'⟩ := hT v hv; have hr := (pole_int hF v f).1 h
      rw [residue_of_mem hF v hr,reduce_zero_iff] at h'
      exact (v.valuation_lt_one_iff_ord_pos hf).mp h'
    simp only [Nat.cast_one,sum_const,nsmul_eq_mul,mul_one,← mass_poles] at hh; exact_mod_cast hh

/-- All discrete valuations and their multiplicity budgets. -/
def places : PlaceSystem (system hF) where
  val := Place.valuation
  zdiv := fun f => poles hF f⁻¹
  le_pole := by
    intro v f; change v.valuation f ≤ WithZero.exp (poles hF f v:ℤ); rw [pole_coeff]; rcases eq_or_ne f 0 with rfl|hf
    · simp
    rw [v.valuation_eq_exp_neg_ord hf,WithZero.exp_le_exp]; omega
  order_le := by
    intro v f h hf hv; change v.valuation f ≤ WithZero.exp (-h) at hv
    rw [v.valuation_eq_exp_neg_ord hf,WithZero.exp_le_exp] at hv
    rw [pole_coeff,v.ord_inv,neg_neg]; omega
  mass_zdiv := by
    intro f; change mass _ (poles hF f⁻¹) ≤ mass _ (poles hF f); exact_mod_cast (mass_poles hF f⁻¹).trans_le ((height_inv hF f).le.trans (mass_poles hF f).symm.le)

/-- Integral local rings and actual reduction. -/
def rings : ResidueRings (system hF) where
  ring := fun v => v.integers.toSubring
  mem_iff := fun v f => (pole_int hF v f).symm
  reduce := reduce hF
  eval_reduce := fun v z => residue_of_mem hF v z.2

theorem compatible : Compatible (places hF) (rings hF) :=
  ⟨fun v _ => v.mem_integers_iff,fun v z => reduce_zero_iff hF v z⟩

/-- The natural bounded-pole spaces are literally the usual spaces of sections. -/
theorem bounded_eq (D : Place k F →₀ ℕ) : (system hF).bounded D=riemannRochSpace (intDiv D) := by
  ext f
  rw [mem_RR_iff hF (show 0 ≤ intDiv D from WeilDivisor.le_iff.mpr fun v => by simp)]
  change poles hF f ≤ D ↔ poleDiv hF f ≤ intDiv D
  rw [← intDiv_poles, WeilDivisor.le_iff]; exact forall_congr' fun v => by simp only [intDiv_coeff]; exact_mod_cast Iff.rfl

/-- Reservoir at one place of degree one, with base cost the intrinsic genus. -/
theorem bank_at (v : Place k F) :
    let T : Place k F →₀ ℕ := Finsupp.single v 1
    mass _ T=1 ∧ mass _ (genus k F • T)=genus k F ∧
    ∀ l : ℕ, mass _ T*(l+1) ≤ Module.finrank k ((system hF).bounded (genus k F • T + l • T)) := by
  intro T
  have hT : mass _ T=1 := by simp [T,mass]
  refine ⟨hT,by simp [map_nsmul,hT],fun l => ?_⟩
  rw [bounded_eq,hT,one_mul]
  have hh := Divisor.degree_add_one_sub_genus_le_dim hF (intDiv (genus k F • T+l•T))
  rw [degree_intDiv hF,map_add,map_nsmul,map_nsmul,hT] at hh
  change _ ≤ (Module.finrank k (riemannRochSpace (intDiv (genus k F • T+l•T))) : ℤ) at hh
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one,Nat.cast_add] at hh; omega

include hF in
omit [IsAlgClosed k] in
/-- Infinitely many distinct places, by separating the translated fibers of one
transcendental function. -/
theorem infinite_places [Infinite k] : Infinite (Place k F) := by
  classical
  obtain ⟨x,hx⟩ := hF.exists_transcendental
  have ht (a:k) : Transcendental k (x-algebraMap k F a) := fun h => hx <| by simpa only [sub_add_cancel] using h.add (isAlgebraic_algebraMap a)
  choose v hv using fun a : k => Place.exists_ord_pos hF (ht a)
  refine Infinite.of_injective v fun a b hab => ?_
  by_contra hn
  have h₁ := hv a; have h₂ := hv b; rw [← hab] at h₂
  have hz (a : k) : x-algebraMap k F a ≠ 0 := fun he => ht a (he ▸ isAlgebraic_zero)
  have hsub := (v a).valuation.map_sub (x-algebraMap k F b) (x-algebraMap k F a)
  have hlt := hsub.trans_lt (max_lt ((v a).valuation_lt_one_iff_ord_pos (hz b) |>.mpr h₂) ((v a).valuation_lt_one_iff_ord_pos (hz a) |>.mpr h₁))
  rw [show x-algebraMap k F b-(x-algebraMap k F a)=algebraMap k F (a-b) by rw [map_sub]; ring,
      (v a).isTrivialOn.eq_one (a-b) (sub_ne_zero.mpr hn)] at hlt
  exact (lt_irrefl _) hlt

end
end Erdos104.JetInterpolation.TC
