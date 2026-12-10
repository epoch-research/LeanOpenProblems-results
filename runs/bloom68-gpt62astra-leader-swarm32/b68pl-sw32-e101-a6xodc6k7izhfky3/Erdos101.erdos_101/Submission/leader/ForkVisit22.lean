import FormalConjecturesUtil
import Submission.TauCeti.FieldTheory.FunctionField.Place.Existence

/-! # Nonvisiting moving-point forks over a function field

When a pair of moving rays is joined through a static center that neither trajectory
visits, projecting away from the center preserves the local size of both rays at every
function-field place.  Hence two-step gain ratios with the same endpoints are constants
up to one fixed function.  If the three coordinates of the first trajectory are linearly
independent over the constants, a three-by-three determinant bounds the number of distinct
two-step gain values by three. -/

open Function Polynomial TauCeti
open scoped WithZero Polynomial

namespace Erdos101.ForkVisit22
abbrev V (k : Type*) := Fin 3 → k
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A missing static center in terms of integral homogeneous lifts. Nonzero residue of
one wedge coordinate certifies distinct projective reductions. -/
def Miss (P : Place k F) (A : V k) (u : V F) : Prop :=
  ∃ (l : F) (_ : l ≠ 0) (w : V P.integers), (∀ i, (w i : F) = l*u i) ∧ ∃ i j,
    IsLocalRing.residue P.integers (algebraMap k P.integers (A i)*w j-algebraMap k P.integers (A j)*w i) ≠ 0

private theorem homogeneous_eval {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    {p : MvPolynomial ι R} {d : ℕ} (hd : p.IsHomogeneous d) (φ : R →+* S) (c : S) (u : ι → S) :
    p.eval₂ φ (fun i => c * u i) = c^d * p.eval₂ φ u := by
  rw [MvPolynomial.eval₂_eq,MvPolynomial.eval₂_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m hm
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← hd.degree_eq_sum_deg_support hm]
  ac_rfl

private theorem eval_natural {R S T ι : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    (p : MvPolynomial ι R) (φ : R →+* S) (u : ι → S) (ψ : S →+* T) :
    ψ (p.eval₂ φ u) = p.eval₂ (ψ.comp φ) (fun i => ψ (u i)) :=
  RingHom.congr_fun (MvPolynomial.comp_eval₂Hom φ u ψ) p

/-- A homogeneous trajectory equation not vanishing at a static center gives `Miss`
at all places, regardless of degree, smoothness, or poles of the chosen coordinates. -/
theorem miss_of_equation (P : Place k F) {u : V F} {A : V k} (hu : ∃ i, u i ≠ 0)
    {p : MvPolynomial (Fin 3) k} {d : ℕ} (hd : p.IsHomogeneous d)
    (hu0 : p.eval₂ (algebraMap k F) u = 0) (ha : MvPolynomial.eval A p ≠ 0) : Miss P A u := by
  classical
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj,hv⟩ := P.exists_ne_zero_forall_div_mem_integers u hi
  let w : V P.integers := fun i => ⟨u i/u j,hv i⟩
  have hw (i) : (w i : F) = (u j)⁻¹*u i := by simp [w,div_eq_inv_mul]
  have wj : w j = 1 := Subtype.ext (by simpa [w] using div_self hj)
  refine ⟨(u j)⁻¹, inv_ne_zero hj, w, hw, ?_⟩
  let res := IsLocalRing.residue P.integers
  let e := res.comp (algebraMap k P.integers)
  have hφ : P.integers.subtype.comp (algebraMap k P.integers) = algebraMap k F := by
    ext x; exact P.coe_algebraMap_constants x
  have hw0 : p.eval₂ (algebraMap k P.integers) w = 0 := by
    apply P.integers.subtype_injective
    rw [map_zero,eval_natural,hφ]
    change p.eval₂ (algebraMap k F) (fun i => (w i : F)) = 0
    simp_rw [hw]; rw [homogeneous_eval hd,hu0,mul_zero]
  have hres : p.eval₂ e (fun i => res (w i)) = 0 := by rw [← eval_natural,hw0,map_zero]
  by_contra! hz
  have hA (i) : e (A i) = e (A j) * res (w i) := by
    have H := hz i j
    simpa only [e,res,RingHom.comp_apply,wj,mul_one,map_sub,map_mul,sub_eq_zero] using H
  apply ha
  apply e.injective
  rw [map_zero,← MvPolynomial.eval₂_id,eval_natural,RingHom.comp_id]
  rw [show (fun i => e (A i)) = (fun i => e (A j) * res (w i)) from funext hA,
    homogeneous_eval hd,hres,mul_zero]

noncomputable def box (P : Place k F) (u : V F) : ℤᵐ⁰ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => P.valuation (u i))

def wedge (A : V k) (u : V F) (i j : Fin 3) : F :=
  algebraMap k F (A i)*u j - algebraMap k F (A j)*u i

private theorem le_box (P : Place k F) (u : V F) (i : Fin 3) : P.valuation (u i) ≤ box P u :=
  Finset.le_sup' (fun j => P.valuation (u j)) (Finset.mem_univ i)

private theorem wedge_le (P : Place k F) (A : V k) (u : V F) (i j : Fin 3) :
    P.valuation (wedge A u i j) ≤ box P u := by
  apply P.valuation.map_sub_le
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (Valuation.IsTrivialOn.valuation_algebraMap_le_one P.valuation (A i))).trans (le_box P u j)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (Valuation.IsTrivialOn.valuation_algebraMap_le_one P.valuation (A j))).trans (le_box P u i)

/-- Some projected coordinate of a nonvisited ray has the full local size. -/
theorem Miss.exists_max {P : Place k F} {A : V k} {u : V F} (h : Miss P A u) :
    ∃ i j, P.valuation (wedge A u i j) = box P u := by
  obtain ⟨l,hl,w,he,i,j,hr⟩ := h
  let b : P.integers := algebraMap k P.integers (A i)*w j-algebraMap k P.integers (A j)*w i
  have heq : (b : F) = l*wedge A u i j := by
    simp [b,wedge,he]; ring
  have hb : P.valuation (b : F) = 1 := le_antisymm (P.mem_integers_iff.mp b.2)
    (not_lt.mp (fun hlt => hr (P.residue_eq_zero_iff_valuation_lt_one.mpr hlt)))
  rw [heq,map_mul] at hb
  obtain ⟨r,-,br⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => P.valuation (u i))
  have hle : P.valuation l * box P u ≤ 1 := by
    change P.valuation l * Finset.univ.sup' _ _ ≤ 1
    rw [br,← map_mul,← he]; exact P.mem_integers_iff.mp (w r).2
  refine ⟨i,j,le_antisymm (wedge_le P A u i j) ?_⟩
  rw [← hb] at hle
  exact le_of_mul_le_mul_left hle (by simpa [pos_iff_ne_zero] using hl)

private theorem wedge_transfer (u v : V F) (A : V k) (g b : F)
    (h : ∀ i, u i - g*v i = b*algebraMap k F (A i)) (i j : Fin 3) :
    wedge A u i j = g*wedge A v i j := by
  dsimp [wedge]; linear_combination algebraMap k F (A i) * h j - algebraMap k F (A j) * h i

/-- Local valuation comparison for the gain of a static secant. -/
theorem gain_size (P : Place k F) {u v : V F} {A : V k} {g b : F}
    (h : ∀ i, u i - g*v i = b*algebraMap k F (A i)) (hu : Miss P A u) (hv : Miss P A v) :
    box P u = P.valuation g * box P v := by
  have W (i j) : P.valuation (wedge A u i j) = P.valuation g * P.valuation (wedge A v i j) := by
    rw [wedge_transfer _ _ _ _ _ h, map_mul]
  apply le_antisymm
  · obtain ⟨i,j,hi⟩ := hu.exists_max
    rw [← hi,W]; gcongr; apply wedge_le
  · obtain ⟨i,j,hi⟩ := hv.exists_max
    rw [← hi,← W]; apply wedge_le

/-- A path with two nonvisiting edges through constant projective pivots. -/
structure Fork (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F] (u w : V F) where
  v : V F
  A : V k
  B : V k
  g : Fˣ
  h : Fˣ
  α : F
  β : F
  first : ∀ i, u i - (g : F)*v i = α*algebraMap k F (A i)
  second : ∀ i, v i - (h : F)*w i = β*algebraMap k F (B i)
  missed : ∀ P : Place k F, Miss P A u ∧ Miss P A v ∧ Miss P B v ∧ Miss P B w

namespace Fork
variable {u w : V F}

def gain (s : Fork k u w) : F := (s.g : F)*s.h
@[simp] theorem gain_ne (s : Fork k u w) : s.gain ≠ 0 := mul_ne_zero s.g.ne_zero s.h.ne_zero

theorem norm_gain (s : Fork k u w) (P : Place k F) : box P u = P.valuation s.gain * box P w := by
  obtain ⟨ha,hb,hc,hd⟩ := s.missed P
  rw [gain_size P s.first ha hb, gain_size P s.second hc hd, gain, map_mul, mul_assoc]

/-- Forks with the same first and last ray have gain ratio in the ground field. -/
theorem relative_constant (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hu : ∃ j, u j ≠ 0) (s t : Fork k u w) : ∃ c : k, algebraMap k F c = s.gain/t.gain := by
  apply (isIntegrallyClosedIn_iff.mp hex).2
  apply mem_algebraicClosure_iff'.mp
  apply (Place.mem_algebraicClosure_iff_forall_mem_integers hF).mpr
  intro P
  apply P.mem_integers_iff.mpr
  have hw : box P w ≠ 0 := by
    intro hw
    have hy : box P u = 0 := by simp [s.norm_gain P, hw]
    obtain ⟨j,hj⟩ := hu
    have hj' := le_box P u j
    rw [hy] at hj'; simp [hj] at hj'
  have hval := (mul_left_inj' hw).mp ((s.norm_gain P).symm.trans (t.norm_gain P))
  rw [map_div₀, hval, div_self (by simp)]

/-- Pointwise static-pivot decomposition after rescaling by a constant. -/
theorem scaled_formula {q : F} {r : k} (s : Fork k u w) (hr : algebraMap k F r = q/s.gain) (i : Fin 3) :
    r • u i - q*w i = s.A i • ((algebraMap k F r)*s.α) + s.B i • (algebraMap k F r * s.g * s.β) := by
  have hh := (eq_div_iff s.gain_ne).mp hr
  simp only [Algebra.smul_def, ← hh, gain]
  linear_combination algebraMap k F r * s.first i + algebraMap k F r * (s.g : F)*s.second i

end Fork

/-- Independent first-trajectory coordinates give a three-dimensional constant-field chart
with its first matrix the identity. -/
private theorem coordinate_test {u : V F} (hu : LinearIndependent k u) :
    ∃ L : F →ₗ[k] (Fin 3 →₀ k), ∀ i j, L (u i) j = (if i=j then 1 else 0) := by
  obtain ⟨L,H⟩ := (Finsupp.linearCombination k u).exists_leftInverse_of_injective (linearIndependent_iff_ker.mp hu)
  refine ⟨L, fun i j => ?_⟩
  have h := LinearMap.congr_fun H (Finsupp.single i 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_coe, id_eq] at h
  rw [h, Finsupp.single_apply]

/-- All two-hop gain values for fixed endpoints, allowing arbitrary moving middle rays and
arbitrary missed static pivots, belong to a list of at most three elements.  Only the
source moving ray is required to span the plane over the constants. -/
theorem fork_catalog (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (u w : V F) (hu : LinearIndependent k u) :
    ∃ S : Finset F, S.card ≤ 3 ∧ ∀ t : Fork k u w, t.gain ∈ S := by
  classical
  by_cases he : Nonempty (Fork k u w)
  case neg => exact ⟨∅, by simp, fun t => (he ⟨t⟩).elim⟩
  obtain ⟨s⟩ := he
  obtain ⟨L,hL⟩ := coordinate_test hu
  let N : Matrix (Fin 3) (Fin 3) k := fun i j => L (s.gain*w i) j
  let R := N.charpoly.roots.toFinset
  let S := R.image fun z => s.gain/algebraMap k F z
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ R.card := Finset.card_image_le
         _ ≤ N.charpoly.roots.card := Multiset.toFinset_card_le _
         _ ≤ N.charpoly.natDegree := Polynomial.card_roots' _
         _ = 3 := by simp
  · intro t
    obtain ⟨r,hr⟩ := Fork.relative_constant hF hex ⟨0,hu.ne_zero 0⟩ s t
    have hr' : algebraMap k F r ≠ 0 := hr ▸ div_ne_zero s.gain_ne t.gain_ne
    refine Finset.mem_image.mpr ⟨r, ?_, (div_eq_iff hr').mpr (by rw [mul_comm]; exact ((eq_div_iff t.gain_ne).mp hr).symm)⟩
    apply Multiset.mem_toFinset.mpr; apply (Polynomial.mem_roots N.charpoly_monic.ne_zero).mpr
    change N.charpoly.eval r = 0
    rw [Matrix.eval_charpoly,Matrix.det_fin_three]
    have coeff (i j : Fin 3) : (Matrix.scalar (Fin 3) r - N) i j =
        t.A i*(L ((algebraMap k F r)*t.α)) j + t.B i*(L (algebraMap k F r * t.g * t.β)) j := by
      have hc := congrArg (fun x => L x j) (t.scaled_formula hr i)
      simp only [map_add,map_sub,map_smul, Finsupp.smul_apply, Finsupp.sub_apply,Finsupp.add_apply,
        smul_eq_mul,hL] at hc
      change _ - L (s.gain*w i) j = _
      rw [Matrix.scalar_apply,Matrix.diagonal_apply]
      simpa [mul_ite] using hc
    simp_rw [coeff]; ring

end Erdos101.ForkVisit22
#print axioms Erdos101.ForkVisit22.miss_of_equation
#print axioms Erdos101.ForkVisit22.fork_catalog
