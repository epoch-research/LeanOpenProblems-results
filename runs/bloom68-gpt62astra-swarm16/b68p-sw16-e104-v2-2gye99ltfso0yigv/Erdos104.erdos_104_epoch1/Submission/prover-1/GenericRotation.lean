import FormalConjecturesUtil

/-! # Choosing generic Cartesian axes for a finite Euclidean configuration -/

open Finset
open scoped EuclideanGeometry Classical

noncomputable section
namespace Erdos104.Cartesian

abbrev Point := ℝ × ℝ

def sqDist (p q : Point) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

@[simp] theorem sqDist_self (p : Point) : sqDist p p = 0 := by simp [sqDist]
theorem sqDist_comm (p q : Point) : sqDist p q = sqDist q p := by unfold sqDist; ring

def xy (p : ℝ²) : Point := (p 0, p 1)

theorem xy_injective : Function.Injective xy := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem sqDist_xy (p q : ℝ²) : sqDist (xy p) (xy q) = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two]
  simp [sqDist, xy, Real.dist_eq]

/-- Rotation associated to the unit vector `(1,t)/sqrt(1+t^2)`. -/
def rot (t : ℝ) (p : ℝ²) : Point :=
  ((p 0 - t * p 1) / Real.sqrt (1 + t^2), (p 1 + t * p 0) / Real.sqrt (1 + t^2))

private lemma sqrt_pos (t : ℝ) : 0 < Real.sqrt (1 + t^2) := by positivity

theorem sqDist_rot (t : ℝ) (p q : ℝ²) : sqDist (rot t p) (rot t q) = dist p q ^ 2 := by
  rw [← sqDist_xy]; unfold rot sqDist xy
  dsimp only
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity)]
  apply (div_eq_iff (by positivity : 1 + t^2 ≠ 0)).2
  ring

theorem rot_injective (t : ℝ) : Function.Injective (rot t) := by
  intro p q h
  have hz := sqDist_rot t p q
  rw [h, sqDist_self] at hz
  have h' := (sq_eq_zero_iff).mp hz.symm
  exact dist_eq_zero.mp h'

/-- For finite `S`, both coordinates in some orthonormal axes separate every
pair in `S`. This includes all distinct site--center pairs if `S` is their union. -/
theorem exists_axes (S : Finset ℝ²) : ∃ t : ℝ,
    Set.InjOn (fun p => (rot t p).1) (S : Set ℝ²) ∧ Set.InjOn (fun p => (rot t p).2) (S : Set ℝ²) := by
  let e₁ := fun z : ℝ² × ℝ² => (z.1 0 - z.2 0) / (z.1 1 - z.2 1)
  let e₂ := fun z : ℝ² × ℝ² => (z.2 1 - z.1 1) / (z.1 0 - z.2 0)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (S.offDiag.image e₁ ∪ S.offDiag.image e₂)
  have both {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := xy_injective (Prod.ext h0 h1)
  have hd := (sqrt_pos t).ne'
  refine ⟨t, ?_, ?_⟩
  · intro p hp q hq he
    by_contra hne
    change (p 0 - t * p 1) / _ = (q 0 - t * q 1) / _ at he
    have lin := (div_left_inj' hd).mp he
    have h1 : p 1 - q 1 ≠ 0 := by
      intro hz
      have he1 := sub_eq_zero.mp hz
      rw [he1] at lin
      exact hne (both (sub_left_inj.mp lin) he1)
    apply ht
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,hne⟩,
      (div_eq_iff h1).mpr (by linear_combination lin)⟩)
  · intro p hp q hq he
    by_contra hne
    change (p 1 + t * p 0) / _ = (q 1 + t * q 0) / _ at he
    have lin := (div_left_inj' hd).mp he
    have h0 : p 0 - q 0 ≠ 0 := by
      intro hz
      have he0 := sub_eq_zero.mp hz
      rw [he0] at lin
      exact hne (both he0 (by linarith))
    apply ht
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,hne⟩,
      (div_eq_iff h0).mpr (by linear_combination -lin)⟩)

/-- One cutoff strictly inside the semicircle domain works simultaneously
on all unit incidences of a finite configuration with separate ordinates. -/
theorem exists_cutoff (S T : Finset Point)
    (hy : Set.InjOn Prod.snd ((S ∪ T : Finset Point) : Set Point)) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ t ∈ T, ∀ p ∈ S, sqDist t p = 1 → |t.1 - p.1| ≤ d := by
  let E := (T ×ˢ S).filter fun e => sqDist e.1 e.2 = 1
  let V := insert (0 : ℝ) (E.image fun e => |e.1.1 - e.2.1|)
  have hV : V.Nonempty := Finset.insert_nonempty ..
  have hlt : ∀ u ∈ V, u < 1 := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · norm_num
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hpq,h⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    have hne : p.2 - q.2 ≠ 0 := by
      intro hh
      have hpq : p = q := hy (Finset.mem_union_right _ hp) (Finset.mem_union_left _ hq) (sub_eq_zero.mp hh)
      subst q
      simp [sqDist] at h
    change (p.1 - q.1)^2 + (p.2 - q.2)^2 = 1 at h
    change |p.1 - q.1| < 1
    have hs := sq_pos_of_ne_zero hne
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (p.1-q.1+1), sq_nonneg (p.1-q.1-1)]
  have hm := hlt _ (V.max'_mem hV)
  have h0 := V.le_max' (0 : ℝ) (Finset.mem_insert_self ..)
  refine ⟨(1 + V.max' hV)/2, by linarith, by linarith, ?_⟩
  intro t ht p hp h
  have hv : |t.1-p.1| ∈ V := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(t,p),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht,hp⟩, h⟩, rfl⟩)
  have hh := V.le_max' _ hv
  linarith

end Erdos104.Cartesian
