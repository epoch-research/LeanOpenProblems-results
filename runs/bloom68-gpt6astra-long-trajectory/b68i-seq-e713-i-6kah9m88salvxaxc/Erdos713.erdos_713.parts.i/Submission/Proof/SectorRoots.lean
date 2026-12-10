import Submission.Proof.SectorWedge

/-! Directed diagonal channels on the actual Sym2-square coordinates.
Every conversion below is proved from the actual four-edge geometry. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Sector713
open Finset SimpleGraph
universe u
attribute [local instance] Classical.propDecidable
noncomputable section

 theorem sum_sym2_at {A : Type*} [Fintype A] (f : Sym2 A → ℝ) (x : A) :
    (∑ q, if x ∈ q then f q else 0) = ∑ y, f s(x,y) := by
  classical
  have hi : Function.Injective (fun y : A => s(x,y)) := fun _ _ h => Sym2.congr_right.mp h
  have he : (univ.image (fun y : A => s(x,y))) = univ.filter (fun q => x ∈ q) := by
    ext q
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨y,rfl⟩; exact Sym2.mem_mk_left _ _
    · intro h; exact ⟨Sym2.Mem.other h, Sym2.other_spec h⟩
  rw [← sum_filter, ← he, sum_image (fun _ _ _ _ h => hi h)]

 theorem sum_sym2_twice {A : Type*} [Fintype A] (f : Sym2 A → ℝ)
    (hd : ∀ x, f s(x,x) = 0) :
    (∑ x, ∑ y, f s(x,y)) = 2 * ∑ q, f q := by
  classical
  simp_rw [← sum_sym2_at f]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro q _
  induction q using Sym2.inductionOn with
  | _ x y =>
    by_cases h : x = y
    · subst y; simp [hd]
    · simp only [← Sym2.mem_toFinset]
      rw [sum_mask_subset univ _ (subset_univ _) (fun _ => f s(x,y))]
      simp [Sym2.toFinset_mk_eq, h, two_mul]

variable {V : Type u} [Fintype V]

theorem square_key_actual_iff (G : SimpleGraph V) (r s : Rung V) :
    squareKey r s ∈ squares G ↔ IsSquare G r s := by
  constructor
  · rintro h
    obtain ⟨a,b,hab,hk⟩ := mem_squares_iff.mp h
    exact orbit_isSquare hab ((key_eq_iff_mem_orbit a b r s).mp hk.symm)
  · intro h; exact mem_squares_iff.mpr ⟨r,s,h,rfl⟩

theorem pair_actual_iff (G : SimpleGraph V) (p : Sym2 V) (y z : V) :
    s(p,s(y,z)) ∈ squares G ↔ IsWedge G (p,y) ∧ IsWedge G (p,z) ∧ y ≠ z := by
  induction p using Sym2.inductionOn with
  | _ x t =>
    change squareKey (x,y) (z,t) ∈ squares G ↔ _
    rw [square_key_actual_iff]
    simp only [IsSquare, isWedge_mk]
    constructor
    · rintro ⟨_,_,hxt,hyz,_,_,hxy,hzt,hxz,hyt⟩
      exact ⟨⟨hxt,hxy,hyt.symm⟩,⟨hxt,hxz,hzt.symm⟩,hyz⟩
    · rintro ⟨⟨hxt,hxy,hty⟩,⟨_,hxz,htz⟩,hyz⟩
      exact ⟨hxy.ne,hxz.ne,hxt,hyz,hty.ne.symm,htz.ne.symm,
        hxy,htz.symm,hxz,hty.symm⟩

theorem pair_actual_ne {G : SimpleGraph V} {p r : Sym2 V}
    (h : s(p,r) ∈ squares G) : p ≠ r := by
  intro he
  have hc := diagonal_card h
  simp [he, Sym2.toFinset_mk_eq] at hc

theorem pair_actual_proper_right {G : SimpleGraph V} {p r : Sym2 V}
    (h : s(p,r) ∈ squares G) : ¬r.IsDiag :=
  diagonal_proper h (Sym2.mem_mk_right _ _)

theorem pair_actual_root {G : SimpleGraph V} {p r : Sym2 V}
    (h : s(p,r) ∈ squares G) {v : V} (hv : v ∈ r) : IsWedge G (p,v) := by
  rw [← Sym2.other_spec hv] at h
  exact ((pair_actual_iff G p v (Sym2.Mem.other hv)).mp h).1

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

def matrix (p r : Sym2 V) : ℝ := if s(p,r) ∈ squares G then w.weight s(p,r) else 0

def q (p : Sym2 V) (v : V) : ℝ := ∑ z, w.matrix p s(v,z)

theorem matrix_nonneg (p r : Sym2 V) : 0 ≤ w.matrix p r := by
  unfold matrix; split_ifs <;> first | exact w.nonneg _ | exact le_rfl

theorem matrix_symm (p r : Sym2 V) : w.matrix p r = w.matrix r p := by
  simp only [matrix, Sym2.eq_swap]

theorem matrix_off {p r : Sym2 V} (h : s(p,r) ∉ squares G) : w.matrix p r = 0 := by
  simp [matrix,h]

@[simp] theorem matrix_diag (p : Sym2 V) (v : V) : w.matrix p s(v,v) = 0 := by
  apply w.matrix_off
  simp [pair_actual_iff]

 theorem demand_eq_row (p : Sym2 V) : w.demand p = ∑ r, w.matrix p r := by
  unfold matrix
  rw [← sum_sym2_at (fun q => if q ∈ squares G then w.weight q else 0) p]
  calc
    _ = ∑ q, if q ∈ squares G then (if p ∈ q then w.weight q else 0) else 0 :=
      (sum_mask_subset univ (squares G) (subset_univ _) _).symm
    _ = _ := by apply sum_congr rfl; intro q _; split_ifs <;> rfl

 theorem total_q (p : Sym2 V) : (∑ v, w.q p v) = 2 * w.demand p := by
  rw [demand_eq_row]
  exact sum_sym2_twice _ (w.matrix_diag p)

 theorem q_nonneg (p : Sym2 V) (v : V) : 0 ≤ w.q p v :=
  sum_nonneg (fun z _ => w.matrix_nonneg p s(v,z))

 theorem q_le_demand (p : Sym2 V) (v : V) : w.q p v ≤ w.demand p := by
  rw [demand_eq_row]
  change (∑ z, w.matrix p s(v,z)) ≤ _
  rw [← sum_sym2_at]
  apply sum_le_sum
  intro r _
  split_ifs <;> first | exact le_rfl | exact w.matrix_nonneg p r

 theorem matrix_mk (x z y t : V) : w.matrix s(x,z) s(y,t) = w.kernel (x,y) (t,z) := by
  change (if squareKey (x,y) (t,z) ∈ squares G then w.weight (squareKey (x,y) (t,z)) else 0) =
    (if IsSquare G (x,y) (t,z) then w.weight (squareKey (x,y) (t,z)) else 0)
  simp only [square_key_actual_iff]

/-- Each role separately sums to ONE physical load. -/
 theorem one_incidence (x y : V) : (∑ z, w.q s(x,z) y) = w.edgeLoad s(x,y) := by
  simp only [q, matrix_mk]
  rw [sum_comm, w.edgeLoad_mk (x,y)]
  simp only [load, Fintype.sum_prod_type]

 theorem other_incidence (x y : V) : (∑ z, w.q s(y,z) x) = w.edgeLoad s(x,y) := by
  rw [one_incidence, Sym2.eq_swap]

 theorem q_le_edgeLoad (x z y : V) : w.q s(x,z) y ≤ w.edgeLoad s(x,y) := by
  rw [← one_incidence]
  exact single_le_sum (fun z _ => w.q_nonneg s(x,z) y) (mem_univ z)

 theorem q_off {p : Sym2 V} {v : V} (h : ¬IsWedge G (p,v)) : w.q p v = 0 := by
  apply sum_eq_zero
  intro z _
  apply w.matrix_off
  intro ha
  exact h ((pair_actual_iff G p v z).mp ha).1

 theorem q_mono {w' : SquareWeight G} (h : ∀ q, w'.weight q ≤ w.weight q)
    (p : Sym2 V) (v : V) : w'.q p v ≤ w.q p v := by
  apply sum_le_sum; intro z _
  unfold matrix; split_ifs <;> first | exact h _ | exact le_rfl

 theorem mass_eq_ambient (h : ∀ q, q ∉ squares G → w.weight q = 0) :
    w.mass = ∑ q, w.weight q := sum_subset (subset_univ _) (fun q _ hq => h q hq)
end SquareWeight

end
end Sector713
