import Submission.Near.Angular
import Submission.Near.Disk
import Submission.Near.Stokes

/-! Obtain the incidence identities for the faces in a disk of the forbidden radius. -/
namespace Near508
open Finset Complex
noncomputable section

/-- The forbidden-radius circles through two sufficiently close centers intersect. -/
private theorem cross {r : ℝ} (hr : 0 < r) (x y : ℂ) (d : dist x y < 2*r) :
    ∃ z, dist z x = r ∧ dist z y = r := by
  by_cases h : x = y
  · subst y
    exact ⟨x+r, by simp [abs_of_pos hr], by simp [abs_of_pos hr]⟩
  have hd := dist_pos.mpr (Ne.symm h)
  rw [dist_comm,dist_eq_norm] at d
  rw [dist_eq_norm] at hd
  set t := r / ‖y - x‖
  have ht : t * ‖y - x‖ = r := div_mul_cancel₀ r hd.ne'
  have ht' : 0 < t := div_pos hr hd
  let z (s : ℝ) := x + (s : ℂ) * (y - x)
  have zx (s) : dist (z s) x = |s| * ‖y - x‖ := by
    simp [z,dist_eq_norm]
  have zy (s) : dist (z s) y = |s - 1| * ‖y - x‖ := by
    rw [dist_eq_norm,show z s - y = (↑(s - 1 : ℝ) : ℂ) * (y-x) by simp [z];ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h₁ : z t ∈ Metric.sphere x r := by rw [Metric.mem_sphere,zx,abs_of_pos ht',ht]
  have h₂ : z (-t) ∈ Metric.sphere x r := by rw [Metric.mem_sphere,zx,abs_neg,abs_of_pos ht',ht]
  have h₃ : r ∈ Set.Icc (dist (z t) y) (dist (z (-t)) y) := by
    rw [zy,zy,abs_of_neg (show -t-1 < 0 by linarith)]
    constructor
    · rcases le_total 1 t with h'|h'
      · rw [abs_of_nonneg (by linarith)]; nlinarith
      · rw [abs_of_nonpos (by linarith)]; nlinarith
    · nlinarith
  exact (isPreconnected_sphere (by simp) x r).intermediate_value h₁ h₂
    (f := fun p => dist p y) (by fun_prop) h₃

def ctr (x : Face) : ℂ := pos x.1

theorem incident {f : ℂ → C} {x : Face} {a : C} (h : a ∈ tri f x) :
    ∃ z, f z = a ∧ dist z (ctr x) ≤ 2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact ⟨pos p,rfl,pos_face x hp⟩

variable {r : ℝ} {f : ℂ → C}

private theorem norm_via (x y : ℂ) : ‖x‖ ≤ dist x y + ‖y‖ := by
  simpa only [dist_zero_right] using dist_triangle x y 0

theorem gap (hr : 100 < r) (hf : Avoids f r) {x y : Face} {a : C} (hx : a ∈ tri f x)
    (hy : a ∈ tri f y) (bx : ‖ctr x‖ ≤ 15*r) (by' : ‖ctr y‖ ≤ 15*r)
    (h : dist (ctr x) (ctr y) < r+10) : dist (ctr x) (ctr y) < r-10 := by
  obtain ⟨z,hz,dz⟩ := incident hx
  obtain ⟨w,hw,dw⟩ := incident hy
  by_contra! hd
  have bz : ‖z‖ ≤ 20*r := by linarith [norm_via z (ctr x)]
  have bw : ‖w‖ ≤ 20*r := by linarith [norm_via w (ctr y)]
  apply hf z w bz bw _ (hz.trans hw.symm)
  have h₁ := dist_triangle4 z (ctr x) (ctr y) w
  have h₂ := dist_triangle4 (ctr x) z w (ctr y)
  rw [dist_comm (ctr y) w] at h₁
  rw [dist_comm _ z] at h₂
  rw [abs_lt]; constructor <;> linarith

theorem meet_near (hr : 100 < r) (hf : Avoids f r) {x y : Face}
    (hx : (tri f x).card = 3) (hy : (tri f y).card = 3)
    (bx : ‖ctr x‖ ≤ 15*r) (by' : ‖ctr y‖ ≤ 15*r) (h : dist (ctr x) (ctr y) < 2*r) :
    ¬ Disjoint (tri f x) (tri f y) := by
  obtain ⟨z,dx,dy⟩ := cross (by linarith : 0 < r) _ _ h
  have bz : ‖z‖ ≤ 20*r := by linarith [norm_via z (ctr x)]
  have ht {w : Face} (bw : ‖ctr w‖ ≤ 15*r) (d : dist z (ctr w) = r) : f z ∉ tri f w := by
    intro hw
    obtain ⟨q,hq,dq⟩ := incident hw
    have bq : ‖q‖ ≤ 20*r := by linarith [norm_via q (ctr w)]
    apply hf q z bq bz _ hq
    have h₁ := dist_triangle q z (ctr w)
    have h₂ := dist_triangle z q (ctr w)
    rw [dist_comm q z]
    rw [dist_comm q z] at h₁
    rw [dist_comm q (ctr w)] at dq h₂
    have h₃ := dist_triangle z (ctr w) q
    rw [abs_lt]; constructor <;> linarith
  intro hj
  have e : tri f x ∪ tri f y = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hj, hx, hy]; rfl
  have hz : f z ∈ tri f x ∪ tri f y := e.symm ▸ mem_univ _
  exact (mem_union.mp hz).elim (ht bx dx) (ht by' dy)

/-- Carve out a finite window of all grid faces with anchors in an open disk. -/
private theorem finite_grid (x : Face) (r : ℝ) :
    {y : Face | dist (ctr y) (ctr x) < r}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (r + ‖ctr x‖)
  let s : Finset ℤ := Icc (-N : ℤ) N
  apply (finite_toSet ((s ×ˢ s) ×ˢ (univ : Finset Bool))).subset
  intro y hy
  have h : ‖ctr y‖ < N := by
    change dist (ctr y) (ctr x) < r at hy
    have h₃ := dist_triangle (ctr y) (ctr x) 0
    simp only [dist_zero_right] at h₃
    linarith
  have h₁ := (abs_re_le_norm (ctr y)).trans_lt h
  have h₂ := (abs_im_le_norm (ctr y)).trans_lt h
  simp [ctr,pos,abs_lt] at h₁ h₂
  simp [s]
  norm_cast at h₁ h₂
  change (- (N : ℤ) ≤ y.1.1 ∧ - (N : ℤ) ≤ y.1.2) ∧ y.1.1 ≤ (N : ℤ) ∧ y.1.2 ≤ (N : ℤ)
  omega

def window (r : ℝ) (x : Face) := (finite_grid x r).toFinset

@[simp] theorem mem_window {x y : Face} : y ∈ window r x ↔ dist (ctr y) (ctr x) < r :=
  Set.Finite.mem_toFinset _

def region (f : ℂ → C) (r : ℝ) (x : Face) : Family :=
  (window r x).filter (fun y => (tri f y).card = 3)

@[simp] theorem mem_region {x y : Face} : y ∈ region f r x ↔
    dist (ctr y) (ctr x) < r ∧ (tri f y).card = 3 := by simp [region]

def density (f : ℂ → C) (r : ℝ) (x : Face) : Chain := tally (tri f) (region f r x)

theorem shared (hr : 100 < r) (hf : Avoids f r) {x y : Face}
    (hx : (tri f x).card = 3) (hy : (tri f y).card = 3)
    (bx : ‖ctr x‖ ≤ 10*r) (d : dist (ctr y) (ctr x) < r+4) : dist (ctr y) (ctr x) < r-10 := by
  have bx' : ‖ctr x‖ ≤ 15*r := by linarith
  have by' : ‖ctr y‖ ≤ 15*r := by linarith [norm_via (ctr y) (ctr x)]
  have hm := meet_near hr hf hy hx by' bx' (by linarith)
  rw [disjoint_left] at hm
  push Not at hm
  obtain ⟨a,hy',hx'⟩ := hm
  exact gap hr hf hy' hx' by' bx' (by linarith)

theorem meet_region (hr : 100 < r) (hf : Avoids f r) (x : Face) (bx : ‖ctr x‖ ≤ 10*r)
    {y z : Face}
    (hy : y ∈ region f r x) (hz : z ∈ region f r x) : ¬ Disjoint (tri f y) (tri f z) := by
  rw [mem_region] at hy hz
  have by' : ‖ctr y‖ ≤ 15*r := by linarith [hy.1, norm_via (ctr y) (ctr x)]
  have bz : ‖ctr z‖ ≤ 15*r := by linarith [hz.1, norm_via (ctr z) (ctr x)]
  exact meet_near hr hf hy.2 hz.2 by' bz (by
    linarith [dist_triangle (ctr y) (ctr x) (ctr z), dist_comm (ctr x) (ctr z)])

private theorem pair_coeff {T : V} (ht : T.card = 3) {a b : C} (hab : a ≠ b) :
    (∑ i : C, if i = a ∨ i = b then (0 : K) else if T = {a,b,i} then 1 else 0) =
      if a ∈ T ∧ b ∈ T then 1 else 0 := by
  split_ifs with h
  · obtain ⟨c,hc,hnc⟩ := exists_mem_notMem_of_card_lt_card
      (t := T) (s := ({a,b} : V)) (by simp [ht,hab])
    simp at hnc
    have hT : T = {a,b,c} := by
      symm
      exact eq_of_subset_of_card_le (by simp [h.1,h.2,hc,insert_subset_iff])
        (by simp [ht,hab,Ne.symm hnc.1,Ne.symm hnc.2])
    rw [sum_eq_single c]
    · simp [hT,hnc]
    · intro i _ hi
      have ne : T ≠ {a,b,i} := by
        intro he
        rw [he] at hc
        simp [hnc, Ne.symm hi] at hc
      simp [ne]
    · simp
  · exact sum_eq_zero fun i _ => by
      have he : T ≠ {a,b,i} := fun eq => h (by rw [eq];simp)
      simp [he]

private theorem bd_tally {t : Face → V} (U : Family) (ht : ∀ x ∈ U, (t x).card = 3)
    {a b : C} (hab : a ≠ b) : bd (tally t U) a b =
    ∑ x ∈ U, if a ∈ t x ∧ b ∈ t x then 1 else 0 := by
  unfold bd tally
  simp_rw [ite_zero_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x hx => pair_coeff (ht x hx) hab

theorem density_circ (hr : 100 < r) (hf : Avoids f r) {x : Face}
    (bx : ‖ctr x‖ ≤ 10*r) (hx : (tri f x).card = 3) : Circ (tri f x) (density f r x) := by
  obtain ⟨D,lo,hi,h⟩ := disk_exists_of_potential hr hf (angular hr hf) x.1 bx (tri f x) hx
    (fun _ ha => incident ha)
  have eq : region f r x = ((D ×ˢ univ).filter fun y : Face => (tri f y).card = 3) := by
    ext y
    simp only [mem_region,mem_filter,mem_product,mem_univ,and_true]
    constructor
    · exact fun ⟨hd,hy⟩ => ⟨lo _ (by
        change dist (ctr y) (ctr x) < r-3
        linarith [shared hr hf hx hy bx (by linarith)]),hy⟩
    · intro h'
      have hd : dist (ctr y) (ctr x) < r+3 := hi _ h'.1
      exact ⟨by linarith [shared hr hf hx h'.2 bx (by linarith)],h'.2⟩
  intro a b hab
  unfold density
  rw [bd_tally _ (fun y hy => (mem_region.mp hy).2) hab,eq,sum_filter,sum_product,← h a b hab]
  refine sum_congr rfl fun p _ => ?_
  rw [show eColor f a b = (fun v w => edge a b (f (pos v)) (f (pos w))) from rfl,
    cell_inc (fun y => f (pos y)) a b hab]
  refine sum_congr rfl fun i _ => ?_
  unfold tri
  simp [ite_and]

end
end Near508
