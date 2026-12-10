import Submission.Proof.VerticalCutBudgets
import Submission.Proof.VerticalCutImplicit

/-! Remove only abscissas actually on a polar or on another component;
the projection parameters of other abscissas are immaterial. -/
namespace Research104.VerticalCut
noncomputable section
open Finset Set MvPolynomial MesoPack
open scoped Classical

theorem polar_proper {q : PP} (ir : Irreducible q) {j : Fin 2} (high : 0<q.degreeOf j) : ¬q ∣ pderiv j q := by
  have hn := support_nonempty.mpr ir.ne_zero
  obtain ⟨s,hs,eq⟩ := q.support.exists_mem_eq_sup hn (fun m ↦ m j)
  have n : s j ≠ 0 := ((degreeOf_eq_sup j q).trans eq ▸ high).ne'
  let m := s-Finsupp.single j 1
  have nz : pderiv j q ≠ 0 := by
    intro z; have e := congrArg (coeff m) z; rw [coeff_pderiv,coeff_zero] at e
    exact (mul_ne_zero (Finsupp.sub_add_single_one_cancel n ▸ mem_support_iff.mp hs) (by positivity : (m j:ℝ)+1≠0)) e
  have lt : (pderiv j q).totalDegree<q.totalDegree := by
    have pos := high.trans_le (degreeOf_le_totalDegree q j); apply Finset.sup_lt_iff pos |>.mpr; intro s hs
    have h := mem_support_iff.mp hs; rw [coeff_pderiv] at h
    have H := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul h)); rw [Finsupp.sum_add_index' (by simp) (by simp)] at H; simpa using H
  rintro ⟨a,eq⟩; have na : a≠0 := fun h ↦ nz (eq.trans (by rw [h,mul_zero])); rw [eq,totalDegree_mul_of_isDomain ir.ne_zero na] at lt; omega

namespace BaseData
variable {T : Table} {D t : ℕ} {C : Chart T D} (F : BaseData C t)
abbrev axes (i : components F.q) : Arc.Axes := Equiv.swap 1 (axis (comp_ir i.property)).choose
def other (i : components F.q) : PP := ∏ j ∈ univ.erase i, (j : PP)
def guard (i : components F.q) := (F.cuts i).coarse.wall*F.other i
def polar (i : components F.q) := pderiv (F.axes i 1) i.val
def faces (e : Arc.Axes) (x : ℂ) : Arc.Plane := (xy x (e 0), xy x (e 1))
theorem face_pos (e : Arc.Axes) (x : ℂ) : Arc.pos e (faces e x)=xy x := by
  funext i; obtain ⟨j,rfl⟩ := e.surjective i; fin_cases j <;> simp [Arc.pos,faces]

theorem other_deg (i) : (F.other i).totalDegree ≤ F.q.totalDegree := (totalDegree_finsetProd ..).trans ((sum_le_sum_of_subset (erase_subset ..)).trans F.sum_d)
theorem guard_deg (i) : (F.guard i).totalDegree ≤ F.a i+F.q.totalDegree := (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_finsetProd ..) (F.other_deg i))
theorem polar_nd (i) : ¬ i.val ∣ F.polar i := by apply polar_proper (comp_ir i.property); simpa [axes] using (axis (comp_ir i.property)).choose_spec.1
theorem other_nd (i) : ¬ i.val ∣ F.other i := by
  intro h; obtain ⟨j,hj,dvd⟩ := (comp_ir i.property).prime.dvd_finsetProd_iff _ |>.mp h
  exact comp_apart i.property j.property (fun eq ↦ (mem_erase.mp hj).1 (Subtype.ext eq.symm)) ((comp_ir i.property).associated_of_dvd (comp_ir j.property) dvd)

def safePins (i : components F.q) := (F.pins i).filter fun u ↦ faces (F.axes i) (C.vertical u)∈Arc.locus (F.axes i) i.val (F.guard i)
def safe (i : components F.q) := (F.req i).filter fun z ↦ T.w z 2∈F.safePins i

/-- On the doubly contained request a coarse wall cannot vanish. Refusing
singular/multiple-component points costs `O(n d_i(d_i+deg q))`, not that
many *entire vertical slices* in a projection of the base. -/
theorem safe_loss (i) : (F.req i).card ≤ (F.safe i).card+T.pins.card*(2*F.d i*(F.d i+F.q.totalDegree)) := by
  let S := F.req i; let bad := S.filter (fun z ↦ T.w z 2∉F.safePins i)
  have sub : bad ⊆ T.sites := (filter_subset ..).trans ((filter_subset ..).trans (F.sub i))
  have cap := card_le_mul_card_image (f := C.x) bad T.pins.card (fun x _ ↦ C.x_cap _ ((filter_subset ..).trans sub) x (fun _ hz ↦ (mem_filter.mp hz).2))
  let f := F.polar i * F.other i
  have nd : ¬ i.val ∣ f := fun h ↦ ((comp_ir i.property).prime.dvd_mul.mp h).elim (F.polar_nd i) (F.other_nd i)
  have de : f.totalDegree ≤ F.d i+F.q.totalDegree := (totalDegree_mul ..).trans (Nat.add_le_add (PacketBlock.partial_degree ..) (F.other_deg i))
  have hit (z) (hz : z∈bad) : eval (xy (C.x z)) i.val=0 ∧ eval (xy (C.x z)) f=0 := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hz; have h := mem_filter.mp hs
    have pin := F.assigned i z h.1; have base := F.onCurve i _ pin
    refine ⟨base,?_⟩; by_contra ne; obtain ⟨a,b⟩ := mul_ne_zero_iff.mp (show eval _ (F.polar i)*eval _ (F.other i)≠0 from by simpa only [f,map_mul] using ne)
    apply hn; apply mem_filter.mpr; refine ⟨pin,?_⟩
    change Arc.val _ _ _=0 ∧ Arc.val _ _ _≠0 ∧ Arc.val _ _ _≠0; simp only [Arc.val,face_pos,guard,map_mul]
    exact ⟨base,a,mul_ne_zero h.2.1 b⟩
  have cnt := Bezout.degree (comp_ir i.property) nd (fun u : bad.image C.x ↦ xy u.val) (fun a b e ↦ Subtype.ext (Complex.ext (congrFun e 0) (congrFun e 1)))
    (fun u ↦ by obtain ⟨z,hz,e⟩ := mem_image.mp u.property; exact e ▸ hit z hz)
  rw [Fintype.card_coe] at cnt
  have small := cap.trans (Nat.mul_le_mul_left _ (cnt.trans (Nat.mul_le_mul_left _ de)))
  exact (card_filter_add_card_filter_not (s := S) (fun z ↦ T.w z 2∈F.safePins i)).symm.le.trans (Nat.add_le_add_left small _)

end BaseData
end
end Research104.VerticalCut
