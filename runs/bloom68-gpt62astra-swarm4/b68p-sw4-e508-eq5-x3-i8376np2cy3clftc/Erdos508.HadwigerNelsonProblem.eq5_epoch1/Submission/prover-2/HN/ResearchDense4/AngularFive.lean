import Submission.HN.ResearchDense4.AngularFamily
import Submission.HN.ResearchDense4.AngularPairs
import Submission.HN.ResearchDense4.CrossingGraph


namespace HN4.Angular.Pairs
open Finset

def names (e : Id) : Finset Label := {(ends e).1,(ends e).2}
lemma mem_names {e x} : mem e x = true ↔ x ∈ names e := by
  simp only [mem,names,Bool.or_eq_true,beq_iff_eq,Finset.mem_insert,Finset.mem_singleton]; exact or_congr eq_comm eq_comm
lemma separate_iff (e f : Id) : separate e f = true ↔ Disjoint (names e) (names f) := by
  rw [← Finset.subset_compl_iff_disjoint_left]
  change (!(mem e (ends f).1 || mem e (ends f).2)) = true ↔ {(ends f).1,(ends f).2} ⊆ (names e)ᶜ
  rw [Bool.not_eq_true',Bool.or_eq_false_iff]
  simp only [Bool.eq_false_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_compl]
  exact and_congr mem_names.not mem_names.not
lemma names_card (e : Id) : (names e).card = 2 := Finset.card_pair (endpoints_diff e)
lemma exists_names {d : Finset Label} (h : d.card=2) : ∃ e : Id, names e = d := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h
  obtain ⟨e,he|he⟩ := represent a b hab
  · exact ⟨e,by simp [names,he]⟩
  · exact ⟨e,by simp [names,he,Finset.pair_comm]⟩


theorem cut_of_no_disjoint_opposite (d : Fin 6 → Finset Label) (h₂ : ∀ j, (d j).card=2)
    (ha : ∀ j, Disjoint (d j) (d (j+1))) (ho : ∀ j, ¬Disjoint (d j) (d (j+3))) :
    ∃ k : Id, ∀ x ∈ names k, ∀ y ∉ names k, ∃ j, d j = {x,y} := by
  choose f hf using fun j => exists_names (h₂ j)
  have DA (j) : separate (f j) (f (j+1)) = true := (separate_iff ..).mpr (by simpa only [hf] using ha j)
  have DO (j) : separate (f j) (f (j+3)) = false := Bool.eq_false_iff.mpr fun h => ho j (by simpa only [hf] using (separate_iff ..).mp h)
  obtain ⟨k,hk⟩ := full_cut (f 0) (f 1) (DA 0) (f 2) (DA 1) (f 3) (DA 2) (DO 0)
    (f 4) (DA 3) (DO 1) (f 5) (DA 4) (DA 5) (DO 2)
  refine ⟨k,?_⟩
  intro x hx y hy
  obtain ⟨e,he⟩ := represent x y (fun h => hy (h ▸ hx))
  have hmem := mem_names.mpr hx
  have hnot := Bool.eq_false_iff.mpr (mem_names.not.mpr hy)
  have hcross : across k e = true := by rcases he with h|h <;> simp [across,h,hmem,hnot]
  have he' : names e = {x,y} := by rcases he with h|h <;> simp [names,h,Finset.pair_comm]
  have hem := hk e hcross
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hem
  rcases hem with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨_,(hf _).symm.trans he'⟩
end HN4.Angular.Pairs

namespace HN4.Chart
open Set Filter Angular Metric
open scoped Topology
noncomputable section
variable (C : Chart)


theorem disjoint_opposite_at_fivefold {p : Plane} (hp : C.L p=Finset.univ) (u : Circle)
    (reg : ∀ j, step j u ∈ C.rimReg p) :
    ∃ j : Fin 6, Disjoint (C.rimList p (step j u)) (C.rimList p (-(step j u))) := by
  let d (j : Fin 6) := C.rimList p (step j u)
  have h₂ (j) : (d j).card=2 := C.internal_rim_card (reg j) (hp ▸ Finset.subset_univ _)
  have ha (j) : Disjoint (d j) (d (j+1)) := by
    dsimp only [d]; rw [step_act,step_one]; exact C.rim_disjoint (reg j)
  by_contra! h
  have ho (j) : ¬Disjoint (d j) (d (j+3)) := by dsimp only [d]; rw [step_act,step_three]; exact h j
  obtain ⟨k,hk⟩ := Pairs.cut_of_no_disjoint_opposite d h₂ ha ho
  have hin : (Pairs.names k).Nonempty := Finset.card_pos.mp (by rw [Pairs.names_card]; decide)
  have hout : (Pairs.names k)ᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl,Pairs.names_card]; decide)
  obtain ⟨a,ha⟩ := hin; obtain ⟨b,hb⟩ := hout
  obtain ⟨i,_,j,_,hi,hj,hg⟩ := C.exists_exactDoubleGerm_across_cut p (Pairs.names k : Set Label)
    ⟨a,by simp [hp],ha⟩ ⟨b,by simp [hp],Finset.mem_compl.mp hb⟩
  obtain ⟨m,hm⟩ := hk i hi j hj
  exact C.not_exactDoubleGerm_of_rim_patch (Circle.norm_coe (step m u)) hm.subset hg

theorem safe_at_fivefold {p : Plane} (hp : C.L p = Finset.univ) : ∃ r, ∀ u, r ∉ C.rimList p u := by
  obtain ⟨u,hu⟩ := (regular_orbit_open_dense step (C.rim_regular_open_dense p).1 (C.rim_regular_open_dense p).2).2.nonempty
  have reg (j) := mem_iInter.mp hu j
  obtain ⟨j,hj⟩ := C.disjoint_opposite_at_fivefold hp u reg
  let v := step j u
  have hr : -v ∈ C.rimReg p := by simpa only [step_act,step_three,v,mem_preimage] using reg (j+3)
  have h₂ {v : Circle} (h : v ∈ C.rimReg p) : (C.rimList p v).card = 2 :=
    C.internal_rim_card h (hp ▸ Finset.subset_univ _)
  let D := C.rimList p v ∪ C.rimList p (-v)
  have hD : D.card=4 := by rw [Finset.card_union_of_disjoint hj,h₂ (reg j),h₂ hr]
  have hrem : Dᶜ.card=1 := by rw [Finset.card_compl,hD]; decide
  obtain ⟨r,hr'⟩ := Finset.card_eq_one.mp hrem
  obtain ⟨a,b,_,he⟩ := Finset.card_eq_two.mp (h₂ (reg j))
  obtain ⟨c,d,_,hf⟩ := Finset.card_eq_two.mp (h₂ hr)
  have heq := Finset.union_compl D
  rw [hr'] at heq
  change (C.rimList p v ∪ C.rimList p (-v)) ∪ {r} = _ at heq
  change C.rimList p v = _ at he
  rw [he,hf] at heq
  have hc : C.L p ⊆ {a,b,c,d,r} := by rw [hp,← heq]; intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at *; tauto
  have hmem (i : Label) := C.mem_L.mp (show i ∈ C.L p by simp [hp])
  refine ⟨r,fun w hw => ?_⟩
  exact C.safe_fifth_of_opposite_pairs (Circle.norm_coe v) hc (hmem a) (hmem b) (hmem c) (hmem d)
    he.subset (by simpa only [rimList,Circle.coe_neg,← sub_eq_add_neg] using hf.subset)
    (by simp [Circle.norm_coe] : dist (p+↑w) p = 1) (C.mem_L.mp hw)

set_option maxHeartbeats 800000 in

theorem big_circle_monochrome_of_fivefold {p : Plane} (hp : C.L p=Finset.univ) {r : Label}
    (hs : ∀ v, r ∉ C.rimList p v) : ∀ u : Circle, p+(1+(rot:ℂ))*(u:ℂ) ∈ C.F r := by
  let γ (u : Circle) := p+(1+(rot:ℂ))*(u:ℂ)
  have hc : Continuous γ := continuous_const.add (continuous_const.mul continuous_subtype_val)
  have D := (C.good_adjacent p).2
  suffices H : C.rimReg p ∩ step 1 ⁻¹' C.rimReg p ⊆ γ ⁻¹' C.F r from fun x =>
    closure_minimal H (isClosed_closure.preimage hc) (D x)
  rintro x ⟨hx,hy⟩
  change step 1 x ∈ C.rimReg p at hy; rw [step_one] at hy
  have h₂ {v : Circle} (hr : v ∈ C.rimReg p) : (C.rimList p v).card=2 := C.internal_rim_card hr (hp ▸ Finset.subset_univ _)
  let d := C.rimList p x ∪ C.rimList p (rot*x)
  have h₄ : d.card=4 := by rw [Finset.card_union_of_disjoint (C.rim_disjoint hx),h₂ hx,h₂ hy]
  have hsub : d ⊆ ({r}:Finset Label)ᶜ := by
    intro i hi; rw [Finset.mem_compl,Finset.mem_singleton]; rintro rfl
    exact (Finset.mem_union.mp hi).elim (hs _) (hs _)
  have he : d = ({r}:Finset Label)ᶜ := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_compl,Finset.card_singleton,h₄]; decide)
  have h := Finset.subset_compl_iff_disjoint_left.mpr (C.rim_sum_disjoint hx hy)
  change C.L (p+↑x+↑(rot*x)) ⊆ dᶜ at h
  rw [he,compl_compl] at h
  obtain ⟨i,hi⟩ := C.angular_list_nonempty (p+↑x+↑(rot*x))
  have eq := Finset.mem_singleton.mp (h hi)
  have H := C.mem_L.mp (eq ▸ hi : r ∈ C.L (p+↑x+↑(rot*x)))
  simpa only [mem_preimage,γ,Circle.coe_mul,add_mul,one_mul,add_assoc] using H


theorem no_fivefold (p : Plane) : (C.L p).card ≠ 5 := by
  intro hp
  have hall := Finset.eq_univ_of_card (C.L p) hp
  obtain ⟨r,hr⟩ := C.safe_at_fivefold hall
  let A : ℂ := 1+↑rot
  let γ (u : Circle) := p+A*(u:ℂ)
  have hc : Continuous γ := continuous_const.add (continuous_const.mul continuous_subtype_val)
  have H := C.dist_le_one_of_preconnected (isPreconnected_range hc)
    (range_subset_iff.mpr (C.big_circle_monochrome_of_fivefold hall hr)) (mem_range_self (1:Circle)) (mem_range_self (-1:Circle))
  change dist (p+A*((1:Circle):ℂ)) (p+A*((-1:Circle):ℂ)) ≤ 1 at H
  simp only [Circle.coe_one,Circle.coe_neg,mul_one,mul_neg,Complex.dist_eq] at H
  rw [show p+A-(p+ -A)=(2:ℂ)*A by ring,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,show ‖A‖=_ from norm_rot_add] at H
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
end
end HN4.Chart
