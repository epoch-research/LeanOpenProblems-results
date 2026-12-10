import Submission.RadiusLocator
import Submission.LineBezout

/-! # Uniform finite fibers and pair intersections for arbitrary-radius compositions -/
noncomputable section
open Polynomial Finset
namespace Erdos104.RadiusPair

variable {K : Type*} [Field K]
private lemma res_le {f g : K[X][X]} {d : ℕ} (m n : ℕ) (hf : ∀i, (f.coeff i).natDegree≤d)
    (hg : ∀i, (g.coeff i).natDegree≤d) : (f.resultant g m n).natDegree ≤ (m+n)*d := by
  classical
  have entry (i j : Fin (m+n)) : ((f.sylvester g m n) i j).natDegree≤d := by
    induction j using Fin.addCases with
    | left j => simp only [sylvester,Matrix.of_apply,Fin.addCases_left]; split_ifs <;> simp [hg]
    | right j => simp only [sylvester,Matrix.of_apply,Fin.addCases_right]; split_ifs <;> simp [hf]
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le; intro σ _
  refine (natDegree_smul_le ..).trans ((natDegree_prod_le _ _).trans ?_)
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun (x : Fin (m+n)) (_ : x ∈ Finset.univ) => entry (σ x) x))

lemma loc_degree (g : K[X][X]) {d e : ℕ} (hy : g.natDegree=e) (hx : ∀i,(g.coeff i).natDegree≤d) :
    (loc g).natDegree ≤ d+(e+(e-1))*d := by
  have hD i : (g.derivative.coeff i).natDegree ≤ d := by
    rw [coeff_derivative,← Nat.cast_succ]
    exact natDegree_mul_le.trans (by simpa only [natDegree_natCast,add_zero] using hx (i+1))
  refine natDegree_mul_le.trans (Nat.add_le_add (hx _) ((res_le _ _ hx hD).trans ?_))
  apply Nat.mul_le_mul_right _; rw [← hy]; exact Nat.add_le_add_left (natDegree_derivative_le _) _

namespace Site
variable (s q : Site)

lemma loc_deg : (loc (s.H q)).natDegree≤32 := loc_degree _ (s.deg_H q) (s.coeffdeg_H q)

def code (u : Site×Site) := Associates.mk ((u.1.H u.2).map π₀)

/-- Two coordinate recovery: one proper irreducible class contains at most 128 parameter pairs. -/
lemma code_fiber {S : Finset (Site×Site)}
    (hinj : Set.InjOn (fun u:Site×Site => (u.1.p,u.2.p)) ↑S)
    (hir : ∀u∈S,Irreducible ((u.1.H u.2).map π₀))
    (hS : ∀u∈S,∀v∈S,code u = code v) : S.card≤128 := by
  classical
  obtain h0|⟨v,hv⟩ := S.eq_empty_or_nonempty; · simp [h0]
  let Q := loc (v.1.H v.2)
  have hQ : Q ≠ 0 := loc_ne (hir v hv)
  have hX (u) (hu:u∈S) : u.1.p ∈ Q.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr; rw [mem_roots hQ]; apply u.1.locates u.2
    · exact Associates.mk_eq_mk_iff_associated.mp (hS v hv u hu)
    · rw [v.1.deg_H]; decide
  have hY (x : ℂ) : (S.filter fun u => u.1.p=x).card≤4 := by
    let T := S.filter fun u => u.1.p=x
    obtain h0|⟨a,ha⟩ := T.eq_empty_or_nonempty; · change T.card≤4; simp [h0]
    obtain ⟨haS,hap⟩ := mem_filter.mp ha
    let f := fiber (a.1.H a.2) a.1.p
    have hf : f≠0 := a.1.self_fiber_ne a.2
    have he (u) (hu : u∈T) : u.1.p=a.1.p := (mem_filter.mp hu).2.trans hap.symm
    have hfun (u) (hu : u∈T) : u.2.p ∈ f.roots.toFinset := by
      have huS := (mem_filter.mp hu).1
      have hfg : Associated ((a.1.H a.2).map π₀) ((u.1.H u.2).map π₀) := Associates.mk_eq_mk_iff_associated.mp (hS _ haS _ huS)
      have hz := u.1.self_fiber_ne u.2
      have hr := u.1.fiber_root u.2
      rw [he u hu] at hz hr
      obtain ⟨c,hc,H⟩ := fiber_scalar hfg hf hz
      apply Multiset.mem_toFinset.mpr; rw [mem_roots hf,IsRoot.def]; simpa [f,H,hr.eq_zero]
    refine (card_le_card_of_injOn (fun u : Site×Site => u.2.p) hfun ?_).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (a.1.self_degree_le a.2)))
    intro u hu w hw h; exact hinj (mem_filter.mp hu).1 (mem_filter.mp hw).1 (Prod.ext ((he u hu).trans (he w hw).symm) h)
  apply (card_le_mul_card_image_of_maps_to hX 4 (fun b _ => hY b)).trans
  exact Nat.mul_le_mul_left 4 ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (v.1.loc_deg v.2)))

lemma delta_roots (D : Finset ℂ) : (D.filter (delta s.R s.p s.P · = 0)).card ≤ 4 := by
  classical
  let g := Delta s.R s.p s.P
  have hg : g≠0 := by intro h; exact delta_nonsquare s.nzp s.off 0 (by change 0^2=π₀ g; simp [h])
  have hd : g.natDegree≤4 := by unfold g Delta delta; compute_degree
  apply (card_le_card (t:=g.roots.toFinset) ?_).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))
  intro x hx; exact Multiset.mem_toFinset.mpr ((mem_roots hg).mpr (by simpa [g,IsRoot.def] using (mem_filter.mp hx).2))

/-- Algebraic vanishing of the projected polynomial on composed traces. -/
lemma eqn_zero {x y z : ℂ} (hx : F s.R s.p s.P z x = 0) (hy : F q.R q.p q.P z y = 0) :
    ((s.H q).eval (C y)).eval x=0 := by
  let ρ := (evalRingHom x).comp (evalRingHom (C y))
  change ρ _ = 0
  unfold H compAt
  rw [← resultant_map_map,map_poly,map_poly]
  have hc a : ρ (C (C a))=a := by simp [ρ]
  have hX : ρ (C X)=x := by simp [ρ]
  have hY : ρ X=y := by simp [ρ]
  rw [hc,hc,hc,hc,hc,hc,hX,hY]
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant (poly s.R s.p s.P x) (poly q.R q.p q.P y) (natDegree_quadratic_le ..) (natDegree_quadratic_le ..) (Or.inl (by decide : 2≠0))
  simpa only [eval_add,eval_mul,eval_C,poly_eval,hx,hy,zero_mul,add_zero] using (congrArg (eval z) he).symm

def row (A : Finset ℂ) (s : Site) (x : ℂ) := A.filter fun z => F s.R s.p s.P z x=0

lemma row_le_two (A : Finset ℂ) {x:ℂ} (hx:x≠0) : (row A s x).card≤2 := by
  classical
  let f := poly s.R s.p s.P x
  have hf : f≠0 := by
    intro e; have h := congrArg (eval s.p) e
    rw [show f = _ from rfl,poly_eval,F_swap,F_self,eval_zero] at h
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr s.off))) (pow_ne_zero 2 hx) h
  apply (card_le_card (t:=f.roots.toFinset) ?_).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_quadratic_le ..)))
  intro z hz; exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr (by simpa only [IsRoot.def,f,poly_eval] using (mem_filter.mp hz).2))

def trace (A : Finset ℂ) (v : Site×Site) := A.biUnion fun z => row A v.1 z ×ˢ row A v.2 z

lemma mem_trace {A : Finset ℂ} {v : Site×Site} {w : ℂ × ℂ} : w∈trace A v ↔ w∈A×ˢA ∧ ∃z∈A,F v.1.R v.1.p v.1.P z w.1=0 ∧ F v.2.R v.2.p v.2.P z w.2=0 := by
  constructor
  · intro hw; obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hw
    exact ⟨mem_product.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩,z,hz,(F_swap ..).trans (mem_filter.mp hx).2,(F_swap ..).trans (mem_filter.mp hy).2⟩
  · rintro ⟨hw,z,hz,hx,hy⟩; exact mem_biUnion.mpr ⟨z,hz,mem_product.mpr
      ⟨mem_filter.mpr ⟨(mem_product.mp hw).1,(F_swap ..).trans hx⟩,mem_filter.mpr ⟨(mem_product.mp hw).2,(F_swap ..).trans hy⟩⟩⟩

lemma trace_fiber {A : Finset ℂ} (hA : ∀ z∈A, z≠0) (v:Site×Site) (a:ℂ) : ((trace A v).filter (·.1 = a)).card ≤ 4 := by
  classical
  by_cases ha:a∈A
  · let S := row A v.1 a
    let T := S.biUnion (row A v.2)
    have hT : T.card≤S.card*2 := card_biUnion_le.trans (by simpa using sum_le_sum (s:=S) (g:=fun _ => 2) (fun x hx => v.2.row_le_two A (hA _ (mem_filter.mp hx).1)))
    apply (card_le_card_of_injOn (fun w:ℂ × ℂ => w.2) (t:=T) ?_ ?_).trans (hT.trans (Nat.mul_le_mul_right 2 (v.1.row_le_two A (hA a ha))))
    · intro w hw; obtain ⟨hw,he⟩ := mem_filter.mp hw; obtain ⟨hxy,z,hz,h1,h2⟩ := mem_trace.mp hw
      exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,he ▸ h1⟩,mem_filter.mpr ⟨(mem_product.mp hxy).2,(F_swap ..).trans h2⟩⟩
    · intro w hw W hW h; exact Prod.ext ((mem_filter.mp hw).2.trans (mem_filter.mp hW).2.symm) h
  · have H : (trace A v).filter (·.1 = a) = ∅ := eq_empty_iff_forall_notMem.mpr (fun w h => ha ((mem_filter.mp h).2 ▸ (mem_product.mp (mem_trace.mp (mem_filter.mp h).1).1).1))
    simp [H]

lemma trace_overlap {A : Finset ℂ} (hA : ∀ z∈A, z≠0) (u v:Site×Site)
    (hu : Irreducible ((u.1.H u.2).map π₀)) (hv : Irreducible ((v.1.H v.2).map π₀)) (h:code u≠code v) :
    (trace A u ∩ trace A v).card≤128 := by
  have ic := (hu.isCoprime_or_dvd ((v.1.H v.2).map π₀)).resolve_right (fun d => h (Associates.mk_eq_mk_iff_associated.mpr (hu.associated_of_dvd hv d)))
  apply LineQuartic.overlap (d:=4) ic (by simp [deg_H]) (by simp [deg_H]) (by simp [deg_H]) (u.1.coeffdeg_H u.2) (v.1.coeffdeg_H v.2) _ Prod.fst Prod.snd
  · intro w hw; obtain ⟨H,L⟩ := mem_inter.mp hw
    obtain ⟨_,z,_,hx,hy⟩ := mem_trace.mp H; obtain ⟨_,r,_,hX,hY⟩ := mem_trace.mp L
    exact ⟨u.1.eqn_zero u.2 hx hy,v.1.eqn_zero v.2 hX hY⟩
  · intro a; exact (card_le_card (t:=(trace A u).filter (·.1=a)) (fun w hw => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩)).trans (trace_fiber hA u a)

end Site
end Erdos104.RadiusPair
