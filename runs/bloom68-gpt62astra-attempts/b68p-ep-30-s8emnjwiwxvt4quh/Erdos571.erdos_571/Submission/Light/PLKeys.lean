import Submission.Light.PLTrimOdd
import Submission.Light.PLFrame

/-! # The actual nonconnector roots and the two ports in the retained Q -/
namespace PP.PL.Shape
open Finset
noncomputable section
open Classical
variable {T : Page} {P : Pin T} (B : Shape P)

lemma pinBase : Pos.direct B.I.a∈B.I.base.vertices := (has_direct ..).mpr (mem_Ico.mpr ⟨le_rfl,B.I.pos⟩)
lemma rootCases {x} (hx : x∈B.I.X) : x∈B.I.base.vertices ∨ ∃ i j, Ray.arm i j∈B.I.rays ∧ x=B.I.endp (.arm i j) := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact Or.inl ((has_direct ..).mpr hi)
  · obtain ⟨i,hi,h⟩ := mem_biUnion.mp h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h; exact Or.inr ⟨i,j,(B.I.rArm ..).mpr ⟨hi,mem_range.mp hj⟩,rfl⟩
lemma xFull {x} (hx : x∈B.I.X) : x∈B.I.full := by
  rcases B.rootCases hx with h|⟨i,j,h,rfl⟩
  · exact B.I.model_base h
  · rw [← B.I.endRay B.pos h]; exact B.I.model_ray B.pos h le_rfl

def source (x : Pos) (hx : x∈B.I.full) : B.foot.dom := if h : x∈B.dom then ⟨x,h⟩ else B.inn ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩
lemma src_base {x} (hx : x∈B.I.base.vertices) : (B.source x (B.I.model_base hx)).val=x := by simp [source,B.I.model_base (len := B.N) hx,dom]
lemma endFull {r} (hr : r∈B.I.rays) : B.I.endp r∈B.I.full := by rw [← B.I.endRay B.pos hr]; exact B.I.model_ray B.pos hr le_rfl
lemma src_end {r} (hr : r∈B.I.rays) : B.source (B.I.endp r) (B.endFull hr)=B.keyPos r hr := by
  by_cases sh : B.shift r
  · have h : B.I.endp r∈B.missing := (B.I.endRay B.pos hr) ▸ B.missing_end hr sh
    let a : B.missing := ⟨_,h⟩; have e := B.ray_eq hr a (B.I.endRay B.pos hr).symm
    change (if hm : B.I.endp r∈B.dom then _ else _) = _; rw [dif_neg (mem_sdiff.mp h).2]; apply Subtype.ext
    change B.I.rp (B.rayOf a) (B.A _)=_; rw [e]; rfl
  · have ha : B.A r=T.k := if_neg sh; have hv : (B.keyPos r hr).val=B.I.endp r := by change B.I.rp r (B.A r)=_; rw [ha,B.I.endRay B.pos hr]
    have hm : B.I.endp r∈B.dom := hv ▸ (B.keyPos r hr).prop
    apply Subtype.ext; simp only [source,dif_pos hm]; exact hv.symm
lemma ref_src {V : Type} (s : B.foot.dom→V) (p : Pos) (hp : p∈B.I.full) : B.odd.ref s p hp=s (B.source p hp) := by
  change (if h : p∈B.dom then s ⟨p,h⟩ else s (B.inn ⟨_,mem_sdiff.mpr ⟨hp,h⟩⟩))=_
  unfold source; split_ifs <;> rfl
lemma keyOff {r} (hr : r∈B.I.rays) : (B.keyPos r hr).val∉B.I.base.vertices :=
  B.I.offBase hr (by have := B.lengths hr; omega) ((B.lengths hr).2.1.trans (B.nLe _))
lemma src_inj {x y} (hx : x∈B.I.X) (hy : y∈B.I.X) (he : B.source x (B.xFull hx)=B.source y (B.xFull hy)) : x=y := by
  have e := congrArg Subtype.val he
  rcases B.rootCases hx with h|⟨i,j,hr,rfl⟩ <;> rcases B.rootCases hy with h'|⟨i',j',hp,rfl⟩
  · simpa only [B.src_base h,B.src_base h'] using e
  · rw [B.src_end hp,B.src_base h] at e; exact (B.keyOff hp (e ▸ h)).elim
  · rw [B.src_end hr,B.src_base h'] at e; exact (B.keyOff hr (e.symm ▸ h')).elim
  · rw [B.src_end hr,B.src_end hp] at he; exact congrArg B.I.endp (B.key_inj hr hp he)

def box := (univ : Finset B.foot.dom).filter fun x => x.val∈B.Q
lemma box_mem {x : B.foot.dom} : x∈B.box ↔ x.val∈B.Q := by simp [box]
lemma src_box {x} (hx : x∈B.I.X) : B.source x (B.xFull hx)∈B.box := by
  rw [B.box_mem]; rcases B.rootCases hx with h|⟨i,j,h,rfl⟩
  · rw [B.src_base h]; exact B.I.model_base h
  · rw [B.src_end h]; apply B.I.model_ray B.pos h; simpa [Qn,cut] using (B.lengths h).2.1

def frame : FixedQ B.foot (B.I.bigMiddle B.pos) where
  Q := B.box
  rep x := ⟨B.source _ (B.xFull x.prop),B.src_box x.prop⟩
  distinct := fun x y e => Subtype.ext (B.src_inj x.prop y.prop (congrArg Subtype.val e))
  parity := congrArg (fun x => (depth T x)%2) (B.src_base B.pinBase)
lemma root_value {V : Type} (s : B.foot.dom→V) {x} (hx : x∈B.I.X) : B.frame.values (B.frame.restrict s) x=s (B.source x (B.xFull hx)) :=
  B.frame.on_roots _ hx

def port {r} (hr : r∈B.I.rays) (hc : cut r) : B.frame.Q := by
  let x := B.I.rp r (B.A r-1); have hq : x∈B.Q := B.I.model_ray B.pos hr (le_of_eq (if_pos hc : B.Qn r=B.A r-1).symm)
  exact ⟨⟨x,B.qsub hq⟩,B.box_mem.mpr hq⟩
lemma port_ne {r} (hr : r∈B.I.rays) (hc : cut r) (p : B.I.X) : B.port hr hc≠B.frame.rep p := by
  intro he; have eq := congrArg (fun x : B.frame.Q => x.val.val) he
  change B.I.rp r (B.A r-1)=(B.source p.val (B.xFull p.prop)).val at eq; have h := B.lengths hr
  rcases B.rootCases p.prop with hp|⟨i,j,ha,e⟩
  · rw [B.src_base hp] at eq; exact B.I.offBase hr (by omega : 0< B.A r-1) (by omega) (eq.symm ▸ hp)
  · have H : (B.source p.val (B.xFull p.prop))=B.keyPos (.arm i j) ha := by obtain ⟨x,hx⟩ := p; simp only at e ⊢; subst x; exact B.src_end ha
    rw [H] at eq; have h' := B.lengths ha
    have rel := (B.I.rpUnique hr ha (by omega : 0< B.A r-1) (by omega) (by omega : 0< B.A (.arm i j)) (by omega) eq).1
    rcases hc with h|h <;> simp_all
lemma port_touch {r} (hr : r∈B.I.rays) (hc : cut r) : Touch T (B.port hr hc).val.val (B.keyPos r hr).val := by
  have h := B.lengths hr; have e := B.I.rayTouch hr (by omega : B.A r-1< T.k)
  change Touch T (B.I.rp r (B.A r-1)) (B.I.rp r (B.A r)); simpa only [Nat.sub_add_cancel (by omega : 1≤ B.A r)] using e
lemma ports_distinct {r p} (hr : r∈B.I.rays) (hp : p∈B.I.rays) (cr : cut r) (cp : cut p) (ne : r≠p) : B.port hr cr≠B.port hp cp := by
  intro e; have h := B.lengths hr; have h' := B.lengths hp
  exact ne (B.I.rpUnique hr hp (by omega : 0< B.A r-1) (by omega) (by omega : 0< B.A p-1) (by omega) (congrArg (fun x : B.frame.Q => x.val.val) e)).1

end
end PP.PL.Shape
