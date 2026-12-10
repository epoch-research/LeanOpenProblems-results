import Submission.UpperEmbed

namespace E571.UpperProof
open Finset
variable {W : Type} {F : Frame} {k : ℕ} {G : SimpleGraph W}

private def orient (s : Bool) (p : Tuple W (k+1)) : Tuple W (k+1) := bif s then reverse p else p
private def index (s : Bool) (i : Fin k) := bif s then i.rev else i
private theorem inner_orient (s : Bool) (p : Tuple W (k+1)) (i : Fin k) : inner (orient s p) i = inner p (index s i) := by
  cases s
  · rfl
  · apply congrArg p; apply Fin.ext; simp [inner,orient,index,Fin.rev];omega

/-- Lift a private family of witnesses. The auxiliary graph is supported on the
*actual* two colored neighborhoods. `Rigid` is used on its induced two-coloring,
so that reversing the witnesses is a single global decision. -/
theorem private_bound [Fintype W] [DecidableRel G.Adj] {b C : ℝ} (hb : 0≤b) (hC : 0<C)
    (hub : ∀ {X : Type} [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj], ¬ F.Occurs J → (J.edgeFinset.card : ℝ) ≤ C*(Fintype.card X : ℝ)^(1+b))
    (hR : F.Rigid) (hn : ¬F.Anchored k G) {D : ℕ} (hd : ∀ v, G.degree v ≤ D)
    (P : Finset (Tuple W (k+1))) (hs : ∀ p∈P, Valid G p) (x y : W) (c : W → ℕ) (hx : c x=0) (hy : c y=k+3)
    (hcol : ∀ p∈P, ∀ i, c (p i) = i.val+1) (ha : ∀ p∈P, G.Adj x (first p) ∧ G.Adj y (last p))
    (hpairs : Set.InjOn (fun p : Tuple W (k+1) => (first p,last p)) (P : Set _))
    (hpriv : ∀ p∈P, ∀ q∈P, ∀ i j, inner p i = inner q j → p=q) :
    (P.card : ℝ) ≤ C*(2*D : ℝ)^(1+b) := by
  classical
  let U := img P first; let V := img P last
  have hU {w} (hw : w∈U) : c w=1 := by obtain ⟨p,hp,rfl⟩ := mem_img.mp hw; exact hcol _ hp 0
  have hV {w} (hw : w∈V) : c w=k+2 := by obtain ⟨p,hp,rfl⟩ := mem_img.mp hw; exact hcol _ hp (Fin.last _)
  let X := {w // w∈U∪V}
  let rel (u v : X) := ∃ p∈P, first p=u.val ∧ last p=v.val
  let J := SimpleGraph.fromRel rel
  let lo (p : P) : X := ⟨first p.val,mem_union_left _ (mem_img.mpr ⟨_,p.2,rfl⟩)⟩
  let hi (p : P) : X := ⟨last p.val,mem_union_right _ (mem_img.mpr ⟨_,p.2,rfl⟩)⟩
  have hl (p : P) : c (lo p).val=1 := hcol _ p.2 0
  have hh (p : P) : c (hi p).val=k+2 := hcol _ p.2 (Fin.last _)
  have hne (p q : P) : lo p ≠ hi q := fun eq => by have := (congrArg (fun a : X => c a.val) eq); have := hl p; have := hh q;omega
  let edge (p : P) : J.edgeFinset := ⟨s(lo p,hi p), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.fromRel_adj ..).mpr ⟨hne p p,Or.inl ⟨_,p.2,rfl,rfl⟩⟩)⟩
  have hei : Function.Injective edge := by
    intro p q h; rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h,h'⟩|⟨h,_⟩
    · exact Subtype.ext (hpairs p.2 q.2 (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val h')))
    · exact (hne p q h).elim
  have hcards : P.card ≤ J.edgeFinset.card := by
    have hh := Fintype.card_le_of_injective _ hei
    simp only [Fintype.card_coe] at hh
    exact hh
  have hcard : Fintype.card X ≤ 2*D := by
    change Fintype.card (U∪V : Finset W) ≤ _; rw [Fintype.card_coe]
    have h₁ : U ⊆ G.neighborFinset x := by rintro w h; obtain ⟨p,hp,rfl⟩ := mem_img.mp h; exact (G.mem_neighborFinset _ _).mpr (ha _ hp).1
    have h₂ : V ⊆ G.neighborFinset y := by rintro w h; obtain ⟨p,hp,rfl⟩ := mem_img.mp h; exact (G.mem_neighborFinset _ _).mpr (ha _ hp).2
    exact (card_union_le ..).trans ((Nat.add_le_add ((card_le_card h₁).trans (hd x)) ((card_le_card h₂).trans (hd y))).trans_eq (two_mul D).symm)
  suffices hfree : ¬F.Occurs J by
    exact (Nat.cast_le.mpr hcards).trans ((hub J hfree).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcard) (by linarith)) hC.le))
  rintro ⟨f,hf⟩; apply hn
  let side (w : X) := decide (w.val ∈ V)
  have sl {p} (hp : p∈P) {w : X} (e : first p=w.val) : side w=false := by
    have h := hcol p hp 0; have he : c w.val=1 := e ▸ h
    simp only [side,decide_eq_false_iff_not]; intro hv; have := hV hv;omega
  have sr {p} (hp : p∈P) {w : X} (e : last p=w.val) : side w=true := by
    exact decide_eq_true (mem_img.mpr ⟨p,hp,e⟩)
  have he (e : F.E) := ((SimpleGraph.fromRel_adj ..).mp (hf e)).2
  obtain ⟨sw,hsw⟩ := hR (fun u => side (f u)) (fun e => by
    rcases he e with ⟨p,hp,h₁,h₂⟩|⟨p,hp,h₁,h₂⟩
    · simp [sl hp h₁,sr hp h₂]
    · simp [sl hp h₁,sr hp h₂])
  let old := fun v => (f v).val
  let pole (b : Bool) := bif xor b sw then y else x
  have ho (v) : c (old v)=1 ∨ c (old v)=k+2 := (mem_union.mp (f v).2).imp hU hV
  have hxy : x≠y := by rintro rfl;omega
  have hpo (b v) : pole b ≠ old v := by
    have := ho v; intro e; have := congrArg c e; cases h : xor b sw <;> simp [pole,h,hx,hy] at this <;> omega
  have hadj (v) : G.Adj (pole (F.col v)) (old v) := by
    change G.Adj (bif xor (F.col v) sw then y else x) _; rw [←hsw v]
    by_cases hv : (f v).val∈V
    · simp [side,hv]; obtain ⟨p,hp,he⟩ := mem_img.mp hv; change G.Adj y (f v).val; rw [←he]; exact (ha _ hp).2
    · simp [side,hv]; obtain ⟨p,hp,he⟩ := mem_img.mp ((mem_union.mp (f v).2).resolve_right hv); change G.Adj x (f v).val; rw [←he]; exact (ha _ hp).1
  let core := mkCore pole old (fun s t => by cases sw <;> cases s <;> cases t <;> simp [pole,hxy,hxy.symm]) (Subtype.val_injective.comp f.injective) hpo hadj
  have witness (e : F.E) : ∃ p∈P, first (orient sw p)=old (F.src e) ∧ last (orient sw p)=old (F.dst e) := by
    have css := hsw (F.src e); simp only [Frame.src_col,Bool.false_xor] at css
    rcases he e with ⟨p,hp,h₁,h₂⟩|⟨p,hp,h₁,h₂⟩
    · rw [sl hp h₁] at css; subst sw; exact ⟨p,hp,h₁,h₂⟩
    · rw [sr hp h₂] at css; subst sw; exact ⟨p,hp,(first_reverse _).trans h₂,(last_reverse _).trans h₁⟩
  choose p hp he₁ he₂ using witness
  let q := fun e => orient sw (p e)
  have hv (e) : Valid G (q e) := by cases sw; exact hs _ (hp e); exact (hs _ (hp e)).reverse
  have pi : Function.Injective p := by
    intro a b eq; have hq : q a=q b := congrArg (orient sw) eq
    apply F.simple; exact Prod.ext ((Subtype.val_injective.comp f.injective) ((he₁ a).symm.trans ((congrArg first hq).trans (he₁ b))))
      ((Subtype.val_injective.comp f.injective) ((he₂ a).symm.trans ((congrArg last hq).trans (he₂ b))))
  apply anchored_routes core q (fun e => (hv e).2) he₁ he₂
  · intro u e i; rw [show inner (q e) i = _ from inner_orient sw (p e) i]
    let t := index sw i
    have hc : c (inner (p e) t) = t.val+2 := hcol _ (hp e) ⟨t.val+1,by omega⟩
    intro eq; have hd := congrArg c eq; change c (core.f u) = c (inner (p e) t) at hd; rw [hc] at hd
    cases u with
    | inl s => change c (pole s) = _ at hd; cases h : xor s sw <;> simp [pole,h,hx,hy] at hd <;> omega
    | inr v => change c (old v) = _ at hd; have := ho v;omega
  · rintro ⟨e,i⟩ ⟨e',i'⟩ h
    change inner (orient sw (p e)) i = inner (orient sw (p e')) i' at h
    have eq := h; simp only [inner_orient] at eq
    obtain rfl := pi (hpriv _ (hp e) _ (hp e') _ _ eq)
    have h' := congrArg Fin.val ((hv e).1 h); change i.val+1=i'.val+1 at h'
    exact Prod.ext rfl (show i=i' from Fin.ext (Nat.add_right_cancel h'))
end E571.UpperProof
