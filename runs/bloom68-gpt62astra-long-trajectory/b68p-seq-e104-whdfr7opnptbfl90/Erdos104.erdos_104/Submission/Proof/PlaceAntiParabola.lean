import Submission.Proof.PlaceAntiBox

/-! # Horizontal or opposite-curvature presentation of the rescaled jet
In the common reciprocal shear, the B curvature is `-2/u³`, independent of
the label. Adding `X²/u³` back produces the two opposite quadratics. Neither
this change of names nor the small-coordinate shears change the raw probes.
-/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
universe u
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {T : Table} {C : Clock K} {B : Raw K T} {s c : K} {d : ℤ}

theorem strict_horizontal {p : K} (v : (G C).Deep d (p-s)) : linA C s p c d=0 := by
  have dp := deep_mul (deep_flip v) (pi_scale C d).inv
  have q : (G C).Deep 0 ((s-p)/C.π^d) := by simpa only [add_neg_cancel,div_eq_mul_inv] using dp
  have eq := (lc_read (deep_flip v).le).unique (deep_res.mp q); simp [linA,eq]

theorem common_curvature {p : K} (a : (G C).At 0 (c-s)) (b : (G C).At 0 (c-p)) (sp : (G C).At 0 (s-p)) (v : (G C).Deep 0 (2*c-s-p)) :
    curvB C s p c= -2/(coeff C (c-s))^3 := by
  let u := coeff C (c-s); have ar := coeff_res a.le; have br := coeff_res b.le; have sr := coeff_res sp.le
  have eq := res_add ar br; rw [show (c-s)+(c-p)=2*c-s-p by ring] at eq
  have opp := eq.unique (deep_res.mp v); have op : coeff C (c-p)= -u := by dsimp only [u]; linear_combination opp
  have sub := res_sub br ar; rw [sub_sub_sub_cancel_left] at sub
  have e := sr.unique sub; rw [curvB,resD,e,op]; change (-u-u)/(u* -u)^2= -2/u^3
  field_simp [res_unit ar a]; ring

structure Box (C : Clock K) (B : Raw K T) (s : K) (d : ℤ) (f₀ : ℂ) : Prop where
  anc : Anchor C B s d
  mem : f₀∈T.sites
  close : ∀ f∈T.sites,boxKey C B s d f=boxKey C B s d f₀

def Box.jet [CharZero C.k] {f₀} (F : Box C B s d f₀) := buildJet F.anc F.mem F.close

/-- All occupied B stars in this box have the very same curvature. -/
theorem Box.curv [CharZero C.k] {f₀} (F : Box C B s d f₀) {h} (hh:h∈T.sites) :
    (F.jet.b (T.w h 1)).Q= -2/(coeff C (B.z f₀-s))^3 := by
  let c := B.z f₀; have dc := (box_eq.mp (F.close h hh)).1; have A := F.anc
  have cen := near_add (near_mul (two_at C).le (near_flip dc)) (show (G C).Near (0+d) (vertex s B h) by simpa using A.delta hh)
  have w : (G C).Deep 0 (2*c-s-B.pole h 1) := by
    convert cen.deep (show 0<0+d by simpa using A.dp) using 1; unfold vertex c; ring
  exact common_curvature (A.base F.mem) ((A.packet.mark h hh).right.changeLeft (deep_flip (dc.deep A.dp))) (((A.packet.mark _ hh).sep (two_at C) (by decide : (0:Fin 3)≠1)).changeLeft (deep_flip ((A.low h hh).deep A.dp))) w

theorem Box.horizontal [CharZero C.k] {f₀ h} (F : Box C B s d f₀) (q : (G C).Deep d (B.pole h 0-s)) : (F.jet.a (T.w h 0)).L=0 := strict_horizontal q

def parShift {k : Type*} [Field k] (t : k) (p : Point k) : Point k := (p.1,p.2+t*p.1^2)
theorem parShift_inj {k : Type*} [Field k] (t : k) : Function.Injective (parShift t) := by
  intro p q eq; have a : p.1=q.1 := show (parShift t p).1=(parShift t q).1 from congrArg Prod.fst eq; have b := congrArg Prod.snd eq; change p.2+t*p.1^2=q.2+t*q.1^2 at b; rw [a] at b; exact Prod.ext a (add_right_cancel b)
def Quad.shift {k : Type*} [Field k] (t : k) (q : Quad k) : Quad k := ⟨q.I,q.L,q.Q+t⟩

theorem shift_read {k : Type*} [Field k] (t : k) {a b : ℂ → Quad k} {v z} (R : Reads2 T a b v z) : Reads2 T (Quad.shift t ∘ a) (Quad.shift t ∘ b) v (parShift t ∘ z) := by
  intro h hh; obtain ⟨A,B,V⟩ := R h hh; refine ⟨?_,?_,V⟩ <;> dsimp [parShift,Quad.shift,Quad.eval] <;> unfold Quad.eval at A B <;> first | linear_combination A | linear_combination B

/-- A diffuse box supplies either horizontal/middle/vertical, or the
opposite-quadratic/vertical chart. Its counting key changes injectively.
The second branch includes distinct derivative readings at the hits. -/
theorem Box.presentation [CharZero C.k] {f₀} (F : Box C B s d f₀) : ∃ (a b : ℂ → Quad C.k) (e : Point C.k → Point C.k), Function.Injective e ∧
    Reads2 T a b F.jet.v (e ∘ F.jet.z) ∧
    ((∀ h∈T.sites,(a (T.w h 0)).Q=0 ∧ (a (T.w h 0)).L=0 ∧ (b (T.w h 1)).Q≠0) ∨
      ∃ t : C.k,t≠0 ∧ ∀ h∈T.sites,(a (T.w h 0)).Q=t ∧ (b (T.w h 1)).Q= -t ∧
        (a (T.w h 0)).L+2*t*(e (F.jet.z h)).1≠(b (T.w h 1)).L-2*t*(e (F.jet.z h)).1) := by
  let J := F.jet; let u := coeff C (B.z f₀-s); let t := 1/u^3
  have a0 (h) : (J.a (T.w h 0)).Q=0 := rfl
  by_cases st : ∀ h∈T.sites,(G C).Deep d (B.pole h 0-s)
  · exact ⟨J.a,J.b,id,Function.injective_id,J.reads,Or.inl (fun h hh => ⟨rfl,F.horizontal (st h hh),J.unlike h hh h hh⟩)⟩
  · refine ⟨Quad.shift t ∘ J.a,Quad.shift t ∘ J.b,parShift t,parShift_inj _,shift_read t J.reads,Or.inr ⟨t,one_div_ne_zero (pow_ne_zero _ (res_unit (coeff_res (F.anc.base F.mem).le) (F.anc.base F.mem))),?_⟩⟩
    intro h hh; have qb : (J.b (T.w h 1)).Q= -2*t := (F.curv hh).trans (by dsimp [t,u]; ring)
    simp only [Function.comp_apply,Quad.shift,a0,qb,zero_add]; refine ⟨trivial,by ring,?_⟩
    intro eq; dsimp only [parShift] at eq; change (J.a _).L+2*t*(J.z h).1=(J.b _).L-2*t*(J.z h).1 at eq; apply J.deriv h hh; rw [qb]; linear_combination eq

def Boxed (C : Clock K) (B : Raw K T) := ∃ s d f,Box C B s d f

theorem boxed_law (H : Input) : Law (Model (@Boxed.{u})) := by
  apply split_law (transverse_law.{u} H).relative 2; intro η hp; obtain ⟨M,hM,bill⟩ := occupied2.{u} H hp
  refine ⟨M,hM,fun T ⟨K,inst,C,cz,B,s,d,f,F⟩ => ?_⟩
  let J := F.jet; obtain ⟨a,b,e,inj,R,_⟩ := F.presentation
  have ex := quad_exposure J.reads J.unlike; have small := bill _ _ _ _ _ R; rw [cells_embed e inj] at small
  exact ⟨Point C.k,J.z,ex.1,ex.2.1.mono (by decide),ex.2.2.mono (by decide),fun u _ => ⟨K,inst,C,cz,⟨J.child u⟩⟩,small⟩
end
end PlaceAnti
