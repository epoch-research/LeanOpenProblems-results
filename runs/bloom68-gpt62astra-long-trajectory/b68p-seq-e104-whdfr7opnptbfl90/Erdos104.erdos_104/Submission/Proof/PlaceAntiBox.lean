import Submission.Proof.PlaceAntiChart

/-! # One prescribed parabolic box
One representative per occupied reduced point is admissible for the static
input. Every fiber inherits actual transverse secants, even below arbitrarily
large contact. The only algebraic multiplicity is two on the low/low product.
-/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset Polynomial
open scoped Classical
universe u
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {T : Table}

theorem quad_roots (a b : Quad k) (ne : b.Q≠a.Q) : ∃ S : Finset (Point k), S.card≤2 ∧ ∀ x y, y=a.eval x → y=b.eval x → (x,y)∈S := by
  let P : k[X] := Polynomial.C (b.Q-a.Q)*Polynomial.X^2+Polynomial.C (b.L-a.L)*Polynomial.X+Polynomial.C (b.I-a.I)
  have deg : P.natDegree=2 := natDegree_quadratic (sub_ne_zero.mpr ne)
  have nz : P≠0 := fun eq => by simp [eq] at deg
  let f (x:k) : Point k := (x,a.eval x)
  refine ⟨P.roots.toFinset.image f,card_image_le.trans ((Multiset.toFinset_card_le _).trans (P.card_roots'.trans_eq deg)),fun x y h j => ?_⟩
  apply mem_image.mpr; refine ⟨x,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr ?_),Prod.ext rfl h.symm⟩
  dsimp only [IsRoot,P]; simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]; unfold Quad.eval at h j; linear_combination h-j

theorem quad_exposure {a b : ℂ → Quad k} {v z} (r : Reads2 T a b v z) (ne : ∀ f∈T.sites, ∀ g∈T.sites,(b (T.w g 1)).Q≠(a (T.w f 0)).Q) :
    Exposure T z 0 1 2 ∧ Exposure T z 0 2 1 ∧ Exposure T z 1 2 1 := by
  refine ⟨expose_by T z ?_,expose_unique z ?_,expose_unique z ?_⟩
  · intro i j; by_cases n : (b j).Q≠(a i).Q
    · obtain ⟨S,c,hit⟩ := quad_roots (a i) (b j) n
      exact ⟨S,c,fun f hf g hg ei ej eq => hit _ _ (ei ▸ (r f hf).1) (eq ▸ ej ▸ (r g hg).2.1)⟩
    · exact ⟨∅,by simp,fun f hf g hg ei ej _ => False.elim (n (ei ▸ ej ▸ ne f hf g hg))⟩
  all_goals intro f hf g hg h hh k hk lo hi fg hck
            have x : (z f).1=(z h).1 := by rw [fg,hck,(r g hg).2.2,(r k hk).2.2,hi]
            apply Prod.ext x
            first | rw [(r f hf).1,(r h hh).1,lo,x] | rw [(r f hf).2.1,(r h hh).2.1,lo,x]

/-- An actual parabolic residue chart and its exact scaled star secants.
This is an intermediate certificate, constructed below from the raw bars. -/
structure Jet (K : Type u) [Field K] (C : Clock K) (T : Table) where
  U : ℂ → K
  V : ℂ → K
  inj : Set.InjOn (fun h => (U h,V h)) T.sites
  z : ℂ → Point C.k
  a : ℂ → Quad C.k
  b : ℂ → Quad C.k
  v : ℂ → C.k
  reads : Reads2 T a b v z
  unlike : ∀ f∈T.sites,∀ g∈T.sites,(b (T.w g 1)).Q≠(a (T.w f 0)).Q
  deriv : ∀ h∈T.sites,(a (T.w h 0)).L≠(b (T.w h 1)).L+(b (T.w h 1)).Q*((z h).1+(z h).1)
  left : ∀ f∈T.sites,∀ g∈T.sites,f≠g → T.w f 0=T.w g 0 → U f≠U g ∧ C.Slope (U f-U g) (V f-V g) ((a (T.w f 0)).L)
  right : ∀ f∈T.sites,∀ g∈T.sites,f≠g → T.w f 1=T.w g 1 → U f≠U g ∧ C.Slope (U f-U g) (V f-V g) ((b (T.w f 1)).L+(b (T.w f 1)).Q*((z f).1+(z g).1))
  vert : ∀ f∈T.sites,∀ g∈T.sites,f≠g → T.w f 2=T.w g 2 → C.v (U f-U g)<C.v (V f-V g)

variable {K : Type u} [Field K] {C : Clock K} {B : Raw K T} {s : K} {d : ℤ}

def Jet.child (J : Jet K C T) (u : Point C.k) : Weak K C (T.restrict (fiber T J.z u) (fiber_sub ..)) := by
  let S := fiber T J.z u; have hs : S⊆T.sites := fiber_sub ..
  let slope (i : Fin 3) (p : ℂ) := if i=0 then (J.a p).L else (J.b p).L+(J.b p).Q*(u.1+u.1)
  have x {f} (hf : f∈S) : (J.z f).1=u.1 := congrArg Prod.fst (fiber_eq hf)
  refine ⟨J.U,J.V,J.inj.mono hs,slope,fun f hf => ?_,fun f hf g hg ne i hi e => ?_,fun _ hf _ hg ne e => J.vert _ (hs hf) _ (hs hg) ne e⟩
  · change slope 0 (T.w f 0)≠slope 1 (T.w f 1); have q := J.deriv f (hs hf); simpa only [slope,if_pos rfl,if_neg (by decide : (1:Fin 3)≠0),x hf] using q
  · fin_cases i
    · exact J.left f (hs hf) g (hs hg) ne e
    · have q := J.right f (hs hf) g (hs hg) ne e; rw [x hf,x hg] at q; exact q
    · exact False.elim (hi rfl)

abbrev Jetted (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k), Nonempty (Jet K C T)

theorem jet_law (H : Input) : Law Jetted.{u} := by
  apply split_law (transverse_law.{u} H).relative 2; intro η hp; obtain ⟨M,hM,bill⟩ := occupied2.{u} H hp
  refine ⟨M,hM,fun T ⟨K,inst,C,cz,⟨J⟩⟩ => ?_⟩; have ex := quad_exposure J.reads J.unlike
  exact ⟨Point C.k,J.z,ex.1,ex.2.1.mono (by decide),ex.2.2.mono (by decide),fun u _ => ⟨K,inst,C,cz,⟨J.child u⟩⟩,bill _ _ _ _ _ J.reads⟩

/-- Choose an actual hit separately for each occupied pin, solely for
intercepts. Empty pin lists have a harmless default. -/
def rep (T : Table) (i : Fin 3) (p : ℂ) := if h : ∃ f∈T.sites,T.w f i=p then h.choose else 0
theorem rep_spec {h} (hh:h∈T.sites) (i : Fin 3) : rep T i (T.w h i)∈T.sites ∧ T.w (rep T i (T.w h i)) i=T.w h i := by
  have e : ∃ f∈T.sites,T.w f i=T.w h i := ⟨_,hh,rfl⟩; rw [rep,dif_pos e]; exact e.choose_spec

/-- Construction in ONE actual coarse box. A depth-d ball need not have any
special center: choose the abscissa and sheared ordinate of any old mark. -/
def buildJet [CharZero C.k] (A : Anchor C B s d) {f₀ : ℂ} (h₀:f₀∈T.sites)
    (close : ∀ f∈T.sites,boxKey C B s d f=boxKey C B s d f₀) : Jet K C T := by
  let D := G C; let c := B.z f₀; let w := y s B f₀; let r := C.π^d; have rn : r≠0 := zpow_ne_zero _ C.pi_ne
  let U h := (B.z h-c)/r; let V h := (y s B h-w)/(r*r)
  let X h := lc C d (B.z h-c); let Y h := coeff C (V h); let z h : Point C.k := (X h,Y h)
  have rad := pi_scale C d; have rad2 : D.At (d+d) (r*r) := rad.mul rad
  have near {f} (hf:f∈T.sites) := box_eq.mp (close f hf)
  have u {f} (hf:f∈T.sites) : Res C (U f) (X f) := lc_read (near hf).1
  have v {f} (hf:f∈T.sites) : Res C (V f) (Y f) := coeff_res (by simpa only [sub_self] using near_div (near hf).2 rad2)
  have inj : Set.InjOn (fun h => (U h,V h)) T.sites := by
    intro f hf g hg eq; have x : B.z f=B.z g := sub_left_inj.mp ((div_left_inj' rn).mp (congrArg Prod.fst eq)); apply B.inj hf hg (Prod.ext x ?_)
    have yw : y s B f=y s B g := sub_left_inj.mp ((div_left_inj' (mul_ne_zero rn rn)).mp (congrArg Prod.snd eq)); change B.w f-rx s (B.z f)=B.w g-rx s (B.z g) at yw; rw [x] at yw; exact sub_left_inj.mp yw
  have dc {h} (hh:h∈T.sites) : D.Deep 0 (B.z h-c) := (near hh).1.deep A.dp
  have a₀ : D.At 0 (c-s) := A.base h₀
  have aC {h} (hh:h∈T.sites) : D.At 0 (c-B.pole h 0) := (A.packet.mark h hh).left.changeLeft (deep_flip (dc hh))
  have bC {h} (hh:h∈T.sites) : D.At 0 (c-B.pole h 1) := (A.packet.mark h hh).right.changeLeft (deep_flip (dc hh))
  have bs {h} (hh:h∈T.sites) : D.At 0 (s-B.pole h 1) := ((A.packet.mark _ hh).sep (two_at C) (by decide : (0:Fin 3)≠1)).changeLeft (deep_flip ((A.low h hh).deep A.dp))
  have cen {h} (hh:h∈T.sites) : D.Near d (2*c-s-B.pole h 1) := by
    have m := near_mul (two_at C).le (near_flip (near hh).1); have n := A.delta hh
    have e := near_add (by simpa only [zero_add] using m : D.Near d (2*(c-B.z h))) n
    convert e using 1; unfold vertex; ring
  let L p := linA C s (B.s p) c d; let M p := linB C s (B.s p) c d; let Q p := curvB C s (B.s p) c
  let t f g p := kick s (B.s p) (B.z f) (B.z g)/r
  have ra {f g} (hf:f∈T.sites) (hg:g∈T.sites) : Res C (t f g (T.w f 0)) (L (T.w f 0)) := jet_A a₀ (aC hf) (dc hf) (dc hg) (near_flip (A.low f hf))
  have rb {f g} (hf:f∈T.sites) (hg:g∈T.sites) : Res C (t f g (T.w f 1)) (M (T.w f 1)+Q (T.w f 1)*(X f+X g)) := jet_B a₀ (bC hf) (bs hf) A.dp (near hf).1 (near hg).1 (cen hf)
  have du f g : U f-U g=(B.z f-B.z g)/r := by dsimp only [U]; ring
  have dv f g : V f-V g=(y s B f-y s B g)/(r*r) := by dsimp only [V]; ring
  have dd {f g} (hf:f∈T.sites) (hg:g∈T.sites) (i : Fin 3) (e:T.w f i=T.w g i) : V f-V g=(U f-U g)*t f g (T.w f i) := by
    have bp := B.bar f hf i; have bg : Bar (B.site g) (B.pin (T.w f i)) := e ▸ B.bar g hg i
    have eq := jj_diff (B.pin (T.w f i)) (A.base hf).nz (A.base hg).nz bp.xn bg.xn; unfold jj at eq; rw [bp.read,bg.read] at eq
    rw [du,dv]; change (_- _)/(r*r)= _; rw [show y s B f-y s B g=_ from eq]; dsimp only [t,Raw.pole,Raw.s]; ring
  have transfer {f g} (hf:f∈T.sites) (hg:g∈T.sites) {i : Fin 3} (e:T.w f i=T.w g i) {a : C.k} (sl : Res C (t f g (T.w f i)) a) : Y f-Y g=(X f-X g)*a :=
    (res_sub (v hf) (v hg)).unique ((dd hf hg i e).symm ▸ (res_sub (u hf) (u hg)).mul sl)
  let a (p : ℂ) : Quad C.k := ⟨Y (rep T 0 p)-L p*X (rep T 0 p),L p,0⟩
  let b (p : ℂ) : Quad C.k := ⟨Y (rep T 1 p)-M p*X (rep T 1 p)-Q p*X (rep T 1 p)^2,M p,Q p⟩
  have hi {f g} (hf:f∈T.sites) (hg:g∈T.sites) (ne:f≠g) (e:T.w f 2=T.w g 2) : C.v (U f-U g)<C.v (V f-V g) := by
    have lt := A.hi hf hg ne e; have small : C.v r<1 := by change D.v (C.π^d)<1; rw [rad]; simpa using D.anti A.dp
    rw [du,dv,map_div₀,map_div₀,map_mul,←div_div]; exact (div_lt_div_iff_of_pos_right (C.v.pos_iff.mpr rn)).mpr ((lt_div_iff₀ (C.v.pos_iff.mpr rn)).mpr ((mul_le_of_le_one_right zero_le small.le).trans_lt lt))
  have highX {f g} (hf:f∈T.sites) (hg:g∈T.sites) (e:T.w f 2=T.w g 2) : X f=X g := by
    rcases eq_or_ne f g with rfl|ne; rfl
    have small := (hi hf hg ne e).trans_le (C.v.map_sub_le (v hf).choose (v hg).choose : C.v (V f-V g)≤1)
    exact sub_eq_zero.mp ((res_sub (u hf) (u hg)).unique (deep_res.mp (by simpa [Gauge.Deep,G,clockGauge] using small)))
  have nt {f g} (hf:f∈T.sites) (hg:g∈T.sites) (ne:f≠g) (i) (e:T.w f i=T.w g i) : U f≠U g := fun eq => B.apart hf hg ne e (sub_left_inj.mp ((div_left_inj' rn).mp eq))
  have slope {f g} (hf:f∈T.sites) (hg:g∈T.sites) (ne:f≠g) (i) (e:T.w f i=T.w g i) {a:C.k} (res : Res C (t f g (T.w f i)) a) : C.Slope (U f-U g) (V f-V g) a := by
    change Res C _ a; rw [dd hf hg i e,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (nt hf hg ne i e))]; exact res
  refine ⟨U,V,inj,z,a,b,fun p => X (rep T 2 p),fun h hh => ?_,fun f _ g hg => curvature_ne a₀ (bC hg) (bs hg),fun h hh => ?_,fun _ hf _ hg ne e => ⟨nt hf hg ne _ e,slope hf hg ne _ e (ra hf hg)⟩,fun _ hf _ hg ne e => ⟨nt hf hg ne _ e,slope hf hg ne _ e (rb hf hg)⟩,fun _ hf _ hg ne e => hi hf hg ne e⟩
  · have h0 := rep_spec hh 0; have h1 := rep_spec hh 1; have h2 := rep_spec hh 2
    have read0 := transfer hh h0.1 h0.2.symm (ra hh h0.1); have read1 := transfer hh h1.1 h1.2.symm (rb hh h1.1)
    refine ⟨?_,?_,highX hh h2.1 h2.2.symm⟩ <;> dsimp only [z,a,b,Quad.eval] <;> first | linear_combination read0 | linear_combination read1
  · exact jet_transverse (A.base hh) (A.packet.mark h hh).left (A.packet.mark h hh).right ((A.packet.mark h hh).sep (two_at C) (by decide : (1:Fin 3)≠0)) (A.defAt h hh) (ra hh hh) (rb hh hh)
end
end PlaceAnti
