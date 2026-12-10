import Submission.SplitCircleFields
import Submission.QuadraticFlips

/-! Arithmetic corner and discriminant identities for three genuinely
marked sites in two independent quadratic fields. -/
namespace Erdos104.FlipCircles
noncomputable section
open CartesianCircleFields (Pt onPt on_inj on_add on_sub)
open QuadraticFlips (flip inl inr SupField Independent)
open IntermediateField

structure Form (K:Type*) where
  hit : Pt K → Pt K → Prop
  disc : Pt K → Pt K → K
  signed : Pt K → Pt K → Pt K → K

structure Laws {K:Type*} [Field K] (F:Form K) : Prop where
  reflect {a b q r:Pt K} : a≠b → q≠r → F.hit a q → F.hit b q → F.hit a r → F.hit b r → q+r=a+b
  square {a b q:Pt K} : F.hit a q → F.hit b q → (F.signed q a b)^2 = F.disc a b
  anti (q a b:Pt K) : F.signed (a+b-q) a b = -F.signed q a b
  fourth {q a c v:Pt K} : F.hit a (q+v-c) → F.hit (a+c-v) q

structure Compatible {k K:Type*} [Field k] [Field K] (F:Form k) (G:Form K) (f:k→+*K) : Prop where
  hit (q a:Pt k) : G.hit (onPt f a) (onPt f q) ↔ F.hit a q
  disc (a b:Pt k) : f (F.disc a b) = G.disc (onPt f a) (onPt f b)
  signed (q a b:Pt k) : f (F.signed q a b)=G.signed (onPt f q) (onPt f a) (onPt f b)

section Geometries
variable {k K:Type*} [Field k] [Field K]

def split (K:Type*) [Field K] : Form K :=
  ⟨SplitCircleFields.hit,SplitCircleFields.disc,SplitCircleFields.signed⟩

theorem split_laws : Laws (split K) where
  reflect := SplitCircleFields.reflect
  square := SplitCircleFields.signed_sq
  anti := SplitCircleFields.flip_signed
  fourth := by intro q a c v h; dsimp [split,SplitCircleFields.hit,SplitCircleFields.dist] at *; linear_combination h

theorem split_compatible (f:k→+*K) : Compatible (split k) (split K) f where
  hit _ _ := SplitCircleFields.map_hit ..
  disc := SplitCircleFields.map_disc f
  signed := SplitCircleFields.map_signed f

def cart (K:Type*) [Field K] : Form K :=
  ⟨CartesianCircleFields.hit,CartesianCircleFields.disc,CartesianCircleFields.signed⟩

theorem cart_laws [LinearOrder K] [IsStrictOrderedRing K] : Laws (cart K) where
  reflect := CartesianCircleFields.reflect
  square := CartesianCircleFields.signed_sq
  anti := CartesianCircleFields.flip_signed
  fourth := by intro q a c v h; dsimp [cart,CartesianCircleFields.hit,CartesianCircleFields.dist] at *; linear_combination h

theorem cart_compatible (f:k→+*K) : Compatible (cart k) (cart K) f where
  hit _ _ := CartesianCircleFields.map_hit ..
  disc := CartesianCircleFields.map_disc f
  signed := CartesianCircleFields.map_signed f
end Geometries

variable {k E L:Type*} [Field k] [Field E] [Field L]

/-- In the double branch, the *roots* of both products live in the seed
field, not just in an unspecified algebraic extension. -/
structure Outcome (F:Form L) (base:k→+*L) (q a b c b' c':Pt L) : Prop where
  midpoint : b+b'=c+c'
  fourth : F.hit (a+c-b') q
  left : ∃r:k,(base r)^2=F.disc a b*F.disc a b'
  right : ∃r:k,(base r)^2=F.disc a c*F.disc a c'

abbrev act [Algebra k E] (s:Gal(E/k)) := onPt s.toRingEquiv.toRingHom

private theorem comm_pt [Algebra k E] {s t:Gal(E/k)} (h:s*t=t*s) (x:Pt E) :
    act s (act t x) = act t (act s x) := Prod.ext (DFunLike.congr_fun h x.1) (DFunLike.congr_fun h x.2)

private theorem root [Algebra k E] (F:Form E) (laws:Laws F) (s t:Gal(E/k))
    (sc : Compatible F F s.toRingEquiv.toRingHom) (tc : Compatible F F t.toRingEquiv.toRingHom)
    (hs:s*s=1) (hcomm:s*t=t*s)
    (fixed:∀u:E,s u=u→t u=u→u∈Set.range (algebraMap k E))
    {q a b:Pt E} (hsa:act s a=a) (hta:act t a=a) (htb:act t b=b)
    (hab:F.hit a q) (hbb:F.hit b q) (htq:act t q=a+b-q) :
    ∃r:k,(algebraMap k E r)^2=F.disc a b*F.disc a (act s b) := by
  let d := F.signed q a b
  have hs2 : s (s d) = d := DFunLike.congr_fun hs d
  have hd : t d = -d := (tc.signed q a b).trans <| by
    change F.signed (act t q) (act t a) (act t b) = -F.signed q a b
    rw [htq,hta,htb,laws.anti]
  have eq : d^2=F.disc a b := laws.square hab hbb
  have eq' : (s d)^2=F.disc a (act s b) := by
    rw [←map_pow,eq]
    exact (sc.disc a b).trans <| congrArg (fun x=>F.disc x (act s b)) hsa
  obtain ⟨r,hr⟩ := fixed (d*s d) (by rw [map_mul,hs2,mul_comm]) (by
    rw [map_mul,show t (s d)=s (t d) from (DFunLike.congr_fun hcomm d).symm,hd,map_neg,neg_mul_neg])
  exact ⟨r,by rw [hr,mul_pow,eq,eq']⟩

/-- Geometry and Galois consequences within the actual joint field, in
either split or Cartesian coordinates. Both forbidden incidences are
literal: the old center must miss each alternative site. -/
theorem orbit [Algebra k E] (F:Form E) (laws:Laws F) (s t:Gal(E/k))
    (sc : Compatible F F s.toRingEquiv.toRingHom) (tc : Compatible F F t.toRingEquiv.toRingHom)
    (hs:s*s=1) (ht:t*t=1) (comm:s*t=t*s)
    (fixed:∀u:E,s u=u→t u=u→u∈Set.range (algebraMap k E))
    {q a b c:Pt E} (hsa:act s a=a) (hta:act t a=a) (htb:act t b=b) (hsc:act s c=c)
    (hab:a≠b) (hac:a≠c) (ha:F.hit a q) (hb:F.hit b q) (hc:F.hit c q)
    (missb:¬F.hit (act s b) q) (missc:¬F.hit (act t c) q) :
    Outcome F (algebraMap k E) q a b c (act s b) (act t c) := by
  have ns : q≠act s q := fun h=>missb (h ▸ (sc.hit q b).mpr hb)
  have nt : q≠act t q := fun h=>missc (h ▸ (tc.hit q c).mpr hc)
  have sq : act s q=a+c-q := by
    have hs := laws.reflect hac ns ha hc (hsa ▸ (sc.hit q a).mpr ha) (hsc ▸ (sc.hit q c).mpr hc)
    rw [← hs]; abel
  have tq : act t q=a+b-q := by
    have ht := laws.reflect hab nt ha hb (hta ▸ (tc.hit q a).mpr ha) (htb ▸ (tc.hit q b).mpr hb)
    rw [← ht];abel
  have stq : act s (act t q) = q+act s b-c := by
    rw [tq];change onPt _ (a+b-q)=_;rw [on_sub,on_add]
    change act s a+act s b-act s q=_;rw [hsa,sq];abel
  have tsq : act t (act s q) = q+act t c-b := by
    rw [sq];change onPt _ (a+c-q)=_;rw [on_sub,on_add]
    change act t a+act t c-act t q=_;rw [hta,tq];abel
  refine ⟨?_,?_,root F laws s t sc tc hs comm fixed hsa hta htb ha hb tq,
    root F laws t s tc sc ht comm.symm (fun u hu hv=>fixed u hv hu) hta hsa hsc ha hc sq⟩
  · have he := comm_pt comm q
    rw [stq,tsq] at he
    calc b+act s b = b+c-q+(q+act s b-c) := by abel
         _ = c+act t c := by rw [he];abel
  · apply laws.fourth
    have h' : F.hit (act t a) (act t q) := (tc.hit q a).mpr ha
    rw [hta] at h'
    have h'' : F.hit (act s a) (act s (act t q)) := (sc.hit (act t q) a).mpr h'
    rwa [hsa,stq] at h''

theorem Outcome.map {F:Form E} {G:Form L} {base:k→+*E} {q a b c b' c':Pt E}
    (f:E→+*L) (hc:Compatible F G f) (H:Outcome F base q a b c b' c') :
    Outcome G (f.comp base) (onPt f q) (onPt f a) (onPt f b) (onPt f c) (onPt f b') (onPt f c') where
  midpoint := by simpa using congrArg (onPt f) H.midpoint
  fourth := by simpa using (hc.hit q _).mpr H.fourth
  left := by
    obtain ⟨r,hr⟩ := H.left
    exact ⟨r,by simpa only [RingHom.comp_apply,map_pow,map_mul,hc.disc] using congrArg f hr⟩
  right := by
    obtain ⟨r,hr⟩ := H.right
    exact ⟨r,by simpa only [RingHom.comp_apply,map_pow,map_mul,hc.disc] using congrArg f hr⟩

/-- A particular triple marked by an actual center in the original ambient
field. -/
structure Mark (F:Form L) (a b c q:Pt L) : Prop where
  ab : a≠b
  ac : a≠c
  bc : b≠c
  ha : F.hit a q
  hb : F.hit b q
  hc : F.hit c q

/-- Universal geometry input for center recovery in an extension; theorems
`SplitCircleFields.center_over` and `CartesianCircleFields.center_over` supply
this without further hypotheses on the triple. -/
private def Centers {E L:Type*} [Field E] [Field L] (G:Form L) (f:E→+*L) :=
  ∀{a b c:Pt E} {q:Pt L}, a≠b→a≠c→b≠c→G.hit (onPt f a) q→G.hit (onPt f b) q→G.hit (onPt f c) q→∃v:Pt E,onPt f v=q

variable [CharZero k] [Algebra k L]

abbrev ofF (p:Pt k) : Pt L := onPt (algebraMap k L) p
abbrev ofI (A:IntermediateField k L) (p:Pt A) : Pt L := onPt A.val.toRingHom p
abbrev other (A:IntermediateField k L) [Algebra.IsQuadraticExtension k A] (p:Pt A) : Pt L :=
  ofI A (act (flip k A) p)

/-- Lift only `q` to `A ⊔ B`; everything else already has a specified
representative in one of the two unary fields. -/
private theorem assemble (A B:IntermediateField k L) [Algebra.IsQuadraticExtension k A]
    [Algebra.IsQuadraticExtension k B] (ne:A≠B)
    (F:Form (SupField A B)) (G:Form L) (laws:Laws F)
    (fmap:Compatible F G (A⊔B).val.toRingHom)
    (smap:∀s:Gal((SupField A B)/k),Compatible F F s.toRingEquiv.toRingHom)
    (centers:Centers G (A⊔B).val.toRingHom)
    {q:Pt L} {a:Pt k} {b:Pt A} {c:Pt B} (mark:Mark G (ofF a) (ofI A b) (ofI B c) q)
    (missb:¬G.hit (other A b) q) (missc:¬G.hit (other B c) q) :
    Outcome G (algebraMap k L) q (ofF a) (ofI A b) (ofI B c) (other A b) (other B c) := by
  let C := SupField A B
  let f : C →+* L := (A⊔B).val.toRingHom
  let a₀ := onPt (algebraMap k C) a
  let b₀ := onPt (inl A B).toRingHom b
  let c₀ := onPt (inr A B).toRingHom c
  have ab : a₀≠b₀ := fun h=>mark.ab (congrArg (onPt f) h)
  have ac : a₀≠c₀ := fun h=>mark.ac (congrArg (onPt f) h)
  have bc : b₀≠c₀ := fun h=>mark.bc (congrArg (onPt f) h)
  obtain ⟨u,hu⟩ := centers (a:=a₀) (b:=b₀) (c:=c₀) (q:=q) ab ac bc mark.ha mark.hb mark.hc
  subst q
  obtain ⟨v⟩ := QuadraticFlips.exists_independent A B ne
  have sa : act v.s a₀=a₀ := Prod.ext (v.s.commutes a.1) (v.s.commutes a.2)
  have ta : act v.t a₀=a₀ := Prod.ext (v.t.commutes a.1) (v.t.commutes a.2)
  have tb : act v.t b₀=b₀ := Prod.ext (v.right _) (v.right _)
  have sc : act v.s c₀=c₀ := Prod.ext (v.left' _) (v.left' _)
  have b' : onPt f (act v.s b₀) = other A b :=
    Prod.ext (congrArg f (v.left b.1)) (congrArg f (v.left b.2))
  have c' : onPt f (act v.t c₀) = other B c :=
    Prod.ext (congrArg f (v.right' c.1)) (congrArg f (v.right' c.2))
  have h := orbit F laws v.s v.t (smap _) (smap _) v.s_sq v.t_sq v.comm v.fixed sa ta tb sc ab ac
    ((fmap.hit u a₀).mp mark.ha) ((fmap.hit u b₀).mp mark.hb) ((fmap.hit u c₀).mp mark.hc)
    (fun h=>missb (b' ▸ (fmap.hit u _).mpr h)) (fun h=>missc (c' ▸ (fmap.hit u _).mpr h))
  exact b' ▸ c' ▸ h.map f fmap

/-- Joint seed-field form of the two discriminant-square and extra-corner
conclusions. Applies to any ambient field, in particular the joint mark germ
field; the square witnesses belong to `k` *itself*. -/
theorem joint_split (A B:IntermediateField k L) [Algebra.IsQuadraticExtension k A]
    [Algebra.IsQuadraticExtension k B] (ne:A≠B)
    {q:Pt L} {a:Pt k} {b:Pt A} {c:Pt B} (mark:Mark (split L) (ofF a) (ofI A b) (ofI B c) q)
    (missb:¬SplitCircleFields.hit (other A b) q) (missc:¬SplitCircleFields.hit (other B c) q) :
    Outcome (split L) (algebraMap k L) q (ofF a) (ofI A b) (ofI B c) (other A b) (other B c) :=
  assemble A B ne _ _ split_laws (split_compatible _) (fun _=>split_compatible _)
    (fun {_ _ _ _} => SplitCircleFields.center_over _) mark missb missc

/-- The same obtained directly on real Cartesian towers, before passing to
split coordinates. -/
theorem joint_cart [LinearOrder L] [IsStrictOrderedRing L] (A B:IntermediateField k L)
    [Algebra.IsQuadraticExtension k A] [Algebra.IsQuadraticExtension k B] (ne:A≠B)
    {q:Pt L} {a:Pt k} {b:Pt A} {c:Pt B} (mark:Mark (cart L) (ofF a) (ofI A b) (ofI B c) q)
    (missb:¬CartesianCircleFields.hit (other A b) q) (missc:¬CartesianCircleFields.hit (other B c) q) :
    Outcome (cart L) (algebraMap k L) q (ofF a) (ofI A b) (ofI B c) (other A b) (other B c) :=
  assemble A B ne _ _ cart_laws (cart_compatible _) (fun _=>cart_compatible _)
    (fun {_ _ _ _} => CartesianCircleFields.center_over _) mark missb missc

omit [CharZero k] in
private theorem comparable {A B:IntermediateField k L} (sub:A≤B)
    (F:Form B) (G:Form L) (laws:Laws F) (comp:Compatible F G B.val.toRingHom)
    (centers:Centers G B.val.toRingHom)
    {q:Pt L} {a:Pt k} {b:Pt A} {c:Pt B} (mark:Mark G (ofF a) (ofI A b) (ofI B c) q) :
    ∃r:B,(r:L)^2=G.disc (ofF a) (ofI B c) := by
  let a₀ := onPt (algebraMap k B) a
  let b₀ := onPt (inclusion sub).toRingHom b
  obtain ⟨u,hu⟩ := centers (a:=a₀) (b:=b₀) (c:=c) (q:=q)
    (fun h=>mark.ab (congrArg (ofI B) h)) (fun h=>mark.ac (congrArg (ofI B) h))
    (fun h=>mark.bc (congrArg (ofI B) h)) mark.ha mark.hb mark.hc
  subst q
  exact ⟨F.signed u a₀ c,by
    have h := laws.square ((comp.hit u a₀).mp mark.ha) ((comp.hit u c).mp mark.hc)
    exact (map_pow B.val _ _).symm.trans <| (congrArg B.val h).trans (comp.disc a₀ c)⟩

omit [CharZero k] in
theorem comparable_split {A B:IntermediateField k L} (sub:A≤B)
    {q:Pt L} {a:Pt k} {b:Pt A} {c:Pt B} (mark:Mark (split L) (ofF a) (ofI A b) (ofI B c) q) :
    ∃r:B,(r:L)^2=SplitCircleFields.disc (ofF a) (ofI B c) :=
  comparable sub _ _ split_laws (split_compatible _) (fun {_ _ _ _} => SplitCircleFields.center_over _) mark

omit [CharZero k] in
theorem comparable_cart [LinearOrder L] [IsStrictOrderedRing L] {A B:IntermediateField k L} (sub:A≤B)
    {q:Pt L} {a:Pt k} {b:Pt A} {c:Pt B} (mark:Mark (cart L) (ofF a) (ofI A b) (ofI B c) q) :
    ∃r:B,(r:L)^2=CartesianCircleFields.disc (ofF a) (ofI B c) :=
  comparable sub _ _ cart_laws (cart_compatible _) (fun {_ _ _ _} => CartesianCircleFields.center_over _) mark

end
end Erdos104.FlipCircles
