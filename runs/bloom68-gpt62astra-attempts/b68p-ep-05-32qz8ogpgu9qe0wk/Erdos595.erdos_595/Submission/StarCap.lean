import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# A star lift with no four-clique arrowing the triangle in countably many edge colors

The construction uses two spaces of branches of well-ordered trees. In each, `comb`
provides branches diverging from a trunk at every prescribed level, with the
label of any pair of teeth determined by the earlier tooth.

In the inner space, a cap is an apex and an uncountable rim. The tag of a pair
is constant within the rim and takes a different constant value from the apex
to the rim. Consequently, if the apex of a cap lies on a second cap's rim, the
two rims have at most one common point (`capLimit`). On the other hand, for any
auxiliary pair labeling by sets of colors, `capHom` gives a cap homogeneous in
the auxiliary labeling. Applied to the sets of colors available on pairs of
rim points, this gives the matching incidences in `glue`.

In the outer space, the first difference of two branches selects a cap and
its star gives the edges between the corresponding parts of the graph. The
intersection bound rules out a four-clique. For an arbitrary edge coloring,
`comb` applied to the tables of star colors lets the matching incidences form
a monochromatic triangle.
-/
noncomputable section
namespace StarCap595
open Cardinal Set Function Order

abbrev scale (A : Type) : Cardinal.{0} := Order.succ (max ℵ₀ (#A))
abbrev Big (A : Type) : Type := (scale A).ord.ToType
lemma reg (A : Type) : (scale A).IsRegular := isRegular_succ (le_max_left ..)
lemma mkBig (A : Type) : #(Big A) = scale A := by simp [Big]
lemma ltBig (A : Type) : #A < #(Big A) := by rw [mkBig]; exact (le_max_right ..).trans_lt (lt_succ _)
lemma BigInf (A : Type) : Infinite (Big A) := infinite_iff.2 ((mkBig A).symm ▸ (reg A).aleph0_le)
lemma upper {A : Type} (f : A → Big A) : ∃ b, ∀ a, f a < b := by
  have h : ¬ IsCofinal (range f) := by
    intro h
    have h' := (Order.cof_le h).trans Cardinal.mk_range_le
    rw [Ordinal.cof_toType, (reg A).cof_ord] at h'
    exact (ltBig A).not_ge (mkBig A ▸ h')
  obtain ⟨b,h⟩ := not_isCofinal_iff.mp h
  exact ⟨b, fun a => h _ ⟨a,rfl⟩⟩

abbrev Hist (I : Type) [LT I] (i : I) := {j : I // j < i}
abbrev Br (I L : Type) := Lex (I → L)

lemma fixSpec {I : Type} [LT I] [WellFoundedLT I] {B : I → Type} (P : ∀ i, (∀ j, j < i → B j) → B i → Prop)
    (step : ∀ i f, ∃ b, P i f b) : ∃ F : ∀ i, B i, ∀ i, P i (fun j _ => F j) (F i) := by
  let m i f := (step i f).choose
  let F := wellFounded_lt.fix m
  have e i : F i = m i (fun j _ => F j) := WellFounded.fix_eq ..
  exact ⟨F, fun i => (e i).symm ▸ (step i (fun j _ => F j)).choose_spec⟩

section comb
variable {I C : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I] [Inhabited C]
local notation "L" => Big (I → C)
local notation "Y" => Br I L

def First {A B : Type} [LT A] [LT B] (x y : Br A B) (i : A) : Prop :=
  (∀ k, k < i → x k = y k) ∧ x i < y i

structure Stage (A D M : Type) [LT A] (i : A) where
  hi : M
  tooth : (Hist A i → D) → Br A M

omit [Nonempty I] in
/-- End-homogeneous comb on *all prescribed levels*, via a tree of possible color histories. -/
theorem comb (d : Y → Y → C) : ∃ (z : Y) (x : I → Y),
    (∀ i, First (x i) z i) ∧ ∀ i j, i < j → First (x i) (x j) i ∧ d (x i) (x j) = d (x i) z := by
  classical
  let : Nonempty L := (BigInf (I → C)).nonempty
  let Req (i : I) (prev : ∀ j, j < i → Stage I C L j) (p : Hist I i → C) (b : Y) :=
    ∀ j (hj : j < i), b j = (prev j hj).hi ∧
      d ((prev j hj).tooth (fun k => p ⟨k.1, k.2.trans hj⟩)) b = p ⟨j,hj⟩
  let P (i : I) (prev : ∀ j, j < i → Stage I C L j) (s : Stage I C L i) :=
    (∀ p, s.tooth p i < s.hi) ∧ ∀ p, (∃ b, Req i prev p b) → Req i prev p (s.tooth p)
  have step (i : I) (prev : ∀ j, j < i → Stage I C L j) : ∃ s, P i prev s := by
    let tooth (p : Hist I i → C) : Y := if h : ∃ b, Req i prev p b then h.choose else toLex (fun _ => Classical.arbitrary L)
    obtain ⟨v,hv⟩ := upper (A:= I → C) (fun q => tooth (fun j => q j.1) i)
    refine ⟨⟨v,tooth⟩,fun p => ?_,fun p h => ?_⟩
    · let q (j : I) : C := if hj : j < i then p ⟨j,hj⟩ else default
      have e : (fun j : Hist I i => q j.1) = p := funext fun j => dif_pos j.2
      exact e ▸ hv q
    · change Req i prev p (tooth p)
      unfold tooth; rw [dif_pos h]; exact h.choose_spec
  obtain ⟨S,hs⟩ := fixSpec P step
  let z : Y := toLex (fun j => (S j).hi)
  obtain ⟨p,hp⟩ := fixSpec (B:= fun _ : I => C)
    (fun i prev n => n = d ((S i).tooth (fun k => prev k.1 k.2)) z) (fun _ _ => ⟨_,rfl⟩)
  let x i : Y := (S i).tooth (fun k => p k.1)
  have R (i : I) : Req i (fun j _ => S j) (fun k => p k.1) (x i) :=
    (hs i).2 _ ⟨z, fun j _ => ⟨rfl, (hp j).symm⟩⟩
  have F (i : I) : First (x i) z i := ⟨fun j h => (R i j h).1, (hs i).1 _⟩
  refine ⟨z,x,F,fun i j hij => ⟨⟨fun k hk => ((F i).1 k hk).trans ((F j).1 k (hk.trans hij)).symm, ?_⟩, ?_⟩⟩
  · rw [(F j).1 i hij]; exact (F i).2
  · exact ((R j i hij).2).trans (hp i)
end comb

section delta
variable {I L : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder L]
local notation "Y" => Br I L

def delta (x y : Y) : I := by
  classical
  exact if h : ∃ i, x i ≠ y i then wellFounded_lt.min {i | x i ≠ y i} h else Classical.arbitrary I

omit [LinearOrder L] in
lemma dComm (x y : Y) : delta x y = delta y x := by
  classical
  simp only [delta, ne_comm (a := y _) (b := x _)]

lemma fstD {x y : Y} {i : I} (f : First x y i) : delta x y = i := by
  classical
  let s := {k | x k ≠ y k}
  have hi : i ∈ s := f.2.ne
  have hs : s.Nonempty := ⟨i,hi⟩
  change (if h : s.Nonempty then wellFounded_lt.min s h else _) = i
  rw [dif_pos hs]; apply le_antisymm
  · exact le_of_not_gt (wellFounded_lt.not_lt_min s hi)
  · apply le_of_not_gt; intro h
    exact (wellFounded_lt.min_mem s hs : x _ ≠ y _) (f.1 _ h)

omit [WellFoundedLT I] [Nonempty I] in
lemma fstMin {x y z : Y} {i j : I} (h : First x y i) (h' : First y z j) : First x z (min i j) := by
  refine ⟨fun k hk => (h.1 k (lt_min_iff.mp hk).1).trans (h'.1 k (lt_min_iff.mp hk).2), ?_⟩
  rcases lt_trichotomy i j with l|rfl|l
  · rw [min_eq_left l.le, ← h'.1 i l]; exact h.2
  · simpa using h.2.trans h'.2
  · rw [min_eq_right l.le, h.1 j l]; exact h'.2

lemma dMin {x y z : Y} (xy : x < y) (yz : y < z) : delta x z = min (delta x y) (delta y z) := by
  obtain ⟨i,hi⟩ : ∃ i, First x y i := xy
  obtain ⟨j,hj⟩ : ∃ j, First y z j := yz
  rw [fstD hi,fstD hj]; exact fstD (fstMin hi hj)
end delta

attribute [local instance] BigInf
abbrev J := Set ℕ
abbrev K := Big J
abbrev IKey := Lex (K × K)
abbrev Key := Br IKey (Big (IKey → J))

def tag (x y : Key) : K := (ofLex (delta x y)).1
lemma tagComm (x y : Key) : tag x y = tag y x := congrArg (fun e => (ofLex e).1) (dComm x y)

/-- In the fixed `tag` coloring, the stem (apex-to-rim) tag differs from the rim tag. -/
structure Cap where
  a : Key
  b : J → Key
  rim : K
  stem : K
  diff : stem ≠ rim
  inj : Injective b
  out : ∀ j, a ≠ b j
  base : ∀ i j, i ≠ j → tag (b i) (b j) = rim
  cone : ∀ j, tag a (b j) = stem

lemma many (f : K → J) : ∃ (q : J) (e : J ↪ K), ∀ i, f (e i) = q := by
  have bound : #J < (#K).ord.cof := by rw [mkBig, (reg J).cof_ord]; simpa only [mkBig] using ltBig J
  obtain ⟨q,hq⟩ := Cardinal.infinite_pigeonhole f (aleph0_le_mk K) bound
  obtain ⟨e⟩ : Nonempty (J ↪ (f ⁻¹' {q})) := (Cardinal.le_def ..).mp (hq ▸ (ltBig J).le)
  exact ⟨q, e.trans (Function.Embedding.subtype _), fun i => (e i).2⟩

lemma collision {A B : Type} (f : A → B) (h : ¬ Injective f) : ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra! hn; exact h (fun a b e => Classical.byContradiction fun ne => hn a b ne e)

lemma capHom (d : Key → Key → J) (ds : ∀ x y, d x y = d y x) :
    ∃ (w : Cap) (q : J), (∀ j, d w.a (w.b j) = q) ∧ ∀ i j, i ≠ j → d (w.b i) (w.b j) = q := by
  classical
  obtain ⟨z,x,_,hc⟩ := comb d
  have xm : StrictMono x := fun _ _ h => ⟨_,(hc _ _ h).1⟩
  choose q g hg using fun v : K => many (fun u => d (x (toLex (v,u))) z)
  obtain ⟨u,v,ne,same⟩ := collision q (fun h => (ltBig J).not_ge (mk_le_of_injective h))
  obtain ⟨u,v,uv,same⟩ : ∃ (u v : K), u < v ∧ q u = q v :=
    (lt_or_gt_of_ne ne).elim (fun h => ⟨u,v,h,same⟩) (fun h => ⟨v,u,h,same.symm⟩)
  let e0 := toLex (u, g u (∅ : J))
  let e (j : J) := toLex (v, g v j)
  have lt0 (i : J) : e0 < e i := Prod.Lex.toLex_lt_toLex.mpr (Or.inl uv)
  have ei : Injective e := fun a b h => (g v).injective (congrArg (fun k => (ofLex k).2) h)
  have ha (j : J) : tag (x e0) (x (e j)) = u ∧ d (x e0) (x (e j)) = q v := by
    have f := hc _ _ (lt0 j)
    exact ⟨congrArg (fun k => (ofLex k).1) (fstD f.1), f.2.trans ((hg u ∅).trans same)⟩
  have hb0 {i j : J} (h : e i < e j) : tag (x (e i)) (x (e j)) = v ∧ d (x (e i)) (x (e j)) = q v := by
    have f := hc _ _ h
    exact ⟨congrArg (fun k => (ofLex k).1) (fstD f.1), f.2.trans (hg v i)⟩
  have hb (i j : J) (hn : i ≠ j) : tag (x (e i)) (x (e j)) = v ∧ d (x (e i)) (x (e j)) = q v := by
    rcases lt_or_gt_of_ne (ei.ne hn) with l|l
    · exact hb0 l
    · rw [tagComm, ds]; exact hb0 l
  let w : Cap := ⟨x e0,x ∘ e,v,u,uv.ne,xm.injective.comp ei,fun j => (xm (lt0 j)).ne,
    fun i j hn => (hb i j hn).1,fun j => (ha j).1⟩
  exact ⟨w,q v,fun j => (ha j).2,fun i j hn => (hb i j hn).2⟩

instance : Nonempty Cap := by obtain ⟨v,_⟩ := capHom (fun _ _ => ∅) (fun _ _ => rfl); exact ⟨v⟩

/-- Label each pair of keys by the set of colors in which it occurs twice on
one rim. On a homogeneous cap, a repeated rim color is also available on an
apex-to-rim pair. -/
lemma glue (h : Cap → J → ℕ) : ∃ f g i j k, f.b i = g.a ∧ f.b j = g.b k ∧ h f i = h f j ∧ h f j = h g k := by
  let d (x y : Key) : J := {n | ∃ f i j, f.b i = x ∧ f.b j = y ∧ h f i = n ∧ h f j = n}
  have ds (x y : Key) : d x y = d y x := by
    have swap (a b : Key) : d a b ⊆ d b a := by
      rintro n ⟨f,i,j,hi,hj,ni,nj⟩; exact ⟨f,j,i,hj,hi,nj,ni⟩
    exact Set.Subset.antisymm (swap ..) (swap ..)
  obtain ⟨g,q,cone,base⟩ := capHom d ds
  obtain ⟨u,k,ne,eq⟩ := collision (h g) (cantor_injective _)
  have bit : h g k ∈ d (g.b u) (g.b k) := ⟨g,u,k,rfl,rfl,eq,rfl⟩
  rw [base u k ne, ← cone k] at bit
  obtain ⟨f,i,j,hi,hj,ni,nj⟩ := bit
  exact ⟨f,g,i,j,k,hi,hj,ni.trans nj.symm,nj⟩

abbrev Table := J → ℕ
abbrev Lev := Lex (Big Table × Big Cap)
abbrev Outer := Br Lev (Big (Lev → Table))
abbrev N := Outer × Key

def enc : Cap ↪ Big Cap := ((Cardinal.le_def ..).mp (ltBig Cap).le).some
def place (r : Lev) : Cap := invFun enc (ofLex r).2
lemma placeAt (t : Big Table) (v : Cap) : place (toLex (t,enc v)) = v := leftInverse_invFun enc.injective v

lemma recurs {A : Type} (h : Big A → A) : ∃ a, ∀ t, ∃ s, t < s ∧ h s = a := by
  classical
  by_contra! hn
  choose bound hb using hn
  obtain ⟨u,hu⟩ := upper bound
  exact hb (h u) u (hu (h u)) rfl

lemma levelGlue (h : Lev → Table) : ∃ r s i j k, r < s ∧ (place r).b i = (place s).a ∧
    (place r).b j = (place s).b k ∧ h r i = h r j ∧ h r j = h s k := by
  choose H occ using fun v : Cap => recurs (fun t => h (toLex (t,enc v)))
  obtain ⟨f,g,i,j,k,m,b,c,e⟩ := glue H
  obtain ⟨t,_,ht⟩ := occ f (Classical.arbitrary (Big Table))
  obtain ⟨t',lt,ht'⟩ := occ g t
  refine ⟨toLex (t,enc f),toLex (t',enc g),i,j,k,Prod.Lex.toLex_lt_toLex.mpr (Or.inl lt),?_,?_,?_,?_⟩
  · simpa only [placeAt] using m
  · simpa only [placeAt] using b
  · rw [ht]; exact c
  · rw [ht,ht']; exact e

def Arc (u v : N) : Prop := u.1 < v.1 ∧ u.2 = (place (delta u.1 v.1)).a ∧ ∃ i, v.2 = (place (delta u.1 v.1)).b i

def G : SimpleGraph N where
  Adj u v := Arc u v ∨ Arc v u
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ e => (lt_irrefl _) (e.elim And.left And.left)⟩

/-- If the rim of `f` contains the apex of `g`, it cannot also contain two distinct rim points of `g`. -/
lemma capLimit {f g : Cap} {i j k l m : J} (a : f.b i = g.a) (b : f.b j = g.b l) (c : f.b k = g.b m) (d : g.b l ≠ g.b m) : False := by
  have ij : i ≠ j := fun e => g.out l (a.symm.trans ((congrArg f.b e).trans b))
  have jk : j ≠ k := fun e => d (b.symm.trans ((congrArg f.b e).trans c))
  have lm : l ≠ m := fun e => d (congrArg g.b e)
  have one := f.base i j ij
  have two := f.base j k jk
  rw [a,b,g.cone] at one
  rw [b,c,g.base l m lm] at two
  exact g.diff (one.trans two.symm)

lemma keyNe {u v : N} (uv : Arc u v) : u.2 ≠ v.2 := by
  obtain ⟨_,e,i,f⟩ := uv
  rw [e,f]; exact (place _).out i

lemma triUp {u v w : N} (uv : Arc u v) (uw : Arc u w) (vw : Arc v w) : delta u.1 v.1 < delta v.1 w.1 := by
  by_contra! h
  have m := dMin uv.1 vw.1
  rw [min_eq_right h] at m
  obtain ⟨i,ei⟩ := uv.2.2
  have e := uw.2.1
  rw [m] at e
  exact (place (delta u.1 v.1)).out i (uv.2.1.symm.trans (e.trans (vw.2.1.symm.trans ei)))

lemma no4ordered {u v w z : N} (uv : Arc u v) (uw : Arc u w) (uz : Arc u z)
    (vw : Arc v w) (vz : Arc v z) (wz : Arc w z) : False := by
  have h1 := triUp uv uw vw
  have h2 := triUp vw vz wz
  have uwd := dMin uv.1 vw.1
  rw [min_eq_left h1.le] at uwd
  have vzd := dMin vw.1 wz.1
  rw [min_eq_left h2.le] at vzd
  have uzd := dMin uv.1 vz.1
  rw [vzd,min_eq_left h1.le] at uzd
  obtain ⟨i,i0⟩ := uv.2.2
  obtain ⟨j,j0⟩ := uw.2.2
  obtain ⟨k,k0⟩ := uz.2.2
  obtain ⟨l,l0⟩ := vw.2.2
  obtain ⟨m,m0⟩ := vz.2.2
  rw [uwd] at j0; rw [uzd] at k0; rw [vzd] at m0
  exact capLimit (i0.symm.trans vw.2.1) (j0.symm.trans l0) (k0.symm.trans m0) (fun e => keyNe wz (l0.trans (e.trans m0.symm)))

lemma free : G.CliqueFree 4 := by
  classical
  intro t ht
  let s : Finset Outer := t.image Prod.fst
  have inj : Set.InjOn Prod.fst (t : Set N) := by
    intro a ha b hb eq
    by_contra ne
    obtain uv|vu := ht.1 ha hb ne
    · exact uv.1.ne eq
    · exact vu.1.ne eq.symm
  have cc : s.card = 4 := (Finset.card_image_of_injOn inj).trans ht.2
  let e := s.orderEmbOfFin cc
  have pick (i : Fin 4) : ∃ v ∈ t, v.1 = e i := Finset.mem_image.mp (s.orderEmbOfFin_mem cc i)
  choose v vm proj using pick
  have arc {i j : Fin 4} (h : i < j) : Arc (v i) (v j) := by
    have l : (v i).1 < (v j).1 := by rw [proj,proj]; exact e.strictMono h
    exact (ht.1 (vm i) (vm j) (fun eq => l.ne (congrArg Prod.fst eq))).resolve_right (fun a => l.asymm a.1)
  exact no4ordered (u:= v 0) (v:= v 1) (w:= v 2) (z:= v 3) (arc (by decide)) (arc (by decide)) (arc (by decide)) (arc (by decide)) (arc (by decide)) (arc (by decide))

lemma arrow (c : N → N → ℕ) : ∃ u v w, Arc u v ∧ Arc u w ∧ Arc v w ∧ c u v = c u w ∧ c u w = c v w := by
  let T (x y : Outer) (j : J) := c (x,(place (delta x y)).a) (y,(place (delta x y)).b j)
  obtain ⟨z,x,endComb,cmb⟩ := comb T
  let h (r : Lev) := T (x r) z
  obtain ⟨r,s,i,j,k,rs,mid,bot,c1,c2⟩ := levelGlue h
  obtain ⟨f,equal⟩ := cmb r s rs
  let u : N := (x r, (place r).a)
  let v : N := (x s, (place s).a)
  let w : N := (z, (place s).b k)
  have drs := fstD f
  have drz := fstD (endComb r)
  have dsz := fstD (endComb s)
  refine ⟨u,v,w,⟨⟨r,f⟩,?_,i,?_⟩,⟨⟨r,endComb r⟩,?_,j,?_⟩,⟨⟨s,endComb s⟩,?_,k,?_⟩,?_,?_⟩
  · simp only [u,v,drs]
  · simpa only [u,v,drs] using mid.symm
  · simp only [u,w,drz]
  · simpa only [u,w,drz] using bot.symm
  · simp only [v,w,dsz]
  · simp only [v,w,dsz]
  · simpa only [T,h,u,v,w,drs,drz,mid,bot] using (congrFun equal i).trans c1
  · simpa only [T,h,u,v,w,drz,dsz,bot] using c2

/-- Exact graph-union formulation of Erdős 595. -/
theorem positive : ∃ (V : Type) (_ : Infinite V) (H : SimpleGraph V), H.CliqueFree 4 ∧
    ¬ ∃ F : ℕ → SimpleGraph V, (∀ n, (F n).CliqueFree 3) ∧ H = ⨆ n, F n := by
  classical
  have infN : Infinite N := Infinite.of_injective (fun m : Big (Lev → Table) => ((toLex fun _ : Lev => m),Classical.arbitrary Key) : _ → N)
    (fun _ _ eq => congrArg (fun n : N => n.1 (Classical.arbitrary Lev)) eq)
  refine ⟨N,infN,G,free,?_⟩
  rintro ⟨F,good,cov⟩
  let c (x y : N) : ℕ := if h : ∃ n, (F n).Adj x y then h.choose else 0
  have inColor {x y} (a : Arc x y) : (F (c x y)).Adj x y := by
    have adj : G.Adj x y := Or.inl a
    rw [cov,SimpleGraph.iSup_adj] at adj
    unfold c; rw [dif_pos adj]; exact adj.choose_spec
  obtain ⟨u,v,w,uv,uw,vw,c₁,c₂⟩ := arrow c
  have A := inColor uv
  have C := inColor vw
  rw [c₁] at A; rw [← c₂] at C
  exact good (c u w) {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨A,inColor uw,C⟩)

universe u

/-- Relabeling the small witness works in every universe. The proposition here is
literally the target after unfolding `IsCountableUnionOfTriangleFree`. -/
theorem positiveU : ∃ (V : Type u) (_ : Infinite V) (H : SimpleGraph V), H.CliqueFree 4 ∧
    ¬ ∃ F : ℕ → SimpleGraph V, (∀ n, (F n).CliqueFree 3) ∧ H = ⨆ n, F n := by
  obtain ⟨V,hi,H,h4,hn⟩ := positive
  let : Infinite V := hi
  let e : ULift.{u} V ≃ V := Equiv.ulift
  refine ⟨ULift.{u} V,inferInstance,H.comap e.toEmbedding,
    h4.comap (SimpleGraph.Embedding.comap e.toEmbedding H).isContained,?_⟩
  rintro ⟨F,hF,eq⟩
  apply hn
  refine ⟨fun n => (F n).comap e.symm.toEmbedding, fun n =>
    (hF n).comap (SimpleGraph.Embedding.comap e.symm.toEmbedding (F n)).isContained, ?_⟩
  ext x y
  have w := congrArg (fun D : SimpleGraph (ULift.{u} V) => D.Adj (e.symm x) (e.symm y)) eq
  rw [SimpleGraph.iSup_adj]
  exact Iff.of_eq w |>.trans SimpleGraph.iSup_adj

end StarCap595
