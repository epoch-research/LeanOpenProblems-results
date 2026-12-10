import Submission.Light.PLLeader

/-! # Passing from positional certificates to host-local reference data

The Q-projection is an actual restriction, not an auxiliary choice of one
reference in each leaf tuple. All properties below only concern references
which extend a page; restoration may still use the entire core reservoir. -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance geometryFunDecEq {α γ : Type} : DecidableEq (α → γ) := fun _ _ => propDecidable _
variable {T : Page} {P : Pin T} {W : Foot T P} {h : T.lo<T.hi} {K : ℕ} {w : Host K} {S : Finset (Restr W w)}

structure Backed {T : Page} {P : Pin T} (W : Foot T P) {K : ℕ} (w : Host K) (S : Finset (Restr W w)) : Prop where
  inj : ∀ r∈S, Function.Injective r
  edge : ∀ r∈S, ∀ a b : W.dom, Touch T a b → w.G.Adj (r a) (r b)
  shade : ∀ r∈S, ∀ a : W.dom, w.col (r a)=flipN (depth T a) w.b

theorem backed {h : T.lo<T.hi} (hk : 0<T.k) (hh : S ⊆ (pages T h w).image W.proj) : Backed W w S := by
  have facts (r) (hr : r∈S) := mem_image.mp (hh hr)
  have val (f : Row T (Fin w.n)) (x : W.dom) : W.proj f x=read h f x := by simp [Foot.proj,read,W.sub x.prop]
  constructor
  · intro r hr a b eq; obtain ⟨f,hf,rfl⟩ := facts r hr; apply Subtype.ext
    exact (mem_pages.mp hf).1 (W.sub a.prop) (W.sub b.prop) ((val f a).symm.trans (eq.trans (val f b)))
  · intro r hr a b ha; obtain ⟨f,hf,rfl⟩ := facts r hr; rw [val,val]; rcases ha with he|he
    · exact (mem_pages.mp hf).2.1 _ he
    · exact ((mem_pages.mp hf).2.1 _ he).symm
  · intro r hr a; obtain ⟨f,hf,rfl⟩ := facts r hr; rw [val,page_side hk w.proper (mem_pages.mp hf).2.1 (W.sub a.prop),(mem_pages.mp hf).2.2]

/-- The retained Q positions, the true nonconnector roots represented in Q,
and a geometric orientation check (only the pinned root at `D.pin` is needed). -/
structure FixedQ {T : Page} {P : Pin T} (W : Foot T P) (D : Middle T) where
  Q : Finset W.dom
  rep : D.X → Q
  distinct : Function.Injective rep
  parity : (depth T (rep ⟨D.pin,D.pinX⟩).val.val)%2=(depth T D.pin)%2

variable {D : Middle T} (L : FixedQ W D)

def FixedQ.restrict {V : Type} (r : W.dom→V) (p : L.Q) := r p.val

def FixedQ.values {V : Type} (q : L.Q→V) (x : Pos) :=
  if hx : x∈D.X then q (L.rep ⟨x,hx⟩) else q (L.rep ⟨D.pin,D.pinX⟩)

theorem FixedQ.on_roots {V : Type} (q : L.Q→V) {x : Pos} (hx : x∈D.X) : L.values q x=q (L.rep ⟨x,hx⟩) := dif_pos hx

theorem FixedQ.geom (A : Backed W w S) {q : L.Q→Fin w.n} (hq : q∈S.image L.restrict) :
    Set.InjOn (L.values q) D.X ∧ w.col (L.values q D.pin)=flipN (depth T D.pin) w.b ∧
    ∀ z : L.Q, (∀ a : D.X, z≠L.rep a) → q z∉D.X.image (L.values q) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy he; rw [L.on_roots _ hx,L.on_roots _ hy] at he
    exact congrArg Subtype.val (L.distinct (Subtype.ext (A.inj _ hr he)))
  · rw [L.on_roots _ D.pinX]; change w.col (r _) = _; rw [A.shade _ hr,flip_mod_two,flip_mod_two (depth T D.pin),L.parity]
  · intro z hz hn; obtain ⟨x,hx,eq⟩ := mem_image.mp hn; rw [L.on_roots _ hx] at eq
    exact hz ⟨x,hx⟩ (Subtype.ext ((A.inj _ hr eq).symm))

/-- Q plus actual keys leave `r` additional positions, each adjacent to
one of the keys. This is the counting argument specific to the shifted cuts. -/
structure Fringe {T : Page} {P : Pin T} (W : Foot T P) (Q : Finset W.dom) (Z : Type) (r : ℕ) where
  key : Z → W.dom
  extra : Fin r → W.dom
  near : Fin r → Z
  edge : ∀ i, Touch T (key (near i)).val (extra i).val
  cover : ∀ x : W.dom, x∈Q ∨ (∃ z, x=key z) ∨ ∃ i, x=extra i

/-- Count *per actual tuple*, not per tuple of artificial short ends. -/
theorem fringe_bound {Q : Finset W.dom} {Z : Type} {r : ℕ} (F : Fringe W Q Z r)
    {S : Finset (Restr W w)} (A : Backed W w S) (q : Q→Fin w.n) (v : Z→Fin w.n) :
    let R := slice (slice S (fun f (i : Q) => f i.val) q) (fun f i => f (F.key i)) v
    R.card ≤ (K*w.d)^r := by
  let R := slice (slice S (fun f (i : Q) => f i.val) q) (fun f i => f (F.key i)) v
  have facts f (hf : f∈R) : f∈S ∧ (∀ i : Q, f i.val=q i) ∧ ∀ i, f (F.key i)=v i := by
    obtain ⟨h1,h2⟩ := mem_slice.mp hf; obtain ⟨h3,h4⟩ := mem_slice.mp h1
    exact ⟨h3,congrFun h4,congrFun h2⟩
  let enc (f : R) (i : Fin r) : ↥(w.G.neighborFinset (v (F.near i))) := ⟨f.val (F.extra i),by
    have hh := A.edge _ (facts _ f.prop).1 _ _ (F.edge i)
    rw [(facts _ f.prop).2.2] at hh; exact (w.G.mem_neighborFinset ..).mpr hh⟩
  have hinj : Function.Injective enc := by
    intro f g he; apply Subtype.ext; funext x; rcases F.cover x with h|⟨i,rfl⟩|⟨i,rfl⟩
    · exact ((facts _ f.prop).2.1 ⟨x,h⟩).trans ((facts _ g.prop).2.1 ⟨x,h⟩).symm
    · exact ((facts _ f.prop).2.2 i).trans ((facts _ g.prop).2.2 i).symm
    · exact congrArg Subtype.val (congrFun he i)
  calc R.card = Fintype.card R := (Fintype.card_coe R).symm
       _ ≤ _ := Fintype.card_le_of_injective enc hinj
       _ = ∏ i : Fin r, w.G.degree (v (F.near i)) := by simp only [Fintype.card_pi,Fintype.card_coe,SimpleGraph.card_neighborFinset_eq_degree]
       _ ≤ ∏ _i : Fin r, K*w.d := prod_le_prod' (fun i _ => w.deg _)
       _ = _ := by simp

end
end PP.PL
