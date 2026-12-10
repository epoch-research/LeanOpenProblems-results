import Submission.Light.PLGeometry
import Submission.Light.PLStatic
import Submission.Light.PLRegion

/-! # Unshortened interval references: host-side compiler common to both cuts -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance flatFunDecEq {α β : Type} : DecidableEq (α→β) := fun _ _ => propDecidable _
variable {T : Page} {P : Pin T} {W : Foot T P} {D : Middle T} {h : T.lo<T.hi} {K : ℕ} {w : Host K} {S : Finset (Restr W w)}

/-- When the interval has full-length terminals and cuts the core itself
is a family of maps on the positions of the *restored* interval. -/
structure Flat (W : Foot T P) (D : Middle T) where
  Q : Finset Pos
  M : D.M=W.dom
  sub : Q⊆W.dom
  fixed : D.X⊆Q
  leaves : ∀ x∈W.dom, x∈W.leaves ↔ x∈D.O ∨ x∈D.X
  inT : D.inside⊆T.edges
  conn : Linked W.dom (Touch T)
  connQ : Linked Q (Touch T)
  count : W.f=W.dom.card-1

variable (A : Flat W D)

def Flat.pQ : A.Q := ⟨D.pin,A.fixed D.pinX⟩
def Flat.val {V : Type} (p : W.dom→V) (x : Pos) := regionRead p ⟨D.pin,A.sub A.pQ.prop⟩ x
def Flat.π {V : Type} (p : W.dom→V) (x : A.Q) := A.val p x.val
lemma Flat.onDom {V : Type} (p : W.dom→V) {x : Pos} (hx : x∈W.dom) : A.val p x=p ⟨x,hx⟩ := region_on ..
lemma Flat.adj (B : Backed W w S) {r} (hr : r∈S) {x y : Pos} (hx : x∈W.dom) (hy : y∈W.dom) (he : Touch T x y) :
    w.G.Adj (A.val r x) (A.val r y) := by rw [A.onDom _ hx,A.onDom _ hy]; exact B.edge r hr _ _ he
lemma Flat.inj (B : Backed W w S) {r} (hr : r∈S) : Set.InjOn (A.val r) W.dom := by
  intro x hx y hy eq; rw [A.onDom _ hx,A.onDom _ hy] at eq; exact congrArg Subtype.val (B.inj _ hr eq)
lemma Flat.col (B : Backed W w S) {r} (hr : r∈S) (x : Pos) (hx : x∈W.dom) : w.col (A.val r x)=flipN (depth T x) w.b := by
  rw [A.onDom _ hx]; exact B.shade r hr _

def Flat.xs {V : Type} (q : A.Q→V) := regionRead q A.pQ
lemma Flat.onQ {V : Type} (p : W.dom→V) {x : Pos} (hx : x∈A.Q) : A.xs (A.π p) x=A.val p x := region_on _ _ hx

lemma Flat.qUpper (B : Backed W w S) : (S.image A.π).card ≤ w.n*(K*w.d)^(A.Q.card-1) := by
  have H := region_upper w.deg A.connQ A.pQ S A.val (fun _ hr _ hx _ hy => A.adj B hr (A.sub hx) (A.sub hy))
  rw [Fintype.card_fin] at H; apply le_trans _ H; apply card_le_card; intro p hp; obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨r,hr,funext fun _ => rfl⟩
lemma Flat.pinUpper (B : Backed W w S) (p) (hp : p∈W.dom) (v) : (slice S (fun r => A.val r p) v).card≤(K*w.d)^W.f := by
  rw [A.count]; apply pin_upper w.deg A.conn S A.val (fun _ hr _ hx _ hy => A.adj B hr hx hy) _ hp v
  intro r _ s _ eq; funext x; simpa only [A.onDom _ x.prop] using eq x x.prop

lemma Flat.geom (B : Backed W w S) {q} (hq : q∈S.image A.π) :
    Set.InjOn (A.xs q) D.X ∧ w.col (A.xs q D.pin)=flipN (depth T D.pin) w.b ∧
    ∀ z : A.Q, z.val∉D.X → q z∉D.X.image (A.xs q) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq; refine ⟨?_,?_,?_⟩
  · intro x hx y hy eq; rw [A.onQ _ (A.fixed hx),A.onQ _ (A.fixed hy)] at eq
    exact A.inj B hr (A.sub (A.fixed hx)) (A.sub (A.fixed hy)) eq
  · rw [A.onQ _ (A.fixed D.pinX)]; exact A.col B hr _ (A.sub A.pQ.prop)
  · intro z hz he; obtain ⟨x,hx,eq⟩ := mem_image.mp he; rw [A.onQ _ (A.fixed hx)] at eq
    exact hz ((A.inj B hr (A.sub (A.fixed hx)) (A.sub z.prop) eq) ▸ hx)

/-- Packing/hitting alternative with no motion: choose the avoiding row anew
at *each* forbidden list, never insisting on keeping a reference interior. -/
lemma Flat.restore {t : ℕ} (hk : 0<T.k) (flex : FreshRows (h := h) W w S (D.budget t)) {r} (hr : r∈S)
    {bd xs : Pos→Fin w.n} (cuts : ∀ x∈D.M, x∈D.O → A.val r x=bd x) (fixed : ∀ x∈D.X, A.val r x=xs x) : D.Restores w.G t bd xs := by
  intro F hF; obtain ⟨p,hp,same,fresh⟩ := flex r hr F hF
  have B := backed hk (Subset.rfl : (pages T h w).image W.proj⊆_)
  have agree x (hx : x∈D.M) (hl : x∈D.O ∨ x∈D.X) : A.val p x=A.val r x := by
    have hm : x∈W.dom := A.M ▸ hx; rw [A.onDom _ hm,A.onDom _ hm]; exact same _ ((A.leaves x hm).mpr hl)
  refine ⟨A.val p,A.M ▸ A.inj B hp,fun x hx ho => (agree x hx (Or.inl ho)).trans (cuts x hx ho),
    fun x hx hX => (agree x hx (Or.inr hX)).trans (fixed x hX),?_,?_⟩
  · intro x hx hn hn'; have hm : x∈W.dom := A.M ▸ hx; rw [A.onDom _ hm]; exact fresh _ (fun hl => ((A.leaves x hm).mp hl).elim hn hn')
  · intro e he; exact A.adj B hp (A.M ▸ (D.inner e he).1) (A.M ▸ (D.inner e he).2) (Or.inl (A.inT he))

include A in
lemma Flat.zero {t : ℕ} (hk : 0<T.k) (no : D.O=∅) : Peel W h K (NoCutState D W t) := by
  apply static_peel W (D.budget t); intro w S sub flex ne; obtain ⟨p,hp⟩ := ne
  have B := backed hk sub; have geom := A.geom B (mem_image_of_mem A.π hp)
  exact ⟨A.xs (A.π p),geom.1,geom.2.1,A.restore hk flex hp (by simp [no]) (fun x hx => (A.onQ _ (A.fixed hx)).symm)⟩

end
end PP.PL
