import Submission.Light.PLGeometry
import Submission.Light.PLRegion

/-! # Upper counting a key determined by a connected subcollection of slots -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance imageCountFunDecEq {α β : Type} : DecidableEq (α→β) := fun _ _ => propDecidable _
variable {T : Page} {P : Pin T} {W : Foot T P} {K : ℕ} {w : Host K} {S : Finset (Restr W w)}

lemma Backed.keyCount {Y : Type} (H : Backed W w S) {U : Finset Pos} (sub : U⊆W.dom) (ne : U.Nonempty) (conn : Linked U (Touch T))
    (key : Restr W w→Y) (det : ∀ f∈S, ∀ g∈S, (∀ x (hx : x∈U), f ⟨x,sub hx⟩=g ⟨x,sub hx⟩) → key f=key g) :
    (S.image key).card≤w.n*(K*w.d)^(U.card-1) := by
  let A := S.image key
  have pick (q : A) := mem_image.mp q.prop
  let rep (q : A) := (pick q).choose
  have ok (q : A) : rep q∈S ∧ key (rep q)=q.val := (pick q).choose_spec
  obtain ⟨u,hu⟩ := ne
  let val (q : A) := regionRead (rep q) ⟨u,sub hu⟩
  have eval (q : A) (x) (hx : x∈U) : val q x=rep q ⟨x,sub hx⟩ := region_on _ _ (sub hx)
  have edges q (_ : q∈(univ : Finset A)) x (hx : x∈U) y (hy : y∈U) (he : Touch T x y) : w.G.Adj (val q x) (val q y) := by
    rw [eval _ _ hx,eval _ _ hy]; exact H.edge _ (ok q).1 _ _ he
  have sep (q : A) (_ : q∈(univ : Finset A)) (r : A) (_ : r∈(univ : Finset A)) (e : ∀ x∈U,val q x=val r x) : q=r := by
    apply Subtype.ext; apply (ok q).2.symm.trans; apply Eq.trans _ (ok r).2
    apply det _ (ok q).1 _ (ok r).1; intro x hx; simpa only [eval _ _ hx] using e x hx
  have bound v := pin_upper w.deg conn univ val edges sep hu v
  have H := (card_le_fibres (univ : Finset A) (fun q => val q u) (fun v _ => bound v)).trans (Nat.mul_le_mul_right _ (card_le_univ _))
  simpa only [card_univ,Fintype.card_coe,Fintype.card_fin,A] using H

lemma Backed.atPosCount (H : Backed W w S) (conn : Linked W.dom (Touch T)) (u : W.dom) (z : Fin w.n) :
    (slice S (fun r => r u) z).card≤(K*w.d)^(W.dom.card-1) := by
  let val (r : Restr W w) := regionRead r u
  have edges (r) (hr : r∈S) x (hx : x∈W.dom) y (hy : y∈W.dom) (he : Touch T x y) : w.G.Adj (val r x) (val r y) := by rw [show val r x=r ⟨_,hx⟩ from region_on _ _ hx,show val r y=r ⟨_,hy⟩ from region_on _ _ hy]; exact H.edge _ hr _ _ he
  have hh := pin_upper w.deg conn S val edges (fun r _ s _ h => funext fun x => (region_on r u x.prop).symm.trans ((h x x.prop).trans (region_on s u x.prop))) u.prop z
  apply le_trans _ hh; apply card_le_card; intro p hp; have e := mem_slice.mp hp
  exact mem_slice.mpr ⟨e.1,(region_on p u u.prop).trans e.2⟩

end
end PP.PL
