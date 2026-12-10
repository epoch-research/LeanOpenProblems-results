import Submission.Light.PLWalkCount
import Submission.Light.PLOrderedCore

/-! # Completed path test, independent of a movable-end support hypothesis -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance pathTestFunDecEq {α β : Type} : DecidableEq (α→β) := fun _ _ => propDecidable _
variable {T U : Page} {P : Pin T} {W : Foot T P} (L : OrderedWitness W) {h : T.lo<T.hi} {K : ℕ}

lemma OrderedWitness.eraseCount (w : Host K) {S : Finset (Restr W w)} (B : Backed W w S) (x) (hx : x∈L.poles) :
    (S.image (off x)).card≤w.n*(K*w.d)^(W.f-1) := by
  obtain ⟨rev,hrev⟩ : ∃ rev, x=L.slot rev 0 := by
    rcases mem_insert.mp hx with hx|ht
    · exact ⟨false,hx.trans (congrArg L.ord (Fin.ext (by simp [idx])))⟩
    · exact ⟨true,(mem_singleton.mp ht).trans (congrArg L.ord (Fin.ext (by simp [idx])))⟩
  have H := walk_keys w.deg S (off x) (fun r i => L.read rev r (i+1)) (j := W.f-1) (by
    intro r hr i hi; exact L.steps w B rev r hr _ (by omega)) (by
    intro r _ s _ same; funext y; obtain ⟨i,hi,e⟩ := L.extent rev y.val
    have hpos : 0 < i := by by_contra! n; apply y.prop; rw [←e,hrev,show i=0 by omega]
    have hh := same (i-1) (by omega); rw [Nat.sub_add_cancel hpos] at hh
    change r (L.slot rev i)=s (L.slot rev i) at hh; rw [e] at hh; exact hh)
  simpa only [Fintype.card_fin] using H

/-- The only positional inputs are an allowed length/direction and the two
pinned endpoints. Restoration, counting, and all core-negation data have been
constructed; no path cap for the predecessor is required for bounded hits. -/
theorem OrderedWitness.test (hk : 0<T.k) (pin : L.Pinned) (D : Tail T U) (len : D.l=T.k ∨ D.l=T.k+1) (K t : ℕ) :
    TestPlan (h := h) D K t W := by
  apply TestPlan.path (by have := L.short; omega)
  let J := t*(D.A.card+T.vertices.card)+D.A.card+D.l+4
  apply movable_peel W L.poles J J _ (fun w x hx => L.eraseCount w (backed (h := h) hk Subset.rfl) x hx)
  intro w C sub fl mo; have B := backed hk sub
  let row := L.row D w len
  have dist := row.distinct
  have hrow : row.shift+1≤W.f := by omega
  apply L.state D w B len t
  · let k := W.f-row.shift-1
    have H := walk_keys w.deg C (suffix W.f row.shift (L.read row.reverse)) (fun r i => L.read row.reverse r (row.shift+1+i)) (j := k) (by
      intro r hr i hi; dsimp [k] at hi; simpa [Nat.add_assoc] using L.steps w B row.reverse r hr (row.shift+1+i) (by omega)) (by
      intro r _ s _ eq; funext i; exact eq i (by have := i.isLt; dsimp [k]; omega))
    rw [Fintype.card_fin] at H; apply le_trans _ H; apply card_le_card; intro p hp; simpa only [mem_image] using hp
  · dsimp only []; intro v; apply walk_pinned w.deg C _ (L.steps w B row.reverse) _ hrow v
    intro r _ s _ eq; funext x; obtain ⟨i,hi,e⟩ := L.extent row.reverse x; have H := eq i hi
    change r (L.slot _ i)=s (L.slot _ i) at H; rwa [e] at H
  · dsimp only []; intro r hr F hF
    exact L.restore B pin fl mo D row.reverse row.shift row.small row.fits r hr F (by dsimp [J]; omega)

end
end PP.PL
