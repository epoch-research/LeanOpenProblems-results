import Submission.StaticTiles

/-! Build actual bounded tiles from finite retained mark sets with original, separately
indexed role rosters. The static-field realization is transported all the way back to
the original vertex labels, mark IDs and flags. -/
namespace Erdos104.MarkedTiles
open Finset StaticGerms
open scoped StaticGerms
noncomputable section

/-- A genuine placement before extraction. `I r` can be different for each role. -/
structure Frame (R E : Type*) (I : Fin 3 → Type*) where
  center : E ↪ Pt R
  site : (r : Fin 3) → I r ↪ Pt R
  mark : E → (r : Fin 3) → I r

namespace Frame
variable {R E : Type*} {I : Fin 3 → Type*} [Field R] (F : Frame R E I)

/-- Bounded extracted mark block. The roster in a role may contain inactive labels,
which is important when the fixed roster is shared by all blocks. -/
structure Block (w h : ℕ) where
  X : Finset E
  G : (r : Fin 3) → Finset (I r)
  width : ∀ r, (G r).card ≤ w
  height : X.card ≤ h
  covers : ∀ e∈X, ∀ r, F.mark e r ∈ G r
  units : ∀ e∈X, ∀ r, UnitPair (F.center e) (F.site r (F.mark e r))
  roles : ∀ r t, ∀ i∈G r, ∀ j∈G t, F.site r i = F.site t j → r = t

namespace Block
variable {F} {w h : ℕ} (B : F.Block w h)
private def fromPt (q : B.X.map F.center) := (mem_map.mp q.2).choose
private lemma owned (q : B.X.map F.center) : B.fromPt q ∈ B.X := (mem_map.mp q.2).choose_spec.1
private lemma placed (q : B.X.map F.center) : F.center (B.fromPt q)=q.val := (mem_map.mp q.2).choose_spec.2

/-- The finite point/center rosters used by the two-ultrafilter theorem. No labels
are identified when passing from marks to coordinates. -/
def tile : Tile R w h where
  pts := fun r => (B.G r).map (F.site r)
  centers := B.X.map F.center
  flag := fun q r => F.site r (F.mark (B.fromPt q) r)
  onRoster q r := mem_map.mpr ⟨_,B.covers _ (B.owned q) _,rfl⟩
  onUnit q r := B.placed q ▸ B.units _ (B.owned q) r
  separate r t p h₁ h₂ := by
    obtain ⟨i,hi,hip⟩ := mem_map.mp h₁
    obtain ⟨j,hj,hjp⟩ := mem_map.mp h₂
    exact B.roles _ _ _ hi _ hj (hip.trans hjp.symm)
  width r := by simp [B.width r]
  height := by simp [B.height]

@[simp] lemma tile_size (r : Fin 3) : (B.tile.pts r).card = (B.G r).card := card_map ..
@[simp] lemma tile_mass : B.tile.centers.card = B.X.card := card_map ..

def sid (r : Fin 3) (i : B.G r) : B.tile.pts r := ⟨F.site r i,mem_map.mpr ⟨i,i.prop,rfl⟩⟩
def eid (e : B.X) : B.tile.centers := ⟨F.center e,mem_map.mpr ⟨e,e.prop,rfl⟩⟩
@[simp] lemma flag_at (e : B.X) (r : Fin 3) : B.tile.flag (B.eid e) r = F.site r (F.mark e r) := by
  exact congrArg (fun i => F.site r (F.mark i r)) (F.center.injective (B.placed (B.eid e)))

/-- Transferred data on the *original* sites and marks. -/
structure Realization (k : Type*) [Field k] (c : Fin 3) where
  site : ((r : Fin 3) × ↥(B.G r)) → Pt (Scalar k)
  center : B.X → Pt (Scalar k)
  injSite : Function.Injective site
  injCenter : Function.Injective center
  hit : ∀ (e : B.X) (r : Fin 3), UnitPair (center e) (site ⟨r,F.mark e r,B.covers _ e.prop r⟩)
  fixed : ∀ x : B.G c, ∃ a b : k, site ⟨c,x⟩ = (diag k a,diag k b)
  moving : ∀ r, r ≠ c → ∀ x : B.G r, Transcendental k (site ⟨r,x⟩).1 ∨ Transcendental k (site ⟨r,x⟩).2

/-- Pull coordinates and flags back through the roster and mark embeddings. -/
def realize {k : Type*} [Field k] {c : Fin 3} (u : B.tile.Realization k c) : B.Realization k c where
  site s := u.site ⟨s.1,B.sid s.1 s.2⟩
  center e := u.center (B.eid e)
  injSite := by
    intro ⟨r,i⟩ ⟨t,j⟩ H
    have he := u.injSite H
    obtain rfl : r=t := congrArg Sigma.fst he
    have h₁ : B.sid r i = B.sid r j := sigma_mk_injective (β:=fun r => ↥(B.tile.pts r)) he
    have h₂ : F.site r i = F.site r j := congrArg Subtype.val h₁
    exact congrArg (Sigma.mk r) (Subtype.ext ((F.site r).injective h₂))
  injCenter := fun e e' h => Subtype.ext (F.center.injective (congrArg Subtype.val (u.injCenter h)))
  hit e r := by
    have h₁ : B.sid r ⟨F.mark e r,B.covers _ e.prop r⟩ = ⟨B.tile.flag (B.eid e) r,B.tile.onRoster _ _⟩ :=
      Subtype.ext (B.flag_at e r).symm
    change UnitPair (u.center _) (u.site ⟨r,B.sid r _⟩)
    rw [h₁]; exact u.hit (B.eid e) r
  fixed x := u.fixed (B.sid c x)
  moving r hr x := u.moving r hr (B.sid r x)
end Block
end Frame

/-- Repeated original mark blocks imply a two-stage-germ realization with one genuinely
fixed role and every other site moving. Mark count and all flags remain those of one
actually occurring input block. Source, labels and block types may all vary by row. -/
theorem realized {R U : Type*} [Field R] {E : U → Type*} {A : U → Fin 3 → Type*}
    (F : ∀ i, Frame R (E i) (A i)) {J : U → Type*} (B : ∀ i, Finset (J i)) {w h : ℕ}
    (T : ∀ i, J i → (F i).Block w h) (c : Fin 3) (many : ∀ m : ℕ, ∃ i, m ≤ (B i).card)
    (common : ∀ i, ∀ b∈B i, ∀ b'∈B i, (T i b).G c = (T i b').G c)
    (fresh : ∀ i, ∀ b∈B i, ∀ b'∈B i, b ≠ b' → ∀ r, r ≠ c → Disjoint ((T i b).G r) ((T i b').G r)) :
    ∃ i, ∃ b∈B i, Nonempty ((T i b).Realization (Scalar R) c) := by
  obtain ⟨i,b,hb,⟨u⟩⟩ := actual_tiles B (fun i b => (T i b).tile) c many
    (fun i b hb b' hb' => congrArg (Finset.map ((F i).site c)) (common i b hb b' hb'))
    (fun i b hb b' hb' hbb r hr => by
      change Disjoint (map _ _) (map _ _)
      exact (Finset.disjoint_map _).mpr (fresh i b hb b' hb' hbb r hr))
  exact ⟨i,b,hb,⟨(T i b).realize u⟩⟩

end
end Erdos104.MarkedTiles
