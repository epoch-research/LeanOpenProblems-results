import Submission.StaticGerms

/-!
# Genuine bounded planar tiles with one repeated roster

This implements the roster enumeration needed by `StaticGerms.transfer`. The
output is indexed by the *actual finite sets* of a retained tile, not by all
possible sites or by subsets of synthetic triples.
-/

noncomputable section
open Finset Filter
namespace Erdos104.StaticGerms

private def index {α : Type*} (F : Finset α) {k : ℕ} (hk : F.card ≤ k) (x : F) : Fin k :=
  Fin.castLE hk (F.equivFin x)

private def read {α : Type*} [Zero α] (F : Finset α) {k : ℕ} (i : Fin k) : α :=
  if h : i.val < F.card then (F.equivFin.symm ⟨i.val,h⟩).val else 0

private lemma index_lt {α : Type*} {F : Finset α} {k : ℕ} (hk : F.card ≤ k) (x : F) :
    (index F hk x).val < F.card := (F.equivFin x).isLt

private lemma read_index {α : Type*} [Zero α] {F : Finset α} {k : ℕ} (hk : F.card ≤ k) (x : F) :
    read F (index F hk x) = x.val := by
  rw [read,dif_pos (index_lt hk x)]; exact congrArg Subtype.val (F.equivFin.symm_apply_apply x)

private lemma read_mem {α : Type*} [Zero α] {F : Finset α} {k : ℕ} {i : Fin k}
    (hi : i.val < F.card) : read F i ∈ F := by
  rw [read,dif_pos hi]; exact (F.equivFin.symm _).2

private lemma read_inj {α : Type*} [Zero α] {F : Finset α} {k : ℕ} {i j : Fin k}
    (hi : i.val < F.card) (hj : j.val < F.card) (h : read F i=read F j) : i=j := by
  rw [read,dif_pos hi,read,dif_pos hj] at h
  exact Fin.ext (congrArg (@Fin.val F.card) (F.equivFin.symm.injective (Subtype.ext h)))

/-- A family of distinct proper centers, with their three original site flags.
There is no padding axiom. In particular, rosters can have different sizes. -/
structure Tile (R : Type*) [Ring R] (w h : ℕ) where
  pts : Fin 3 → Finset (Pt R)
  centers : Finset (Pt R)
  flag : centers → Fin 3 → Pt R
  onRoster : ∀ q r, flag q r ∈ pts r
  onUnit : ∀ q r, UnitPair q.val (flag q r)
  separate : ∀ r t p, p ∈ pts r → p ∈ pts t → r=t
  width : ∀ r, (pts r).card ≤ w
  height : centers.card ≤ h

namespace Tile
variable {R : Type*} [Field R] {w h : ℕ} (T : Tile R w h)

abbrev Site (T : Tile R w h) := (r : Fin 3) × ↥(T.pts r)

def sid (s : T.Site) : Fin 3 × Fin w := (s.1,index _ (T.width _) s.2)
def eid (q : T.centers) : Fin h := index _ T.height q

def profile : Profile (Fin 3×Fin w) (Fin h) where
  sites := univ.filter (fun s ↦ s.2.val < (T.pts s.1).card)
  marks := univ.filter (fun m ↦ m.val < T.centers.card)
  flags := T.centers.attach.biUnion (fun q ↦ univ.image (fun r ↦ (T.eid q,T.sid ⟨r,T.flag q r,T.onRoster q r⟩)))

def coord : Place R (Fin 3×Fin w) (Fin h) where
  site s := read (T.pts s.1) s.2
  center := read T.centers

lemma sid_mem (s : T.Site) : T.sid s ∈ T.profile.sites := mem_filter.mpr ⟨mem_univ _,index_lt (T.width s.1) s.2⟩
lemma eid_mem (q : T.centers) : T.eid q ∈ T.profile.marks := mem_filter.mpr ⟨mem_univ _,index_lt T.height q⟩
lemma flag_mem (q : T.centers) (r : Fin 3) :
    (T.eid q,T.sid ⟨r,T.flag q r,T.onRoster q r⟩) ∈ T.profile.flags :=
  mem_biUnion.mpr ⟨q,mem_attach ..,mem_image.mpr ⟨r,mem_univ _,rfl⟩⟩

lemma sid_inj : Function.Injective T.sid := by
  intro ⟨r,x⟩ ⟨t,y⟩ h; obtain ⟨rfl,ex⟩ := Prod.ext_iff.mp h
  congr 1; apply Subtype.ext
  exact ((read_index (T.width r) x).symm.trans (congrArg (read (T.pts r)) ex)).trans (read_index (T.width r) y)

lemma eid_inj : Function.Injective T.eid := by
  intro p q h; apply Subtype.ext
  exact ((read_index T.height p).symm.trans (congrArg (read T.centers) h)).trans (read_index T.height q)

lemma proper : T.coord.Proper T.profile where
  sites := by
    intro ⟨r,x⟩ hx ⟨t,y⟩ hy hxy
    have h : read (T.pts r) x = read (T.pts t) y := hxy
    have hr : x.val < (T.pts r).card := (mem_filter.mp hx).2
    have ht : y.val < (T.pts t).card := (mem_filter.mp hy).2
    have eq := T.separate r t _ (read_mem hr) (h.symm ▸ read_mem ht)
    subst t; exact Prod.ext rfl (read_inj hr ht h)
  centers p hp q hq := read_inj (mem_filter.mp hp).2 (mem_filter.mp hq).2
  unit e he := by
    obtain ⟨q,_,hh⟩ := mem_biUnion.mp he; obtain ⟨r,_,rfl⟩ := mem_image.mp hh
    change UnitPair (read T.centers (index _ T.height q)) (read (T.pts r) (index _ (T.width r) ⟨T.flag q r,T.onRoster q r⟩))
    simpa only [read_index] using T.onUnit q r

/-- Same parameter sizes, same marked triples on the original rosters, and a
real motion over an extension of `k`. The other two roles genuinely move at
every single active site. Point coordinates are not required to have finite
or nonzero limits in the original affine frame. -/
structure Realization (k : Type*) [Field k] (c : Fin 3) where
  site : T.Site → Pt (Scalar k)
  center : T.centers → Pt (Scalar k)
  injSite : Function.Injective site
  injCenter : Function.Injective center
  hit : ∀ q r, UnitPair (center q) (site ⟨r,T.flag q r,T.onRoster q r⟩)
  fixed : ∀ x : T.pts c, ∃ a b : k, site ⟨c,x⟩ = (diag k a, diag k b)
  moving : ∀ r, r ≠ c → ∀ x : T.pts r,
    Transcendental k (site ⟨r,x⟩).1 ∨ Transcendental k (site ⟨r,x⟩).2

def unpack {k : Type*} [Field k] {c : Fin 3} {D : Place (Scalar k) (Fin 3×Fin w) (Fin h)}
    (hz : Motion T.profile {s | s.1=c} D) : T.Realization k c where
  site s := D.site (T.sid s)
  center q := D.center (T.eid q)
  injSite := fun _ _ h ↦ T.sid_inj (hz.proper.sites (T.sid_mem _) (T.sid_mem _) h)
  injCenter := fun _ _ h ↦ T.eid_inj (hz.proper.centers (T.eid_mem _) (T.eid_mem _) h)
  hit q r := hz.proper.unit _ (T.flag_mem q r)
  fixed x := hz.fixed _ (T.sid_mem ⟨c,x⟩) rfl
  moving r h x := hz.moving _ (T.sid_mem ⟨r,x⟩) h

end Tile

/-- Fully geometric finite-tiles version, with the number of original centers
and all three genuine rosters inherited from one of the input tiles. -/
theorem actual_tiles {R I : Type*} [Field R] {J : I → Type*} (blocks : (i:I) → Finset (J i))
    {w h : ℕ} (T : (i:I) → J i → Tile R w h) (c : Fin 3)
    (hun : ∀ m : ℕ, ∃ i, m ≤ (blocks i).card)
    (hc : ∀ i, ∀ b ∈ blocks i, ∀ b' ∈ blocks i, (T i b).pts c = (T i b').pts c)
    (hm : ∀ i, ∀ b ∈ blocks i, ∀ b' ∈ blocks i, b ≠ b' → ∀ r, r ≠ c →
      Disjoint ((T i b).pts r) ((T i b').pts r)) :
    ∃ i, ∃ b ∈ blocks i, Nonempty ((T i b).Realization (Scalar R) c) := by
  classical
  obtain ⟨P,⟨i,b,hb,eq⟩,D,hD⟩ := transfer blocks (fun i b ↦ (T i b).profile) {s | s.1=c}
    (fun i b ↦ (T i b).coord) hun (fun _ _ _ ↦ Tile.proper _) (by
      intro i b hb b' hb' _ s _ hs
      change read ((T i b).pts s.1) s.2 = read ((T i b').pts s.1) s.2
      rw [(hs : s.1 = c),hc i b hb b' hb']) (by
      intro i b hb b' hb' eq hbb s hs hc'
      have h₁ := (mem_filter.mp hs).2
      have h₂ := (mem_filter.mp (eq ▸ hs : s ∈ (T i b').profile.sites)).2
      intro e
      change read ((T i b).pts s.1) s.2 = read ((T i b').pts s.1) s.2 at e
      exact disjoint_left.mp (hm i b hb b' hb' hbb s.1 hc') (read_mem h₁) (e.symm ▸ read_mem h₂))
  exact ⟨i,b,hb,⟨(T i b).unpack (eq.symm ▸ hD)⟩⟩

end Erdos104.StaticGerms
end
