import Submission.RealMarkFrame
import Submission.AdditivePlane

/-! # Uniform additive quotas on ordinary labeled co-unit snapshots

Both the width and the ordered tag group may vary with the physical mark
roster. No compatibility between additive tags and real coordinates is used.
-/
noncomputable section
open Finset
namespace Erdos104.RealMark
open MarkedTiles StaticGerms AdditiveStatic
universe u v w

private structure Row where
  G : Type u
  [grp : AddCommGroup G]
  [ord : LinearOrder G]
  [compat : IsOrderedAddMonoid G]
  n : ℕ
  h : ℕ
  tile : Tile ℝ n h
  tags : Tags tile G

attribute [local instance] Row.grp Row.ord Row.compat

/-- One threshold for *all* ordered tag groups, tiles, tags and widths. -/
theorem all_tiles (H : StaticQuota ℝ) (d : ℕ) :
    ∃ N : ℕ, ∀ (G : Type u) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G],
      ∀ n ≥ N, ∀ h (T : Tile ℝ n h), Tags T G → d*T.centers.card < n^2 := by
  obtain ⟨N,hN⟩ := density_bound (I:=Row.{u}) (Γ:=Row.G) H Row.n Row.h Row.tile Row.tags
    (fun i => cap_of_order i.tile) d
  refine ⟨N,?_⟩; intro G _ _ _ n hn h T g
  let i : Row.{u} := { G:=G, n:=n, h:=h, tile:=T, tags:=g }
  exact hN i hn

variable {E : Type*} {I : Fin 3 → Type*} {F : Frame ℝ E I} {n h : ℕ}

/-- Transport a true labeling on any original block of a marked frame. The
intermediate tag map is arbitrary, including constant on the entire roster. -/
def labelBlock {G : Type*} [AddCommGroup G] (B : F.Block n h)
    (x:I 0→G) (y:I 1→G) (z:I 2→G)
    (hx:Set.InjOn x (B.G 0)) (hz:Set.InjOn z (B.G 2))
    (law:∀ e∈B.X, x (F.mark e 0) + y (F.mark e 1) = z (F.mark e 2)) : Tags B.tile G := by
  let ext (r:Fin 3) (f:I r→G) := Function.extend (F.site r) f (fun _ => 0)
  have hval (r:Fin 3) (f:I r→G) (k:I r) : ext r f (F.site r k) = f k :=
    (F.site r).injective.extend_apply ..
  have hinj (r:Fin 3) (f:I r→G) (hf:Set.InjOn f (B.G r)) : Set.InjOn (ext r f) (B.tile.pts r) := by
    intro a ha b hb h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha; obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    rw [hval,hval] at h; exact congrArg _ (hf hi hj h)
  refine ⟨ext 0 x,ext 1 y,ext 2 z,hinj 0 x hx,hinj 2 z hz,?_⟩
  intro e; obtain ⟨i,hi,hi'⟩ := mem_map.mp e.prop
  let e' : B.X := ⟨i,hi⟩
  have he : B.eid e'=e := Subtype.ext hi'
  rw [←he,B.flag_at,B.flag_at,B.flag_at,hval,hval,hval]; exact law i hi

variable {M:Finset E} {a:E→(r:Fin 3)→I r} {p:(r:Fin 3)→I r→ℂ} {q:E→ℂ}

def Proper.tags (P:Proper M a p q) {n:ℕ} (hn:∀r,(active M a r).card≤n)
    {G:Type*} [AddCommGroup G] (x:I 0→G) (y:I 1→G) (z:I 2→G)
    (hx:Set.InjOn x (active M a 0)) (hz:Set.InjOn z (active M a 2))
    (law:∀e∈M,x (a e 0) + y (a e 1) = z (a e 2)) : Tags (P.block n hn).tile G :=
  labelBlock (P.block n hn) (fun i => x i.val) (fun i => y i.val) (fun i => z i.val)
    (fun i _ j _ h => Subtype.ext (hx i.prop j.prop h)) (fun i _ j _ h => Subtype.ext (hz i.prop j.prop h))
    (fun e _ => law e.val e.prop)

/-- Source-side target: the bound concerns genuine selected mark IDs, not all
formal additive triples. `n` can be a loose parent bound. -/
def Bound (G:Type u) [AddCommGroup G] (N d:ℕ) : Prop :=
  ∀ n≥N, ∀ {E : Type v} {I : Fin 3 → Type w} (M:Finset E) (a:E→(r:Fin 3)→I r)
    (p:(r:Fin 3)→I r→ℂ) (q:E→ℂ), Proper M a p q → (∀r,(active M a r).card≤n) →
    ∀ (x:I 0→G) (y:I 1→G) (z:I 2→G), Set.InjOn x (active M a 0) → Set.InjOn z (active M a 2) →
    (∀e∈M,x (a e 0) + y (a e 1) = z (a e 2)) → d*M.card<n^2

theorem ordered (H:StaticQuota ℝ) (d:ℕ) :
    ∃N:ℕ,∀ (G:Type u) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G], Bound.{u,v,w} G N d := by
  obtain ⟨N,hN⟩ := all_tiles.{u} H d
  refine ⟨N,?_⟩; intro G _ _ _ n hn E I M a p q P hsize x y z hx hz law
  simpa only [P.mass] using hN G n hn _ (P.block n hsize).tile (P.tags hsize x y z hx hz law)

/-- The residue group may have no chosen order: a finite functional separates
both outer active tag lists simultaneously. -/
theorem rational (H:StaticQuota ℝ) (d:ℕ) :
    ∃N:ℕ,∀ (V:Type u) [AddCommGroup V] [Module ℚ V], Bound.{u,v,w} V N d := by
  obtain ⟨N,hN⟩ := all_tiles.{0} H d
  refine ⟨N,?_⟩; intro V _ _ n hn E I M a p q P hsize x y z hx hz law
  obtain ⟨tags⟩ := Tags.project (k:=ℚ) (P.tags hsize x y z hx hz law)
  simpa only [P.mass] using hN ℚ n hn _ _ tags

end Erdos104.RealMark
