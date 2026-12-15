import Submission.Density

/-!
# Balanced profiles and the local density bound

Apply the density bound also after exposing part of a track.  This
controls the width of a position conditional on earlier labels, when
the next transversal is specified.
-/
namespace EP713
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}
    {P : Profile} {r : Route V} {k : ℕ} {x y t c : V} {w : ℝ}

structure Balanced (P : Profile) (w : ℝ) : Prop where
  pos : 0 < w
  small : w < 1
  p : P.p = 1
  q : P.q = 1
  m : P.m = 2 - 2*w
  z : P.z = 1
  a : P.a = w
  b : P.b = w
  h : P.h = w

namespace Balanced
lemma flip (B : Balanced P w) : Balanced P.flip w :=
  ⟨B.pos,B.small,B.q,B.p,B.m,B.z,B.b,B.a,B.h⟩

lemma turn (B : Balanced P w) (i : ℕ) : Balanced (P.turn i) w := by
  rcases P.turn_alt i with e|e <;> rw [e]
  · exact B
  · exact B.flip

lemma wide (B : Balanced P w) : P.Wide := by
  constructor <;> linarith [B.pos,B.small,B.a,B.b,B.h,B.p,B.q,B.m]

lemma gain (B : Balanced P w) : P.gain = 1 + w := by
  rw [Profile.gain,B.m,B.a,B.b,B.h,B.p,B.q]; ring
end Balanced

/-- Given the two incidences with a box, sample the opposite vertex and the
color independently over it. -/
lemma fork_step (R : Room G d) (hz : d {L,M} = 0) (hL : G.Adj L x) (hM : G.Adj M y)
    (ht : G.Adj t x) (hu : G.Adj t y) {a b : ℝ}
    (ha : relD d {t} {x} = a) (hb : relD d {t} {y} = b) :
    ∃ u c l r, CellStep G d L M ⟨d {x},d {y},d {t},d {x},a,b,a,l,r⟩ x u t c := by
  obtain ⟨f,hf,_,hfm⟩ := R.copyLM {t} {x} hz
  obtain ⟨g,hg,_,_⟩ := R.copyLM {t} {x,f y} hz
  have hft := hf.fix t (mem_singleton_self _)
  have hgt := hg.fix t (mem_singleton_self _)
  have fy := hf.dim {y,t}
  have gx := hg.dim {x,t}
  simp only [image_insert,image_singleton,hft,hgt] at fy gx
  refine ⟨f y,g x,d {x,g x},d {f y,g x},hL,hfm ▸ hf.adj hM,ht,hft ▸ hf.adj hu,
    hgt ▸ hg.adj ht,rfl,?_,rfl,?_,?_,?_,?_,rfl,rfl,?_⟩
  · dcalc [hf.dim {y}]
  · dcalc [hg.dim {x}]
  · dcalc [ha]
  · dcalc [fy,hb]
  · dcalc [gx,ha]
  · dcalc [hf.fresh1 y,hg.fresh1 x,ha,hb]

/-- Density inequality with labels sampled on the left side. -/
lemma fork_density (R : Room G d) (hz : d {L,M} = 0) (hne : L ≠ M) (hL : G.Adj L x)
    (hM : G.Adj M y) (ht : G.Adj t x) (hu : G.Adj t y) {a b : ℝ}
    (ha : relD d {t} {x} = a) (hb : relD d {t} {y} = b)
    (ha' : 0 < a) (hb' : 0 < b) (hx : d {x} < d {t} + a) (hy : d {y} < d {t} + b) :
    2*d {t} + 3*a + b ≤ 3*d {x} + d {y} := by
  obtain ⟨u,c,l,r,H⟩ := fork_step R hz hL hM ht hu ha hb
  have hi := step_density R hz hne ⟨ha',hb',ha',sub_pos.mpr hx,sub_pos.mpr hy⟩ H
  simp only [Profile.gain] at hi
  linarith only [hi]

/-- Nonconcentration in a box. When `t` has its full rank over a
position x even given A, then specifying it either determines x over A,
or takes at least `1-w` away from the uncertainty of x. -/
lemma box_loss (R : Room G d) (hz : d {L,M} = 0) (hne : L ≠ M)
    (B : Balanced P w) (S : CellStep G d L M P x y t c) (A : Finset V)
    (h : relD d (insert x A) {t} = 1-w) :
    relD d (insert t A) {x} = 0 ∨
      1-w ≤ relD d A {x} - relD d (insert t A) {x} := by
  let s := relD d A {x}
  let b := relD d (insert t A) {x}
  by_cases hb : b = 0
  · exact Or.inl hb
  right
  have D := R.toIsDim
  have bp : 0 < b := lt_of_le_of_ne ((D.rel _).nn _) (Ne.symm hb)
  have ha : relD (relD d A) {t} {x} = b := by unfold b; dnorm; ring
  have hu : relD d A {t} = s+1-w-b := by unfold s b; dcalc [h]
  have hs : b < s := by
    have hs' : b ≤ s := D.more (subset_insert ..) _
    refine lt_of_le_of_ne hs' ?_
    intro e
    apply (R.relRoom A).avoid_rectangle S.tx (bp.trans_le hs') (by linarith only [hu,e,B.small])
    change b = relD d A {x} at e
    dcalc [e,ha]
  obtain ⟨f,hf,_,hfm⟩ := R.copyLM {t} A hz
  have hft := hf.fix t (mem_singleton_self _)
  have hw : relD (relD d A) {t} {f y} = w := by
    dcalc [hf.fresh1 y,S.dty,S.dt,B.b]
  have hy : relD d A {f y} ≤ 1 := by
    dcalc [R.rel_bound A {f y},hf.dim {y},S.dy,B.q]
  have hz' := (D.null_union hz A)
  have bound := fork_density (R.relRoom A) (by dcalc [hz']) hne S.onL
    (show G.Adj M (f y) from hfm ▸ hf.adj S.onM) S.tx (hft ▸ hf.adj S.ty) ha hw bp B.pos
    (by change s < _; linarith only [hu,B.small]) (by linarith only [hu,hy,hs])
  change 1-w ≤ s-b
  unfold s at *
  linarith only [hy,hu,bound]

/-- Rank of the boundary in excess of one plus the number of steps. -/
noncomputable def Route.excess (r : Route V) (d : Finset V → ℝ) (k : ℕ) :=
  d (r.boundary k) - k - 1

namespace Track
lemma point_one (H : Track G d L M P r k) (B : Balanced P w) {i : ℕ} (hi : i ≤ k) :
    d {r.p i} = 1 := by
  rcases hi.eq_or_lt with rfl|hi
  · exact H.finish.trans (B.turn _).p
  · exact (H.step i hi).dx.trans (B.turn i).p

lemma color_one (H : Track G d L M P r k) (B : Balanced P w) {i : ℕ} (hi : i < k) :
    d {r.c i} = 1 := (H.step i hi).dc.trans (B.turn i).z

lemma excess_eq (H : Track G d L M P r k) (B : Balanced P w) :
    r.excess d k = k*w - r.latent d k := by
  rw [Route.excess,Route.latent_eq,H.rank,B.gain,H.point_one B (Nat.zero_le k),H.point_one B le_rfl]
  ring

lemma excess_le (H : Track G d L M P r k) (D : IsDim d) (B : Balanced P w) :
    r.excess d k ≤ 1 := by
  rw [Route.excess,Route.boundary]
  linarith only [D.add1 (r.p 0) (insert (r.p k) (r.colors k)),D.add1 (r.p k) (r.colors k),
    H.color_bound D,B.z ▸ H.color_bound D,H.point_one B (Nat.zero_le k),H.point_one B le_rfl]

lemma excess_ge (H : Track G d L M P r k) (R : Room G d) (hz : d {L,M} = 0)
    (hne : L ≠ M) (B : Balanced P w) (hk : 0 < k) : w ≤ r.excess d k := by
  have h := H.latent_bound R hz hne B.wide hk
  rw [B.a,B.b,(B.turn k).a] at h
  rw [H.excess_eq B]
  linarith

lemma point_excess {m n : ℕ} (H : Track G d L M P r (m+n)) (D : IsDim d) (B : Balanced P w)
    (h : relD d (r.boundary (m+n)) {r.p m} = 0) :
    r.excess d m + (r.shift m).excess d n ≤ r.excess d (m+n) := by
  rw [H.excess_eq B,(H.take D (Nat.le_add_right m n)).excess_eq B,
    (H.drop D).excess_eq (B.turn m),Nat.cast_add]
  linarith only [Route.point_pivot D h]
end Track
end EP713
