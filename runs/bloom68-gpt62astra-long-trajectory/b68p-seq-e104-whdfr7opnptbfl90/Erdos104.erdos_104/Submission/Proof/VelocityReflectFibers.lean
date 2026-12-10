import Submission.Proof.VelocityReflectWall
import Submission.Proof.VelocityReflectElim
import Submission.Proof.VelocityReflectPivot
import Submission.Proof.VelocityReflectCover

/-! # The planar endpoint correspondence is finite-to-finite

The pivot is an arbitrary *fixed jet*, with no wall hypothesis. Only endpoint
positions are free labels. The witnesses are numerical complex velocities and
a single site jet. Nothing in this relation restricts a label to a static list.
-/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped Classical

private theorem velocity_cover {D : ℕ} {G : Plane} (hi : Irreducible G) (hp : 0 < G.natDegree)
    (hd : Bounded D G) (x : ℂ) : Cover D (fun v ↦ value G x v = 0) := by
  let q := G.map (evalRingHom x)
  exact ⟨q.roots.toFinset, q.roots.toFinset_card_le.trans (q.card_roots'.trans (natDegree_map_le.trans hd.1)),
    fun v hv ↦ Multiset.mem_toFinset.mpr ((mem_roots (fiber_ne hi hp x)).mpr hv)⟩

/-- The whole affine intersection with the cleared pullback, including any
spurious points introduced by clearing. No genericity of abscissas. -/
theorem nonfull_intersection {D : ℕ} {G : Plane} (hi : Irreducible G) (hp : 0 < G.natDegree)
    (hd : Bounded D G) {s a : ℂ} (hn : ¬ Full G s a) :
    Cover (18*D^2*D) (fun t : ℂ × ℂ ↦ value G t.1 t.2 = 0 ∧ value (pull D s a G) t.1 t.2 = 0) := by
  obtain ⟨Q,hQ,dQ,h⟩ := pull_eliminant hd hi hp hn
  have hpos := Cover.finset Q.roots.toFinset (Q.roots.toFinset_card_le.trans (Q.card_roots'.trans dQ))
  have hvel (x : ℂ) (_ : x ∈ Q.roots.toFinset) : Cover D (fun t : ℂ × ℂ ↦ t.1 = x ∧ value G x t.2 = 0) := by
    obtain ⟨V,hV,hm⟩ := velocity_cover hi hp hd x
    exact ⟨V.image (Prod.mk x),card_image_le.trans hV,fun ⟨u,v⟩ ⟨he,hv⟩ ↦
      mem_image.mpr ⟨v,hm _ hv,Prod.ext he.symm rfl⟩⟩
  exact (hpos.bind hvel).mono fun ⟨x,v⟩ ⟨hz,hr⟩ ↦
    ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (h x v hz hr)),rfl,hz⟩

namespace Wall
variable {D : ℕ} (W : Wall D)

/-- All wall velocities over *any* continuum endpoint position. -/
theorem velocities (x : ℂ) : Cover (D*D) (W.Hit x) :=
  (Cover.finset _ W.num_curves).bind fun _ hg ↦
    velocity_cover (W.parts.component _ hg).1 (W.parts.component _ hg).2.1 (W.piece_bound _ hg) x

/-- Possible endpoint positions given the center jet, once the explicit tests pass. -/
theorem positions {s a : ℂ} (hs : W.Safe s a) :
    Cover (D*(18*D^2)) (fun y ↦ ∃ v, W.Hit y v ∧ Bar s a y v) := by
  have hc (G : Plane) (hg : G ∈ W.parts.curves) :
      Cover (18*D^2) (fun y ↦ ∃ v, value G y v = 0 ∧ Bar s a y v) := by
    obtain ⟨Q,hQ,hd,he⟩ := nonfull_eliminant (W.piece_bound _ hg) (W.parts.component _ hg).1
      (W.parts.component _ hg).2.1 (W.safe_nonfull hs hg)
    exact ⟨Q.roots.toFinset,Q.roots.toFinset_card_le.trans (Q.card_roots'.trans hd),
      fun y ⟨v,hv,hb⟩ ↦ Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (he _ _ hb hv))⟩
  exact ((Cover.finset _ W.num_curves).bind hc).mono fun y ⟨v,⟨G,hg,hv⟩,hb⟩ ↦ ⟨G,hg,v,hv,hb⟩

def Slot (s a p z : ℂ) : Prop := Trans s p z ∧ ∃ v, W.Hit z v ∧ Bar s a z v

end Wall

/-- Relation on two copies of the position plane, with both pivot transversality tests. -/
def Rel {D : ℕ} (U W : Wall D) (p w x y : ℂ) : Prop := ∃ s a,
  Bar s a p w ∧ U.Safe s a ∧ W.Safe s a ∧ U.Slot s a p x ∧ W.Slot s a p y

theorem Rel.swap {D : ℕ} {U W : Wall D} {p w x y : ℂ} : Rel U W p w x y → Rel W U p w y x :=
  fun ⟨s,a,hp,hu,hw,hx,hy⟩ ↦ ⟨s,a,hp,hw,hu,hy,hx⟩

/-- Fixed endpoint: at most `D²` velocities, two centers, one center velocity,
and `18D³` other positions. -/
theorem rel_cover {D : ℕ} (U W : Wall D) (p w x : ℂ) : Cover (36*D^5) (Rel U W p w x) := by
  let site (v s : ℂ) := ∃ a, Bar s a p w ∧ Bar s a x v ∧ Trans s p x ∧ W.Safe s a
  have centers (v : ℂ) : Cover 2 (site v) := ⟨PairRoots.choices p x,PairRoots.card_choices_le ..,
    fun s ⟨_,hp,hx,ht,_⟩ ↦ PairRoots.mem_choices_of_unit ht.distinct hp.1 hx.1⟩
  let side (v s y : ℂ) := ∃ u, W.Hit y u ∧ Bar s (solveVel p w x v s) y u
  have H (v : ℂ) (_ : U.Hit x v) : Cover (2*(D*(18*D^2))) (fun y ↦ ∃ s, site v s ∧ side v s y) := by
    apply (centers v).bind
    rintro s ⟨a,hp,hx,ht,hs⟩
    have he := solveVel_eq hp hx ht
    exact W.positions (he ▸ hs)
  rw [show 36*D^5 = D*D*(2*(D*(18*D^2))) by ring]
  apply ((U.velocities x).bind H).mono
  rintro y ⟨s,a,hp,_,hs,⟨ht,v,hv,hx⟩,_,u,hu,hy⟩
  exact ⟨v,hv,s,⟨a,hp,hx,ht,hs⟩,u,hu,solveVel_eq hp hx ht ▸ hy⟩

/-- Both continuum fibers, with a uniform polynomial cardinal bound. -/
theorem finite_fibers {D : ℕ} (U W : Wall D) (p w : ℂ) :
    (∀ x, {y | Rel U W p w x y}.Finite ∧ {y | Rel U W p w x y}.ncard ≤ 36*D^5) ∧
    (∀ y, {x | Rel U W p w x y}.Finite ∧ {x | Rel U W p w x y}.ncard ≤ 36*D^5) :=
  ⟨fun x ↦ (rel_cover U W p w x).finite_card,fun y ↦ ((rel_cover W U p w y).mono (fun _ h ↦ h.swap)).finite_card⟩

end
end Audit104.VelocityReflect
