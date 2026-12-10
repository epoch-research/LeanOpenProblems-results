import Submission.RankSequence12
import Submission.AffineSource12

/-! Literal field coordinates and supported tags on the initial finite
windows. Both the field restriction and the sampling support preserve the
same points: there is no need for a redraw that happens to be consistent
between independently drawn windows. -/
namespace Erdos101.WindowScene12
open AffineSource12 Exhaust12 Finset SeedCoords12 PrimaryGeo12
variable {E L F : Type*} [Field F]

/-- Data on a family with *one* underlying affine catalog, before choosing
new finite integer ID types. -/
structure Scene {A:E→Finset L} [DecidableEq L] {W:DenseWindows A} (S : Sample W) (F:Type*) [Field F] where
  xy : L→F×F
  tag : ∀ n, (W.marks (S.radius n))→Fin 4→L
  listed : ∀n (e:W.marks (S.radius n)) (l:L), l∈A e ↔ l∈Set.range (tag n e)
  source (n) : Source xy (tag n)

/-- On a selected mark's component mask, choose the affine value of each
represented row directly in the actual coordinate subfield. Its two values
in the original ordered field agree with the tagged label there, regardless
of which selected occurrence was used. -/
theorem subfield_xy [LinearOrder F] [IsStrictOrderedRing F] {A:E→Finset L} {w:E×Fin 4→F×F}
    (N:Names w (fun l e=>l∈A e)) (Q:Set E) (keep:L→Prop)
    (out : ∀l:Subtype keep,∃e∈Q,l.val∈A e) (B:IntermediateField ℚ F)
    (mem : ∀e∈Q,∀i,(w (e,i)).1∈B ∧ (w (e,i)).2∈B) :
    ∃y:Subtype keep→B×B,∀l,map2 (algebraMap B F) (y l)=w (N.repr l.val) := by
  have h (l:Subtype keep) : (w (N.repr l.val)).1∈B ∧ (w (N.repr l.val)).2∈B := by
    obtain ⟨e,he,hl⟩ := out l; obtain ⟨i,hi⟩ := (N.listed _ _).mp hl
    rw [←hi,N.repr_point]; exact mem _ he _
  exact ⟨fun l=>(⟨_,(h l).1⟩,⟨_,(h l).2⟩),fun l=>rfl⟩

/-- Crop labels to the selected component, marks to the chosen windows,
and use any faithful exact field of definition of the resulting affine
coordinates. The parent `Pattern` is only needed on the full retained
pre-component event type, not on every selected subtype afresh. -/
noncomputable def from_named [LinearOrder F] [IsStrictOrderedRing F] {A:E→Finset L} {w:E×Fin 4→F×F}
    (Z:FinitelyDrawn w) (N:Names w (fun l e=>l∈A e)) (Q:Set E) (keep:L→Prop) [DecidablePred keep]
    (marked:∀e∈Q,∀l∈A e, keep l) [DecidableEq (Subtype keep)]
    (W:DenseWindows (fun e => (A e).subtype keep)) (S:Sample W)
    (stay : ∀n,∀e∈W.marks (S.radius n),e∈Q)
    {G:Type*} [Field G] (f:G→+*F) (y:Subtype keep→G×G) (eq : ∀l,map2 f (y l)=w (N.repr l.val)) : Scene S G := by
  let u (n) (e:W.marks (S.radius n)) (i:Fin 4) : Subtype keep :=
    ⟨N.id (e.val,i),marked _ (stay _ _ e.2) _ ((N.listed _ _).2 ⟨i,rfl⟩)⟩
  refine { xy := y, tag := u, listed := ?_, source := ?_ }
  · intro n e l
    simp only [Finset.mem_subtype]
    rw [N.listed]; constructor
    · rintro ⟨i,hi⟩; exact ⟨i,Subtype.ext hi⟩
    · rintro ⟨i,hi⟩; exact ⟨i,congrArg Subtype.val hi⟩
  · intro n
    exact restrict (named Z N) f (Function.Embedding.subtype _) (Function.Embedding.subtype _) y (u n) eq (fun _ _=>rfl)

namespace Scene
variable [DecidableEq L] {A:E→Finset L} {W:DenseWindows A} {S:Sample W} (D:Scene S F)

abbrev V (S:Sample W) (n:ℕ) := ↥(W.sites (S.radius n))
abbrev H (S:Sample W) (n:ℕ) := ↥(W.marks (S.radius n))

def x (n : ℕ) (e:H S n) (i:Fin 4) : V S n :=
  ⟨D.tag n e i,W.inside _ _ e.2 ((D.listed n _ _).2 ⟨i,rfl⟩)⟩

def pt (n:ℕ) (v:V S n) := hom (D.xy v.val)

theorem native (n:ℕ) : Source (fun v:V S n=>D.xy v.val) (D.x n) :=
  restrict (D.source n) (RingHom.id F) (Function.Embedding.refl _) (Function.Embedding.subtype _)
    _ _ (fun _=>rfl) (fun _ _=>rfl)

theorem slot_iff (n) (e:H S n) (l:V S n) : l.val∈A e.val ↔ l∈Set.range (D.x n e) := by
  rw [D.listed]; constructor
  · rintro ⟨i,hi⟩; exact ⟨i,Subtype.ext hi⟩
  · rintro ⟨i,hi⟩; exact ⟨i,congrArg Subtype.val hi⟩

open scoped Classical in
/-- Cardinal degrees are the original unweighted event degrees, measured
on truthful distinct mark IDs. -/
theorem degree_eq (n) (l:V S n) :
    (Finset.univ.filter fun e:H S n=>l∈Set.range (D.x n e)).card = degree A (W.marks (S.radius n)) l.val := by
  rw [degree,Exhaust12.star]
  let U := W.marks (S.radius n)
  let X := Finset.univ.filter (fun e:H S n=>l∈Set.range (D.x n e))
  have eq : X.map (Function.Embedding.subtype _) = U.filter (fun e=>l.val∈A e) := by
    ext e; constructor
    · intro h; obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨v.2,(D.slot_iff _ _ _).2 (Finset.mem_filter.mp hv).2⟩
    · intro h; obtain ⟨hu,hp⟩ := Finset.mem_filter.mp h
      exact Finset.mem_map.mpr ⟨⟨e,hu⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.slot_iff _ _ _).1 hp⟩,rfl⟩
  simpa only [Finset.card_map] using congrArg Finset.card eq

open scoped Classical in
/-- Full no-five pair-span cardinality, valid for unmarked as well as
marked secants, in these exact finite ID types. -/
theorem pair_cap (n) (l k:V S n) (hne:l≠k) :
    ((Finset.univ:Finset (V S n)).filter fun v => D.pt n v∈Submodule.span F {D.pt n l,D.pt n k}).card ≤ 4 := by
  apply (D.native n).cap hne
  intro v hv; apply (in_hom _ _ _).2
  obtain ⟨a,b,hh⟩ := Submodule.mem_span_pair.mp (Finset.mem_filter.mp hv).2
  exact ⟨a,b,hh.symm⟩

theorem models_ex (n) (e:H S n) (r:Equiv.Perm (Fin 4)) : ∃ a b:F, D.pt n (D.x n e (r 0)) = a • D.pt n (D.x n e (r 1)) + b • D.pt n (D.x n e (r 2)) := by
  apply (in_hom _ _ _).1
  exact ((D.native n).trace _ (r.injective.ne (by decide : (1:Fin 4)≠2)) _).1 ⟨r 0,rfl⟩

end Scene
end Erdos101.WindowScene12
