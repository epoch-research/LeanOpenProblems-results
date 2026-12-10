import Submission.E101.Field.PeriodsRank
import Submission.E101.Process.CoreRank

/-! # Apply descent to an actual peeled incidence template

Use the *parent* path units on `Core.label` columns. A useful economy in the
component selection: each independent component constant is itself an
offset motion on the core. Hence the very same Gram ceiling bounds the
number of parent components met by the peeled crop. One can take a largest
fiber **after** peeling: no second degree estimate is needed.
-/
namespace E101.Periods
open Gauge Process Module Submodule Matrix LinearMap
noncomputable section
variable {W S I T : Type*} {K : Subfield ℝ}

/-- Pull a table back along its *actual* site and wire names. -/
def pullDrawing (D : Drawing W S) (s : T → S) (w : I → W) (L : T → Fin 4 ↪ I)
    (role : ∀ p j, w (L p j) = D.wire (s p) j) : Drawing I T where
  wire := L
  v := D.v ∘ w
  h := D.h ∘ w
  pos := D.pos ∘ s
  inc p j := by simpa only [Function.comp_apply,role] using D.inc (s p) j
  transverse p := by simpa only [Function.comp_def,role] using D.transverse (s p)

def Scale.pull {D : Drawing W S} (N : Scale K D) (s : T → S) (w : I → W) (L : T → Fin 4 ↪ I) (role) :
    Scale K (pullDrawing D s w L role) where
  u := N.u ∘ w
  pos i := N.pos (w i)
  normalized := by
    rintro i j k ⟨p,a,b,d,hab,had,hbd,rfl,rfl,rfl⟩
    change coeff D.v N.u (w (L p a)) (w (L p b)) (w (L p d)) ∈ K
    rw [role,role,role]; exact N.normalized (Scale.rowEdge _ hab had hbd)

theorem role_connected (D : Drawing W S) (p : S) (a b : Fin 4) :
    Connected (drawingEdges D) (D.wire p a) (D.wire p b) := by
  by_cases e : a = b; · exact e ▸ Connected.refl _
  have aux : ∀ i j : Fin 4, ∃ k : Fin 4, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,hk,hl⟩ := aux a b; exact .edge (Scale.rowEdge p e hk hl)

/-- If the color of a wire is constant on every *whole* pencil, independently
varying the offsets by color costs that many dimensions in the actual lab. -/
theorem colors_le_nullity {J : Type*} [Fintype W] [Fintype J] (D : Drawing W S) (f : W → J)
    (onto : Function.Surjective f) (mono : ∀ p j, f (D.wire p j) = f (D.wire p 0)) :
    Fintype.card J ≤ Gram.nullity (Gram.fourJacobian D.wire D.v fun p => (D.pos p).1) := by
  let F : (J → ℝ) →ₗ[ℝ] (W × Fin 2 → ℝ) :=
    { toFun := fun x t => if t.2 = 0 then x (f t.1) else 0
      map_add' := fun x y => by funext t; by_cases h : t.2 = 0 <;> simp [h]
      map_smul' := fun a x => by funext t; by_cases h : t.2 = 0 <;> simp [h] }
  let U := ker (Gram.fourJacobian D.wire D.v (fun p => (D.pos p).1)).mulVecLin
  have mem (x : J → ℝ) : F x ∈ U := by
    apply (Gram.mem_ker_fourJacobian_iff _ _ _ _ (fun p => (D.transverse p).ne (by decide))).2
    exact fun p => ⟨x (f (D.wire p 0)),0,fun j => by simp [F,mono]⟩
  have inj : Function.Injective (F.codRestrict U mem) := by
    intro x y e; funext j; obtain ⟨i,rfl⟩ := onto j
    exact congrFun (congrArg Subtype.val e) (i,0)
  simpa only [Module.finrank_pi] using finrank_le_finrank_of_injective inj

namespace Crop
open CodeGraph

/-- The already post-critical record. Any later keep bits select rows *of*
this parent, not a graph on which we recompute the normalizations. -/
abbrev parent (x : Code) : Base := (x, fun _ => true)
abbrev read (x : Code) (i : Flag) := C (parent x) (repOf x i)
abbrev color (x : Code) (p : Cell) := ref (parent x) (label x p 0)

variable {x : Code} {n : ℕ} {S₀ : Finset Cell} {gap B θ : ℝ}

abbrev Wire (n : ℕ) (x : Code) (S₀ : Finset Cell) := ↥(Core.names (Core.table n x) S₀)

def tableDrawing (V : Valid gap x) (hg : 0 < gap) (hS : S₀ ⊆ Core.liveRows n x) : Drawing (Wire n x S₀) S₀ :=
  pullDrawing (drawing (z := parent x) V hg) (fun p => ⟨p.val,(Core.mem_liveRows.mp (hS p.property)).2,rfl⟩)
    Subtype.val (Core.label V hS) (fun _ _ => rfl)

def tableScale (V : Valid gap x) (hg : 0 < gap) (hc : ClosedIn K (edges (parent x)) x.vel)
    (hS : S₀ ⊆ Core.liveRows n x) : Scale K (tableDrawing V hg hS) :=
  (scale V hg hc).pull _ _ _ (fun _ _ => rfl)

/-- Rank of this one *finite* physical Jacobian, not of the full-flag system. -/
theorem gram_bound (h : Core.Pass gap B θ n x) (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ) :
    let D := tableDrawing h.1 hg (Core.crop_sub hθ.le n x (gap := gap) (B := B))
    Gram.nullity (Gram.fourJacobian D.wire D.v fun p => (D.pos p).1) ≤ Core.rankBound gap B θ := by
  let S₀ := Core.crop gap B θ n x
  have hS : S₀ ⊆ Core.liveRows n x := Core.crop_sub hθ.le ..
  let D := tableDrawing h.1 hg hS
  have hn : 0 < (n : ℝ) := by by_contra! e; have := h.2.1; nlinarith only [this,mul_nonpos_of_nonneg_of_nonpos hθ.le e]
  have H := Gram.visible_lab_nullity D.wire D.v D.h (fun p => (D.pos p).1) (fun p => (D.pos p).2)
    (B := B) (θ := θ) (s₀ := 1) (V := 1) (t₀ := 0) hn h.2.1 zero_lt_one hg zero_le_one
    (by rw [Fintype.card_coe]; exact Core.crop_name_bound hB.le hθ.le ..)
    (fun p => by change |(x.pos p).1 - 0| ≤ _; simpa only [sub_zero] using (Core.pos_bounds x (Core.mem_liveRows.mp (hS p.property)).1).1)
    (fun i => Core.speed_bound x i) D.inc
    (fun p a b hab => by change gap ≤ |x.vel (Core.label h.1 hS p a) - x.vel (Core.label h.1 hS p b)|; simpa only [Core.core_speed] using Core.core_port h.1 hS 0 p a b hab)
    (fun i => by change _ ≤ ((Gram.marks (Core.label h.1 hS) i).card : ℝ); rw [Core.marks_card]; exact Core.crop_rich hθ.le n x i i.property)
    (fun p q hpq => by change (1 : ℝ)^2 ≤ ((x.pos q).1-(x.pos p).1)^2+((x.pos q).2-(x.pos p).2)^2
                       simpa [Motion.FlagCore.time,Motion.FlagCore.height,Core.flagCore] using Core.core_separated h.1 hS 0 p q hpq)
  exact Nat.cast_le.mp (H.trans (Nat.le_ceil (Core.rankCost gap B θ)))

theorem finite_list (V : Valid gap x) (hg : 0 < gap) (hc : ClosedIn K (edges (parent x)) x.vel)
    (hB : 0 < B) (hθ : 0 < θ) (l : I → Flag) (hl : ∀ j, (l j).1 ∈ Core.crop gap B θ n x) :
    finrank K (NameSpan K (read x ∘ l)) ≤ Core.rankBound gap B θ := by
  classical
  by_cases h : Core.Pass gap B θ n x
  · let S₀ := Core.crop gap B θ n x
    have hS : S₀ ⊆ Core.liveRows n x := Core.crop_sub hθ.le ..
    let N := tableScale V hg hc hS
    let pick (j : I) := Core.label V hS ⟨(l j).1,hl j⟩ (l j).2
    have hr : NameSpan K (read x ∘ l) ≤ NameSpan K N.C := span_mono fun _ ⟨j,hj⟩ => ⟨pick j,hj⟩
    have := Module.Finite.span_of_finite K (Set.finite_range N.C)
    exact (finrank_mono hr).trans (N.nameSpan_le_nullity.trans (gram_bound h hg hB hθ))
  · have : IsEmpty I := ⟨fun j => Finset.notMem_empty _ (Core.crop_of_fail h ▸ hl j)⟩
    unfold NameSpan; rw [Set.range_eq_empty,span_empty,finrank_bot]; exact Nat.zero_le _

theorem ref_role (V : Valid gap x) (hg : 0 < gap) {p : Cell} (hp : x.live p = true) (a : Role) :
    ref (parent x) (label x p a) = color x p := root_eq_of_connected _ (rowEdges_symm _)
      (role_connected (drawing (z := parent x) V hg) ⟨p,hp,rfl⟩ a 0)

theorem color_count (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ) (n : ℕ) (x : Code) :
    ((Core.crop gap B θ n x).image (color x)).card ≤ Core.rankBound gap B θ := by
  classical
  by_cases h : Core.Pass gap B θ n x
  · let S₀ := Core.crop gap B θ n x
    have hS : S₀ ⊆ Core.liveRows n x := Core.crop_sub hθ.le ..
    let D := tableDrawing h.1 hg hS
    let c (i : Wire n x S₀) := ref (parent x) i.val
    let f (i : Wire n x S₀) : Set.range c := ⟨_,Set.mem_range_self i⟩
    have mono (p : S₀) (a : Role) : f (D.wire p a) = f (D.wire p 0) :=
      Subtype.ext (ref_role h.1 hg (Core.mem_liveRows.mp (hS p.property)).2 a)
    have H := colors_le_nullity D f (fun ⟨_,i,hi⟩ => ⟨i,Subtype.ext hi⟩) mono
    have incl (i : S₀.image (color x)) : i.val ∈ Set.range c := by
      obtain ⟨p,hp,e⟩ := Finset.mem_image.mp i.property; exact ⟨D.wire ⟨p,hp⟩ 0,e⟩
    let emb (i : S₀.image (color x)) : Set.range c := ⟨_,incl i⟩
    have hc := Fintype.card_le_of_injective emb (fun i j e => Subtype.ext (congrArg (fun a : Set.range c => a.val) e))
    rw [Fintype.card_coe] at hc; exact hc.trans (H.trans (gram_bound h hg hB hθ))
  · simp [Core.crop_of_fail h]

end Crop
end
end E101.Periods
