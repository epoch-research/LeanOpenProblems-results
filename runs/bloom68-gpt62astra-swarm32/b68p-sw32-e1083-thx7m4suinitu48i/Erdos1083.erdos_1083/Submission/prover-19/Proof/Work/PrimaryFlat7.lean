import Submission.Proof.Work.SplitHom2
import Submission.Proof.Work.SplitRoot32
import Submission.Proof.Work.FlatMaskPrice21

/-! # Flat critical traces on an actual positive split chart

Use the *same* native affine window for the regularity certificates, the
marked rows and every saturated trace.  The homogeneous polars we feed to the
flat divisor bound are obtained from the complete opposite carrier, including
its grade-zero part.  Only selected edges need to be high or marked on the
window.  Both price-scene orientations retain the original parent labels.
-/
noncomputable section
namespace Erdos1083.PrimaryFlat7
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 SplitShore32 FlatCorePackages21
open Module (finrank)
open Finset QuadraticMap MvPolynomial
open scoped Classical

abbrev Slot (n : ℕ) := Option (Fin n)
abbrev total (d e f : ℕ) := (d-e)+(d-f)
abbrev σn (d e : ℕ) := width d (e+1)

/-- Literal geometric outputs of the cone-of-regular-piece theorem; `H` is the affine
projection test (no monotonicity, definability or counting postulate is needed here).
The defining support need not equal the entire real zero locus of the equations. -/
structure Patch (n h D F : ℕ) (S : Set (Pt n)) (H : Set (Pt n) → ℕ → Prop) where
  P : Set (MvPolynomial (Slot n) ℝ)
  deg : ∀ p ∈ P, p.totalDegree ≤ D
  cert : ∀ j : Fin ((h+1)+1) ↪ Slot n, ∃ p : MvPolynomial (Fin ((h+1)+1)) ℝ,
    p ≠ 0 ∧ p.totalDegree ≤ F ∧ ∀ z, (∀ q ∈ P, eval z q = 0) → eval (z ∘ j) p = 0
  tan : ∀ z ∈ S, finrank ℝ (FlatDivisor.tangent P (RootSlice.gradeOne z)) ≤ h+1
  full : ∀ m (L : Space (Slot n → ℝ)), finrank ℝ L = m+1 → H {z ∈ S | RootSlice.gradeOne z ∈ L} m →
    ∀ w ∈ L, ∀ p ∈ P, eval w p = 0

section Shore
variable {d e f D F : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V} {X Y Xc Yc : Finset (Space V)}
  (t : Shore B X Y (e+1)) (hd : finrank ℝ V = 2*d+2)
  {H : Set (Pt (σn d e)) → ℕ → Prop} {S : Set (Pt (σn d e))}
  (w : Patch (σn d e) (total d e f) D F S H)

/-- The true chart trace at every affine point, not a test just on a finite sample. -/
theorem trace_eq (U : Space V) :
    {z ∈ S | RootSlice.gradeOne z ∈ SplitHom2.cut t (chart t hd) U} =
    {z ∈ S | eval z (hit t hd U) = 0} := by
  ext z
  simp only [Set.mem_ofPred_eq, SplitHom2.gradeOne_mem_cut_iff, eval_hit]

include w in
/-- Convert same-window high tests into the price scene on *exactly* the supplied
original tester and marked-row sublists. The second conclusion certifies that every
actual crossed hit passes its scene test (hence in particular every selected hit). -/
theorem scene (hn : B.Nondegenerate) (he : e ≤ d) (hf : f ≤ d) (hh : 2 ≤ total d e f)
    (hYc : Yc ⊆ Y) (ranks : ∀ j ∈ Yc, finrank ℝ j = f+1)
    (marks : ∀ u ∈ Xc, point t hd u ∈ S)
    (high : ∀ j ∈ Yc, H {z ∈ S | eval z (hit t hd j) = 0} (total d e f - 1)) :
    ∃ g : FlatMaskPrice21.Scene D F (total d e f) f Xc Yc (Slot (σn d e)),
      ∀ (a : Xc) (j : Yc), eval (point t hd a.val) (hit t hd j.val) = 0 → g.x a ∈ flat g.A j.val := by
  let c := chart t hd
  let A := c.homLift.dualMap.comp B
  have eqf (j : Space V) : SplitHom2.cut t c j = flat A j := SplitHom2.cut_eq_dualCoannihilator t c j
  have hj (j : Yc) : finrank ℝ (SplitHom2.cut t c j.val) = total d e f := by
    have hc := (SplitHom2.regular_homCut t c _ (t.reg_polar ⟨j.val,hYc j.prop⟩)).1
    change finrank ℝ (SplitHom2.cut t c j.val) = finrank ℝ (B.orthogonal j.val) - (e+1) at hc
    have hp := PolarRanks28.finrank_orthogonal_add hn j.val
    have hr := ranks j.val j.prop
    dsimp only [total]
    omega
  let g : FlatMaskPrice21.Scene D F (total d e f) f Xc Yc (Slot (σn d e)) := {
    hh := hh
    coord := by simp only [Slot, Fintype.card_option, Fintype.card_fin, σn, width, total]; omega
    A := A
    rankY := fun j ↦ ranks j.val j.prop
    pair := by
      intro j k
      simpa only [A, Module.finrank_fintype_fun_eq_card] using
        (SplitHom2.pairRank t c hn j.val (hYc j.prop) k.val (hYc k.prop))
    x := fun a ↦ RootSlice.gradeOne (point t hd a.val)
    P := w.P
    deg := w.deg
    full := by
      intro j
      rw [← eqf]
      apply w.full (total d e f - 1)
      · rw [hj]; omega
      · rw [trace_eq t hd]
        exact high j.val j.prop
    tan := fun a ↦ w.tan _ (marks a.val a.prop)
    cert := w.cert }
  refine ⟨g, fun a j h ↦ ?_⟩
  change RootSlice.gradeOne (point t hd _) ∈ flat A _
  rw [← eqf, SplitHom2.gradeOne_mem_cut_iff]
  exact (eval_hit t hd _ _).mp h

end Shore

section Root
variable {d e f L D F : ℕ} {i : SplitInput RealCanon d e f L} {X Y : Finset (Space i.A.V)}
  (Z : Finset (Space i.A.V × Space i.A.V))

/-- Both positive and negative indices exhaust the actual ambient dimension. -/
theorem nondegenerate (i : SplitInput RealCanon d e f L) : (AmbientForm i.A).Nondegenerate := by
  rw [nondegenerate_associated_iff, nondegenerate_iff_radical_eq_bot, ← Submodule.finrank_eq_zero]
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := i.A.Q)
  rw [i.hpos,i.hneg,i.hdim] at h
  omega

/-- Only endpoint images of the given mask participate in the divisor count. The full
ordinary relation, including its parent-tested exemption, is not recomputed. -/
theorem blue_scene (T : Charts i X Y 1 0) (he : e ≤ d) (hf : f ≤ d) (hh : 2 ≤ total d e f)
    {H : Set (Pt (σn d e)) → ℕ → Prop} {S : Set (Pt (σn d e))} (w : Patch _ (total d e f) D F S H)
    (eligible : Z ⊆ (splitFamily RealCanon d e f L).flags i) (ends : Z ⊆ X ×ˢ Y)
    (marks : ∀ z ∈ Z, T.rx z.1 ∈ S)
    (high : ∀ z ∈ Z, H {x ∈ S | eval x (T.redEq z.2) = 0} (total d e f - 1)) :
    ∃ g : FlatMaskPrice21.Scene D F (total d e f) f (Z.image Prod.fst) (Z.image Prod.snd) (Slot (σn d e)),
      ∀ (a : Z.image Prod.fst) (j : Z.image Prod.snd), (a.val, j.val) ∈ Z → g.x a ∈ flat g.A j.val := by
  have hy : Z.image Prod.snd ⊆ Y := by
    rintro j h; obtain ⟨z,hz,rfl⟩ := mem_image.mp h; exact (mem_product.mp (ends hz)).2
  obtain ⟨g,hg⟩ := scene (Xc:=Z.image Prod.fst) T.red i.hdim w (nondegenerate i) he hf hh hy
    (fun j hj ↦ T.blue_rank j (hy hj))
    (by rintro a ha; obtain ⟨z,hz,rfl⟩ := mem_image.mp ha; exact marks z hz)
    (by rintro j hj; obtain ⟨z,hz,rfl⟩ := mem_image.mp hj; exact high z hz)
  exact ⟨g,fun a j hz ↦ hg a j ((T.selected eligible ends) _ hz).2.1⟩

/-- Same construction with the nonflat blue marker shore. The original ordered mask
is *not* transposed at the price interface. -/
theorem red_scene (T : Charts i X Y 0 1) (he : e ≤ d) (hf : f ≤ d) (hh : 2 ≤ total d e f)
    {H : Set (Pt (σn d f)) → ℕ → Prop} {S : Set (Pt (σn d f))} (w : Patch _ (total d e f) D F S H)
    (eligible : Z ⊆ (splitFamily RealCanon d e f L).flags i) (ends : Z ⊆ X ×ˢ Y)
    (marks : ∀ z ∈ Z, T.by' z.2 ∈ S)
    (high : ∀ z ∈ Z, H {x ∈ S | eval x (T.blueEq z.1) = 0} (total d e f - 1)) :
    ∃ g : FlatMaskPrice21.Scene D F (total d e f) e (Z.image Prod.snd) (Z.image Prod.fst) (Slot (σn d f)),
      ∀ (a : Z.image Prod.snd) (j : Z.image Prod.fst), (j.val, a.val) ∈ Z → g.x a ∈ flat g.A j.val := by
  have hx : Z.image Prod.fst ⊆ X := by
    rintro a ha; obtain ⟨z,hz,rfl⟩ := mem_image.mp ha; exact (mem_product.mp (ends hz)).1
  have hcomm : total d e f = total d f e := Nat.add_comm ..
  rw [hcomm] at w hh high ⊢
  obtain ⟨g,hg⟩ := scene (Xc:=Z.image Prod.snd) T.blue i.hdim w (nondegenerate i) hf he hh hx
    (fun j hj ↦ T.red_rank j (hx hj))
    (by rintro a ha; obtain ⟨z,hz,rfl⟩ := mem_image.mp ha; exact marks z hz)
    (by rintro j hj; obtain ⟨z,hz,rfl⟩ := mem_image.mp hj; exact high z hz)
  exact ⟨g,fun a j hz ↦ hg a j ((T.selected eligible ends) _ hz).2.2.2⟩

end Root
end Erdos1083.PrimaryFlat7
