import Submission.FiniteCode17Grid
import Submission.RankDiagram17

/-!
# Exact real windows and the ordinary Euclidean input bridge

No clipping of roots to interior boxes is needed. Reduction is injective on every fixed
finite subset of the integer plane for all sufficiently large side lengths. On such a
window the actual finite center/label coordinates draw the diagram, simultaneously for
*every* root, including at the seam. This file constructs `RankDiagram.SampleWindows`.
-/

open Filter Finset Function
open Erdos104.ExactCompact.Plane

namespace Erdos104.Stationary

namespace Torus

private theorem intCast_inj_of_sub_lt {m : ℕ} {a b : ℤ} (h : (b-a).natAbs < m)
    (he : (a : ZMod m) = (b : ZMod m)) : a = b :=
  (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 he) h)).symm

/-- A fixed finite window has no identifications modulo `m` once `m` is large. -/
theorem eventually_injOn_reduce (W : Finset Grid) : ∀ᶠ m : ℕ in atTop, Set.InjOn (reduce m) (↑W : Set Grid) := by
  have H : ∀ᶠ m : ℕ in atTop, ∀ a ∈ W, ∀ b ∈ W, reduce m a = reduce m b → a = b := by
    apply (eventually_all_finset W).2; intro a _
    apply (eventually_all_finset W).2; intro b _
    filter_upwards [eventually_gt_atTop (b.1-a.1).natAbs,eventually_gt_atTop (b.2-a.2).natAbs] with m hx hy he
    exact Prod.ext (intCast_inj_of_sub_lt hx (congrArg (fun t : Torus m => t.1) he))
      (intCast_inj_of_sub_lt hy (congrArg (fun t : Torus m => t.2) he))
  exact H.mono fun _ h _ ha _ hb => h _ ha _ hb

theorem injOn_site {m : ℕ} {W : Set Grid} (hW : Set.InjOn (reduce m) W) (r : Torus m) : Set.InjOn (site r) W :=
  fun _ ha _ hb he => hW ha hb (add_left_cancel he)

end Torus

namespace FiniteArray

open Torus
variable {m : ℕ} [NeZero m] (A : FiniteArray m)

/-- The real constraints to be used on a finite stage. -/
structure Geometry (P : Finset (Polynomial ℚ)) : Prop where
  center_inj : Injective A.center
  unit : ∀ s : A.FSlot, distSq (A.label s) (A.center s.1) = 1
  avoids : ∀ (u : A.occupied) (i j : Role), i ≠ j → ∀ f ∈ P, f ≠ 0 →
    Polynomial.aeval (distSq (A.label (u,i)) (A.label (u,j))) f ≠ 0

/-- Use actual point data at occupied roots; there are no conditions at the dummy values. -/
noncomputable def drawCenter (r : Torus m) (u : Grid) : ℝ × ℝ :=
  if h : site r u ∈ A.occupied then A.center ⟨_,h⟩ else 0

noncomputable def drawLabel (r : Torus m) (a : Slot) : ℝ × ℝ :=
  if h : site r a.1 ∈ A.occupied then A.label (A.project r a h) else 0

theorem hasWindow {P : Finset (Polynomial ℚ)} (h : A.Geometry P) {W : Finset Grid}
    (hW : Set.InjOn (reduce m) W) (r : Torus m) : RankDiagram.HasWindow (A.code r) W P := by
  refine ⟨A.drawCenter r, A.drawLabel r, ⟨?_,?_,?_,?_⟩⟩
  · intro u hu v hv he
    obtain ⟨huW,hu⟩ := hu
    obtain ⟨hvW,hv⟩ := hv
    have hu' := (A.marked_iff ..).1 hu
    have hv' := (A.marked_iff ..).1 hv
    rw [drawCenter,drawCenter,dif_pos hu',dif_pos hv'] at he
    exact injOn_site hW r huW hvW (congrArg Subtype.val (h.center_inj he))
  · intro s t _ _ hs ht
    have hs' := (A.active_iff ..).1 hs
    have ht' := (A.active_iff ..).1 ht
    simp [drawLabel, hs', ht', A.same_iff]
  · intro s _ hs
    have hs' := (A.active_iff ..).1 hs
    simpa only [drawLabel,drawCenter,dif_pos hs',project] using h.unit (A.project r s hs')
  · intro u _ hu i j hij f hf hne
    have hu' := (A.marked_iff ..).1 hu
    simpa only [drawLabel,dif_pos hu',project] using h.avoids ⟨_,hu'⟩ i j hij f hf hne

theorem sampleWindows {m : ℕ → ℕ} [∀ n, NeZero (m n)] (B : ∀ n, FiniteArray (m n))
    (hm : Tendsto m atTop atTop) (hgeom : ∀ P, ∀ᶠ n in atTop, (B n).Geometry P) :
    RankDiagram.SampleWindows (fun n => (B n).code) := by
  intro W P
  filter_upwards [hm.eventually (eventually_injOn_reduce W),hgeom P] with n hinj hg
  exact (B n).hasWindow hg hinj

/-- If roles name distinct labels at a site (as in the rich-center arrays), a zero
spatial displacement really fixes the slot; it cannot hide part of a longer cycle. -/
theorem same_role_iff (distinct : ∀ u : A.occupied, Injective (fun i : Role => A.label (u,i)))
    (r : Torus m) (u : Grid) (i j : Role) : Same (A.code r) (u,i) (u,j) ↔ Marked (A.code r) u ∧ i = j := by
  constructor
  · intro hs
    obtain ⟨hu,_,he⟩ := (A.same_iff ..).1 hs
    exact ⟨(A.marked_iff ..).2 hu,distinct ⟨_,hu⟩ he⟩
  · rintro ⟨hu,rfl⟩; exact (A.same_refl_iff ..).2 hu

theorem shortReturn_one_of_zero_jump (distinct : ∀ u : A.occupied, Injective (fun i : Role => A.label (u,i)))
    {r : Torus m} {u : Grid} {i j : Role} (h : Next (A.code r) (u,i) (u,j)) : ShortReturn (A.code r) 1 (u,i) := by
  obtain rfl := ((A.same_role_iff distinct ..).1 (A.next_endpoints h).2.2).2
  exact ⟨1,by simp,(u,i),h,rfl⟩

/-- Transport the ordinary finite geometric hypotheses along an injective ranking. -/
theorem geometry_ofRank {I : Type*} [Fintype I] (B : RankedSites I m) {P : Finset (Polynomial ℚ)}
    (hc : Injective B.center) (hu : ∀ s, distSq (B.label s) (B.center s.1) = 1)
    (ha : ∀ (u : I) (i j : Role), i ≠ j → ∀ f ∈ P, f ≠ 0 →
      Polynomial.aeval (distSq (B.label (u,i)) (B.label (u,j))) f ≠ 0) : (ofRank B).Geometry P := by
  constructor
  · exact hc.comp B.siteEquiv.symm.injective
  · intro s
    obtain ⟨t,rfl⟩ := B.slotEquiv.surjective s
    simpa only [ofRank_label,RankedSites.slotEquiv_fst,ofRank_center] using hu t
  · intro u i j hij f hf hne
    obtain ⟨a,rfl⟩ := B.siteEquiv.surjective u
    change Polynomial.aeval (distSq ((ofRank B).label (B.slotEquiv (a,i)))
      ((ofRank B).label (B.slotEquiv (a,j)))) f ≠ 0
    simpa only [ofRank_label] using ha a i j hij f hf hne

end FiniteArray

namespace RankedSites

/-- Cartesian pair of an ordinary point in the mathlib real Euclidean plane. -/
def coords (p : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (p 0,p 1)

theorem coords_injective : Injective coords := by
  intro x y h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

@[simp] theorem distSq_coords (p q : EuclideanSpace ℝ (Fin 2)) : distSq (coords p) (coords q) = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp [coords,distSq,Real.dist_eq]

/-- Input adapter for `FiniteInput.Array`-shaped data. Point labels are converted
injectively; no metric on a product with the max norm is used. -/
def onEuclideanFinset {m : ℕ} (U : Finset (Torus.Square m)) (q : ↥U → EuclideanSpace ℝ (Fin 2))
    (p : ↥U × Role → EuclideanSpace ℝ (Fin 2)) (e : Equiv.Perm (↥U × Role)) (he : ∀ s, p (e s) = p s) :
    RankedSites ↥U m := onFinset U (coords ∘ q) (coords ∘ p) e (fun s => congrArg coords (he s))

theorem geometry_onEuclideanFinset {m : ℕ} [NeZero m] (U : Finset (Torus.Square m))
    (q : ↥U → EuclideanSpace ℝ (Fin 2)) (p : ↥U × Role → EuclideanSpace ℝ (Fin 2))
    (e : Equiv.Perm (↥U × Role)) (he : ∀ s, p (e s) = p s) {P : Finset (Polynomial ℚ)}
    (hq : Injective q) (hu : ∀ s, dist (p s) (q s.1) = 1)
    (ha : ∀ (u : U) (i j : Role), i ≠ j → ∀ f ∈ P, f ≠ 0 →
      Polynomial.aeval (dist (p (u,i)) (p (u,j)) ^ 2) f ≠ 0) :
    (FiniteArray.ofRank (onEuclideanFinset U q p e he)).Geometry P := by
  apply FiniteArray.geometry_ofRank
  · exact coords_injective.comp hq
  · intro s; change distSq (coords _) (coords _) = 1; simp [hu]
  · intro u i j hij f hf hne
    change Polynomial.aeval (distSq (coords _) (coords _)) f ≠ 0
    simpa only [distSq_coords] using ha u i j hij f hf hne

end RankedSites
end Erdos104.Stationary
