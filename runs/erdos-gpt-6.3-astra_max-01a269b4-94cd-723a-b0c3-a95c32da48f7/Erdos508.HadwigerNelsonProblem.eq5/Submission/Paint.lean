import Submission.Angle

/-!
Boundary palettes of a dense open coloring. A closed color that crosses
a unit circle rules out its own color at the center, even on its boundary.
-/

open Set Filter Topology Metric
noncomputable section
namespace HN

def pal (S : Cover) (x : ℂ) : Set C := {i | x ∈ S i}

structure Paint (S : Cover) : Prop where
  closed : ∀ i, IsClosed (S i)
  covers : ∀ x, (pal S x).Nonempty
  avoid : ∀ i x y, x ∈ interior (S i) → y ∈ S i → dist x y ≠ 1
  crosses : ∀ {i : C} {K : Set ℂ}, IsPreconnected K → K ⊆ S i →
    ∀ {x a b : ℂ}, a ∈ K → b ∈ K → dist x a < 1 → 1 < dist x b → x ∉ S i

/-- A regular direction on the unit circle of `x`: its boundary palette
is constant on an arc. -/
def Patch (S : Cover) (x : ℂ) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, pal S (rim x s) = pal S (rim x t)

variable {S : Cover} {i j : C} {x y : ℂ} {s t : ℝ}

lemma mk_paint (O : Cover) (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hp : ∀ i x y, x ∈ O i → y ∈ O i → dist x y ≠ 1) :
    Paint (fun i => closure (O i)) := by
  have H {i : C} {x y : ℂ} (hx : x ∈ O i) (hy : y ∈ closure (O i)) : dist x y ≠ 1 := by
    intro e
    have h : ∀ᶠ z in 𝓝 y, x + (z - y) ∈ O i := by
      apply (show ContinuousAt (fun z => x + (z-y)) y by fun_prop).eventually
      exact (ho i).eventually_mem (by simpa)
    obtain ⟨z,hz,hw⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually h).exists
    apply hp i _ _ hw hz
    simpa only [dist_eq_norm, show x + (z-y) - z = x-y by abel] using e
  refine ⟨fun i => isClosed_closure, fun x => ?_, ?_, ?_⟩
  · have h := hd x
    rw [closure_iUnion_of_finite] at h
    exact mem_iUnion.mp h
  · intro i x y hx hy e
    have f : ∀ᶠ z in 𝓝 y, x + (z - y) ∈ interior (closure (O i)) := by
      apply (show ContinuousAt (fun z => x + (z-y)) y by fun_prop).eventually
      exact isOpen_interior.eventually_mem (by simpa)
    obtain ⟨z,hz,hw⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually f).exists
    apply H hz (interior_subset hw)
    rw [dist_comm]
    simpa only [dist_eq_norm, show x + (z-y) - z = x-y by abel] using e
  · intro i K hk hsub x a b ha hb h₁ h₂ hx
    have f : ∀ᶠ z in 𝓝 x, dist z a < 1 ∧ 1 < dist z b :=
      ((isOpen_lt (continuous_id.dist (continuous_const (y := a))) continuous_const).eventually_mem h₁).and
        ((isOpen_lt continuous_const (continuous_id.dist (continuous_const (y := b)))).eventually_mem h₂)
    obtain ⟨z,hz,ha',hb'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually f).exists
    obtain ⟨w,hw,he⟩ := hk.intermediate_value ha hb
      (f := fun w => dist z w) (by fun_prop) ⟨ha'.le, hb'.le⟩
    exact H hz (hsub hw) he

namespace Paint
variable (P : Paint S)
include P

lemma small (i : C) (K : Set ℂ) (hk : IsPreconnected K) (h : K ⊆ S i)
    (x : ℂ) (hx : x ∈ K) (y : ℂ) (hy : y ∈ K) : dist x y ≤ 1 := by
  exact le_of_not_gt fun gt => P.crosses hk h hx hy (by simp : dist x x < 1) gt (h hx)

/-- Palettes are upper semicontinuous. -/
lemma shrink (x : ℂ) : ∀ᶠ y in 𝓝 x, pal S y ⊆ pal S x := by
  change ∀ᶠ y in 𝓝 x, ∀ i, y ∈ S i → x ∈ S i
  rw [eventually_all]
  intro i
  by_cases h : x ∈ S i
  · exact Eventually.of_forall fun _ _ => h
  · filter_upwards [(P.closed i).isOpen_compl.mem_nhds h] with y hy h'
    exact False.elim (hy h')

lemma mono (h : pal S x ⊆ {i}) : x ∈ interior (S i) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [P.shrink x] with z hz
  obtain ⟨a,ha⟩ := P.covers z
  have hai : a = i := h (hz ha)
  rwa [← hai]

lemma adj (h : i ∈ pal S x) (d : dist x y = 1) : ¬ pal S y ⊆ {i} := by
  intro sub
  exact P.avoid i y x (P.mono sub) h (by rwa [dist_comm])

lemma patch_dense (x : ℂ) : Dense {t | Patch S x t} := by
  let U (i : C) := (rim x) ⁻¹' S i
  have hc (i) : IsClosed (U i) := (P.closed i).preimage (continuous_rim x)
  have hd (i) : Dense (interior (U i) ∪ (U i)ᶜ) := by
    intro t
    rw [_root_.mem_closure_iff]
    intro V ho ht
    by_cases h : V ⊆ U i
    · exact ⟨t,ht,.inl (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds ht) h))⟩
    · obtain ⟨z,hz,hz'⟩ := not_subset.mp h
      exact ⟨z,hz,.inr hz'⟩
  refine (dense_iInter_of_isOpen (fun i => isOpen_interior.union (hc i).isOpen_compl) hd).mono ?_
  intro t ht
  suffices ∀ᶠ s in 𝓝 t, ∀ i, s ∈ U i ↔ t ∈ U i from this.mono (fun _ h => Set.ext h)
  rw [eventually_all]
  intro i
  rcases mem_iInter.mp ht i with h|h
  · exact (isOpen_interior.eventually_mem h).mono fun _ k => iff_of_true (interior_subset k) (interior_subset h)
  · exact ((hc i).isOpen_compl.eventually_mem h).mono fun _ k => iff_of_false k h

end Paint

lemma Patch.near (h : Patch S x t) : ∀ᶠ s in 𝓝 t, Patch S x s := by
  filter_upwards [eventually_eventually_nhds.mpr h, h] with s hs he
  unfold Patch
  rwa [he]

lemma patch_open (S : Cover) (x : ℂ) : IsOpen {t | Patch S x t} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Patch.near h

end HN
