import Submission.LayoutProfile
import Submission.E66World

/-! # Representative targets preserve the actual field-indexed raw contribution -/

namespace Erdos66.World
open Window LayoutProfile ProfileEntropy NearProfile Finset
noncomputable section
variable (G : World)

/-- Profiles/nets are independent of every sampled palette and activation. -/
abbrev sig (E : Finset ℕ) (M n : ℕ) := signature G.radix G.D (LayoutProfile.port G.layout G.D)
  (lower G.layout E) (upper G.layout E) M n

abbrev reps (E : Finset ℕ) (j : ℕ) := ProfileEntropy.reps G.radix G.D (LayoutProfile.port G.layout G.D)
  (lower G.layout E) (upper G.layout E) j

/-- Stable slab hypotheses for equality of all represented weights. -/
structure Ready (E : Finset ℕ) (J : ℕ) (err rare : ℕ → ℝ) : Prop where
  ord : lower G.layout E ≤ upper G.layout E
  top : ∀ i ∈ E, i ≤ J
  port : ∀ i ∈ E, J/2 < G.lo i
  good : ∀ k, lower G.layout E ≤ k → k < upper G.layout E → (G.D k).Good (err k) (rare k)

/-- Independent choices of the palettes on both ends are allowed, including fake copies
of one frame. No information other than the profile and endpoint palettes is needed. -/
lemma sig_frame {E : Finset ℕ} {J : ℕ} {err rare : ℕ → ℝ} (h : G.Ready E J err rare)
    {M n m : ℕ} (hn : n≤M) (hm : m≤M) (he : G.sig E M n = G.sig E M m)
    (v w : Raw) (hv : G.layout.valid v) (hw : G.layout.valid w) (hE₁ : v.era∈E) (hE₂ : w.era∈E)
    (k : G.Palette v) (l : G.Palette w) : G.frameWeight n v w k l = G.frameWeight m v w k l := by
  have fit (z : Raw) (hz : G.layout.valid z) (hE : z.era∈E) (c : G.Palette z) :=
    LayoutProfile.fits G.layout G.D (fun _ ↦ rfl) E J z hz hE (h.top _ hE) (h.port _ hE)
      (fun _ ↦ G.tab z c) (fun j hj hj' ↦ ⟨c ⟨j,mem_Ico.mpr ⟨hj,hj'⟩⟩, G.tab_digits z c (mem_Ico.mpr ⟨hj,hj'⟩)⟩)
  exact two_sides G.D (LayoutProfile.port G.layout G.D) G.lo G.len (G.tab v k) (G.tab w l) err rare v w
    _ _ M n m h.ord hn hm (by intros; rfl) h.good (fit _ hv hE₁ k) (fit _ hw hE₂ l) he

lemma sig_edge {E : Finset ℕ} {J : ℕ} {err rare : ℕ → ℝ} (h : G.Ready E J err rare)
    {M n m : ℕ} (hn : n≤M) (hm : m≤M) (he : G.sig E M n = G.sig E M m)
    (v w : Raw) (hv : G.layout.valid v) (hw : G.layout.valid w) (hE₁ : v.era∈E) (hE₂ : w.era∈E)
    (k : Option (G.Palette v)) (l : Option (G.Palette w)) : G.edge n v w k l = G.edge m v w k l := by
  cases k <;> cases l <;> first | rfl | exact G.sig_frame h hn hm he v w hv hw hE₁ hE₂ _ _

lemma reps_subset (E : Finset ℕ) (j : ℕ) : G.reps E j ⊆ slab j := (reps_spec ..).1

/-- Every target has a representative with identical *entire* realized edge array on V,
and the same residue at every smaller low cut, simultaneously. -/
theorem cover {E : Finset ℕ} {J j : ℕ} {err rare : ℕ → ℝ} (h : G.Ready E J err rare)
    (V : Finset Raw) (valid : ∀ v∈V, G.layout.valid v) (elig : ∀ v∈V, v.era∈E) {n : ℕ} (hn : n∈slab j) :
    ∃ m ∈ G.reps E j, m ∈ slab j ∧ (∀ v∈V, ∀ w∈V, ∀ k l, G.edge n v w k l = G.edge m v w k l) ∧
      ∀ i ≤ lower G.layout E, n%G.P i=m%G.P i := by
  obtain ⟨m,hm,he⟩ := (reps_spec G.radix G.D (LayoutProfile.port G.layout G.D)
        (lower G.layout E) (upper G.layout E) j).2.2 n hn
  have hsl := G.reps_subset E j hm
  have h₁ := (mem_slab.mp hn).2.le
  have h₂ := (mem_slab.mp hsl).2.le
  refine ⟨m,hm,hsl,?_,?_⟩
  · exact fun v hv w hw ↦ G.sig_edge h h₁ h₂ he.symm v w (valid v hv) (valid w hw) (elig v hv) (elig w hw)
  · exact fun i hi ↦ same_residue G.radix G.D _ _ _ _ hi h₁ h₂ he.symm

/-- Representative invariance for *arbitrary* simultaneous pointwise transforms of the
realized edges and any target-independent choice of vertex pool on this slab. In particular
light edges may be trimmed from the total, heavy edges counted with their full weight,
and equal low classes or equal frames deleted before grouping. -/
lemma cover_fold {E : Finset ℕ} {J j : ℕ} {err rare : ℕ → ℝ} (h : G.Ready E J err rare)
    (V : Finset Raw) (valid : ∀ v∈V, G.layout.valid v) (elig : ∀ v∈V, v.era∈E) {n : ℕ} (hn : n∈slab j) :
    ∃ m ∈ G.reps E j, ∀ (ω : G.Ω) (F : Raw → Raw → ℕ → ℝ),
        (∑ v∈V, ∑ w∈V, F v w (G.edge n v w (ω v) (ω w))) =
        ∑ v∈V, ∑ w∈V, F v w (G.edge m v w (ω v) (ω w)) := by
  obtain ⟨m,hm,_,harr,_⟩ := G.cover h V valid elig hn
  exact ⟨m,hm,fun ω F ↦ sum_congr rfl (fun v hv ↦ sum_congr rfl (fun w hw ↦ congrArg _ (harr v hv w hw _ _)))⟩

end
end Erdos66.World
