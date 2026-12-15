import Mathlib
import Submission.ValuationColors172

/-!
A uniform finite finite-sums theorem derived from Mathlib's infinite
Hindman theorem by compactness.  This formalizes one Ramsey input used in
Erdos172SupportReservoir.md; it is not the sum-product conjecture.
Spec.lean is neither imported nor modified.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace FiniteFolkman172

/-- A bounded, injective, positive finite-sums witness for a coloring. -/
def Good (r m N : ℕ) (f : ℕ → Fin r) : Prop :=
  ∃ e : Fin m → ℕ, Function.Injective e ∧ (∀ i, 0 < e i) ∧
    ∃ c : Fin r, ∀ F : Finset (Fin m), F.Nonempty →
      (∑ i ∈ F, e i) ≤ N ∧ f (∑ i ∈ F, e i) = c

/-- The witness property is open in the product space of all colorings. -/
theorem good_open (r m N : ℕ) : IsOpen {f : ℕ → Fin r | Good r m N f} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro f hf
  obtain ⟨e, heinj, hepos, c, hc⟩ := hf
  let W : Set (ℕ → Fin r) := {g | ∀ F : Finset (Fin m), F.Nonempty →
    g (∑ i ∈ F, e i) = c}
  have hW : IsOpen W := by
    have hWeq : W = ⋂ F : Finset (Fin m), ⋂ _ : F.Nonempty,
        (fun g : ℕ → Fin r => g (∑ i ∈ F, e i)) ⁻¹' {c} := by
      ext g
      simp [W]
    rw [hWeq]
    apply isOpen_iInter_of_finite
    intro F
    apply isOpen_iInter_of_finite
    intro _
    exact (isOpen_discrete ({c} : Set (Fin r))).preimage
      (continuous_apply (∑ i ∈ F, e i) : Continuous
        (fun g : ℕ → Fin r => g (∑ i ∈ F, e i)))
  refine ⟨W, ?_, hW, ?_⟩
  · intro g hg
    refine ⟨e, heinj, hepos, c, ?_⟩
    intro F hF
    exact ⟨(hc F hF).1, hg F hF⟩
  · intro F hF
    exact (hc F hF).2

/-- Increasing the bound preserves a witness. -/
theorem good_mono {r m N N' : ℕ} (hNN' : N ≤ N')
    {f : ℕ → Fin r} (hf : Good r m N f) : Good r m N' f := by
  obtain ⟨e, heinj, hepos, c, hc⟩ := hf
  refine ⟨e, heinj, hepos, c, ?_⟩
  intro F hF
  exact ⟨(hc F hF).1.trans hNN', (hc F hF).2⟩

/-- Infinite Hindman supplies some (coloring-dependent) finite bound. -/
theorem exists_good (r m : ℕ) (f : ℕ → Fin r) : ∃ N, Good r m N f := by
  classical
  obtain ⟨a, hpos, hinj, c, hc⟩ := ValuationColors172.exists_injective_mono_FS f
  let e : Fin m → ℕ := fun i => a.get i.val
  let N : ℕ := ∑ i : Fin m, e i
  have heinj : Function.Injective e := hinj.comp Fin.val_injective
  have hepos : ∀ i, 0 < e i := fun i => hpos i.val
  refine ⟨N, e, heinj, hepos, c, ?_⟩
  intro F hF
  have hbound : (∑ i ∈ F, e i) ≤ N :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ F)
  have himage : (F.image Fin.val).Nonempty := Finset.image_nonempty.mpr hF
  have himage_sum : (∑ i ∈ F.image Fin.val, a.get i) = ∑ i ∈ F, e i := by
    simpa [e] using (Finset.sum_image (f := a.get) Fin.val_injective.injOn)
  exact ⟨hbound, by simpa [himage_sum] using hc (F.image Fin.val) himage⟩

/-- Uniform finite Hindman/Folkman: `N` depends only on `r,m`, and works
for every coloring of the positive initial interval `[1,N]` (expressed here
using an arbitrary extension to all of `ℕ`).  The generators are distinct. -/
theorem finite_folkman (r m : ℕ) : ∃ N, ∀ f : ℕ → Fin r, Good r m N f := by
  classical
  let U (N : ℕ) : Set (ℕ → Fin r) := {f | Good r m N f}
  have hUopen : ∀ N, IsOpen (U N) := fun N => good_open r m N
  have hcover : Set.univ ⊆ ⋃ N, U N := by
    intro f _
    exact Set.mem_iUnion.mpr (exists_good r m f)
  have hdir : Directed (· ⊆ ·) U := by
    apply directed_of_isDirected_le
    intro i j hij f hf
    exact good_mono hij hf
  obtain ⟨N, hN⟩ := isCompact_univ.elim_directed_cover U hUopen hcover hdir
  exact ⟨N, fun f => hN (Set.mem_univ f)⟩

/-- A version for an actual finite initial interval, rather than its
extension to an infinite coloring. -/
theorem finite_folkman_interval (r m : ℕ) (hr : 0 < r) :
    ∃ N, ∀ f : Fin (N+1) → Fin r,
      ∃ e : Fin m → ℕ, Function.Injective e ∧ (∀ i, 0 < e i) ∧
        ∃ c : Fin r, ∀ F : Finset (Fin m), F.Nonempty →
          ∃ h : (∑ i ∈ F, e i) < N+1, f ⟨∑ i ∈ F, e i, h⟩ = c := by
  classical
  obtain ⟨N, hN⟩ := finite_folkman r m
  refine ⟨N, ?_⟩
  intro f
  let extend (n : ℕ) : Fin r :=
    if h : n < N+1 then f ⟨n, h⟩ else ⟨0, hr⟩
  obtain ⟨e, heinj, hepos, c, hc⟩ := hN extend
  refine ⟨e, heinj, hepos, c, ?_⟩
  intro F hF
  have hb : (∑ i ∈ F, e i) < N+1 := by have := (hc F hF).1; omega
  refine ⟨hb, ?_⟩
  have hext : extend (∑ i ∈ F, e i) = f ⟨∑ i ∈ F, e i, hb⟩ := by
    dsimp only [extend]
    rw [dif_pos hb]
  rw [← hext]
  exact (hc F hF).2

#print axioms good_open
#print axioms exists_good
#print axioms finite_folkman
#print axioms finite_folkman_interval

end FiniteFolkman172
