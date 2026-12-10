import Submission.HierarchyLists
import Submission.HierarchyExterior

/-! # Cleanup of one robust parent

First try to list exceptional and heavy exterior vertices. Remove saturated
ports and heavy interior vertices for the *actual* (post-listing) boundary.
Only the listed exterior and the surviving interior need degree guarantees.
-/
namespace EG.Hierarchy
noncomputable section
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

structure Cleaned (E : Edges V) (S C : Finset V) (β : ℝ) (D t r : ℕ) (B Y : Finset V) (f : V → Finset V) : Prop where
  removed_sub : B ⊆ C
  removed_size : sz B ≤ β*sz C
  listed_sub : Y ⊆ S \ C
  listed_size : sz Y ≤ 2*sz C
  neighbors : ∀ y ∈ Y, f y ⊆ nb E C y
  card : ∀ y ∈ Y, (f y).card = t
  cap : ∀ c ∈ C, load Y f c ≤ r
  inside : ∀ x ∈ C \ B, (nb E (S \ (C ∪ Y)) x).card ≤ D
  outside : ∀ y ∈ S \ (C ∪ Y), (nb E (C \ B) y).card ≤ D

/-- Local quantitative cleanup. `q` bounds the nonexceptional exterior incidences.
The three thirds of `β` pay for saturation, old cut edges, and unlisted outsiders. -/
theorem cleanup (E : Edges V) (S C : Finset V) {z q β : ℝ} {D t r : ℕ}
    (hb : Boundary E S C z q) (hz : z ≤ sz C) (hβ : β ≤ 1)
    (hr : 0 < r) (hD : 0 < D) (hsat : 6*(t:ℝ) ≤ r*β)
    (hq : q ≤ D*(β/3)*sz C) (ht : 6*(t:ℝ) ≤ β*D) :
    ∃ B Y f, Cleaned E S C β D t r B Y f := by
  obtain ⟨Z,hZ,hZsz,hinc⟩ := hb
  let O := S \ (C ∪ Z)
  let H := heavy E O C D
  let A := Z ∪ H
  have hAS : A ⊆ S \ C := union_subset hZ ((filter_subset ..).trans (sdiff_subset_sdiff Subset.rfl subset_union_left))
  have hDr : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hrr : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hHC : sz H ≤ (β/3)*sz C := by
    apply (mul_le_mul_iff_right₀ hDr).mp; rw [← mul_assoc]
    calc (D:ℝ)*sz H ≤ inc E O C := heavy_cost ..
         _ = inc E C O := inc_comm ..
         _ ≤ _ := hinc.trans hq
  have hAsz : sz A ≤ 2*sz C := by
    linarith only [size_union Z H,hZsz,hz,hHC,mul_le_mul_of_nonneg_right hβ (size_nn C),size_nn C]
  obtain ⟨Y,U,f,hl⟩ := capacitated_lists E C A t r
  let T := C \ U
  let R := S \ (C ∪ Y)
  let I := heavy E T R D
  let B := U ∪ I
  have hYsz := (size_mono hl.sub).trans hAsz
  have hBsub : B ⊆ C := union_subset hl.sat_sub ((filter_subset ..).trans sdiff_subset)
  have hU : sz U ≤ (β/3)*sz C := by
    apply (mul_le_mul_iff_right₀ hrr).mp
    linarith only [hl.saturation, mul_le_mul_of_nonneg_left hYsz (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_right hsat (size_nn C)]
  have hRsub : R ⊆ O ∪ (A \ Y) := by
    intro x hx; simp only [R,O,A,mem_union,mem_sdiff] at *; tauto
  have hun : inc E (A \ Y) T ≤ (t:ℝ)*sz A := by
    calc inc E (A \ Y) T ≤ ∑ _y ∈ A \ Y, (t:ℝ) := sum_le_sum fun y hy => Nat.cast_le.mpr (hl.unlisted y hy).le
         _ = sz (A \ Y)*(t:ℝ) := size_const ..
         _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (size_mono sdiff_subset) (Nat.cast_nonneg _)
  have hres : inc E T R ≤ q + (t:ℝ)*sz A :=
    ((inc_mono E Subset.rfl hRsub).trans (inc_right_union ..)).trans (add_le_add
      ((inc_mono E (sdiff_subset : T ⊆ C) Subset.rfl).trans hinc) ((inc_comm ..).le.trans hun))
  have hI : sz I ≤ (2*β/3)*sz C := by
    apply (mul_le_mul_iff_right₀ hDr).mp
    have hcost := (heavy_cost E T R D).trans hres
    linarith only [hcost,hq,mul_le_mul_of_nonneg_left hAsz (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_right ht (size_nn C)]
  refine ⟨B,Y,f,hBsub,?_,hl.sub.trans hAS,hYsz,hl.neighbors,hl.card,hl.cap,?_,?_⟩
  · linarith only [size_union U I,hU,hI]
  · intro x hx; obtain ⟨hc,hnot⟩ := mem_sdiff.mp hx
    exact light_degree (mem_sdiff.mpr ⟨hc,fun hu => hnot (mem_union_left I hu)⟩ : x ∈ T)
      (fun hi => hnot (mem_union_right U hi) : x ∉ I)
  · intro y hy; obtain ⟨hyS,hout⟩ := mem_sdiff.mp hy
    have hTC : C \ B ⊆ T := sdiff_subset_sdiff Subset.rfl subset_union_left
    by_cases hyA : y ∈ A
    · have hdeg := hl.unlisted y (mem_sdiff.mpr ⟨hyA,fun h => hout (mem_union_right C h)⟩)
      have htd : t ≤ D := by
        exact_mod_cast (show (t:ℝ) ≤ D by linarith only [ht,mul_le_mul_of_nonneg_right hβ hDr.le, (Nat.cast_nonneg t : (0:ℝ) ≤ t)])
      exact (card_le_card (nb_mono E hTC y)).trans (hdeg.le.trans htd)
    · have hO : y ∈ O := mem_sdiff.mpr ⟨hyS,fun h => (mem_union.mp h).elim
          (fun hc => hout (mem_union_left _ hc)) (fun hz => hyA (mem_union_left _ hz))⟩
      exact (card_le_card (nb_mono E sdiff_subset y)).trans
        (light_degree hO (fun hh => hyA (mem_union_right _ hh) : y ∉ H))

end
end EG.Hierarchy
