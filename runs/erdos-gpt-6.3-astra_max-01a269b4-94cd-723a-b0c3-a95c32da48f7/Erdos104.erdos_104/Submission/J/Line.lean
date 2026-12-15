import Submission.J.Base
noncomputable section
namespace Erdos104.J
open Erdos104 D A M L I Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {S : Set (TrioV ι)} {m o : ι}
variable {s k r c : ℝ} {f : FieldV ι} {t : Tune} {u v : Vec ι}

lemma forms (hp : Pencils m o S) {x : TrioV ι} (hx : x ∈ S) :
    ∃ u v : Vec ι, Forms m x u v := by
  have hd := sub_ne_zero.mpr (hp.sep x hx 1 0 (by decide))
  let w : Vec ι := fun i => (x 1 i - x 0 i) / (x 1 m - x 0 m)
  refine ⟨x 0 - x 0 m • w, w, ?_⟩
  intro j
  funext i
  have hc := hp.col x hx i
  simp only [L.rel] at hc
  simp only [pencil, one_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w]
  field_simp
  rcases (show ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl | rfl | rfl
  · ring
  · ring
  · linear_combination -hc

private lemma interp (hp : Pencils m o S) {x : TrioV ι} (hx : x ∈ S) (hf : Forms m x u v) (b : ℝ) :
    pencil u v (dir b) = x 0 + ((b - x 0 m) / (x 1 m - x 0 m)) • (x 1 - x 0) := by
  have hd := sub_ne_zero.mpr (hp.sep x hx 1 0 (by decide))
  funext i
  have h₀ := congrFun (hf 0) i
  have h₁ := congrFun (hf 1) i
  simp only [pencil, one_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₀ h₁ ⊢
  rw [h₀, h₁]
  field_simp
  ring

lemma continue_line (hp : Pencils m o S) {P : Vec ι → ℝ} (ha : AnalyticOnNhd ℝ P Set.univ)
    (hz : ∀ x ∈ S, ∀ j, P (x j) = 0) {x : TrioV ι} (hx : x ∈ S) (hf : Forms m x u v) (b : ℝ) :
    P (pencil u v (dir b)) = 0 := by
  rw [interp hp hx hf b]
  exact hp.ruled P ha hz x hx _

lemma proj_slope (hp : Pencils m o S) {x : TrioV ι} (hx : x ∈ S) (hf : Forms m x u v) (b : ℝ) :
    pencil u v (dir b) m = b := by
  have hd := sub_ne_zero.mpr (hp.sep x hx 1 0 (by decide))
  rw [interp hp hx hf b, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      div_mul_cancel₀ _ hd, add_sub_cancel]

end Erdos104.J
