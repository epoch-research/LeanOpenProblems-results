import Submission.HNSix.SphericalLocal
import Submission.HNSix.SphericalChords
import Submission.HNSix.SphericalGram

/-! # Radial singular coefficients on the discrete translation plane

`HNSix.TrRep.radial_sing_eq_zero` is the real-Hilbert-space conclusion of
§§3–4 of `regularity.md`. The representation need not be strongly continuous
or measurable. `Sing` uses the ordinary topology only to identify its
continuous-orbit vectors. There are no smoothing or volume hypotheses in the
final theorem: the proof takes `LocalVolume.standard`.

The main intermediate results are `Spherical.local_singular_coefficient`,
`Spherical.profile_smooth_poly`, and `Spherical.circle_gram_bound`.
-/
noncomputable section
namespace HNSix
namespace Spherical
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "⟪" x "," y "⟫" => inner ℝ x y

/-- Quantitative finite Gram test. Only the diagonal survives the parameter
average, despite the complete lack of measurability of the orbit map. -/
theorem circle_gram_bound (Λ : LocalVolume) (π : TrRep ℂ E) {S : E} (hS : π.Sing S)
    (hg : Radial (coeff π S)) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    ((n:ℝ)*coeff π S z)^2 ≤ ‖S‖^4*n := by
  obtain ⟨w,hw,hK,hw₀,hw₁,hsupp,htest⟩ := chord_test Λ hz n
  have bw := BoxFn.of_compact hw hK
  let u (i : Fin n) (t : ℝ) := π.U (site z i.val t) S
  have hd (i : Fin n) (t : ℝ) : ⟪u i t,u i t⟫ = ‖S‖^2 := by
    simp only [u,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
  have off (i j : Fin n) (hij : i.val < j.val) : Λ.L (fun t => w t * ⟪u i t,u j t⟫) = 0 := by
    let k := j.val-i.val
    have hk : 0 < k := Nat.sub_pos_of_lt hij
    have hk' : k ≤ n := (Nat.sub_le ..).trans j.isLt.le
    have hj : i.val+k = j.val := by dsimp [k]; omega
    obtain ⟨a,b,ha,_,hp⟩ := htest k hk hk'
    have H := profile_smooth_poly Λ π hS hg ha (chord z k) (by rwa [natDegree_chord hz hk]) w hw hK hp
    rw [← H]; congr 1; funext t
    by_cases h : w t=0
    · simp [h]
    · have ht := Ioo_subset_Icc_self (hsupp (subset_tsupport w h))
      have hc := sq_chord z i.val k ht
      rw [hj] at hc
      simp only [u,π.inner_orbits]
      change w t * coeff π S _ = _
      rw [eq_profile hg,hc]
  have G (i j : Fin n) : Λ.L (fun t => w t * ⟪u i t,u j t⟫) = if i=j then ‖S‖^2 else 0 := by
    by_cases h : i=j
    · subst j; simp only [if_true,hd,mul_comm _ (‖S‖^2),Λ.smul _ bw,hw₁,mul_one]
    · rw [if_neg h]
      rcases lt_or_gt_of_ne (fun H => h (Fin.ext H)) with h'|h'
      · exact off i j h'
      · simpa only [real_inner_comm (u j _) (u i _)] using off j i h'
  have B (i j : Fin n) : BoxFn (fun t => w t * ⟪u i t,u j t⟫) := by
    simpa only [u,π.inner_orbits] using π.box_coeff (fun t => site z j.val t-site z i.val t) S S bw
  have m (t : ℝ) (_ : w t ≠ 0) (i : Fin n) : ⟪S,u i t⟫ = coeff π S z :=
    hg _ _ (norm_site z i.val t)
  calc _ ≤ ‖S‖^2 * (n*‖S‖^2) := weighted_gram Λ S u bw hw₀ hw₁ m B G
    _ = _ := by ring

end Spherical

/-- A norm-radial coefficient with translation-singular input on the plane
vanishes at every nonzero displacement. No measurability hypothesis. -/
theorem TrRep.radial_sing_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (π : TrRep ℂ E) {S : E} (hS : π.Sing S)
    (hg : ∀ z w : ℂ, ‖z‖ = ‖w‖ → inner ℝ S (π.U z S) = inner ℝ S (π.U w S))
    {z : ℂ} (hz : z ≠ 0) : inner ℝ S (π.U z S) = 0 :=
  Spherical.eq_zero_of_gram_bounds (Spherical.circle_gram_bound LocalVolume.standard π hS hg hz)

end HNSix
