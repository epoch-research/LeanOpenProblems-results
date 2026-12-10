import Submission.E97States
import Submission.E97Leading
import Submission.E97Pairs
import Submission.E97ProductSupport
import Submission.E97ComplexSupport
import Submission.E97SiteCount

/-!
# A convex-independent configuration with four equidistant points at each site

Each selected mask represents the inverse product of its selected complex factors.
Consecutive sizes of masks give three packets of sites. A size-increasing move
adds a whole pair, and a size-decreasing move erases one bit. The two circle
conditions on the factors make the lengths constant among the four moves out
of any one site. The choice of a variable full pair by the checksum is used
in the supporting-line inequalities, which ensure all the sites are exposed.
-/

open EuclideanGeometry Filter
open scoped Topology

namespace E97

theorem realize {J E : Type} [Fintype J] [Fintype E] [DecidableEq J] [DecidableEq E]
    [Nonempty E] (cfg : ConfigData J E) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ ∀ z ∈ A, ∃ r : ℝ, 0 < r ∧
      4 ≤ (A.filter (fun q => dist z q = r)).card := by
  classical
  obtain ⟨Y, s, m, hY, hs, hl⟩ := exists_leading cfg
  obtain ⟨F, t, hF, _, ht, hExp, hprim, hsec⟩ := exists_pairs Y hY s hs
  let x (b : J × Bool) := pairTLim Y (s b.1) b.2
  let f (n : ℕ) (b : J × Bool) := F n b.1 b.2
  let t' (n : ℕ) (b : J × Bool) := t n b.1 b.2
  have hh := product_support Y hY f t' x cfg.sel cfg.lev cfg.count cfg.cards m
    (fun b => ht b.1 b.2) (fun b => hExp b.1 b.2) hl
  obtain ⟨n, hsep, R, hR, hrev⟩ := (hh.and hsec).exists
  let z := statePoint cfg (F n)
  have hz := normalized_complex_support (z := z) (U := fun i => cloudBase Y (cfg.sel i))
    (N := fun _ => pairN Y) (e := fun i => -(eps n * m i / 2)) (by
      intro i j hij
      simpa only [cloudHeight, normalizedHeight, z, cloudSite, statePoint, f, neg_mul, sub_eq_add_neg] using hsep i j hij)
  obtain ⟨hinj, hcvx⟩ := complex_support_finset hz
  apply rich_finite_image _ hinj hcvx cfg.next cfg.inj_next
  have hD : 0 < ‖1 - pairU Y‖ := by
    apply norm_pos_iff.mpr
    intro heq
    have h := congrArg Complex.im heq
    norm_num [pairU, Complex.div_im] at h
    linarith
  intro i
  obtain ⟨r, hr, h⟩ := distance_next cfg (F n) (hF n) _ R hD hR (hprim n) hrev i
  exact ⟨r, hr, fun k => (complexPlaneIso.dist_map _ _).trans (h k)⟩

/-- A nonempty finite set of extreme points, with a positive distance occurring
at least four times from each point. -/
theorem counterexample :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ ∀ z ∈ A, ∃ r : ℝ, 0 < r ∧
      4 ≤ (A.filter (fun q => dist z q = r)).card :=
  realize theCfg

end E97
