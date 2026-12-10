import Submission.HouseholderRows
import Submission.PreparedDirectionTests
import Submission.PhysicalCloudInputs
import Submission.EuclideanCloudClipping

/-! # The higher-dimensional Euclidean incidence profile

Use one dense directed set of segments for both marginal tests.  In these dimensions
all points of any isometric matching fit the angular budget, so no exceptional motions
or deletions of sites are necessary. -/

noncomputable section
namespace Erdos1083.EuclideanHigher
open Filter PhysicalRows HouseholderRows HouseholderScale EuclideanCloudClipping
open scoped EuclideanGeometry

variable {K : Type} [Field K] [Algebra ℂ K]
local notation "ρ" => algebraMap ℝ ℂ

/-- Interpolating values on distinct unit directions is precisely the marginal test needed
by the ray rank theorem, even if a tag family repeats some of the directions. -/
private theorem unitMarginal {d D : ℕ} {p : ℝ^d} {B : Finset (ℝ^d)}
    (T : PreparedDirectionTests.Tests.{0} B (· - p) D) {J : Type*} (x : J → ℝ^d)
    (hx : ∀ j, x j ∈ B) :
    AngularFieldRank.Marginal (fun j => (IntrinsicEuclideanRay.dir p (x j)).ofLp) D :=
  SampleRegular.marginal_of_values (fun v : ℝ^d => v.ofLp) (B.image (IntrinsicEuclideanRay.dir p))
    (fun j => IntrinsicEuclideanRay.dir p (x j)) (fun j => Finset.mem_image_of_mem _ (hx j))
    (T.unit (EuclideanSpace.basisFun (Fin d) ℝ))

/-- All four physical inputs live on this same set `S`. The palette and angular
interpolation degrees both fit the root test scale `D`. -/
theorem tests {m D R mult : ℕ} {Q : Finset (ℝ^(m+1))} {S : Finset (Label (ℝ^(m+1)))}
    (hm : 1 ≤ m) (hS : S ⊆ Q.offDiag) (hs : distinctDistances Q ≤ D) (hR : R ≤ D)
    (hp : Q.card ≤ D^m) (hc : Q.card ≤ D^(m-1)) (hmu : 1 ≤ mult)
    (hf : ∀ p w, fiber Q S p (fun x => unitVec (x-p)) w ≤ mult)
    (hr : ∀ p ∈ Q, PreparedDirectionTests.Tests.{0} (row Q S p) (· - p) R)
    (act : Unit → ℝ^(m+1) → ℝ^(m+1)) :
    Tests K (Q ×ˢ Q) (accepted Q S act (fun _ => False)) (a ρ) (b ρ) D 8 mult := by
  classical
  constructor
  · exact ⟨4*distinctDistances Q, by omega, PhysicalCloudInputs.euclidean_root_reg Q ρ le_rfl⟩
  · exact EuclideanCloudClipping.root ρ Q hp
  · intro p hpQ
    rw [accepted_false]
    refine ⟨R+R+2*(2*D+1), by omega, ?_⟩
    let Z := candidates Q S p
    have hmemb {x y : ℝ^(m+1)} (hxy : (x,y) ∈ S) : y ∈ row Q S x := by
      simpa only [row, Finset.mem_filter] using And.intro (Finset.mem_offDiag.mp (hS hxy)).2.1 hxy
    have hs1 (q : Label (ℝ^(m+1))) (hq : q ∈ Z) := ((mem_candidates ..).mp hq).2.1
    have hs2 (q : Label (ℝ^(m+1))) (hq : q ∈ Z) := ((mem_candidates ..).mp hq).2.2.1
    apply PhysicalCloudInputs.euclidean_ray_reg (K:=K) (Z:=Z) p
      (fun q hq => ((mem_candidates ..).mp hq).2.2.2)
      (fun q hq => (Finset.mem_offDiag.mp (hS (hs1 q hq))).2.2)
      (row Q S p.1) (fun q hq => hmemb (hs1 q hq)) _
      (unitMarginal (hr p.1 (Finset.mem_product.mp hpQ).1) (fun q : Z => q.val.1)
        (fun q => hmemb (hs1 q.val q.property)))
      (unitMarginal (hr p.2 (Finset.mem_product.mp hpQ).2) (fun q : Z => q.val.2)
        (fun q => hmemb (hs2 q.val q.property))) ρ (2*D+1)
    intro u
    refine le_trans (le_of_eq ?_) (hf p.1 u)
    unfold fiber
    apply congrArg Finset.card
    exact @Finset.filter_congr_decidable _ (row Q S p.1)
      (fun x => IntrinsicEuclideanRay.dir p.1 x = u) (fun _ => inferInstance)
      (fun _ => Classical.propDecidable _)
  · intro p _
    rw [accepted_false]
    exact EuclideanCloudClipping.rays ρ p (Q:=Q)
      (fun q hq => ((mem_candidates ..).mp hq).1) hm
      (hc.trans (Nat.pow_le_pow_left (by omega) _)) hmu

/-- The Euclidean profile in dimension `m+1≥4`, for any one projected-rank law in that
same dimension. No profile, spherical cap or motion estimate in dimension `m+1` is assumed. -/
theorem profile_of_projector {m fee : ℕ} (hm : 3 ≤ m)
    (ih : ∀ j, 2 ≤ j → j < m+1 → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j)
    {M : Matrix (Fin (m+1)) (Fin (m+1)) K} (law : Projector (Label (ℝ^(m+1))) ℂ m 8 fee M) :
    RankProfile Unit K m (fun _ : Finset (ℝ^(m+1)) => True) := by
  intro δ hδ ξ hξ
  refine ⟨allowance 1 fee 100000000, allowance_nonneg .., ?_⟩
  have hprepare := PreparedDirectionTests.euclidean.{0} (d:=m+1) (by omega) ih hδ 1 le_rfl
  filter_upwards [hprepare, eventually_ge_atTop 1] with n hrows hn
  intro Q hcard _ hpal
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hexp : (2:ℝ)/(m+1 : ℕ) = alpha m := by simp only [alpha,Nat.cast_add,Nat.cast_one]
  obtain ⟨S,hS,hden,hf,hr⟩ := hrows Q hcard.le (by simp [hcard]) (by simpa only [hexp] using hpal)
  let D := degree m n ξ
  have hlo : (n:ℝ)^(alpha m+ξ) ≤ D := (degree_bounds (m:=m) hn hξ.le).2.1
  have hs : distinctDistances Q ≤ D := by
    have h' := (hpal.le.trans (Real.rpow_le_rpow_of_exponent_le hn' (show alpha m-δ ≤ alpha m+ξ by linarith))).trans hlo
    exact_mod_cast h'
  have hR : ⌊(n:ℝ)^((2:ℝ)/(m+1 : ℕ))⌋₊ ≤ D := by
    rw [hexp]
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(alpha m))).trans
      ((Real.rpow_le_rpow_of_exponent_le hn' (show alpha m ≤ alpha m+ξ by linarith)).trans hlo)
  let act : Unit → ℝ^(m+1) → ℝ^(m+1) := fun _ x => x
  have htest := tests (K:=K) (D:=D) (by omega) hS hs hR (hcard.le.trans (size_le_degree (by omega) hn hξ.le).2)
    (hcard.le.trans (all_sites_le_angular_power hm hn hξ.le)) (by decide) hf hr act
  refine ⟨Q,by rfl,?_⟩
  exact exists_control (by omega) hn hξ.le law act (fun _ => False) (a ρ) (b ρ) htest
    hS hden (by simp only [one_mul,hcard,le_rfl]) hcard.le
    (fun _ _ _ _ he => eqDist_of_dist_eq ρ he) (Cover.no_high _ _ _ (by positivity))

/-- Close the Euclidean induction step given the single dimension's quantitative projector. -/
theorem of_projector {m fee : ℕ} (hm : 3 ≤ m)
    (ih : ∀ j, 2 ≤ j → j < m+1 → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j)
    {M : Matrix (Fin (m+1)) (Fin (m+1)) K} (law : Projector (Label (ℝ^(m+1))) ℂ m 8 fee M) :
    DimensionCap.Euclidean (m+1) := by
  let _ : Infinite K := Infinite.of_injective (algebraMap ℂ K) (algebraMap ℂ K).injective
  exact euclidean_of_profile (profile_of_projector hm ih law)

end Erdos1083.EuclideanHigher
