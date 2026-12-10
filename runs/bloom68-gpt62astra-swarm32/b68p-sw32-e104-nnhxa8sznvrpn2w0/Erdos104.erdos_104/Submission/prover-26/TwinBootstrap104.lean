import Submission.CleanStatic104
import Submission.SupportBootstrap104

/-! A curved alternative on either true endpoint role gives the clean estimate for twin
marks, from precisely the real one-supported bound. Polynomial tests on Euclidean space
use its ordinary (not isotropic) real coordinates. -/
namespace Erdos104.SupportBootstrap
open Filter Finset TwinTransfer CleanTwin RealLens
open scoped EuclideanGeometry
noncomputable section

/-- A curve containing many of the *distinct marked sites'* endpoints. In particular
these endpoints are not counted only as unweighted labels. -/
def Rich (n R : ℕ) (S : Finset ℝ²) (p : ℝ² → ℝ²) : Prop :=
  ∃ F : Poly, F ≠ 0 ∧ F.totalDegree ≤ R ∧
    n^2 ≤ R*(S.filter (fun q => MvPolynomial.eval ![(p q) 0,(p q) 1] F=0)).card

/-- Finite geometry input: each dense configuration of nonbad twinned marks forces one
true site-weighted endpoint concentration. No injectivity of the twin is needed. -/
def TwinInverse : Prop := ∀ k : ℕ, ∃ R : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : Marks,
  m.Budget n → m.Proper → (∀q∈m.sites, ¬m.Bad q) → n^2 ≤ k*m.sites.card →
    Rich n R m.sites m.a ∨ Rich n R m.sites m.b

/-- Exact single-cut bound using the Cartesian snapshot equation. The three roles on
`S` retain their original true points; their image sets may overlap. -/
theorem bound_filter {D k n : ℕ} (hb : OneCurve.Bound ℝ D k n) (S : Finset ℝ²) (p₀ p₁ p₂ : ℝ² → ℝ²)
    (s₀ : (S.image p₀).card≤n) (s₁ : (S.image p₁).card≤n) (s₂ : (S.image p₂).card≤n)
    (law : ∀q∈S, p₀ q≠p₁ q ∧ p₀ q≠p₂ q ∧ p₁ q≠p₂ q ∧ dist q (p₀ q)=1 ∧ dist q (p₁ q)=1 ∧ dist q (p₂ q)=1)
    {F : Poly} (hF : Good D F) :
    k*(S.filter fun q => MvPolynomial.eval ![(p₀ q) 0,(p₀ q) 1] F=0).card ≤ n^2 := by
  classical
  let cv := toPlane.symm
  let e := cv.toEmbedding
  let pool (p : ℝ²→ℝ²) := (S.image p).map e
  let T := S.filter fun q => MvPolynomial.eval ![(p₀ q) 0,(p₀ q) 1] F=0
  have test : ∀x∈T.map e, OneCurve.Witness (pool p₀) (pool p₁) (pool p₂) F x := by
    intro x hx; obtain ⟨q,hq,rfl⟩ := mem_map.mp hx
    obtain ⟨hq,hZ⟩ := mem_filter.mp hq
    obtain ⟨h01,h02,h12,u₀,u₁,u₂⟩ := law q hq
    have mem (p:ℝ²→ℝ²) : cv (p q) ∈ pool p := mem_map_of_mem _ (mem_image_of_mem p hq)
    have inc {p} (hh : dist q p=1) : Inc (cv p) (cv q) := RealLens.inc_comm.mp ((inc_coords_iff q p).2 hh)
    exact ⟨cv (p₀ q),mem _,cv (p₁ q),mem _,cv (p₂ q),mem _,cv.injective.ne h01,cv.injective.ne h02,cv.injective.ne h12,
      inc u₀,inc u₁,inc u₂,hZ⟩
  simpa only [card_map] using hb (pool p₀) (pool p₁) (pool p₂) (T.map e)
    (by simpa only [pool,card_map] using s₀) (by simpa only [pool,card_map] using s₁) (by simpa only [pool,card_map] using s₂) F hF.1 hF.2 test

theorem clean_of_one (one : ∀D k : ℕ, ∀ᶠ n : ℕ in atTop, OneCurve.Bound ℝ D k n) (twins : TwinInverse) : CleanEstimate := by
  classical
  intro k
  obtain ⟨r,hr⟩ := twins k
  filter_upwards [one r (r+1),hr,eventually_ge_atTop 1] with n hn ht hp
  intro m hN proper clean
  by_contra! hmany
  have law (q) (hq : q∈m.sites) : m.a q ≠ m.b q ∧ m.a q≠m.c q ∧ m.b q≠m.c q ∧ dist q (m.a q)=1 ∧ dist q (m.b q)=1 ∧ dist q (m.c q)=1 :=
    ⟨m.ab_ne q hq,(proper q hq).1,(proper q hq).2,m.unit_a q hq,(dist_comm ..).trans (m.unit_b q hq),m.unit_c q hq⟩
  have kill (z : ℕ) (hz : n^2 ≤ r*z) (hy : (r+1)*z ≤ n^2) : False := by
    have hpos : z ≠ 0 := by rintro rfl; simp at hz; omega
    rw [Nat.add_mul,one_mul] at hy; omega
  rcases ht m hN proper clean hmany.le with ⟨F,h₁,h₂,e⟩|⟨F,h₁,h₂,e⟩
  · exact kill _ e (bound_filter hn m.sites m.a m.b m.c hN.1 hN.2.1 hN.2.2 law ⟨h₁,h₂⟩)
  · refine kill _ e (bound_filter hn m.sites m.b m.a m.c hN.2.1 hN.1 hN.2.2 ?_ ⟨h₁,h₂⟩)
    intro q hq; obtain ⟨ab,ac,bc,ua,ub,uc⟩ := law q hq
    exact ⟨Ne.symm ab,bc,ac,ub,ua,uc⟩

/-- The original f390 real static hypothesis from the three finite geometric statements
at f138 (twin), f77 (one-supported), and f181 (three-supported). -/
theorem static_of_three (twins : TwinInverse) (next : SecondInverse) (three : ThreeEstimate) : RealStatic :=
  realStatic_of_clean (clean_of_one (oneCurve_of_three next three) twins)

end
end Erdos104.SupportBootstrap
