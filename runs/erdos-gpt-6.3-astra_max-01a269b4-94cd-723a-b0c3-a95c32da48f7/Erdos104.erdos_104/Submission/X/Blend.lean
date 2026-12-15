import Submission.X.Base
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

lemma blend (z : Lens Y C F) : Nonempty (Blend z) := by
  have ratio (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ depth z i) :
      ∃ v, Tendsto (fun i => u i / depth z i) z.U (𝓝 v) := by
    have hb : Bd z.time (fun i => u i / depth z i) := Bd.of_le
      (Eventually.of_forall fun i => div_nonneg (hu i) (depthPos z i).le)
      (Eventually.of_forall fun i => (div_le_one (depthPos z i)).mpr (hu' i))
    exact ⟨_,hb.tend⟩
  obtain ⟨Q,hQ⟩ := ratio (fun i => (q z i)^2) (fun i => sq_nonneg _)
    (fun i => le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨J,hJ⟩ := ratio (gapScale z) (fun i => (gapPos z i).le) (fun i => by
    unfold gapScale depth
    nlinarith [sq_nonneg (q z i - z.r i)])
  obtain ⟨R,hR⟩ := ratio (fun i => (z.r i)^2) (fun i => sq_nonneg _)
    (fun i => le_add_of_nonneg_left (sq_nonneg _))
  have hsum : Q + R = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (hQ.add hR) tendsto_const_nhds
      (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [← add_div]
    exact div_self (depthPos z i).ne'
  have hprod : J^2 = Q * R := by
    refine tendsto_nhds_unique_of_eventuallyEq (hJ.pow 2) (hQ.mul hR)
      (Eventually.of_forall fun i => ?_)
    dsimp only [gapScale]
    rw [div_pow, mul_pow, div_mul_div_comm, pow_two (depth z i)]
  refine ⟨⟨Q,J,R,hQ,hJ,hR,?_⟩⟩
  by_cases h : Q = 0
  · rw [h,zero_mul] at hprod
    rw [h,zero_add] at hsum
    exact Or.inr ⟨sq_eq_zero_iff.mp hprod, hsum.symm ▸ one_ne_zero⟩
  exact Or.inl h

lemma allowed (m : ι) (S : Set (TrioV ι)) (b : Blend z) : Allowed a.s m S (tune a.s b.Q b.J b.R) := by
  refine Or.inr (Or.inr ⟨3/8*b.Q,3/2*b.J,9/4*b.R,?_,?_⟩)
  · rcases b.good with h | ⟨h,k⟩
    · exact Or.inl (mul_ne_zero (by norm_num) h)
    exact Or.inr ⟨by rw [h,mul_zero], mul_ne_zero (by norm_num) k⟩
  intro x _ j p
  dsimp only [second,tune]
  intro hd
  field_simp

lemma regular (b : Blend z) (j : R) (m : ℝ) (hd : den a.s m ≠ 0) (x r v : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => centralDiff a.s (tune a.s b.Q b.J b.R) j q.1 (x,q.1*x+q.2) r) (m,v) := by
  simp only [centralDiff,second,tune,raw,den]
  fun_prop (disch := exact hd)

open Polynomial in
private lemma main_poly (d Q J R m : ℝ) : Poly (fun x => d * mainTerm Q J R m x) := by
  refine ⟨C d * (C (3/16) * (C m * X)^2 * (C (Q*m^2) + C R * X^2) +
    C (1/4*J) * (C m * X)^3), by compute_degree!, ?_⟩
  intro x
  simp [mainTerm]

lemma symbolic (b : Blend z) (l : Line z) (hd : den a.s l.m ≠ 0) :
    let g := fun x => den a.s l.m * mainTerm b.Q b.J b.R (l.m / den a.s l.m) (raw a.s (l.point x))
    Poly g ∧ ∀ x r : ℝ, g (x+r) - 2*g x + g (x-r) = centralDiff a.s (tune a.s b.Q b.J b.R) l.role l.m (l.point x) r := by
  intro g
  have hraw (x : ℝ) : raw a.s (l.point x) = -(a.s*l.b) + den a.s l.m * x := by
    simp only [raw,den]; ring
  constructor
  · simp only [g,hraw]
    exact poly_pull (main_poly _ _ _ _ _) _ _
  intro x r
  simp only [g,centralDiff,second,tune,hraw,mainTerm]
  field_simp
  ring

end Erdos104.Flex
