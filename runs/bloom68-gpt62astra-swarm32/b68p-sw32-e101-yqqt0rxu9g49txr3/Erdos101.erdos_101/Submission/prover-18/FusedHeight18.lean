import Submission.RankPatch3
import Submission.RankPotential
import Submission.WhitneyHeight

/-! The finite rank cut and Whitney selection in one Euclidean rank chart.
The domain is the interior of the actual support-halfspace zonogon; its macro
ball is a conclusion of the cut, not a boundary hypothesis. -/

namespace Erdos101.FusedHeight18
noncomputable section
open Set Metric MeasureTheory E101Whitney
open scoped InnerProductSpace NNReal

universe u

/-- A `20*t` support probe loses at most `t` in moving to a genuine mark.
Thus even the open `18*t` disk satisfies every support inequality. No
boundary measure, unit-normal assumption or bound on the normals is used. -/
theorem interior_disk {I : Type u} [Fintype I] (n : I → Plane) {G : Set Plane}
    {z : Plane} {t T : ℝ} {h : Plane → ℝ} (ht : 0 < t) (hT : 2*T ≤ t)
    (hG : IsClosed G) (hne : G.Nonempty) (gZ : G ⊆ RankPotential.zonogon n)
    (lip : LipschitzWith (1/2 : ℝ≥0) h)
    (major : ∀ x ∈ closedBall z (20*t), infDist x G ≤ h x)
    (small : volume.real (ball z (40*t) ∩ {y | T < h y}) < volume.real (ball (0 : Plane) t)) :
    closedBall z (16*t) ⊆ interior (RankPotential.zonogon n) := by
  refine (closedBall_subset_ball (by linarith : 16*t < 18*t)).trans (interior_maximal ?_ isOpen_ball)
  intro y hy d
  by_cases hd : d = 0
  · simp [hd, RankPotential.supfun]
  let x := z + (20*t) • NormedSpace.normalize d
  have hxz : dist x z = 20*t := by
    simp [x, dist_eq_norm, norm_smul, abs_of_pos ht, NormedSpace.norm_normalize hd]
  have hx := RankPatchBad3.le_of_small_bad_area lip Subset.rfl
    (show t + dist x z ≤ 40*t by rw [hxz]; linarith) small
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hx
  obtain ⟨a, ha, hea⟩ := hG.exists_infDist_eq_dist hne x
  have hxa : dist x a ≤ t := by
    rw [← hea]
    exact (major x (mem_closedBall.mpr hxz.le)).trans (by linarith only [hx, hT])
  have hxd : ⟪x,d⟫_ℝ = ⟪z,d⟫_ℝ + (20*t)*‖d‖ := by
    rw [show x = z + (20*t) • (‖d‖⁻¹ • d) from rfl, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
      ← mul_assoc ‖d‖⁻¹, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd), one_mul]
  have h₁ := real_inner_le_norm (x-a) d
  have h₂ := real_inner_le_norm (y-z) d
  rw [inner_sub_left, ← dist_eq_norm, hxd] at h₁
  rw [inner_sub_left, ← dist_eq_norm] at h₂
  linarith only [h₁, h₂, gZ ha d, mul_le_mul_of_nonneg_right hxa (norm_nonneg d),
    mul_le_mul_of_nonneg_right (mem_ball.mp hy).le (norm_nonneg d), mul_nonneg ht.le (norm_nonneg d)]

/-- Height coefficient and floor; the bad-height coefficient is exactly `2 * factor η`. -/
def factor (η : ℝ) : ℝ := max 1 (100/η)
def floorAt (η k : ℝ) : ℝ := max 1 (8*k/η)

/-- Slack for the probe disk as well as the exact smallness needed by `height_patch`. -/
def areaBudget (θ : ℝ) : ℝ := min (Real.pi/2) (θ^2*Real.pi)

/-- In particular, `2 * (2 * D * K) ≤ L` as required at the Whitney scale. -/
def Lmin (D : ℝ) (K : ℕ) : ℕ := max (K+1) ⌈4*D*(K:ℝ)⌉₊

/-- The `q = 40` cut has strict room for the closed flag window, even with four ties. -/
lemma flag_windows (z : Plane) {t M : ℝ} (ht : 0 < t) (hM : M ≤ t) :
    closedBall z (9*t+t) ⊆ closedBall z (16*t) ∧ closedBall z (9*t+t+4*M) ⊆ ball z (40*t) :=
  ⟨closedBall_subset_closedBall (by linarith), closedBall_subset_ball (by linarith)⟩

/-- Geometric output, with rank marks themselves, not approximate physical positions. -/
abbrev Patch {I : Type u} [Fintype I] (n : I → Plane) (G : Set Plane) (f : Plane → Plane)
    (z : Plane) (K L : ℕ) (D θ hfloor : ℝ) : Prop :=
  closedBall z (16*(L:ℝ)) ⊆ interior (RankPotential.zonogon n) ∧
    ∃ (o : Plane) (H : ℝ), 0 < H ∧ ∃ Q : Finset Plane,
      (Q : Set Plane) ⊆ G ∩ closedBall z (9*(L:ℝ)) ∧
      θ^2*(L:ℝ)^2 ≤ (4*D*(K:ℝ))^2*Q.card ∧ (∀ a ∈ Q, f a ∈ ball o H) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → θ*H*hfloor/(L:ℝ) ≤ dist (f a) (f b))

/-- Uniform local adapter. The constants `η,θ` are independent even of `k`;
`floorAt η k`, `factor η`, and `areaBudget θ` can all be fixed before selecting the cut. -/
theorem exists_cut_height (δ : ℝ) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ∃ η > (0:ℝ), ∃ θ > (0:ℝ), ∀ (k : ℝ) {I : Type u} [Fintype I] {n : I → Plane}
      {G : Set Plane} {f F : Plane → Plane} {z : Plane} {K L : ℕ},
      IsClosed G → G.Nonempty → G ⊆ interior (RankPotential.zonogon n) → InjOn f G →
      ConeLens.AngleOn (interior (RankPotential.zonogon n)) G f δ k →
      (∀ w, ∀ a ∈ G, 0 ≤ ⟪w-f a, F w-a⟫_ℝ) → Lmin (factor η) K ≤ L →
      volume.real (ball z (40*(L:ℝ)) ∩ {y | 2*factor η*(K:ℝ) <
        RankPatchBad3.height G z (120*(L:ℝ)) (factor η) (1/2) (floorAt η k) y}) ≤
          areaBudget θ*(L:ℝ)^2 → Patch n G f z K L (factor η) θ (floorAt η k) := by
  obtain ⟨η,hη,θ,hθ,whitney⟩ := E101WhitneyAssembly.height_patch δ hδ h₁
  refine ⟨η,hη,θ,hθ,?_⟩
  intro k I inst n G f F z K L hG ne gZ inj ang mon hL small
  let t : ℝ := L
  let D := factor η
  let m := floorAt η k
  let T := 2*D*(K:ℝ)
  let h := RankPatchBad3.height G z (120*t) D (1/2) m
  change volume.real (ball z (40*t) ∩ {y | T < h y}) ≤ areaBudget θ*t^2 at small
  have hD : 1 ≤ D := le_max_left ..
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hDη : 100/η ≤ D := le_max_right ..
  have ht : 0 < t := by
    have hKL : K+1 ≤ L := (le_max_left ..).trans hL
    exact Nat.cast_pos.mpr (by omega)
  have hT : 2*T ≤ t := by
    have e : 4*D*(K:ℝ) ≤ t := Nat.ceil_le.mp ((le_max_right ..).trans hL)
    dsimp [T]; linarith only [e]
  have hT₀ : 0 ≤ T := by dsimp [T]; positivity
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left ..)
  have hk : k ≤ η*(m/8) := by
    have e := (div_le_iff₀ hη).mp (show 8*k/η ≤ m from le_max_right ..)
    linarith only [e]
  have lip : LipschitzWith (1/2 : ℝ≥0) h := by
    simpa only [Real.toNNReal_div zero_le_one, Real.toNNReal_one, Real.toNNReal_ofNat] using
      RankPatchBad3.lipschitz_height G z (ro := 120*t) (h0 := m) hD₀ (by norm_num : (0:ℝ) ≤ 1/2)
  have major (x : Plane) (hx : x ∈ closedBall z (32*t)) : D*infDist x G ≤ h x :=
    RankPatchBad3.height_majorizes hD₀ (by norm_num) (mem_ball.mpr
      ((mem_closedBall.mp hx).trans_lt (by linarith)))
  have probe : volume.real (ball z (40*t) ∩ {y | T < h y}) < volume.real (ball (0 : Plane) t) := by
    rw [area_ball _ _ ht.le]
    calc _ ≤ areaBudget θ*t^2 := small
         _ ≤ (Real.pi/2)*t^2 := mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg t)
         _ < _ := by nlinarith only [mul_pos (sq_pos_of_pos ht) Real.pi_pos]
  have disk := interior_disk n ht hT hG ne (gZ.trans interior_subset) lip (fun x hx ↦
    (le_mul_of_one_le_left infDist_nonneg hD).trans
      (major x (closedBall_subset_closedBall (by linarith) hx))) probe
  have smallW : volume.real (ball z (34*t) ∩ {y | T < h y}) ≤ θ^2*t^2*Real.pi := by
    calc _ ≤ volume.real (ball z (40*t) ∩ {y | T < h y}) :=
              measureReal_mono (inter_subset_inter_left _ (ball_subset_ball (by linarith)))
                (measure_ne_top_of_subset inter_subset_left isBounded_ball.measure_lt_top.ne)
         _ ≤ areaBudget θ*t^2 := small
         _ ≤ (θ^2*Real.pi)*t^2 := mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg t)
         _ = _ := by ring
  have s := whitney h hG ne gZ ((closedBall_subset_closedBall (by linarith : 8*t ≤ 16*t)).trans disk)
    inj ang mon ht hT₀ hT hm hk (RankPatchBad3.floor_le_height G z (120*t) D (1/2) m) lip
    (fun x hx ↦ (mul_le_mul_of_nonneg_right hDη infDist_nonneg).trans (major x hx)) smallW
  rw [show 2*T = 4*D*(K:ℝ) by dsimp [T]; ring] at s
  exact ⟨disk,s⟩

open Filter

/-- Compose the actual §7 cut with the local adapter. Normal indices may vary by instance.
The abstract roster and flag hypotheses are precisely inputs to `exists_rank_patch`;
no particular configuration, weight or flag constructor is required here. -/
theorem exists_frequent_cut_height (δ : ℝ) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ∃ η > (0:ℝ), ∃ θ > (0:ℝ), ∀ (k : ℝ) {I : ℕ → Type u} [∀ j, Fintype (I j)]
      (n : ∀ j, I j → Plane) (G : ℕ → Finset Plane) (V : ℕ → Measure Plane)
      [∀ j, IsFiniteMeasure (V j)] (N : ℕ → ℝ) (f F : ℕ → Plane → Plane) {E ρ c C : ℝ},
      (∀ j, (G j).Nonempty) → (∀ j, 0 < N j) → Tendsto N atTop atTop →
      0 ≤ E → (∀ j, (G j : Set Plane) ⊆ closedBall (0 : Plane) (E*N j)) →
      0 < ρ → 0 < c → (∀ j, c*(N j)^2 ≤ (G j).card) →
      (∀ j, ∀ a ∈ G j, ∀ b ∈ G j, a ≠ b → 2*ρ ≤ dist a b) →
      0 ≤ C → (∀ j, (V j).real univ ≤ C*(N j)^2) →
      (∀ j, (G j : Set Plane) ⊆ interior (RankPotential.zonogon (n j))) →
      (∀ j, InjOn (f j) (G j)) →
      (∀ j, ConeLens.AngleOn (interior (RankPotential.zonogon (n j))) (G j) (f j) δ k) →
      (∀ j w, ∀ a ∈ G j, 0 ≤ ⟪w-f j a, F j w-a⟫_ℝ) →
      ∃ K : ℕ, 0 < K ∧ ∃ A > (0:ℝ), ∀ L : ℕ, Lmin (factor η) K ≤ L →
        ∃ᶠ j in atTop, ∃ z : Plane, infDist z (G j) ≤ K ∧
          (V j).real (ball z (40*(L:ℝ))) < A*(L:ℝ)^2 ∧
          Patch (n j) (G j) (f j) z K L (factor η) θ (floorAt η k) := by
  obtain ⟨η,hη,θ,hθ,one⟩ := exists_cut_height.{u} δ hδ h₁
  refine ⟨η,hη,θ,hθ,?_⟩
  intro k I inst n G V instV N f F E ρ c C ne hN hinf hE box hρ hc card sep hC flags gZ inj ang mon
  obtain ⟨K,hK,A,hA,cut⟩ := RankPatch3.exists_rank_patch G V N (D := factor η)
    (hfloor := floorAt η k) (ε := areaBudget θ) 40 (by decide) ne hN hinf hE box hρ hc card sep
    hC flags (zero_lt_one.trans_le (le_max_left ..)) (by norm_num : (0:ℝ) < 1/2)
    (lt_min (by positivity) (by positivity))
  refine ⟨K,hK,A,hA,?_⟩
  intro L hL
  have hKL : K+1 ≤ L := (le_max_left ..).trans hL
  apply (cut L (by omega)).mono
  rintro j ⟨z,hz,hv,small⟩
  refine ⟨z,hz,?_,one k (G j).finite_toSet.isClosed (ne j).to_set (gZ j) (inj j) (ang j) (mon j) hL ?_⟩
  · simpa only [Nat.cast_ofNat] using hv
  · simpa only [Nat.cast_ofNat, show (3:ℝ)*40 = 120 by norm_num] using small.le

end
end Erdos101.FusedHeight18
