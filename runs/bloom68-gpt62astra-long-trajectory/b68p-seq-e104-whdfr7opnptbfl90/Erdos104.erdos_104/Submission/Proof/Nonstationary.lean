import Submission.Proof.NonstationaryGuards
import Submission.Proof.NonstationaryDerivation
import Submission.Proof.BlaschkeFrame

/-! # One nonstationary ordinary frame for a collapsing template

All pins (even unused columns) and all sites have Cartesian coordinates in a
single copy in `ℝ` of their rational coordinate-germ field. One global rational
derivation gives every velocity. Only its algebraic first-jet rules are used.
The signs of the nonzero intersite rates need not agree.
-/
namespace Audit104.Nonstationary
noncomputable section
open Filter Patterns SecantFrames
open scoped Topology EuclideanGeometry

variable {q m : ℕ} {T : Template q m} {δ : ℝ}

/-- Apply a global `ℚ`-derivation to the two real Cartesian coordinates. -/
def velocity (D : Derivation ℚ ℝ ℝ) (x : ℝ²) : ℝ² := WithLp.toLp 2 fun k ↦ D (x k)

/-- The first variation of squared distance. Slots are point, point, velocity, velocity. -/
def sqRate (x y v w : ℝ²) : ℝ := 2 * ((x 0-y 0)*(v 0-w 0) + (x 1-y 1)*(v 1-w 1))

theorem deriv_dist_sq (D : Derivation ℚ ℝ ℝ) (x y : ℝ²) :
    D (dist x y ^ 2) = sqRate x y (velocity D x) (velocity D y) := by
  rw [cartesian_dist_sq, map_add]
  simp only [sq, D.leibniz, map_sub, smul_eq_mul]
  change _ = 2 * ((x 0-y 0)*(D (x 0)-D (y 0)) + (x 1-y 1)*(D (x 1)-D (y 1)))
  ring

/-- A normalized ordinary frame. The two embeddings are even disjoint from
one another. `D` is shared across all points, bars and site pairs. -/
structure RealJet {q m : ℕ} (T : Template q m) (δ : ℝ) extends Frame T δ where
  separate : ∀ i j, pin i ≠ center j
  D : Derivation ℚ ℝ ℝ
  trans_sq : ∀ j l, j ≠ l → Transcendental ℚ (dist (center j) (center l) ^ 2)
  detected : ∀ j l, j ≠ l → D (dist (center j) (center l) ^ 2) ≠ 0

def RealJet.pinVel (J : RealJet T δ) (i : Fin q) := velocity J.D (J.pin i)
def RealJet.siteVel (J : RealJet T δ) (j : Fin m) := velocity J.D (J.center j)

theorem RealJet.marked_rate (J : RealJet T δ) {j i} (he : i ∈ T.val j) :
    sqRate (J.center j) (J.pin i) (J.siteVel j) (J.pinVel i) = 0 := by
  rw [RealJet.siteVel, RealJet.pinVel, ← deriv_dist_sq, (J.incident j i).mp he, one_pow,
    J.D.map_one_eq_zero]

theorem RealJet.site_rate (J : RealJet T δ) {j l} (hne : j ≠ l) :
    sqRate (J.center j) (J.center l) (J.siteVel j) (J.siteVel l) ≠ 0 := by
  rw [RealJet.siteVel, RealJet.siteVel, ← deriv_dist_sq]; exact J.detected j l hne

/-- The two kinds of labels index one Cartesian coordinate table. -/
def framePoints {σ : ℕ → ℝ} (A : ∀ n, Frame T (σ n)) (n : ℕ) : Fin q ⊕ Fin m → ℝ² :=
  Sum.elim (A n).pin (A n).center

/-- Specialize a given separated shrinking sequence, not just an unspecified
solution to the marked equations. `f` has domain *exactly* its coordinate field.
`J` can still meet the requested normalization in ordinary real space. -/
theorem read_frames {σ : ℕ → ℝ} (A : ∀ n, Frame T (σ n)) (hσ : Tendsto σ atTop (𝓝 0))
    (hsep : ∀ i j, ∀ᶠ n in hyperfilter ℕ, (A n).pin i ≠ (A n).center j) (hδ : 0 < δ) :
    ∃ (f : coordinateField (framePoints A) →ₐ[ℚ] ℝ) (J : RealJet T δ),
      (∀ i, J.pin i = placed f (.inl i)) ∧ ∀ j, J.center j = placed f (.inr j) := by
  let a := framePoints A
  have hnorm (j : Fin m) : Tendsto (fun n ↦ ‖a n (.inr j)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hσ.div_const 2)
    exact (dist_zero_right ((A n).center j) ▸ Metric.mem_ball.mp ((A n).normalized j)).le
  obtain ⟨f,hball⟩ := exists_located_embedding a Sum.inr hnorm (half_pos hδ)
  let p : Fin q ↪ ℝ² := ⟨fun i ↦ placed f (.inl i), Function.injective_iff_pairwise_ne.mpr
    fun _ _ hij ↦ placed_ne_of_eventually_ne f _ _ (.of_forall fun n ↦ (A n).pin.injective.ne hij)⟩
  let z : Fin m ↪ ℝ² := ⟨fun j ↦ placed f (.inr j), Function.injective_iff_pairwise_ne.mpr
    fun _ _ hjl ↦ placed_ne_of_eventually_ne f _ _ (.of_forall fun n ↦ (A n).center.injective.ne hjl)⟩
  have trans (j l : Fin m) (hjl : j ≠ l) : Transcendental ℚ (dist (z j) (z l)^2) :=
    placed_transcendental_sq f _ _ (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ ((A n).dist_lt j l).le) hσ) (.of_forall fun n ↦ (A n).center.injective.ne hjl)
  let pairs := {e : Fin m × Fin m // e.1 ≠ e.2}
  obtain ⟨D,hD⟩ := exists_derivation_nonzero (fun e : pairs ↦ dist (z e.1.1) (z e.1.2)^2)
    (fun e ↦ trans _ _ e.2)
  refine ⟨f, { pin := p, center := z, D := D, trans_sq := trans,
               separate := fun i j ↦ placed_ne_of_eventually_ne f _ _ (hsep i j),
               incident := ?_, normalized := ?_, detected := fun j l h ↦ hD ⟨(j,l), h⟩ },
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  · intro j i
    exact eventually_const.symm.trans ((eventually_congr (.of_forall fun n ↦ (A n).incident j i)).trans
      (placed_unit_iff f (.inr j) (.inl i)).symm)
  · intro j; rw [Metric.mem_ball, dist_zero_right]; exact hball j

/-- Use the existing matched-frame construction to keep *unused* pins away
from the shrinking center cluster as well. No disjointness premise on `T`. -/
private theorem separated_source (hc : T.Collapses) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Frame T ε, ∀ i j, A.pin i ≠ A.center j := by
  let r := min ε (1/4)
  obtain ⟨M,t,ht,hp,hE⟩ := PhaseMatching.fitsAt_of_collapses hc (lt_min hε (by norm_num) : 0 < r)
  let g := PairRoots.coords.symm.toEquiv.toEmbedding
  let p := Function.Embedding.trans ⟨M.pin,M.pin_injective⟩ g
  let z := t.trans g
  refine ⟨{ pin := p, center := z, incident := ?_, normalized := ?_ }, ?_⟩
  · intro j i
    rw [← hE j, M.mem_hits (ht j).2.1]
    change dist (M.pin i) (t j) = 1 ↔ dist (PairRoots.coords.symm (t j)) (PairRoots.coords.symm (M.pin i)) = 1
    rw [PairRoots.coords.symm.dist_map, dist_comm]
  · intro j
    rw [Metric.mem_ball,dist_zero_right]; change ‖PairRoots.coords.symm (t j)‖ < ε / 2
    rw [PairRoots.coords.symm.norm_map]; linarith [(ht j).2.2, min_le_left ε (1/4 : ℝ)]
  · intro i j he
    have eq : M.pin i = t j := g.injective he
    have h := (abs_lt.mp (hp i)).1
    rw [eq] at h; linarith [(ht j).2.2, min_le_right ε (1/4 : ℝ)]

def shrinkScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Strong endpoint: an actual source sequence, a single injective `ℚ`-field
map of all its Cartesian coordinate germs, and a normalized, everywhere
nonstationary site jet at the image. For the polynomial-kernel iff use
`placed_relation_iff`; `marked_rate` and `site_rate` expose Cartesian velocities. -/
theorem exists_readout (hc : T.Collapses) (hδ : 0 < δ) :
    ∃ (A : ∀ n, Frame T (shrinkScale n)) (f : coordinateField (framePoints A) →ₐ[ℚ] ℝ)
      (J : RealJet T δ), (∀ i, J.pin i = placed f (.inl i)) ∧ ∀ j, J.center j = placed f (.inr j) := by
  choose A hA using fun n : ℕ ↦ separated_source hc (Nat.one_div_pos_of_nat : 0 < shrinkScale n)
  exact ⟨A, read_frames A tendsto_one_div_add_atTop_nhds_zero_nat
    (fun i j ↦ .of_forall fun n ↦ hA n i j) hδ⟩

/-- Germ-free client interface, at any requested positive scale. -/
theorem exists_cartesian_jet (hc : T.Collapses) (hδ : 0 < δ) :
    ∃ (F : Frame T δ) (D : Derivation ℚ ℝ ℝ), (∀ i j, F.pin i ≠ F.center j) ∧
      (∀ j i, i ∈ T.val j → sqRate (F.center j) (F.pin i)
        (velocity D (F.center j)) (velocity D (F.pin i)) = 0) ∧
      ∀ j l, j ≠ l → Transcendental ℚ (dist (F.center j) (F.center l)^2) ∧
        sqRate (F.center j) (F.center l) (velocity D (F.center j)) (velocity D (F.center l)) ≠ 0 := by
  obtain ⟨_,_,J,_,_⟩ := exists_readout hc hδ
  exact ⟨J.toFrame, J.D, J.separate, fun _ _ h ↦ J.marked_rate h,
    fun j l h ↦ ⟨J.trans_sq j l h, J.site_rate h⟩⟩

end
end Audit104.Nonstationary
