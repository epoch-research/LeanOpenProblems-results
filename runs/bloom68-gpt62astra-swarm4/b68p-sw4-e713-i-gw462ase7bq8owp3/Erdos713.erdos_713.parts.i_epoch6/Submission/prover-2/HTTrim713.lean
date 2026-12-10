import Submission.HTArc713
import Submission.HTPair713

/-! # Finite stability after degree trimming

The initial tolerance pays for the arcs discarded at cutoff `η`. The larger
intermediate tolerance `θ` pays for a fresh moment estimate on the trimmed
graph: its patch parameter error is not monotone under deletion of edges.
-/

namespace HT713.Trim

open Finset SimpleGraph Arc
open scoped Classical
noncomputable section

-- The two square roots are on different scales: `√θ` controls the final
-- errors, whereas `√δ / η` must be small on the scale of `θ` itself.
private theorem tolerances {η : ℝ} (hη : 0 < η) (hη10 : η ≤ 1/10) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ η ∧ 24 * Real.sqrt θ ≤ η ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ θ/2 ∧ (2 / η) * (60 * Real.sqrt δ) ≤ θ/4 := by
  let q := η / 24
  let θ := q^2
  have hq : 0 < q := by dsimp only [q]; positivity
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith only [hη10]
  have hθ : 0 < θ := sq_pos_of_pos hq
  have hθη : θ ≤ η := calc
    θ = q*q := sq q
    _ ≤ 1*q := mul_le_mul_of_nonneg_right hq1 hq.le
    _ ≤ η := by dsimp only [q]; linarith only [hη]
  refine ⟨θ, hθ, hθη, ?_, ?_⟩
  · dsimp only [θ]; rw [Real.sqrt_sq hq.le]; dsimp only [q]; linarith
  let r := η * θ / 480
  have hr : 0 < r := by dsimp only [r]; positivity
  let δ := min (θ/2) (r^2)
  have hδ : 0 < δ := lt_min (by positivity) (sq_pos_of_pos hr)
  have hsqrt : Real.sqrt δ ≤ r :=
    (Real.sqrt_le_sqrt (min_le_right (θ/2) (r^2))).trans_eq (Real.sqrt_sq hr.le)
  refine ⟨δ, hδ, min_le_left .., ?_⟩
  calc
    _ ≤ (2 / η) * (60 * r) := by gcongr
    _ = θ/4 := by dsimp only [r]; field_simp [hη.ne']; ring

private theorem carrier_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V)
    (he : 0 < 2 * (G.edgeFinset.card : ℝ)) : Nonempty (Carrier G) := by
  apply Fintype.card_pos_iff.mp
  rw [card_carrier]
  exact_mod_cast he

private theorem edges_upper {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {D ε : ℝ} (hD : 0 < D) (hε : ε ≤ 1) (hc : |coeff G D - 1| ≤ ε) :
    2 * (G.edgeFinset.card : ℝ) ≤ 2 * ((Fintype.card V : ℝ) * D) := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ (mul_pos hn hD)).mp
  change coeff G D ≤ 2
  linarith only [(le_abs_self (coeff G D - 1)).trans hc, hε]

/-- One tolerance works for every host and patch graph on a finite nonempty
vertex type. The host in all seven conclusions is the actual degree trim at
cutoff `η`, with the same vertices, patch graph, and scales as in the input. -/
theorem aggregate {η : ℝ} (hη : 0 < η) (hη10 : η ≤ 1/10) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type*} [Fintype V] [Nonempty V] (G Γ : SimpleGraph V)
      {s : ℕ} {D : ℝ}, 0 < s → 0 < D → D^2 = (s : ℝ) * Fintype.card V →
      Cap G Γ s → (1 - δ) * (Fintype.card V : ℝ) * D ≤ 2 * G.edgeFinset.card →
      Pair.B G Γ ≤ δ * (Fintype.card V : ℝ)^2 →
      let K := trim G D η
      K ≤ G ∧ (∀ v, (K.degree v : ℝ) ≤ (1 + η) * D) ∧ Cap K Γ s ∧
        (1 - η) * (Fintype.card V : ℝ) * D ≤ 2 * K.edgeFinset.card ∧
        Pair.E K Γ s ≤ η * s * Fintype.card V * D ∧
        (∑ v, |(K.degree v : ℝ) - D|) ≤ η * Fintype.card V * D ∧
        Pair.B K Γ ≤ η * (Fintype.card V : ℝ)^2 := by
  obtain ⟨θ, hθ, hθη, hp, δ, hδ, hδhalf, hc⟩ := tolerances hη hη10
  have hδθ : δ ≤ θ := by linarith only [hδhalf, hθ]
  have hθsmall : θ ≤ 1/4 := by linarith only [hθη, hη10]
  have hδsmall := hδθ.trans hθsmall
  refine ⟨δ, hδ, ?_⟩
  intro V _ _ G Γ s D hs hD hscale hcap hdense hB
  let n : ℝ := Fintype.card V
  let K := trim G D η
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hnD := mul_pos hn hD
  change (1 - δ) * n * D ≤ _ at hdense
  have : Nonempty (Carrier G) := carrier_nonempty G <|
    (mul_pos (mul_pos (by linarith only [hδsmall] : 0 < 1 - δ) hn) hD).trans_le hdense
  have HG := Arc.nearOne G Γ hs hD hscale hcap hδ.le hδsmall hdense hB
  have hg := edges_upper G hD (by linarith only [hδsmall]) HG.coeff
  have hloss : 2 * ((G.edgeFinset.card : ℝ) - K.edgeFinset.card) ≤ θ/2 * (n * D) := calc
    _ ≤ (2 / η) * (60 * Real.sqrt δ) * (2 * G.edgeFinset.card) := trim_loss_le G Γ hD hη HG
    _ ≤ θ/4 * (2 * (n * D)) := mul_le_mul hc hg (by positivity) (by positivity)
    _ = _ := by ring
  have hdenK : (1 - θ) * n * D ≤ 2 * K.edgeFinset.card := by
    linarith only [hdense, hloss, mul_le_mul_of_nonneg_right hδhalf hnD.le]
  have : Nonempty (Carrier K) := carrier_nonempty K <|
    (mul_pos (mul_pos (by linarith only [hθsmall] : 0 < 1 - θ) hn) hD).trans_le hdenK
  have hcapK : Cap K Γ s := trim_cap G Γ D η hcap
  have hBK : Pair.B K Γ ≤ θ * n^2 :=
    ((trim_error_le G Γ D η).trans hB).trans (mul_le_mul_of_nonneg_right hδθ (sq_nonneg n))
  -- The parameter in HK, unlike that in HG, counts neighbors inside K.
  have HK := Arc.nearOne K Γ hs hD hscale hcapK hθ.le hθsmall hdenK hBK
  have hk := edges_upper K hD (by linarith only [hθsmall]) HK.coeff
  refine ⟨trim_le G D η, trim_degree_le G hD.le hη.le, hcapK, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hθη 1) hn.le) hD.le).trans hdenK
  · calc
      Pair.E K Γ s ≤ 12 * Real.sqrt θ * s * (2 * K.edgeFinset.card) := sum_param_le K Γ hs HK
      _ ≤ 12 * Real.sqrt θ * s * (2 * (n * D)) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = (24 * Real.sqrt θ) * (s * n * D) := by ring
      _ ≤ η * (s * n * D) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by change _ = η * s * n * D; ring
  · calc
      _ ≤ 6 * Real.sqrt θ * D * n := sum_vertex_le K Γ hD HK
      _ = (6 * Real.sqrt θ) * (n * D) := by ring
      _ ≤ η * (n * D) := mul_le_mul_of_nonneg_right (by linarith only [hp, Real.sqrt_nonneg θ]) hnD.le
      _ = _ := by change _ = η * n * D; ring
  · exact hBK.trans (mul_le_mul_of_nonneg_right hθη (sq_nonneg n))

end
end HT713.Trim
