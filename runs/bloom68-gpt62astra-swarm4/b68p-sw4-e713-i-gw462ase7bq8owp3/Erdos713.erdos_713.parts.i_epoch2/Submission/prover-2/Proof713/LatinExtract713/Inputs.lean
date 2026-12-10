import Submission.Proof713.LatinExtract713.Sequence

/-! # Input and output forms of the extraction estimate

This file takes the literal one-sided maximum-degree and edge-normalization inputs.
It also supplies the finite degree-variance identity and Markov estimates, the
padded-square hole count, and the capacity bound for any two distinct pencils. -/

namespace Erdos713.LatinExtract
open Finset SimpleGraph Filter Erdos713.Twins
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V]

/-- The error in near-equality of Cauchy--Schwarz about `√n` has this exact form. -/
theorem degree_variance_identity (G : SimpleGraph V) :
    ∑ x, ((deg G x : ℝ) - √(ordR V))^2 = (Q G : ℝ) - 2 * #(flags G) * √(ordR V) + ordR V^2 := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ←sum_mul, ←mul_sum, ←Nat.cast_pow, ←Nat.cast_sum,
    sum_deg, Real.sq_sqrt (Nat.cast_nonneg _), sum_const, card_univ, nsmul_eq_mul]
  simp only [Q, sq, Nat.cast_mul]

/-- Finite Markov estimates, with positive thresholds not required. -/
theorem degree_outliers_le (G : SimpleGraph V) (t : ℝ) (ht : 0 ≤ t) :
    t^2 * (#{x : V | t ≤ |(deg G x : ℝ) - √(ordR V)|} : ℝ) ≤
      ∑ x, ((deg G x : ℝ) - √(ordR V))^2 := by
  let S := univ.filter fun x ↦ t ≤ |(deg G x : ℝ) - √(ordR V)|
  calc
    _ = ∑ _x ∈ S, t^2 := by simp [S,mul_comm]
    _ ≤ ∑ x ∈ S, ((deg G x : ℝ) - √(ordR V))^2 := by
      apply sum_le_sum; intro x hx
      have h : t ≤ |(deg G x : ℝ) - √(ordR V)| := (mem_filter.mp hx).2
      simpa only [sq_abs] using (sq_le_sq₀ ht (abs_nonneg _)).2 h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

theorem missing_outliers_le (G : SimpleGraph V) (t : ℕ) :
    t * #{x : V | t ≤ #(missing G x)} ≤ M G := by
  let S := univ.filter fun x ↦ t ≤ #(missing G x)
  calc
    _ = ∑ _x ∈ S, t := by simp [S,mul_comm]
    _ ≤ ∑ x ∈ S, #(missing G x) := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem flags_le_cap (G : SimpleGraph V) (D : ℕ) (hd : ∀ x, deg G x ≤ D) :
    #(flags G) ≤ Fintype.card V * D := by
  rw [← sum_deg]; calc
    _ ≤ ∑ _x : V, D := sum_le_sum fun x _ ↦ hd x
    _ = _ := by simp

theorem flagRatio_le_capRatio (G : SimpleGraph V) (D : ℕ) (hd : ∀ x, deg G x ≤ D) (hn : 0 < ordR V) :
    flagRatio G ≤ capRatio V D := by
  have hF : (#(flags G) : ℝ) ≤ ordR V * (D : ℝ) := by exact_mod_cast flags_le_cap G D hd
  have hq := Real.sqrt_pos.mpr hn
  unfold flagRatio capRatio; rw [div_le_div_iff₀ (mul_pos hn hq) hq]
  nlinarith only [mul_le_mul_of_nonneg_right hF hq.le]

namespace CleanNet
variable {G : SimpleGraph V} {D : ℕ} (N : CleanNet G D)

/-- Each pair of distinct pencils really indexes a partial rectangle, with one entry
per *distinct actual corner*. In particular high density also lower-bounds each pencil size. -/
theorem card_corners_le_product (i j : Fin 3) (hij : i ≠ j) :
    #(N.corners) ≤ #(N.pencil i) * #(N.pencil j) := by
  let f (p : ↥N.corners) : ↥(N.pencil i) × ↥(N.pencil j) :=
    (⟨N.tag i p,N.tag_mem i p⟩, ⟨N.tag j p,N.tag_mem j p⟩)
  have hf : Function.Injective f := fun _ _ e ↦ N.latin i j hij
    (congrArg (fun q : ↥(N.pencil i) × ↥(N.pencil j) ↦ (q.1.val,q.2.val)) e)
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem card_corners_le_square : #(N.corners) ≤ D^2 :=
  (N.card_corners_le_product 0 1 (by decide)).trans <| by
    simpa only [sq] using Nat.mul_le_mul (N.pencil_cap 0) (N.pencil_cap 1)

end CleanNet

section Sequence
universe u
variable {U : ℕ → Type u} [∀ k, Fintype (U k)]
variable {G : (k : ℕ) → SimpleGraph (U k)} {D : ℕ → ℕ}

/-- No lower bound on the maximum degree is necessary as input: it follows from flag density. -/
theorem normalized_of_edge_cap (η : ℕ → ℝ) (hn : Tendsto (fun k ↦ Fintype.card (U k)) atTop atTop)
    (hE : Tendsto (fun k ↦ 2 * ((G k).edgeFinset.card : ℝ) / (ordR (U k) * √(ordR (U k)))) atTop (𝓝 1))
    (hB : Tendsto (fun k ↦ (excess (G k) 1 : ℝ) / ordR (U k)^2) atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0))
    (hΔ : ∀ᶠ k in atTop, ((G k).maxDegree : ℝ) ≤ (1+η k) * √(ordR (U k))) :
    Normalized G (fun k ↦ (G k).maxDegree) := by
  have hd (k : ℕ) (x : U k) : deg (G k) x ≤ (G k).maxDegree :=
    (deg_eq_degree (G k) x).le.trans ((G k).degree_le_maxDegree x)
  have hF : Tendsto (fun k ↦ flagRatio (G k)) atTop (𝓝 1) := by
    simpa only [flagRatio, card_flags_eq_twice_edges, Nat.cast_mul, Nat.cast_ofNat] using hE
  have hu : Tendsto (fun k ↦ 1+η k) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1:ℝ))).add hη
  have hg : Tendsto (fun k ↦ ordR (U k)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hp := hg.eventually_gt_atTop (0:ℝ)
  refine ⟨hn,hF,hB,hF.squeeze' hu ?_ ?_,.of_forall hd⟩
  · exact hp.mono fun k hk ↦ flagRatio_le_capRatio (G k) _ (hd k) hk
  · filter_upwards [hp,hΔ] with k hk h
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hk)).mpr h

/-- Literal normalized input-to-net wrapper, with the side bound equal to `Δ`, not `2Δ`.
No choice of a rate for the output is required. -/
theorem eventually_cleanNet_edges (η : ℕ → ℝ)
    (hn : Tendsto (fun k ↦ Fintype.card (U k)) atTop atTop)
    (hE : Tendsto (fun k ↦ 2 * ((G k).edgeFinset.card : ℝ) / (ordR (U k) * √(ordR (U k)))) atTop (𝓝 1))
    (hB : Tendsto (fun k ↦ (excess (G k) 1 : ℝ) / ordR (U k)^2) atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0))
    (hΔ : ∀ᶠ k in atTop, ((G k).maxDegree : ℝ) ≤ (1+η k) * √(ordR (U k))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ N : CleanNet (G k) (G k).maxDegree,
      (1-ε) * ordR (U k) ≤ N.corners.card ∧ (1-ε) * ((G k).maxDegree : ℝ)^2 ≤ N.corners.card :=
  eventually_cleanNet (normalized_of_edge_cap η hn hE hB hη hΔ) ε hε

/-- Natural-number version for direct use with the Latin stability threshold, e.g. `K=10^40`. -/
theorem eventually_cleanNet_nat (H : Normalized G D) (K : ℕ) (hK : 0 < K) :
    ∀ᶠ k in atTop, ∃ N : CleanNet (G k) (D k), K * (D k ^ 2 - N.corners.card) ≤ D k ^ 2 := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  filter_upwards [eventually_cleanNet H (1/(K:ℝ)) (by positivity)] with k ⟨N, _, hN⟩
  refine ⟨N, (Nat.cast_le (α := ℝ)).mp ?_⟩
  push_cast [Nat.cast_sub N.card_corners_le_square]
  have h := mul_le_mul_of_nonneg_left hN hk.le
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hk.ne'] at h
  linarith only [h]

/-- Centered degree square error is `o(n²)`, in addition to the pair defect ratio `→0`. -/
theorem Normalized.variance_zero (H : Normalized G D) :
    Tendsto (fun k ↦ (∑ x, ((deg (G k) x : ℝ) - √(ordR (U k)))^2) / ordR (U k)^2) atTop (𝓝 0) := by
  have h : Tendsto (fun k ↦ wedgeRatio (G k) - 2*flagRatio (G k) + 1) atTop (𝓝 0) := by
    convert (H.near_equality.1.sub (H.flags.const_mul 2)).add_const 1 using 1; norm_num
  apply h.congr'; filter_upwards [H.order_pos] with k hp
  rw [degree_variance_identity, wedgeRatio, flagRatio]
  have hq := Real.sq_sqrt hp.le
  have hq' := Real.sqrt_pos.mpr hp
  field_simp; nlinarith only [hq]

end Sequence
end
end Erdos713.LatinExtract
