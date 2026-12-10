import FormalConjecturesUtil
import Submission.Compiler713.Clipping
import Submission.Compiler713.FiniteCor

/-! # Pure power asymptotics and the bare exponent obstruction -/

open Filter Finset SimpleGraph
open scoped Topology Classical

namespace Compiler713.Clipping

variable {X : Type*} {F : SimpleGraph X} {α c : ℝ}

/-- A pure-power equivalent gives additive error `ε` in the leading coefficient,
for any real exponent and any forbidden graph. -/
theorem eventually_bounds_of_isEquivalent
    (hp : Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n F : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ) ^ α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (c - ε) * (n : ℝ) ^ α ≤ (extremalNumber n F : ℝ) ∧
      (extremalNumber n F : ℝ) ≤ (c + ε) * (n : ℝ) ^ α := by
  obtain ⟨φ, hφ, heq⟩ := hp.exists_eq_mul
  have ht : Tendsto (fun n ↦ φ n * c) atTop (𝓝 c) := by simpa using hφ.mul_const c
  filter_upwards [heq, ht (Icc_mem_nhds (sub_lt_self c hε) (lt_add_of_pos_right c hε))] with n hn hI
  change (extremalNumber n F : ℝ) = φ n * (c * (n : ℝ) ^ α) at hn
  have hpow := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) α
  simp only [hn, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right hI.1 hpow, mul_le_mul_of_nonneg_right hI.2 hpow⟩

/-- The equivalent controls *all* positive orders, not just the tail. The
finitely many normalized values before the tail are absorbed in `C`. -/
theorem exists_powerBound_of_isEquivalent
    (hp : Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n F : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ) ^ α)) : ∃ C : ℝ, PowerBound F C α := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_bounds_of_isEquivalent hp zero_lt_one)
  let r (k : ℕ) : ℝ := extremalNumber k F / (k : ℝ) ^ α
  refine ⟨max (c + 1) (∑ k ∈ range N, r k), ?_⟩
  intro k hk
  have hpow := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (show 0 < k from hk) : 0 < (k : ℝ)) α
  by_cases h : N ≤ k
  · exact (hN k h).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hpow.le)
  · apply (div_le_iff₀ hpow).mp
    exact (single_le_sum (f := r) (fun i _ ↦ div_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) α)) (mem_range.mpr (lt_of_not_ge h))).trans (le_max_right ..)

end Compiler713.Clipping

namespace Compiler713.Bare

/-- The port and a corner of its own bus give an edge of the bare pattern. -/
theorem S_ne_bot : S ≠ ⊥ :=
  ne_bot_iff_exists_adj.mpr ⟨.port .abpA, .bus .abpA (.corner false), Or.inl rfl⟩

/-- A literal extremizer on `Fin n`, including its adjacency decider. -/
theorem exists_extremal_fin (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      S.Free G ∧ G.edgeFinset.card = extremalNumber n S := by
  obtain ⟨G, dec, hG⟩ := exists_isExtremal_free (V := Fin n) S_ne_bot
  let _ : DecidableRel G.Adj := dec
  exact ⟨G, dec, hG.prop, by simpa only [Fintype.card_fin] using card_edgeFinset_of_isExtremal_free hG⟩

/-- Unsquare the finite, integer, almost-regular bound on degree volume. -/
private theorem volume_le_three_halves {n B : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (free : S.Free G) (reg : G.maxDegree * n ≤ B * ∑ v, G.degree v) :
    ((∑ v, G.degree v : ℕ) : ℝ) ≤ Real.sqrt (40000 * (8 * B + 1)^8 + 30 : ℕ) * (n : ℝ) ^ (3/2 : ℝ) := by
  have h := almost_regular_bound G free G.degree_le_maxDegree (B := B) (by simpa only [Fintype.card_fin] using reg)
  rw [Fintype.card_fin] at h
  have hr : ((∑ v, G.degree v : ℕ) : ℝ)^2 ≤ ((40000 * (8 * B + 1)^8 + 30 : ℕ) : ℝ) * (n : ℝ)^3 := by
    exact_mod_cast h
  have hthree : ((n : ℝ) ^ (3/2 : ℝ)) ^ (2 : ℕ) = (n : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
  simpa only [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _), ← hthree,
    Real.sqrt_sq (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using Real.sqrt_le_sqrt hr

/-- A positive pure-power asymptotic for the bare graph cannot grow faster
than `n^(3/2)`: clipping preserves a positive fraction of the extremal volume
but puts the maximum degree within a fixed multiple of the average. -/
theorem pure_exponent_le {α c : ℝ} (hα : α ≤ 2) (hc : 0 < c)
    (hp : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (SimpleGraph.extremalNumber n S : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ)^α)) : α ≤ 3/2 := by
  by_contra! hsuper
  have hη : 0 < c/4 := by positivity
  obtain ⟨C, hC⟩ := Clipping.exists_powerBound_of_isEquivalent hp
  obtain ⟨D, _hD, clipBound⟩ := Clipping.exists_clip.{0,0} hC hsuper.le hα hη
  obtain ⟨B, hB⟩ := exists_nat_ge (D/c)
  have hDB : D ≤ (B : ℝ) * c := (div_le_iff₀ hc).mp hB
  let K : ℕ := 40000 * (8 * B + 1)^8 + 30
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 3/2)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hsuper)).comp tendsto_natCast_atTop_atTop
  have lower := (Clipping.eventually_bounds_of_isEquivalent hp hη).mono fun _ h ↦ h.1
  obtain ⟨n, hn, hex, hratio⟩ := ((eventually_ge_atTop 1).and (lower.and
    (ht.eventually_gt_atTop (Real.sqrt K / c)))).exists
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  obtain ⟨G, dec, free, he⟩ := exists_extremal_fin n
  let _ : DecidableRel G.Adj := dec
  let J := Clipping.clip G D α
  obtain ⟨freeJ, hΔ, hloss⟩ := clipBound (Fin n) G free
  simp only [Fintype.card_fin] at hΔ hloss
  rw [he] at hloss
  have hedge : c/2 * (n : ℝ)^α ≤ (J.edgeFinset.card : ℝ) := by
    dsimp only [J]; linarith only [hex, hloss]
  let vol := ∑ v, J.degree v
  have hvol : (vol : ℝ) = 2 * (J.edgeFinset.card : ℝ) := by exact_mod_cast J.sum_degrees_eq_twice_card_edges
  have hvlo : c * (n : ℝ)^α ≤ (vol : ℝ) := by linarith only [hedge, hvol]
  have hreg : J.maxDegree * n ≤ B * vol := by
    exact_mod_cast (calc
      (J.maxDegree : ℝ) * n ≤ (D * (n : ℝ)^(α - 1)) * n := mul_le_mul_of_nonneg_right hΔ hnR.le
      _ = D * (n : ℝ)^α := by rw [mul_assoc, ← Real.rpow_add_one hnR.ne', sub_add_cancel]
      _ ≤ ((B : ℝ) * c) * (n : ℝ)^α := mul_le_mul_of_nonneg_right hDB (Real.rpow_nonneg hnR.le _)
      _ = (B : ℝ) * (c * (n : ℝ)^α) := mul_assoc ..
      _ ≤ (B : ℝ) * (vol : ℝ) := mul_le_mul_of_nonneg_left hvlo (Nat.cast_nonneg B))
  have hvhi : (vol : ℝ) ≤ Real.sqrt K * (n : ℝ) ^ (3/2 : ℝ) :=
    volume_le_three_halves J freeJ hreg
  have hg := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hratio) (Real.rpow_pos_of_pos hnR (3/2))
  rw [mul_comm _ c, mul_assoc, ← Real.rpow_add hnR, sub_add_cancel] at hg
  exact (not_lt_of_ge (hvlo.trans hvhi)) hg

end Compiler713.Bare
