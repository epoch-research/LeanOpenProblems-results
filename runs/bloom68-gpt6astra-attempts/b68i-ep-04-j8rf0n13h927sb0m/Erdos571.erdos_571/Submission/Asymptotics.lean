import Mathlib
import Submission.Basic

/-! Elementary extremal and asymptotic lemmas used in the conditional assembly. -/

open Filter SimpleGraph Asymptotics
open scoped BigOperators

namespace Erdos571Proof

/-- Ordinary containment transfers a global extremal upper bound. -/
theorem UpperBound.of_isContained {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {a : ℝ} (h : G ⊑ H) (hH : UpperBound H a) :
    UpperBound G a := by
  obtain ⟨C, hC, hbound⟩ := hH
  refine ⟨C, hC, fun n => ?_⟩
  exact (Nat.cast_le.mpr h.extremalNumber_le).trans (hbound n)

/-- The positive polynomial bounds imply the norm-based `IsTheta` statement. -/
theorem bounds_isTheta {V : Type*} {G : SimpleGraph V} {a : ℝ}
    (hu : UpperBound G a) (hl : LowerBound G a) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a) := by
  obtain ⟨C, hC, hupper⟩ := hu
  obtain ⟨c, hc, N, hlower⟩ := hl
  constructor
  · apply isBigO_iff.mpr
    refine ⟨C, Filter.Eventually.of_forall fun n => ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ extremalNumber n G from Nat.cast_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hupper n
  · apply isBigO_iff.mpr
    refine ⟨c⁻¹, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      abs_of_nonneg (Nat.cast_nonneg _)]
    have h := mul_le_mul_of_nonneg_left (hlower n hn) (inv_nonneg.mpr hc.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h

/-- A star-free graph has bounded degree. A deliberately loose bound also handles
zero leaves uniformly. -/
theorem star_free_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (h : (completeBipartiteGraph (Fin 1) (Fin p)).Free G) (v : V) :
    G.degree v ≤ p := by
  by_contra hd
  have hcard : p ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hcard
  apply h
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨{v}, t, by simp, by simpa using htc, ?_⟩
  intro u hu w hw
  have huv : u = v := by simpa using hu
  subst u
  exact (mem_neighborFinset G v w).mp (ht hw)

theorem extremalNumber_star_le (p n : ℕ) :
    extremalNumber n (completeBipartiteGraph (Fin 1) (Fin p)) ≤ n * p := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hG
  have hsum : (∑ v : Fin n, G.degree v) ≤ ∑ _v : Fin n, p :=
    Finset.sum_le_sum fun v _ => star_free_degree_le G p hG v
  rw [sum_degrees_eq_twice_card_edges] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum ⊢
  omega

theorem star_upperBound (p : ℕ) :
    UpperBound (completeBipartiteGraph (Fin 1) (Fin p)) 1 := by
  refine ⟨(p : ℝ) + 1, by positivity, fun n => ?_⟩
  rw [Real.rpow_one]
  have h : (extremalNumber n (completeBipartiteGraph (Fin 1) (Fin p)) : ℝ) ≤
      (n : ℝ) * p := by exact_mod_cast extremalNumber_star_le p n
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The claw provides the exponent-one endpoint. -/
abbrev endpointClaw := completeBipartiteGraph (Fin 1) (Fin 3)

private instance endpointClaw_decidable : DecidableRel endpointClaw.Adj :=
  inferInstanceAs (DecidableRel fun v w : Fin 1 ⊕ Fin 3 =>
    v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft)

private theorem endpointClaw_center_degree : endpointClaw.degree (Sum.inl 0) = 3 := by
  decide

private theorem endpointClaw_free_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : endpointClaw.Free G) (v : V) :
    G.degree v ≤ 2 := by
  by_contra hd
  have hcard : 3 ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hcard
  apply h
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨{v}, t, by simp, by simpa using htc, ?_⟩
  intro u hu w hw
  have huv : u = v := by simpa using hu
  subst u
  exact (mem_neighborFinset G v w).mp (ht hw)

private theorem extremalNumber_endpointClaw_le (n : ℕ) :
    extremalNumber n endpointClaw ≤ n := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hG
  have hsum : (∑ v : Fin n, G.degree v) ≤ ∑ _v : Fin n, 2 :=
    Finset.sum_le_sum fun v _ => endpointClaw_free_degree_le G hG v
  rw [sum_degrees_eq_twice_card_edges] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  simp only [Fintype.card_fin]
  omega

theorem extremalNumber_endpointClaw_eq {n : ℕ} (hn : 3 ≤ n) :
    extremalNumber n endpointClaw = n := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  apply le_antisymm (extremalNumber_endpointClaw_le _)
  have hfree : endpointClaw.Free (cycleGraph (k + 3)) := by
    rintro ⟨f⟩
    have h := f.degree_le (Sum.inl 0)
    rw [endpointClaw_center_degree, cycleGraph_degree_three_le] at h
    omega
  have he : (cycleGraph (k + 3)).edgeFinset.card = k + 3 := by
    have h := (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
    simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    omega
  simpa only [Fintype.card_fin, he] using card_edgeFinset_le_extremalNumber hfree

theorem exponent_one_witness :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((1 : ℚ) : ℝ)) := by
  let e : (Fin 1 ⊕ Fin 3) ≃ Fin 4 := finSumFinEquiv
  let G := endpointClaw.map e.toEmbedding
  have hb : endpointClaw.IsBipartite := by
    simpa only [Fintype.card_bool] using
      (CompleteBipartiteGraph.bicoloring (Fin 1) (Fin 3)).colorable
  refine ⟨4, G, hb.map e.toEmbedding, ?_⟩
  apply Filter.EventuallyEq.isTheta
  filter_upwards [eventually_ge_atTop 3] with n hn
  have heq : extremalNumber n endpointClaw = extremalNumber n G :=
    extremalNumber_congr_right (Iso.map e endpointClaw)
  rw [← heq, extremalNumber_endpointClaw_eq hn]
  simp

/-- Relabel an arbitrary finite witness by `Fin`, preserving both bipartiteness
and its ordinary extremal numbers. -/
theorem finite_theta_witness {V : Type} [Fintype V] {H : SimpleGraph V} {a : ℝ}
    (hb : H.IsBipartite)
    (hθ : IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ a) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G := H.map e.toEmbedding
  refine ⟨Fintype.card V, G, hb.map e.toEmbedding, ?_⟩
  have heq : ∀ n : ℕ, extremalNumber n G = extremalNumber n H :=
    fun _ => (extremalNumber_congr_right (Iso.map e H)).symm
  simpa only [heq] using hθ

end Erdos571Proof
