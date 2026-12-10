import Submission.HeavyCycles
import Submission.PacketBatch
import Submission.PacketGlue
import Submission.AssemblyAPI

/-! # Weighted coarse packets and power-refined fine packets

Heavy cycles are paid for using the reservoir degrees at the coarse stage.
The density decrement inside each coarse packet pays for the reduction to
strictly sublinear circumference at the fine stage. -/

namespace Erdos184
universe u
open SimpleGraph

open scoped Classical in
/-- Quantitative interface for the power-saving cycle packing. -/
def NearAllBound (c e : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ), 1 ≤ k →
    Fintype.card V ≤ k^100 → ∃ P : SimpleGraph V, P ≤ G ∧
      CostLE P (c * Fintype.card V) ∧ (G \ P).edgeFinset.card ≤ e * k^99 * Fintype.card V

open scoped Classical in
theorem coarse_packet_preparation {V : Type*} [Fintype V] (F : SimpleGraph V) (A : Finset V)
    (d : V → ℕ) (hs : F.support ⊆ (A : Set V)) (hdeg : ∀ x ∈ A, F.degree x ≤ d x)
    (hd : ∀ x ∈ A, 16 ≤ d x) : ∃ (P : SimpleGraph V) (T : Finset (Finset V)),
    P ≤ F ∧ CostLE P (8 * A.card) ∧ IsPackets (F \ P) A T ∧
    A.card ≤ 6 * (∑ Q ∈ T, Q.card) ∧ ∀ Q ∈ T, ∀ x ∈ Q, 4 * Q.card ≤ d x := by
  let μ : V → ℝ := fun x ↦ 1 / (d x : ℝ)
  have hsum : (∑ x, (F.degree x : ℝ) * μ x) ≤ (A.card : ℝ) := calc
    _ ≤ ∑ x, if x ∈ A then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x ∈ A
      · rw [if_pos hx]
        have hpos : 0 < (d x : ℝ) := by have := hd x hx; exact_mod_cast (by omega : 0 < d x)
        change (F.degree x : ℝ) * (1 / (d x : ℝ)) ≤ _
        rw [mul_one_div, div_le_iff₀ hpos, one_mul]
        exact_mod_cast hdeg x hx
      · rw [if_neg hx, (F.degree_eq_zero_iff_notMem_support x).mpr (fun h ↦ hx (hs h))]
        simp
    _ = _ := by simp
  have hb : (∑ x, (F.degree x : ℝ) * μ x) ≤ 2 * (1/16 : ℝ) * ((8*A.card : ℕ) : ℝ) := by
    push_cast
    linarith
  obtain ⟨P,hP,hc,hcyc⟩ := delete_heavy_cycles F μ (fun x ↦ by dsimp [μ]; positivity)
    (1/16 : ℝ) (by norm_num) (8*A.card) hb
  obtain ⟨T,hT,hcover,hrich⟩ := exists_trimmed_packet_batch (F \ P) A d hd hcyc
  exact ⟨P,T,hP,hc,hT,hcover,hrich⟩

open scoped Classical in
theorem fine_packet_preparation {V : Type*} [Fintype V] (J : SimpleGraph V) (A : Finset V)
    (t K : ℕ) (ht : 1 ≤ t) (hE : J.edgeFinset.card ≤ t * K) :
    ∃ (P : SimpleGraph V) (T : Finset (Finset V)), P ≤ J ∧ CostLE P K ∧
      IsPackets (J \ P) A T ∧ A.card ≤ 3 * (∑ R ∈ T, R.card) ∧
      ∀ R ∈ T, R.card ≤ 2*t := by
  obtain ⟨P, hP, hc, hlight⟩ := delete_long_cycles J t K hE
  obtain ⟨T, hT, hn, hw⟩ := exists_packet_batch (J \ P) A (fun _ ↦ 1) (t : ℝ)
    (by intros; norm_num) (by intros; exact_mod_cast ht) (fun v p hp ↦ by simpa using
      (show (p.support.toFinset.card : ℝ) ≤ (t : ℝ) by exact_mod_cast hlight v p hp))
  refine ⟨P,T,hP,hc,hT,hn,fun R hR ↦ ?_⟩
  have h : (R.card : ℝ) ≤ 2*(t : ℝ) := by simpa using hw R hR
  exact_mod_cast h

/-- Power buckets with multiplicative width `2^100`. -/
private def coarseBand (n : ℕ) := Nat.log (2^100) n

private theorem coarseBand_bounds (n : ℕ) (h : 0 < n) :
    2^(100 * coarseBand n) ≤ n ∧ n ≤ (2^(coarseBand n + 1))^100 := by
  unfold coarseBand
  refine ⟨?_, ?_⟩
  · rw [pow_mul]
    exact Nat.pow_log_le_self _ h.ne'
  · rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)^100) n).le

open scoped Classical in
private theorem local_fine_step {V : Type u} [Fintype V] (J : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) (hn : Fintype.card V ≤ k^100) {c e : ℕ} (cfs : NearAllBound.{u} c e) :
    ∃ H : SimpleGraph V, H ≤ J ∧ CostLE H ((c+e)*Fintype.card V) ∧
      ∃ T : Finset (Finset V), IsPackets (J \ H) Finset.univ T ∧
        Fintype.card V ≤ 3 * (∑ R ∈ T, R.card) ∧ ∀ R ∈ T, R.card ≤ 2*k^99 := by
  obtain ⟨P, hP, hcost, hE⟩ := cfs J k hk hn
  have he : (J \ P).edgeFinset.card ≤ k^99 * (e * Fintype.card V) := by
    simpa only [mul_assoc, Nat.mul_left_comm e] using hE
  obtain ⟨K, U, hKP, hcK, hpack, hcover, hsize⟩ := fine_packet_preparation (J \ P)
    Finset.univ (k^99) (e * Fintype.card V) (Nat.one_le_pow _ _ hk) (by simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using he)
  refine ⟨P ⊔ K, sup_le hP (hKP.trans sdiff_le), ?_, U, ?_, ?_, hsize⟩
  · simpa only [Nat.add_mul] using hcost.sup hcK (disjoint_sdiff_self_right.mono_right hKP)
  · simpa only [sdiff_sdiff_left] using hpack
  · simpa using hcover

/-- Obtain the graph and scale-labelled fine packets required by the owner-packing stage. -/
theorem packetStep_of_nearAllBound {c e : ℕ} (cfs : NearAllBound.{u} c e) :
    PacketStep.{u} (8 + (c + e)) 18 2 := by
  classical
  intro V _ F A d hs hd hpos
  obtain ⟨P,T,hPF,hcP,hT,hcover,hrich⟩ := coarse_packet_preparation F A d hs hd hpos
  let k : Finset V → ℕ := fun Q ↦ 2^(coarseBand Q.card+1)
  have hlocal (Q : Finset V) (hQ : Q ∈ T) := local_fine_step ((F \ P).induce (Q : Set V))
    (k Q) (Nat.one_le_pow _ _ (by decide)) (by simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] using
      (coarseBand_bounds _ (Finset.card_pos.mpr (hT.nonempty Q hQ))).2) cfs
  obtain ⟨H, hHP, hc, _, S, hS, hsum, hparent⟩ := glue_packet_refinements hT (c+e) 3
    (fun Q ↦ 2 * k Q ^ 99) (fun Q hQ ↦ by
      obtain ⟨J,hJ,hc,U,hU,hcount,hsize⟩ := hlocal Q hQ
      refine ⟨J,hJ,?_,U,hU,?_,hsize⟩
      · simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset,
          Subsingleton.elim (FinsetCoe.fintype Q) (Finset.Subtype.fintype Q)] using hc
      · rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] at hcount
        exact hcount)
  choose! parent hmem hsub hsize using hparent
  refine ⟨P ⊔ H,S,fun R ↦ coarseBand (parent R).card, sup_le hPF (hHP.trans sdiff_le), ?_,
    hS.contained, hS.disjoint, ?_, by omega, ?_⟩
  · simpa only [Nat.add_mul] using hcP.sup hc (disjoint_sdiff_self_right.mono_right hHP)
  · simpa only [sdiff_sdiff_left] using hS.separated
  · intro R hR
    refine ⟨hsize R hR, fun x hx ↦ ?_⟩
    exact (Nat.mul_le_mul_left 4 (coarseBand_bounds _
      (Finset.card_pos.mpr (hT.nonempty _ (hmem R hR)))).1).trans (hrich _ (hmem R hR) x (hsub R hR hx))

end Erdos184
