import Submission.Glue
import Submission.LightCore
import Submission.Posa
import Submission.Weight

/-! From the uniform near-dense decomposition theorem to the general bound. -/

open SimpleGraph
namespace Erdos184.Core

set_option exponentiation.threshold 1100

universe u

open scoped Classical in
/-- The required bound in the polynomially near-dense regime, before global peeling. -/
def DenseBound (a : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    (∀ v : V, (Fintype.card V)^999 ≤ (G.degree v)^1000) → Bound G (a * Fintype.card V)

open scoped Classical in
theorem denseBound_of_eventually (a n₀ : ℕ)
    (h : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V →
      (∀ v : V, (Fintype.card V)^999 ≤ (G.degree v)^1000) → Bound G (a * Fintype.card V)) :
    DenseBound.{u} (a + n₀) := by
  intro V inst G hD
  by_cases hn : n₀ ≤ Fintype.card V
  · exact (h G hn hD).mono (Nat.mul_le_mul_right _ (by omega))
  · apply (trivial_bound G).mono
    calc
      _ ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
      _ ≤ (Fintype.card V)^2 := Nat.choose_le_pow ..
      _ = Fintype.card V * Fintype.card V := pow_two _
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem pow_cond {m d : ℕ} (h : (m:ℝ)^((999:ℝ)/1000) ≤ d) :
    m^999 ≤ d^1000 := by
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg m) _) h 1000
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) _ 1000] at hpow
  norm_num only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (1000:ℝ) ≠ 0),
    Real.rpow_ofNat] at hpow
  exact_mod_cast hpow

private theorem charge {a : ℕ} (h : DenseBound.{u} a) (K : ℕ)
    (hK : lightCoreThreshold + 20*(a+2) + 1 ≤ K) (n e : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      open scoped Classical in
      Fintype.card V = n → G.edgeFinset.card = e →
      ∃ b : ℕ, Bound G b ∧ (b:ℝ) ≤ potential G + (K:ℝ) * n := by
  classical
  induction n using Nat.strong_induction_on generalizing e with
  | h n IH =>
    induction e using Nat.strong_induction_on with
    | h e IH' =>
      intro V inst G hcard hedge
      rcases isEmpty_or_nonempty V with hV | hV
      · obtain ⟨b, hb⟩ : ∃ b : ℕ, b = G.edgeFinset.card := ⟨_, rfl⟩
        refine ⟨b, hb ▸ trivial_bound G, ?_⟩
        have hz : G.edgeFinset.card = 0 := by simpa using G.card_edgeFinset_le_card_choose_two
        rw [hb, hz, Nat.cast_zero]
        positivity [potential_nonneg G]
      · have single (v : V) (hdeg : G.degree v ≤ K) :
            ∃ b : ℕ, Bound G b ∧ (b:ℝ) ≤ potential G + (K:ℝ) * n := by
          let X := ({v} : Set V)ᶜ
          have hx : Fintype.card X + 1 = n := by
            dsimp only [X]
            rw [Fintype.card_compl_set, Set.card_singleton, hcard]
            have hp := Fintype.card_pos_iff.mpr hV
            omega
          obtain ⟨R, hR, ext⟩ := peel_one G v
          obtain ⟨b, hb, hfee⟩ := IH (Fintype.card X) (by omega) R.edgeFinset.card R rfl rfl
          have hpot := potential_induce_le G X R hR
          refine ⟨b+G.degree v, ext b hb, ?_⟩
          rw [← hx, Nat.cast_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          have hdec : ((G.degree v:ℕ):ℝ) ≤ K := by exact_mod_cast hdeg
          linarith
        by_cases hd : ∀ v, 2 ≤ G.degree v
        · obtain ⟨u,p,S,M,hp,hs,hsc,hSM,hm,hnb⟩ := posa G hd
          by_cases hweight : 1 ≤ ∑ v ∈ p.support.toFinset, weight (G.degree v)
          · let R := G.deleteEdges p.edges.toFinset
            have hlt : R.edgeFinset.card < e := by
              rw [← hedge]; exact card_edgeFinset_deleteEdges_cycle_lt hp
            obtain ⟨b,hb,hfee⟩ := IH' R.edgeFinset.card hlt R hcard (by congr 1; ext t; simp)
            have hg : Good G p.edges.toFinset := Or.inr ⟨u,p,hp,rfl⟩
            have hp' := potential_deleteEdges_cycle hp
            refine ⟨b+1, restore hg hb, ?_⟩
            change (b:ℝ) ≤ potential (G.deleteEdges p.edges.toFinset) + _ at hfee
            rw [Nat.cast_add, Nat.cast_one]; linarith
          · have hlight : ∑ v ∈ S, weight (G.degree v) < 1 := lt_of_le_of_lt
              (Finset.sum_le_sum_of_subset_of_nonneg hsc (fun _ _ _ ↦ weight_nonneg _)) (lt_of_not_ge hweight)
            by_cases hsize : lightCoreThreshold ≤ M.card
            · obtain ⟨H,T,hHM,hT,hTS,hTH,hcharge,hcore⟩ := light_core G S M hSM hm hnb hd hlight hsize
              have hcl : H.card ≤ M.card := Finset.card_le_card hHM
              have hA : Bound (G.induce (H:Set V)) (a * H.card) := by
                have hcore' : ∀ v : (H:Set V), Fintype.card ↥(H:Set V) ^ 999 ≤ ((G.induce (H:Set V)).degree v)^1000 := by
                  intro v
                  apply pow_cond
                  have hvCard : Fintype.card ↥(H:Set V) ≤ M.card := by simpa using hcl
                  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hvCard) (by norm_num)).trans (hcore v)
                simpa using h (G.induce (H:Set V)) hcore'
              obtain ⟨R, hR, ext⟩ := peel G H T M hHM hTH (fun x hx ↦ hnb x (hTS hx)) _ hA
              let X := ((T:Set V)ᶜ)
              have hx : Fintype.card X + T.card = n := by
                dsimp only [X]
                rw [Fintype.card_compl_set, hcard]
                simp only [SetLike.coe_sort_coe, Fintype.card_coe]
                have := T.card_le_univ
                omega
              have htp : 0 < T.card := Finset.card_pos.mpr hT
              obtain ⟨b,hb,hfee⟩ := IH (Fintype.card X) (by omega) R.edgeFinset.card R rfl rfl
              have hpot := potential_induce_le G X R hR
              have har : a * H.card + 2 * M.card ≤ K * T.card := calc
                _ ≤ (a+2)*M.card := by rw [add_mul]; gcongr
                _ ≤ (a+2)*(20*T.card) := Nat.mul_le_mul_left _ hcharge
                _ = (20*(a+2))*T.card := by ring
                _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
              refine ⟨_, ext b hb, ?_⟩
              have hr : (a:ℝ) * H.card + 2 * M.card ≤ (K:ℝ) * T.card := by exact_mod_cast har
              simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
              rw [← hx, Nat.cast_add, mul_add]; linarith
            · obtain ⟨v,hv⟩ := hs
              apply single v
              have hsubset : G.neighborFinset v ⊆ M := fun w hw ↦ hnb v hv w ((G.mem_neighborFinset _ _).mp hw)
              have hb : G.degree v ≤ M.card := Finset.card_le_card hsubset
              omega
        · push Not at hd
          obtain ⟨v, hv⟩ := hd
          exact single v (by omega)

open scoped Classical in
theorem global_of_dense {a : ℕ} (h : DenseBound.{u} a) :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Bound G (C * Fintype.card V) := by
  let K := lightCoreThreshold + 20*(a+2) + 1
  refine ⟨potentialBound + K, ?_⟩
  intro V inst G
  obtain ⟨b, hb, hfee⟩ := charge h K le_rfl _ _ G rfl rfl
  have hpot := potential_le_bound G
  apply hb.mono
  have : (b:ℝ) ≤ (potentialBound + K : ℕ) * Fintype.card V := by
    rw [Nat.cast_add, add_mul]; linarith
  exact_mod_cast this

end Erdos184.Core
