import Submission.LocalPull
import Submission.DegreePotential
import Submission.RemovePack
import Submission.Posa

/-!
# From local semidensity to a linear decomposition

Each vertex pays an absolute amount on isolation and has a bounded stock of
credits varying with its degree. A Pósa cycle of weight at least one pays
for itself. Otherwise many of its reachable endpoints have large degree
inside a set only a constant factor larger than they are. Apply the local
packing lemma there and use the isolation payments for the vertices peeled.
-/

namespace EG184
open SimpleGraph
set_option linter.style.openClassical false
open scoped Classical
set_option maxRecDepth 2048
set_option exponentiation.threshold 10005

universe u

private noncomputable def score (m d : ℕ) : ℝ := degCredit d + (if d = 0 then 0 else m : ℝ)

private theorem score_nonneg (m d : ℕ) : 0 ≤ score m d := by
  unfold score
  exact add_nonneg (degCredit_nonneg _) (by split <;> positivity)

private theorem score_mono (m : ℕ) : Monotone (score m) := by
  intro a b hab
  apply add_le_add (credit_mono hab)
  split_ifs <;> first | rfl | positivity | omega

private theorem score_drop (m : ℕ) {a b : ℕ} (h : a < b) :
    score m a + degWeight b ≤ score m b := by
  have hb : b ≠ 0 := by omega
  have hh := weight_le_credit_drop h
  unfold score
  simp only [if_neg hb]
  split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem score_isolate (m d : ℕ) (h : d ≠ 0) : score m 0 + m ≤ score m d := by
  simp [score,h,degCredit_nonneg]

private noncomputable def energy {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) (G : SimpleGraph V) : ℝ :=
  ∑ v, score m (G.degree v)

private theorem energy_charge {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) (G : SimpleGraph V)
    (L : List (Piece G)) (R : Finset V) (p : V → ℝ)
    (h : ∀ v ∈ R, score m ((residual G L).degree v) + p v ≤ score m (G.degree v)) :
    energy m (residual G L) + ∑ v ∈ R, p v ≤ energy m G := by
  classical
  unfold energy
  have hs : (∑ v, if v ∈ R then p v else 0) = ∑ v ∈ R, p v := by
    rw [← Finset.sum_filter]; simp
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  split_ifs with hv
  · exact h v hv
  · simp only [add_zero]
    exact score_mono m (residual_degree_le G L v)

private theorem energy_bound {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) (G : SimpleGraph V) :
    energy m G ≤ (creditBound + m) * Fintype.card V := by
  calc
    energy m G ≤ ∑ _ : V, (creditBound + m) := by
      apply Finset.sum_le_sum
      intro v _
      exact add_le_add (credit_le _) (by split <;> first | positivity | rfl)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

private theorem charged_step {c n₀ : ℕ} (hlocal : SemiLocal.{u} c n₀)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G ≠ ⊥)
    (m : ℕ) (hm : m = 24 * (max c n₀ + 1)) :
    ∃ L : List (Piece G), IsPack L ∧ (covered L).Nonempty ∧
      energy m (residual G L) + L.length ≤ energy m G := by
  classical
  by_cases hdeg : ∀ v, G.degree v ≠ 1
  · obtain ⟨R,u,C,hR,hC,hsub,hcard⟩ := posa_cycle G hG hdeg
    by_cases hsum : 1 ≤ ∑ v ∈ R, degWeight (G.degree v)
    · let L : List (Piece G) := [.cycle C hC]
      refine ⟨L, isPack_singleton _, covered_cycle_nonempty C hC, ?_⟩
      have charge := energy_charge m G L R (fun v => degWeight (G.degree v)) (by
        intro v hv
        obtain ⟨w, _, he⟩ := cycle_incident C hC v (hsub hv)
        have hp : s(v,w) ∈ covered L := by rwa [show covered L=(Piece.cycle C hC).edges from covered_singleton _]
        exact score_drop m (residual_degree_lt G L hp))
      have hlen : (L.length : ℝ) = 1 := by simp [L]
      rw [hlen]
      linarith
    · let S := R ∪ R.biUnion (fun v => G.neighborFinset v)
      have hRS : R ⊆ S := Finset.subset_union_left
      have hScard : 0 < S.card := Finset.card_pos.mpr (hR.mono hRS)
      obtain ⟨A,hAR,hsz,hdense⟩ := dense_or_heavy R S (fun v => G.degree v) hR hcard (lt_of_not_ge hsum)
      have hAS : A ⊆ S := hAR.trans hRS
      have hN : ∀ a ∈ A, ∀ v, G.Adj a v → v ∈ S := by
        intro a ha v hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, hAR ha, (G.mem_neighborFinset _ _).mpr hv⟩)
      have local' : ∃ B ⊆ A, A.card ≤ 2 * B.card ∧ ∃ L : List (Piece G), IsPack L ∧
          (∀ b ∈ B, ∀ v, G.Adj b v → s(b,v)∈covered L) ∧ L.length ≤ max c n₀ * S.card := by
        by_cases hmin : n₀ ≤ S.card
        · obtain ⟨B,hB,hh,L,hp,hc,hl⟩ := localPull hlocal G S A hAS hN hmin hsz hdense
          exact ⟨B,hB,hh,L,hp,hc, hl.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
        · obtain ⟨B,hB,hh,L,hp,hc,hl⟩ := smallLocal G S A hAS hN
          rw [pow_two] at hl
          exact ⟨B,hB,hh,L,hp,hc,hl.trans (Nat.mul_le_mul_right _ (by omega))⟩
      obtain ⟨B,hB,hBcard,L,hpack,hcover,hlen⟩ := local'
      have hpos : ∀ b ∈ B, 0 < G.degree b := by
        intro b hb
        have hh := hdense b (hB hb)
        by_contra! hn
        rw [show G.degree b = 0 by omega, zero_pow (by decide)] at hh
        exact (Nat.pow_pos hScard).not_ge hh
      have hbne : B.Nonempty := Finset.card_pos.mp (by omega)
      have hcovered : (covered L).Nonempty := by
        obtain ⟨b,hb⟩ := hbne
        obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj b).mp (hpos b hb)
        exact ⟨s(b,w), hcover b hb w hw⟩
      refine ⟨L,hpack,hcovered,?_⟩
      have hpay := energy_charge m G L B (fun _ => (m : ℝ)) (by
        intro v hv
        rw [residual_degree_zero G L v (hcover v hv)]
        exact score_isolate m _ (hpos v hv).ne')
      have hSB : S.card ≤ 24*B.card := by omega
      have hl : L.length ≤ B.card * m := hlen.trans (calc
        max c n₀ * S.card ≤ max c n₀ * (24 * B.card) := Nat.mul_le_mul_left _ hSB
        _ ≤ B.card * m := by rw [hm]; ring_nf; omega)
      have hl' : (L.length : ℝ) ≤ (B.card : ℝ) * (m : ℝ) := by exact_mod_cast hl
      apply (add_le_add_right hl' _).trans
      simpa only [Finset.sum_const,nsmul_eq_mul] using hpay
  · push Not at hdeg
    obtain ⟨v,hv⟩ := hdeg
    obtain ⟨w,hadj⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
    let L : List (Piece G) := [.single hadj]
    have he : s(v,w) ∈ covered L := by simp [L]
    refine ⟨L,isPack_singleton _,⟨_,he⟩,?_⟩
    have hlt := residual_degree_lt G L he
    have hpay := energy_charge m G L {v} (fun _ => (m : ℝ)) (by
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      rw [show (residual G L).degree x = 0 by omega]
      exact score_isolate m _ (by omega))
    have hml : (L.length : ℝ) ≤ m := by simp only [L,List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one]; exact_mod_cast (show 1 ≤ m by omega)
    apply (add_le_add_right hml _).trans
    simpa only [Finset.sum_singleton] using hpay

private theorem pack_le_energy {c n₀ : ℕ} (hlocal : SemiLocal.{u} c n₀)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (hm : m = 24*(max c n₀+1)) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = G.edgeFinset ∧ (L.length : ℝ) ≤ energy m G := by
  classical
  by_cases hG : G = ⊥
  · refine ⟨[],isPack_nil,(edgeFinset_eq_empty.mpr hG).symm,?_⟩
    simpa only [List.length_nil,Nat.cast_zero,energy] using Finset.sum_nonneg (s := Finset.univ)
      (f := fun v => score m (G.degree v)) (fun v _ => score_nonneg _ _)
  · obtain ⟨L,hL,hcov,hdecrease⟩ := charged_step hlocal G hG m hm
    have hlt := residual_edgeCard_lt G L hcov
    obtain ⟨M,hM,hMc,hMl⟩ := pack_le_energy hlocal (residual G L) m hm
    obtain ⟨N,hN,hNc,hNl⟩ := extend_residual_pack G L M hL hM hMc
    refine ⟨N,hN,hNc,?_⟩
    rw [hNl,Nat.cast_add]
    linarith
termination_by G.edgeFinset.card
decreasing_by exact hlt

/-- The local semidense packing assertion is enough for a uniform linear bound on every graph. -/
theorem localReduction (c n₀ : ℕ) (hlocal : SemiLocal.{u} c n₀) :
    ∃ K : ℝ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ L : List (Piece G), IsPack L ∧ covered L = G.edgeFinset ∧ (L.length : ℝ) ≤ K * Fintype.card V := by
  let m := 24 * (max c n₀ + 1)
  use creditBound + m
  intro V _ _ G
  obtain ⟨L,hp,hcov,h⟩ := pack_le_energy hlocal G m rfl
  exact ⟨L,hp,hcov,h.trans (energy_bound m G)⟩

end EG184
