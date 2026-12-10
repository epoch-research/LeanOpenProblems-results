import Submission.Proof.Work12.DonorSlice
import Submission.Proof.Work.CanonicalBill

/-! # Pricing disjoint blocks of original red donors

The blocks live in the original compressed problem, not in a lift. A block with
span of rank greater than `P` has few blue neighbors. The remaining blocks enter
the higher-order terminal claim at the exact projective dimension of their span.
-/

namespace Erdos1083.Pad12
open PolarClaims5 QuadraticMap Finset
open Module (finrank)

open Classical in
/-- Above the induction range, every blue neighbor lies in a coannihilator of rank
at most `B`. This bill uses no higher-order theorem or admissibility assumption. -/
private theorem large_price {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} {P B e f R : ℕ} {ε : ℝ} (hf : f < B) (hε : 0 ≤ ε)
    (hdim : finrank ℝ V = P+B+1) (hR : 1 ≤ R) {X : Finset (Space (Dual V))} {Y : Finset (Space V)}
    (hX : Good LinearCarrier P e R X) (hY : Good (RealCanon (associated Q)) B f R Y)
    {ι : Type*} (I : Finset ι) (F : ι → Finset (Space (Dual V)))
    (hsub : ∀ i ∈ I, F i ⊆ X) (hd : (I : Set ι).PairwiseDisjoint F)
    (hr : ∀ i ∈ I, P < finrank ℝ ((F i).sup id : Space (Dual V))) :
    ((∑ i ∈ I, (F i).card * (Y.filter (Annihilates ((F i).sup id))).card : ℕ) : ℝ) ≤
      2 * price (P-e) (B-f) R ε := by
  classical
  have cap (T : Space (Dual V)) (hT : P < finrank ℝ T) :
      (Y.filter (Annihilates T)).card ≤ 2 * R^(B-1-f) := by
    have sum_dim : finrank ℝ T + finrank ℝ T.dualCoannihilator = P+B+1 :=
      (Subspace.finrank_add_finrank_dualCoannihilator_eq T).trans hdim
    have cut : CanonicalBill.RankCut (associated Q) (B-1) T.dualCoannihilator := Or.inl (by omega)
    have hinside := CanonicalBill.canonical_inside ⟨associated_isSymm ℝ Q⟩ hR hY (by omega) cut
    refine (card_le_card ?_).trans hinside
    intro S hS
    obtain ⟨hs, hann⟩ := mem_filter.mp hS
    exact mem_inside.mpr ⟨hs, Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mp hann⟩
  have hnat : (∑ i ∈ I, (F i).card * (Y.filter (Annihilates ((F i).sup id))).card) ≤
      2 * R^((P-e)+(B-f)-1) := calc
    _ ≤ ∑ i ∈ I, (F i).card * (2 * R^(B-1-f)) :=
      sum_le_sum fun i hi => Nat.mul_le_mul_left _ (cap _ (hr i hi))
    _ = (∑ i ∈ I, (F i).card) * (2 * R^(B-1-f)) := (sum_mul ..).symm
    _ ≤ R^(P-e) * (2 * R^(B-1-f)) :=
      Nat.mul_le_mul_right _ ((Donor.sum_card_le hd hsub).trans hX.size)
    _ = _ := by rw [mul_left_comm, ← pow_add, show P-e+(B-1-f) = (P-e)+(B-f)-1 by omega]
  have hcast : ((∑ i ∈ I, (F i).card * (Y.filter (Annihilates ((F i).sup id))).card : ℕ) : ℝ) ≤
      2 * (R : ℝ)^((P-e)+(B-f)-1) := by exact_mod_cast hnat
  refine hcast.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold price
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (by linarith)

universe u

open Classical in
/-- Price any disjoint family of blocks of at least two original red donors. The
constant is chosen before the ambient realization, scale and family. The exponent
and `ε` are exactly those of the parent problem, including at `ε = 0`. -/
theorem block_price {m : Mode} {P B e f : ℕ} {ε : ℝ} (he : e < P) (hf : f < B)
    (hε : 0 ≤ ε) (higher : ∀ t, e < t → t < P → TermClaim RealCanon m P B t f ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), finrank ℝ V = P+B+1 → ∀ (R : ℕ), 1 ≤ R →
      ∀ (X : Finset (Space (Dual V))) (Y : Finset (Space V)), Good LinearCarrier P e R X →
      Good (RealCanon (associated Q)) B f R Y → Admissible m P B Q X →
      ∀ {ι : Type u} (I : Finset ι) (F : ι → Finset (Space (Dual V))),
      (∀ i ∈ I, F i ⊆ X) → (∀ i ∈ I, 2 ≤ (F i).card) → (I : Set ι).PairwiseDisjoint F →
      ((∑ i ∈ I, (F i).card * (Y.filter (Annihilates ((F i).sup id))).card : ℕ) : ℝ) ≤
        C * price (P-e) (B-f) R ε := by
  classical
  let orders := Ioo e P
  choose! K hK bill using fun t (ht : t ∈ orders) =>
    Donor.slice_price.{u} (mem_Ioo.mp ht).1 (mem_Ioo.mp ht).2 hf
      (higher t (mem_Ioo.mp ht).1 (mem_Ioo.mp ht).2)
  refine ⟨(∑ t ∈ orders, K t) + 2,
    add_pos_of_nonneg_of_pos (sum_nonneg fun t ht => (hK t ht).le) (by norm_num), ?_⟩
  intro V _ _ _ Q hdim R hR X Y hX hY hA ι I F hsub hpop hd
  let grade (i : ι) := finrank ℝ ((F i).sup id : Space (Dual V)) - 1
  let cost (i : ι) := (F i).card * (Y.filter (Annihilates ((F i).sup id))).card
  let pr := price (P-e) (B-f) R ε
  have gt (i) (hi : i ∈ I) : e < grade i := by
    have hg := Donor.span_rank_gt (hpop i hi) (fun U hu => hX.mem_carrier U (hsub i hi hu))
    dsimp only [grade]
    omega
  have small : ((∑ i ∈ I with grade i ∈ orders, cost i : ℕ) : ℝ) ≤ (∑ t ∈ orders, K t) * pr := by
    rw [← sum_fiberwise_eq_sum_filter I orders grade cost, Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro t ht
    let J := I.filter (fun i => grade i = t)
    have hJI : J ⊆ I := filter_subset _ _
    apply bill t ht V Q hdim R hR X Y hX hY hA J F (fun i hi => hsub i (hJI hi))
      (fun i hi => (by omega : 1 ≤ 2).trans (hpop i (hJI hi))) (hd.subset hJI)
    intro i hi
    have eq : grade i = t := (mem_filter.mp hi).2
    have hg := gt i (hJI hi)
    dsimp only [grade] at eq hg
    change finrank ℝ ((F i).sup id : Space (Dual V)) = t+1
    omega
  have large : ((∑ i ∈ I with grade i ∉ orders, cost i : ℕ) : ℝ) ≤ 2 * pr := by
    let J := I.filter (fun i => grade i ∉ orders)
    have hJI : J ⊆ I := filter_subset _ _
    apply large_price hf hε hdim hR hX hY J F (fun i hi => hsub i (hJI hi)) (hd.subset hJI)
    intro i hi
    have hn : grade i ∉ orders := (mem_filter.mp hi).2
    have hge : P ≤ grade i := le_of_not_gt fun hlt => hn (mem_Ioo.mpr ⟨gt i (hJI hi), hlt⟩)
    dsimp only [grade] at hge
    omega
  change ((∑ i ∈ I, cost i : ℕ) : ℝ) ≤ ((∑ t ∈ orders, K t) + 2) * pr
  rw [← sum_filter_add_sum_filter_not I (fun i => grade i ∈ orders) cost, Nat.cast_add, add_mul]
  exact add_le_add small large

end Erdos1083.Pad12
