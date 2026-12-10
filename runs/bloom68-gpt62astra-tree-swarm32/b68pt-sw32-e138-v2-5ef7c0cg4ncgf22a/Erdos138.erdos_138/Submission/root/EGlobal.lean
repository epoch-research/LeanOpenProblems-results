import Submission.EProb0

/-! Counting sparse cells on a finite family of edge site sets. -/
namespace Erdos138.Sparse
open scoped Classical BigOperators

private theorem prob_cover_le {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (P : Ω→Prop)
    (Q : ι→Ω→Prop) (h : ∀ x, P x → ∃ i ∈ I, Q i x) : prob P ≤ ∑ i∈I, prob (Q i) :=
  (prob_mono h).trans (prob_biUnion I Q)

theorem exists_sparse_sets {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    (G : Finset (Finset (α×β))) (k r : ℕ) {q : ℝ}
    (hq : 1 ≤ q) (hG : ∀ T ∈ G, T.card ≤ k) (rare : Ω → α × β → Prop)
    (hp : ∀ U : Finset (α×β), prob (fun ω => ∀ x ∈ U, rare ω x) ≤
      (2:ℝ) ^ (U.image Prod.fst).card * (1/q)^U.card)
    (hbound : (G.card : ℝ) * ((2:ℝ)^(2*k) * (1/q)^r) < 1) :
    ∃ ω, ∀ T ∈ G, (T.filter fun x => rare ω x).card < r := by
  classical
  have hinv : 0 ≤ 1/q := div_nonneg zero_le_one (zero_le_one.trans hq)
  have hinv' : 1/q ≤ 1 := (div_le_one (lt_of_lt_of_le zero_lt_one hq)).mpr hq
  have hT (T : Finset (α×β)) (hm : T ∈ G) : prob (fun ω => r ≤ (T.filter (rare ω)).card) ≤
      (2:ℝ)^(2*k) * (1/q)^r := by
    let K := T.powerset.filter fun U => r ≤ U.card
    have hK : K.card ≤ 2^k := (Finset.card_filter_le ..).trans <| by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) (hG _ hm)
    have hc (ω : Ω) (hω : r ≤ (T.filter (rare ω)).card) : ∃ U ∈ K, ∀ x ∈ U, rare ω x :=
      ⟨T.filter (rare ω), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),hω⟩,
       fun x hx => (Finset.mem_filter.mp hx).2⟩
    refine (prob_cover_le K _ (fun U ω => ∀ x ∈ U, rare ω x) hc).trans ?_
    calc
      _ ≤ ∑ _U ∈ K, (2:ℝ)^k * (1/q)^r := by
        apply Finset.sum_le_sum
        intro U hU
        obtain ⟨hsU,hrU⟩ := Finset.mem_filter.mp hU
        have hu := (Finset.card_mono (Finset.mem_powerset.mp hsU)).trans (hG _ hm)
        exact (hp U).trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Finset.card_image_le.trans hu))
          (pow_le_pow_of_le_one hinv hinv' hrU) (pow_nonneg hinv _) (by positivity))
      _ = (K.card:ℝ) * ((2:ℝ)^k * (1/q)^r) := by simp
      _ ≤ (2:ℝ)^k * ((2:ℝ)^k * (1/q)^r) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (pow_nonneg hinv _))
        exact_mod_cast hK
      _ = _ := by rw [two_mul, pow_add, mul_assoc]
  by_contra! h
  have hc := prob_cover_le G (fun _ : Ω => True)
    (fun T ω => r ≤ (T.filter (rare ω)).card) (fun ω _ => h ω)
  have hs := Finset.sum_le_sum (s := G) hT
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hu := (hc.trans hs).trans_lt hbound
  simp [prob, Fintype.card_ne_zero] at hu

end Erdos138.Sparse
