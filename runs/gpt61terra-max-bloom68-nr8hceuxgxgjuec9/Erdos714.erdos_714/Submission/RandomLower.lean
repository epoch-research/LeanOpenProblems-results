import FormalConjecturesUtil
import Submission.RandomDeletion

/-!
# A general probabilistic lower bound for Erdős 714

This file does not import `Submission.Spec`.  The proof uses a finite
Bernoulli product average, counts labelled non-induced copies of the balanced
biclique, and removes an edge from every copy.
-/

open Filter Finset SimpleGraph
open scoped BigOperators

namespace Erdos714Random

open scoped Classical in
/-- The balanced biclique has exactly `r²` edges. -/
lemma biclique_edge_card (r : ℕ) :
    (completeBipartiteGraph (Fin r) (Fin r)).edgeFinset.card = r * r := by
  classical
  let edge : Fin r × Fin r → Sym2 (Fin r ⊕ Fin r) :=
    fun x => s(Sum.inl x.1, Sum.inr x.2)
  have hinj : Function.Injective edge := by
    intro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [edge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, false_and, or_false] at h
    exact Prod.ext h.1 h.2
  calc
    _ = (completeBipartiteGraph (Fin r) (Fin r)).edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    _ = Nat.card (Fin r × Fin r) := by
      rw [edgeSet_completeBipartiteGraph]
      exact Set.ncard_range_of_injective hinj
    _ = r*r := by simp [Nat.card_eq_fintype_card, Fintype.card_prod]

lemma biclique_ne_bot {r : ℕ} (hr : 0 < r) :
    completeBipartiteGraph (Fin r) (Fin r) ≠ ⊥ := by
  let i : Fin r := ⟨0, hr⟩
  intro h
  have hadj : (completeBipartiteGraph (Fin r) (Fin r)).Adj (.inl i) (.inr i) := by simp
  simp [h] at hadj

/-- For every `p ∈ [0,1]`, delete one edge per labelled biclique. -/
theorem biclique_deletion_bound (n r : ℕ) (hr : 0 < r)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (n.choose 2 : ℝ) * p ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) +
        (n : ℝ) ^ (2*r) * p ^ (r*r) := by
  classical
  have htop : #(Sym2.diagSet.toFinsetᶜ : Finset (Sym2 (Fin n))) = n.choose 2 := by
    simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  have h : (n.choose 2 : ℝ) * p ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) +
        (Fintype.card ((Fin r ⊕ Fin r) ↪ Fin n) : ℝ) * p ^ (r*r) := by
    convert! probabilistic_deletion (V := Fin n)
      (completeBipartiteGraph (Fin r) (Fin r)) (biclique_ne_bot hr) p hp hp' using 1 <;>
      simp [htop, biclique_edge_card]
  have hmaps : Fintype.card ((Fin r ⊕ Fin r) ↪ Fin n) ≤ n^(2*r) := by
    calc
      _ ≤ Fintype.card ((Fin r ⊕ Fin r) → Fin n) :=
        Fintype.card_le_of_injective (fun (f : (Fin r ⊕ Fin r) ↪ Fin n) => (f : (Fin r ⊕ Fin r) → Fin n))
          Function.Embedding.coe_injective
      _ = n^(2*r) := by simp [Fintype.card_sum, two_mul]
  have hmaps' : (Fintype.card ((Fin r ⊕ Fin r) ↪ Fin n) : ℝ) ≤ (n : ℝ)^(2*r) := by
    exact_mod_cast hmaps
  exact h.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right hmaps' (pow_nonneg hp _)))

/-- The balancing exponent `2/(r+1)` in the Bernoulli probability. -/
noncomputable def beta (r : ℕ) : ℝ := 2 / ((r : ℝ) + 1)

/-- The scale of the edge probability. -/
noncomputable def probabilityScale (n r : ℕ) : ℝ := (n : ℝ) ^ (-beta r)

lemma probabilityScale_pos {n : ℕ} (r : ℕ) (hn : 0 < n) :
    0 < probabilityScale n r := by
  unfold probabilityScale
  exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _

lemma probabilityScale_le_one {n : ℕ} (r : ℕ) (hn : 1 ≤ n) :
    probabilityScale n r ≤ 1 := by
  unfold probabilityScale
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast hn
  · exact neg_nonpos.mpr (by dsimp [beta]; positivity)

/-- Both the expected edge term and the expected copy term have the same
    power of `n` at the balancing probability. -/
lemma edge_power_balance {n : ℕ} (r : ℕ) (hn : 0 < n) :
    (n : ℝ)^2 * probabilityScale n r = (n : ℝ) ^ (2 - beta r) := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold probabilityScale
  calc
    _ = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-beta r) := by norm_num
    _ = (n : ℝ) ^ ((2 : ℝ) + (-beta r)) := (Real.rpow_add hx _ _).symm
    _ = _ := by congr 1

lemma copy_exponent_balance (r : ℕ) :
    ((2*r : ℕ) : ℝ) + (-beta r) * ((r*r : ℕ) : ℝ) = 2 - beta r := by
  have hd : ((r : ℝ) + 1) ≠ 0 := by positivity
  dsimp [beta]
  push_cast
  field_simp
  ring

lemma copy_power_balance {n : ℕ} (r : ℕ) (hn : 0 < n) :
    (n : ℝ)^(2*r) * (probabilityScale n r)^(r*r) = (n : ℝ) ^ (2 - beta r) := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold probabilityScale
  calc
    _ = (n : ℝ) ^ ((2*r : ℕ) : ℝ) *
          (n : ℝ) ^ ((-beta r) * ((r*r : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast, Real.rpow_mul_natCast hx.le]
    _ = (n : ℝ) ^ (((2*r : ℕ) : ℝ) + (-beta r) * ((r*r : ℕ) : ℝ)) :=
      (Real.rpow_add hx _ _).symm
    _ = _ := by rw [copy_exponent_balance]

lemma choose_two_lower (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ)^2 / 4 ≤ (n.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_nonneg hn0 (show (0 : ℝ) ≤ n - 2 by linarith)]

lemma quarter_pow_le_256 {r : ℕ} (hr : 2 ≤ r) :
    (1/4 : ℝ)^(r*r) ≤ 1/256 := by
  have hrr : 4 ≤ r*r := by nlinarith
  have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1/4 by norm_num)
    (show (1/4 : ℝ) ≤ 1 by norm_num) hrr
  norm_num at h ⊢
  exact h

/-- The lower bound obtained from any probability between `a` and `1/4`
    times the balancing scale.  This applies in particular to rational `p`. -/
theorem bound_of_balanced_probability (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (a p : ℝ) (ha : 0 ≤ a)
    (hp_lo : a * probabilityScale n r ≤ p)
    (hp_hi : p ≤ (1/4) * probabilityScale n r) :
    (a/4 - 1/256) * (n : ℝ) ^ (2 - beta r) ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
  have hnpos : 0 < n := by omega
  have htpos := probabilityScale_pos r hnpos
  have htle := probabilityScale_le_one r (by omega : 1 ≤ n)
  have hp : 0 ≤ p := (mul_nonneg ha htpos.le).trans hp_lo
  have hp1 : p ≤ 1 := by nlinarith
  have hchoose := choose_two_lower n hn
  have hpow := edge_power_balance r hnpos
  have hpower : 0 ≤ (n : ℝ) ^ (2 - beta r) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hedges : (a/4) * (n : ℝ) ^ (2 - beta r) ≤ (n.choose 2 : ℝ) * p := by
    have hmul := mul_le_mul hchoose hp_lo (mul_nonneg ha htpos.le)
      (by positivity : (0 : ℝ) ≤ (n.choose 2 : ℝ))
    calc
      _ = ((n : ℝ)^2 / 4) * (a * probabilityScale n r) := by rw [← hpow]; ring
      _ ≤ _ := hmul
  have hcopies : (n : ℝ)^(2*r) * p^(r*r) ≤
      (1/256) * (n : ℝ) ^ (2 - beta r) := by
    have hp_pow := pow_le_pow_left₀ hp hp_hi (r*r)
    have hmul := mul_le_mul_of_nonneg_left hp_pow (by positivity : (0 : ℝ) ≤ (n : ℝ)^(2*r))
    calc
      _ ≤ (n : ℝ)^(2*r) * ((1/4) * probabilityScale n r)^(r*r) := hmul
      _ = (1/4 : ℝ)^(r*r) * ((n : ℝ)^(2*r) * (probabilityScale n r)^(r*r)) := by
        rw [mul_pow]; ring
      _ = (1/4 : ℝ)^(r*r) * (n : ℝ) ^ (2 - beta r) := by rw [copy_power_balance r hnpos]
      _ ≤ (1/256) * (n : ℝ) ^ (2 - beta r) :=
        mul_le_mul_of_nonneg_right (quarter_pow_le_256 hr) hpower
  have hdel := biclique_deletion_bound n r (by omega) p hp hp1
  nlinarith

/-- Rational probabilities can be chosen arbitrarily close from below to one
    quarter of the balancing scale.  The bound is proved by deletion at the
    selected rational `q`. -/
theorem rational_probability_bound (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1/4) :
    ∃ q : ℚ, 0 < q ∧ q ≤ 1 ∧ a * probabilityScale n r < (q : ℝ) ∧
      (q : ℝ) < (1/4) * probabilityScale n r ∧
      (a/4 - 1/256) * (n : ℝ) ^ (2 - beta r) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
  have hscale := probabilityScale_pos r (by omega : 0 < n)
  have hinterval : a * probabilityScale n r < (1/4) * probabilityScale n r :=
    mul_lt_mul_of_pos_right ha' hscale
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hinterval
  have hqpos : (0 : ℝ) < q := (mul_nonneg ha hscale.le).trans_lt hqlo
  have hscale_le := probabilityScale_le_one r (by omega : 1 ≤ n)
  have hqone : (q : ℝ) ≤ 1 := by nlinarith
  have hqpos' : 0 < q := by exact_mod_cast hqpos
  have hqone' : q ≤ 1 := by exact_mod_cast hqone
  exact ⟨q, hqpos', hqone', hqlo, hqhi,
    bound_of_balanced_probability n r hn hr a q ha hqlo.le hqhi.le⟩

/-- Uniform probabilistic lower bound for all `n,r ≥ 2`.  The constant
    `15/256` is independent of both `n` and `r`.  Its endpoint value follows
    by approximating the balancing probability from below by rational numbers. -/
theorem random_lower_bound (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    (15/256 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 2 / ((r : ℝ) + 1)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let P : ℝ := (n : ℝ) ^ (2 - beta r)
  have hP : 0 < P := Real.rpow_pos_of_pos hnpos _
  change (15/256 : ℝ) * P ≤ _
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := min (1/8) (ε/P)
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε hP)
  have hδsmall : δ ≤ 1/8 := min_le_left _ _
  have hδε : δ*P ≤ ε := (le_div_iff₀ hP).mp (min_le_right _ _)
  have ha : 0 ≤ (1/4 : ℝ) - δ := by linarith
  have ha' : (1/4 : ℝ) - δ < 1/4 := by linarith
  obtain ⟨q, hqpos, hqone, hqlo, hqhi, hbound⟩ := rational_probability_bound n r hn hr (1/4 - δ) ha ha'
  change (((1/4 : ℝ) - δ)/4 - 1/256) * P ≤ _ at hbound
  nlinarith

/-- Eventual general-`r` form of the probabilistic bound. -/
theorem erdos_714_random_lower (r : ℕ) (hr : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 2 / ((r : ℝ) + 1)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) :=
  ⟨15/256, by norm_num,
    Filter.eventually_atTop.mpr ⟨2, fun n hn => random_lower_bound n r hn hr⟩⟩

open scoped Classical in
/-- There exists a `K_{r,r}`-free graph on `n` vertices meeting the
    universal probabilistic lower bound. -/
theorem exists_large_free_graph (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    ∃ G : SimpleGraph (Fin n),
      (completeBipartiteGraph (Fin r) (Fin r)).Free G ∧
      (15/256 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 2 / ((r : ℝ) + 1)) ≤
        (G.edgeFinset.card : ℝ) := by
  classical
  obtain ⟨G, hdec, hG⟩ := exists_isExtremal_free (V := Fin n)
    (biclique_ne_bot (r := r) (by omega))
  let : DecidableRel G.Adj := hdec
  refine ⟨G, hG.1, ?_⟩
  have hc := card_edgeFinset_of_isExtremal_free hG
  simp only [← Set.ncard_coe_finset, coe_edgeFinset, Fintype.card_fin] at hc
  simp only [← Set.ncard_coe_finset, coe_edgeFinset, hc]
  exact random_lower_bound n r hn hr

/-- The probabilistic exponent is strictly below the conjectured exponent. -/
theorem random_exponent_lt_conjectured (r : ℕ) (hr : 2 ≤ r) :
    (2 : ℝ) - 2 / ((r : ℝ) + 1) < 2 - 1 / (r : ℝ) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : 0 < (r : ℝ) := by linarith
  have hdpos : 0 < (r : ℝ) + 1 := by linarith
  have h : 1 / (r : ℝ) < 2 / ((r : ℝ) + 1) := by
    apply (div_lt_div_iff₀ hrpos hdpos).2
    linarith
  linarith

#print axioms probabilistic_deletion
#print axioms biclique_deletion_bound
#print axioms rational_probability_bound
#print axioms random_lower_bound
#print axioms erdos_714_random_lower
#print axioms exists_large_free_graph

end Erdos714Random
