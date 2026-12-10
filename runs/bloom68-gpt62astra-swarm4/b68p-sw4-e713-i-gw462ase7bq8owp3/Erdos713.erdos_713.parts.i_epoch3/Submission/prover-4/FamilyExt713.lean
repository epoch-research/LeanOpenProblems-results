import Submission.LatinExtract713
import Submission.Polarity713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The extremal number for the common-neighbor and entry-pattern conditions

We maximize over ordinary simple graphs with `CodegUnique G ∧ Polarity.H.Free G`.
The degree bound counts *ordered* pairs of distinct neighbors. The lower bound
uses the affine polarity graph over a field of characteristic two; it is only
asserted at the orders for which that construction is used.
-/

namespace Erdos713.FamilyExt

open Finset
open scoped Classical

noncomputable section

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

private theorem codegUnique_pull (e : G ≃g G') (h : CodegUnique G') : CodegUnique G := by
  intro u v huv p q hup hvp huq hvq
  exact e.injective (h (e.injective.ne huv) (e.map_rel_iff.2 hup) (e.map_rel_iff.2 hvp)
    (e.map_rel_iff.2 huq) (e.map_rel_iff.2 hvq))

/-- Relabeling vertices does not change common-neighbor uniqueness. -/
theorem codegUnique_congr (e : G ≃g G') : CodegUnique G ↔ CodegUnique G' :=
  ⟨codegUnique_pull e.symm, codegUnique_pull e⟩

/-- The family of admissible graphs on a specified vertex type. -/
def candidates (V : Type*) [Fintype V] : Finset (SimpleGraph V) :=
  univ.filter fun G => CodegUnique G ∧ Polarity.H.Free G

@[simp] theorem mem_candidates [Fintype V] : G ∈ candidates V ↔ CodegUnique G ∧ Polarity.H.Free G :=
  mem_filter_univ G

/-- The supremum of the edge counts in the family on `Fin n`. -/
def fe (n : ℕ) : ℕ := (candidates (Fin n)).sup (fun G => G.edgeFinset.card)

theorem bot_mem_candidates (V : Type*) [Fintype V] : (⊥ : SimpleGraph V) ∈ candidates V := by
  apply mem_candidates.2
  constructor
  · intro _ _ _ _ _ h
    exact h.elim
  · apply SimpleGraph.free_bot
    exact SimpleGraph.ne_bot_iff_exists_adj.2 ⟨.inl .o, .inr .A, by decide⟩

/-- Transport the supremum in either direction along a bijection of vertex types. -/
private theorem sup_le_of_equiv [Fintype V] [Fintype W] (e : V ≃ W) :
    (candidates V).sup (fun G => G.edgeFinset.card) ≤
      (candidates W).sup (fun G => G.edgeFinset.card) := by
  apply Finset.sup_le
  intro G hG
  let i := SimpleGraph.Iso.map e G
  obtain ⟨hU, hF⟩ := mem_candidates.mp hG
  have hm := mem_candidates.2 ⟨(codegUnique_congr i).mp hU,
    (SimpleGraph.free_congr_right i).mp hF⟩
  rw [i.card_edgeFinset_eq]
  convert! Finset.le_sup (f := fun G => G.edgeFinset.card) hm

/-- The same finite optimization can be performed on any `n`-element type. -/
theorem fe_of_fintype_card_eq [Fintype V] {n : ℕ} (hV : Fintype.card V = n) :
    fe n = (candidates V).sup (fun G => G.edgeFinset.card) := by
  let e := Fintype.equivFinOfCardEq hV
  exact le_antisymm (sup_le_of_equiv e.symm) (sup_le_of_equiv e)

/-- Any admissible graph on a finite vertex type supplies a lower bound for `fe`. -/
theorem card_edges_le_fe [Fintype V] [DecidableRel G.Adj]
    (hU : CodegUnique G) (hF : Polarity.H.Free G) : G.edgeFinset.card ≤ fe (Fintype.card V) := by
  rw [fe_of_fintype_card_eq (V := V) rfl]
  convert! Finset.le_sup (f := fun G => G.edgeFinset.card) (mem_candidates.2 ⟨hU, hF⟩)

/-- There is a maximizer on every finite vertex type, including the empty type. -/
theorem exists_maximizer_fintype (V : Type*) [Fintype V] :
    ∃ G : SimpleGraph V, CodegUnique G ∧ Polarity.H.Free G ∧ G.edgeFinset.card = fe (Fintype.card V) := by
  obtain ⟨G, hm, he⟩ := (candidates V).exists_mem_eq_sup ⟨⊥, bot_mem_candidates V⟩
    (fun G => G.edgeFinset.card)
  obtain ⟨hU, hF⟩ := mem_candidates.mp hm
  exact ⟨G, hU, hF, he.symm.trans (fe_of_fintype_card_eq rfl).symm⟩

theorem exists_maximizer (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), CodegUnique G ∧ Polarity.H.Free G ∧ G.edgeFinset.card = fe n := by
  simpa only [Fintype.card_fin] using exists_maximizer_fintype (Fin n)

section DegreeCount

variable [Fintype V] [DecidableRel G.Adj]

/-- Each ordered pair of different vertices occurs in at most one neighborhood. -/
theorem sum_degree_mul_pred_le (hU : CodegUnique G) :
    ∑ v, G.degree v * (G.degree v - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  let pairs (v : V) := (G.neighborFinset v).offDiag
  have hd : ((univ : Finset V) : Set V).PairwiseDisjoint pairs := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro xy hp hq
    obtain ⟨hxp, hyp, hxy⟩ := mem_offDiag.mp hp
    obtain ⟨hxq, hyq, _⟩ := mem_offDiag.mp hq
    simp only [SimpleGraph.mem_neighborFinset] at hxp hyp hxq hyq
    exact hpq (hU hxy hxp.symm hyp.symm hxq.symm hyq.symm)
  have hs : univ.biUnion pairs ⊆ (univ : Finset V).offDiag := by
    intro xy hxy
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hxy
    exact offDiag_mono (subset_univ (G.neighborFinset v)) hv
  simpa only [card_biUnion hd, pairs, offDiag_card, card_univ,
    SimpleGraph.card_neighborFinset_eq_degree, Nat.mul_sub_one] using card_le_card hs

/-- Cauchy–Schwarz and the ordered-pair count, before taking square roots. -/
theorem twice_edges_sq_le (hU : CodegUnique G) :
    (2 * G.edgeFinset.card) ^ 2 ≤ Fintype.card V *
      (Fintype.card V * (Fintype.card V - 1) + 2 * G.edgeFinset.card) := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    _ ≤ Fintype.card V * ∑ v, G.degree v ^ 2 := by
      simpa only [card_univ, Nat.cast_id] using
        (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => G.degree v))
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      have hs (d : ℕ) : d ^ 2 = d * (d - 1) + d := by
        cases d with
        | zero => decide
        | succ d => simp only [Nat.succ_sub_one]; ring
      simp_rw [hs, sum_add_distrib]
      exact Nat.add_le_add_right (sum_degree_mul_pred_le hU) _

end DegreeCount

/-- Quadratic inequality for the extremal number, with natural-number arithmetic. -/
theorem twice_fe_sq_le (n : ℕ) :
    (2 * fe n) ^ 2 ≤ n * (n * (n - 1) + 2 * fe n) := by
  obtain ⟨G, hU, _, he⟩ := exists_maximizer n
  simpa only [he, Fintype.card_fin] using twice_edges_sq_le hU

/-- The positive root of the quadratic gives the finite-order upper bound. -/
theorem twice_fe_le_quadratic_root (n : ℕ) :
    2 * (fe n : ℝ) ≤ n * (1 + Real.sqrt (4 * n - 3)) / 2 := by
  have h := twice_fe_sq_le n
  rcases n with _ | m
  · have hz : fe 0 = 0 := by simpa using h
    simp [hz]
  · let n := m + 1
    change (2 * fe n) ^ 2 ≤ n * (n * (n - 1) + 2 * fe n) at h
    change 2 * (fe n : ℝ) ≤ n * (1 + Real.sqrt (4 * n - 3)) / 2
    have hn : 1 ≤ n := Nat.le_add_left 1 m
    have hR : (2 * (fe n : ℝ)) ^ 2 ≤ n * (n * ((n : ℝ) - 1) + 2 * (fe n : ℝ)) := by
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hn,
        Nat.cast_ofNat, Nat.cast_one] using (Nat.cast_le (α := ℝ)).2 h
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : (2 * (2 * (fe n : ℝ)) - n)^2 ≤ (n * Real.sqrt (4 * n - 3))^2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith only [hR]
    linarith [le_of_sq_le_sq hsq (by positivity)]

/-- Sharp leading coefficient, with the explicit linear error `n/2`. -/
theorem twice_fe_le (n : ℕ) :
    2 * (fe n : ℝ) ≤ n * Real.sqrt n + n / 2 := by
  have hs : Real.sqrt (4 * n - 3) ≤ 2 * Real.sqrt n := by
    calc
      _ ≤ Real.sqrt (4 * n) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  calc
    _ ≤ _ := twice_fe_le_quadratic_root n
    _ ≤ n * (1 + 2 * Real.sqrt n) / 2 := by gcongr
    _ = _ := by ring

/-- A rough homogeneous upper bound valid at every order. -/
theorem twice_fe_le_rough (n : ℕ) : 2 * (fe n : ℝ) ≤ 2 * n * Real.sqrt n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using twice_fe_le 0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn'
  nlinarith [twice_fe_le n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hs)]

section PolarityBound

open Polarity

/-- In any field, two distinct vertices on a common line have different first
coordinates. The four incidence equations then determine the common line uniquely. -/
theorem polarity_codegUnique (K : Type*) [Field K] : CodegUnique (polarity K) := by
  intro u v huv p q hup hvp huq hvq
  have h₁ : Incident u p := hup.2
  have h₂ : Incident v p := hvp.2
  have h₃ : Incident u q := huq.2
  have h₄ : Incident v q := hvq.2
  have hne := h₁.fst_ne h₂ huv
  apply h₁.symm.eq_of_fst_eq h₃.symm
  have hprod : (u.1 - v.1) * (p.1 - q.1) = 0 := by
    unfold Incident at h₁ h₂ h₃ h₄
    linear_combination -h₁ + h₂ + h₃ - h₄
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))

/-- The polarity graph, relabeled onto `Fin (q^2)`, is an admissible competitor. -/
theorem polarity_lower (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {q : ℕ} (hq : Fintype.card K = q) : q ^ 2 * (q - 1) ≤ 2 * fe (q ^ 2) := by
  have he := card_edges_le_fe (polarity_codegUnique K) (polarity_free K)
  rw [Fintype.card_prod, hq, ← pow_two] at he
  exact (polarity_edges K hq).trans (Nat.mul_le_mul_left 2 he)

/-- At orders `n = (2^k)^2` with `k > 0`, use the field with `2^k` elements. -/
theorem twice_fe_ge_field (k : ℕ) (hk : 0 < k) :
    (2 ^ k) ^ 2 * (2 ^ k - 1) ≤ 2 * fe ((2 ^ k) ^ 2) := by
  let : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  exact polarity_lower (GaloisField 2 k) (by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k hk.ne')

end PolarityBound

section Asymptotics

open Filter Asymptotics Topology

/-- The orders of the characteristic-two polarity graphs. -/
def polarityOrder (k : ℕ) : ℕ := (2 ^ k) ^ 2

theorem tendsto_polarityOrder : Tendsto polarityOrder atTop atTop :=
  (tendsto_pow_atTop (n := 2) (by decide)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))

/-- On the polarity orders the two bounds squeeze the normalized edge count to `1/2`.
No global power-law hypothesis is needed for this subsequential limit. -/
theorem tendsto_fe_polarityOrder :
    Tendsto (fun k => (fe (polarityOrder k) : ℝ) / (polarityOrder k : ℝ) ^ (3 / 2 : ℝ))
      atTop (𝓝 (1 / 2)) := by
  let q (k : ℕ) : ℝ := 2 ^ k
  have hp (k) : 0 < q k := by dsimp [q]; positivity
  have hcard (k) : (polarityOrder k : ℝ) = q k ^ 2 := by simp [polarityOrder, q]
  have hpow (k) : (polarityOrder k : ℝ) ^ (3 / 2 : ℝ) = q k ^ 3 := by
    rw [hcard, ← Real.rpow_natCast_mul (hp k).le]
    norm_num
  have hcancel (k) : ((1 / 2 : ℝ) / q k) * q k ^ 3 = q k ^ 2 / 2 := by
    field_simp [(hp k).ne']
  have hq : Tendsto q atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have herr := hq.const_div_atTop (1 / 2 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun k => 1 / 2 - (1 / 2) / q k) (h := fun k => 1 / 2 + (1 / 2) / q k)
  · simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub herr
  · simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add herr
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hq₁ : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
    have hl : q k ^ 2 * (q k - 1) ≤ 2 * (fe (polarityOrder k) : ℝ) := by
      simpa only [q, polarityOrder, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq₁,
        Nat.cast_one, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).2 (twice_fe_ge_field k hk)
    rw [hpow, le_div_iff₀ (pow_pos (hp k) _), sub_mul, hcancel]
    linarith only [hl]
  · apply Eventually.of_forall
    intro k
    have hu := twice_fe_le (polarityOrder k)
    rw [hcard, Real.sqrt_sq (hp k).le] at hu
    rw [hpow, div_le_iff₀ (pow_pos (hp k) _), add_mul, hcancel]
    nlinarith only [hu, sq_nonneg (q k)]

/-- If the family extremal number is asymptotically a positive monomial,
its exponent and leading constant are both forced. -/
theorem power_law_rigid {a c : ℝ} (hc : 0 < c)
    (h : (fun n : ℕ => (fe n : ℝ)) ~[atTop] (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = 3 / 2 ∧ c = 1 / 2 := by
  let x (k : ℕ) : ℝ := polarityOrder k
  have hx : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_polarityOrder
  have hx₀ (k) : 0 < x k := by dsimp [x, polarityOrder]; positivity
  -- Divide the equivalence along the subsequence by the known scale.
  have hdiv := (h.comp_tendsto tendsto_polarityOrder).div
    (IsEquivalent.refl (u := fun k => x k ^ (3 / 2 : ℝ)))
  have hlim : Tendsto (fun k => c * x k ^ a / x k ^ (3 / 2 : ℝ)) atTop (𝓝 (1 / 2)) :=
    hdiv.tendsto_nhds tendsto_fe_polarityOrder
  have hpower : Tendsto (fun k => c * x k ^ (a - 3 / 2)) atTop (𝓝 (1 / 2)) :=
    hlim.congr fun k => by rw [Real.rpow_sub (hx₀ k)]; ring
  rcases lt_trichotomy a (3 / 2) with ha | ha | ha
  · have hz := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp hx).const_mul c
    have hz' : Tendsto (fun k => c * x k ^ (a - 3 / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, neg_sub, mul_zero] using hz
    have := tendsto_nhds_unique hpower hz'
    norm_num at this
  · refine ⟨ha, ?_⟩
    have hconst : Tendsto (fun _ : ℕ => c) atTop (𝓝 (1 / 2)) := by
      simpa only [ha, sub_self, Real.rpow_zero, mul_one] using hpower
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  · have htop := ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp hx).const_mul_atTop hc
    exact (not_tendsto_nhds_of_tendsto_atTop htop _ hpower).elim

/-- A positive power law therefore implies a near-sharp lower bound at *all*
sufficiently large orders, not merely along the polarity subsequence. -/
theorem eventually_lower_of_power_law {a c : ℝ} (hc : 0 < c)
    (h : (fun n : ℕ => (fe n : ℝ)) ~[atTop] (fun n : ℕ => c * (n : ℝ) ^ a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * (fe n : ℝ) := by
  obtain ⟨rfl, rfl⟩ := power_law_rigid hc h
  have hp : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (3 / 2 : ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn => Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hlim := (isEquivalent_iff_tendsto_one (v := fun n : ℕ => 1 / 2 * (n : ℝ) ^ (3 / 2 : ℝ))
    (hp.mono fun n hn => (mul_pos (by norm_num) hn).ne')).mp h
  filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self (1 : ℝ) hε)), hp] with n hn hpos
  change 1 - ε < (fe n : ℝ) / ((1 / 2) * (n : ℝ) ^ (3 / 2 : ℝ)) at hn
  linarith only [(lt_div_iff₀ (mul_pos (by norm_num) hpos)).1 hn]

end Asymptotics
end
end Erdos713.FamilyExt
