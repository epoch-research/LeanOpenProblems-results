import Submission.ModelDensityCounts

/-!
# Dense nonexceptional specializations

Schwartz–Zippel controls the zero locus of the coefficient certificate. The edge
variance separately controls the lower tail of the edge count. Their union cannot
cover the coefficient space when the field is large.
-/

noncomputable section
open scoped Classical
open Finset MvPolynomial

namespace Erdos571.ModelDensity
open Model

variable {a b d : ℕ} {K : Type} [Field K] [Fintype K]

/-- The indicator sum counts undirected graph edges exactly once: the two parts
are tagged, so there is a unique left-to-right ordering of each edge. -/
theorem sum_indicator_eq_edges (c : Assignment a b d K) :
    ∑ e, indicator e c = ((graph c).edgeFinset.card : ℝ) := by
  classical
  simp only [indicator, sum_boole, Nat.cast_inj]
  apply card_bij (fun e _ => s(Sum.inl e.1, Sum.inr e.2))
  · intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (((graph c).mem_edgeSet).mpr (mem_filter.mp he).2)
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ h
    simpa [Sym2.eq_iff] using h
  · intro edge
    induction edge using Sym2.ind with
    | _ v w =>
      intro h
      have he := ((graph c).mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp h)
      rcases v with x | y <;> rcases w with x' | y'
      · exact False.elim he
      · exact ⟨(x,y'), mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
      · exact ⟨(x',y), mem_filter.mpr ⟨mem_univ _, he⟩, Sym2.eq_swap⟩
      · exact False.elim he

/-- A finite Chebyshev bound, in units of coefficient assignments. -/
theorem deficient_count (hd : 0 < d) (hab : a ≤ 2*b) :
    let μ := (Fintype.card K : ℝ) ^ (2*b-a)
    ((univ.filter (fun c : Assignment a b d K => ((graph c).edgeFinset.card : ℝ) < μ/2)).card : ℝ) * μ
      ≤ 4 * Fintype.card (Assignment a b d K) := by
  classical
  let q : ℝ := Fintype.card K
  let p := (q^a)⁻¹
  let μ := q^(2*b-a)
  have hq : 0 < q := by
    change 0 < (Fintype.card K : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hμ : 0 < μ := pow_pos hq _
  have hp : 0 ≤ p := inv_nonneg.mpr (pow_nonneg hq.le _)
  have hmean : (Fintype.card (Candidate b K) : ℝ) * p = μ := by
    simp only [Candidate, Point, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    change (q^b * q^b) * (q^a)⁻¹ = q^(2*b-a)
    rw [pow_sub₀ _ hq.ne' hab, two_mul, pow_add]
  have hv := BukhConlonCore.indicator_variance_sum (indicator (a := a) (b := b) (d := d) (K := K)) p
    sum_indicator (sum_indicator_mul hd)
  rw [hmean] at hv
  simp only [sum_indicator_eq_edges] at hv
  apply BukhConlonCore.few_deficient (fun c : Assignment a b d K => ((graph c).edgeFinset.card : ℝ)) μ hμ
    _ (fun _ hc => (mem_filter.mp hc).2)
  exact hv.le.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ hp))

/-- Cleared-denominator Schwartz–Zippel over an extension field. -/
theorem exceptional_count {k : Type} [Field k] [Algebra k K] {N : ℕ}
    {h : MvPolynomial (Fin N) k} (hh : h ≠ 0) :
    (univ.filter (fun c : Fin N → K => aeval c h = 0)).card * Fintype.card K ≤
      h.totalDegree * Fintype.card (Fin N → K) := by
  classical
  let f := algebraMap k K
  let P := MvPolynomial.map f h
  have hP : P ≠ 0 := fun he => hh (map_injective f f.injective (he.trans (map_zero _).symm))
  have hdeg : P.totalDegree ≤ h.totalDegree := Finset.sup_mono (support_map_subset f h)
  have hev (c : Fin N → K) : eval c P = aeval c h := eval_map f c h
  have hz := schwartz_zippel_totalDegree hP (univ : Finset K)
  simp only [Fintype.piFinset_univ, card_univ, hev] at hz
  have hz' := (div_le_div_iff₀ (by positivity) (by positivity)).mp hz
  have hcount : (univ.filter (fun c : Fin N → K => aeval c h = 0)).card * Fintype.card K ≤
      P.totalDegree * Fintype.card K ^ N := by exact_mod_cast hz'
  simpa only [Fintype.card_fun, Fintype.card_fin] using hcount.trans (Nat.mul_le_mul_right _ hdeg)

/-- There is a nonexceptional assignment with at least half the mean edge count.
It suffices that `q > deg h + 4`, since the mean is at least `q` in this range. -/
theorem exists_dense [Algebra (ZMod 2) K] (hb : 0 < b) (hd : 0 < d) (hab : a ≤ b)
    {h : MvPolynomial (Fin (Ncoeff a b d)) (ZMod 2)} (hh : h ≠ 0)
    (hsize : h.totalDegree + 4 < Fintype.card K) :
    ∃ c : Assignment a b d K, aeval c h ≠ 0 ∧
      (Fintype.card K : ℝ)^(2*b-a)/2 ≤ ((graph c).edgeFinset.card : ℝ) := by
  classical
  let Ω := Assignment a b d K
  let q := Fintype.card K
  let μ := (q : ℝ)^(2*b-a)
  let A := univ.filter (fun c : Ω => ((graph c).edgeFinset.card : ℝ) < μ/2)
  let B := univ.filter (fun c : Ω => aeval c h = 0)
  have hμ : (q : ℝ) ≤ μ := le_self_pow₀ (by exact_mod_cast (Fintype.card_pos : 0 < q))
    (by omega : 2*b-a ≠ 0)
  have hA := deficient_count (K := K) hd (by omega : a ≤ 2*b)
  have hAq : A.card * q ≤ 4 * Fintype.card Ω := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ (A.card : ℝ))).trans hA
  have hBq : B.card * q ≤ h.totalDegree * Fintype.card Ω := exceptional_count hh
  by_contra! hnone
  have hcover : univ ⊆ A ∪ B := by
    intro c _
    by_cases h0 : aeval c h = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h0⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hnone c h0⟩)
  have hcard : Fintype.card Ω ≤ A.card + B.card := by
    simpa only [card_univ] using (card_le_card hcover).trans (card_union_le A B)
  have hub : Fintype.card Ω * q ≤ (h.totalDegree + 4) * Fintype.card Ω := calc
    _ ≤ (A.card + B.card) * q := Nat.mul_le_mul_right _ hcard
    _ = A.card * q + B.card * q := Nat.add_mul ..
    _ ≤ 4 * Fintype.card Ω + h.totalDegree * Fintype.card Ω := add_le_add hAq hBq
    _ = _ := by ring
  rw [mul_comm (Fintype.card Ω) q] at hub
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hsize Fintype.card_pos)) hub

/-- Extremal bound directly at the orders of the binary-field construction. -/
theorem tower_lower {W : Type*} (H : SimpleGraph W) (hb : 0 < b) (hd : 0 < d) (hab : a ≤ b)
    {h : MvPolynomial (Fin (Ncoeff a b d)) (ZMod 2)} (hh : h ≠ 0)
    (hfree : ∀ (L : Type) [Field L] [Algebra (ZMod 2) L] (c : Assignment a b d L),
      aeval c h ≠ 0 → H.Free (graph c)) {j : ℕ} (hj : j ≠ 0) (hsize : h.totalDegree + 4 < 2^j) :
    ((2^j : ℕ) : ℝ)^(2*b-a)/2 ≤ (SimpleGraph.extremalNumber (2*(2^j)^b) H : ℝ) := by
  classical
  let L := GaloisField 2 j
  let : Fintype L := Fintype.ofFinite L
  have hq : Fintype.card L = 2^j := (Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 j hj))
  obtain ⟨c, hgood, hedges⟩ := exists_dense (K := L) hb hd hab hh (hq.symm ▸ hsize)
  have horder : Fintype.card (Point b L ⊕ Point b L) = 2*(2^j)^b := by
    simp only [Point, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, hq, two_mul]
  rw [← horder, ← hq]
  exact hedges.trans (mod_cast SimpleGraph.card_edgeFinset_le_extremalNumber (hfree L c hgood))

end Erdos571.ModelDensity
