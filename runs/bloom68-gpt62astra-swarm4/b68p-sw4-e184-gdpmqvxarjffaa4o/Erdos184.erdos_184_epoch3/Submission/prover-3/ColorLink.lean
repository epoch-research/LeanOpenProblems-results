import Submission.DenseAPI

/-! # Concentration of color patterns on graph edges -/

namespace Erdos184.Dense

open SimpleGraph
open scoped BigOperators

noncomputable section

variable {V : Type*}

private def linkRate (eqIdx : Bool) : ℝ := if eqIdx then 1 / 12 else 1 / 6

/-- The centered indicator, as a function of just the two endpoint colors. -/
private def pairDev (b eqIdx : Bool) (p q : Palette) : ℝ :=
  (if p.1 = b ∧ q.1 = b ∧ (p.2 == q.2) = eqIdx then 1 else 0) - linkRate eqIdx

private lemma pairDev_mean (b eqIdx : Bool) :
    (𝔼 p : Palette, 𝔼 q : Palette, pairDev b eqIdx p q) = 0 := by
  -- Of the 36 ordered pairs, exactly 3 or 6 pass the test, respectively.
  have hcard : (Finset.univ.filter (fun z : Palette × Palette =>
      z.1.1 = b ∧ z.2.1 = b ∧ (z.1.2 == z.2.2) = eqIdx)).card =
        (if eqIdx then 3 else 6) := by
    cases b <;> cases eqIdx <;> decide
  calc
    _ = 𝔼 z : Palette × Palette, pairDev b eqIdx z.1 z.2 :=
      (Finset.expect_product' Finset.univ Finset.univ (pairDev b eqIdx)).symm
    _ = 0 := by
      unfold pairDev
      rw [Finset.expect_sub_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
        Finset.sum_boole, hcard]
      cases eqIdx <;> norm_num [linkRate, Palette, Fintype.card_prod]

open scoped Classical in
private def edgeDev (b eqIdx : Bool) (c : V → Palette) (e : Sym2 V) : ℝ :=
  (if pattern c b eqIdx e then 1 else 0) - linkRate eqIdx

private lemma edgeDev_mk (b eqIdx : Bool) (c : V → Palette) (x y : V) :
    edgeDev b eqIdx c s(x, y) = pairDev b eqIdx (c x) (c y) := by
  simp only [edgeDev, pattern, Sym2.lift_mk, pairDev]
  split_ifs with h <;> simp [h]

section Resampling

variable [DecidableEq V]

private lemma edgeDev_update (b eqIdx : Bool) {x : V} {e : Sym2 V} (hx : x ∉ e)
    (c : V → Palette) (p : Palette) :
    edgeDev b eqIdx (Function.update c x p) e = edgeDev b eqIdx c e := by
  obtain ⟨u, v⟩ := e
  obtain ⟨hu, hv⟩ : u ≠ x ∧ v ≠ x := by simpa [eq_comm] using hx
  simp [edgeDev_mk, hu, hv]

variable [Fintype V]

/-- Resampling one coordinate does not change a uniform average. The proof exchanges that
coordinate with a fresh color; this is an involution of the finite product space. -/
private lemma expect_resample (x : V) (f : (V → Palette) → ℝ) :
    (𝔼 c, f c) = 𝔼 c, 𝔼 p : Palette, f (Function.update c x p) := by
  let swap (z : (V → Palette) × Palette) := (Function.update z.1 x z.2, z.1 x)
  have hinv : Function.Involutive swap := by rintro ⟨c, p⟩; simp [swap]
  have h := Fintype.expect_equiv (hinv.toPerm swap) (fun z => f (Function.update z.1 x z.2))
    (fun z => f z.1) (fun _ => rfl)
  have prodE (g : ((V → Palette) × Palette) → ℝ) :
      (𝔼 z, g z) = 𝔼 c, 𝔼 p, g (c, p) := Finset.expect_product _ _ _
  simpa only [prodE, Fintype.expect_const] using h.symm

/-- Resample the endpoints of the first edge. If the other edge avoids both, its indicator is
unchanged, while the centered indicator of the first averages to zero. -/
private lemma edgeDev_cross_zero (b eqIdx : Bool) {x y : V} (hxy : x ≠ y)
    (e : Sym2 V) (hx : x ∉ e) (hy : y ∉ e) :
    (𝔼 c, edgeDev b eqIdx c s(x, y) * edgeDev b eqIdx c e) = 0 := by
  let f (c : V → Palette) := edgeDev b eqIdx c s(x, y) * edgeDev b eqIdx c e
  change (𝔼 c, f c) = 0
  rw [expect_resample y f, expect_resample x (fun c => 𝔼 q, f (Function.update c y q))]
  apply Finset.expect_eq_zero
  intro c _
  simp only [f, edgeDev_mk, Function.update_of_ne hxy, Function.update_self,
    edgeDev_update b eqIdx hy, edgeDev_update b eqIdx hx, ← Finset.expect_mul, pairDev_mean,
    zero_mul]

private lemma edgeDev_cross_le_one (b eqIdx : Bool) (e f : Sym2 V) :
    (𝔼 c, edgeDev b eqIdx c e * edgeDev b eqIdx c f) ≤ 1 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro c _
  cases eqIdx <;> unfold edgeDev linkRate <;> split_ifs <;> norm_num

end Resampling

variable [Fintype V]

open scoped Classical in
/-- In the row of the covariance sum belonging to `s(x,y)`, only the edges incident to `x`
or to `y` can contribute. -/
private lemma edgeDev_row_le (F : SimpleGraph V) (b eqIdx : Bool) (L : ℕ)
    (hdeg : ∀ v, (F.neighborSet v).ncard ≤ L) {e : Sym2 V} (he : e ∈ F.edgeFinset) :
    (∑ f ∈ F.edgeFinset, 𝔼 c, edgeDev b eqIdx c e * edgeDev b eqIdx c f) ≤ 2 * (L : ℝ) := by
  obtain ⟨x, y⟩ := e
  have hxy : x ≠ y := fun h => F.not_isDiag_of_mem_edgeFinset he (Sym2.mk_isDiag_iff.mpr h)
  have hcount (v : V) : (F.incidenceFinset v).card ≤ L := by
    simpa only [card_incidenceFinset_eq_degree, degree, neighborFinset_def,
      ← Set.ncard_eq_toFinset_card'] using hdeg v
  calc
    _ ≤ ∑ f ∈ F.edgeFinset, if x ∈ f ∨ y ∈ f then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum (fun f _ => ?_)
      split_ifs with h
      · exact edgeDev_cross_le_one b eqIdx _ _
      · rw [edgeDev_cross_zero b eqIdx hxy f (fun hx => h (.inl hx)) (fun hy => h (.inr hy))]
    _ = ((F.incidenceFinset x ∪ F.incidenceFinset y).card : ℝ) := by
      rw [Finset.sum_boole, Finset.filter_or, ← F.incidenceFinset_eq_filter,
        ← F.incidenceFinset_eq_filter]
    _ ≤ _ := by
      have h := (Finset.card_union_le (F.incidenceFinset x) (F.incidenceFinset y)).trans
        (Nat.add_le_add (hcount x) (hcount y))
      exact_mod_cast h.trans_eq (two_mul L).symm

open scoped Classical in
private lemma link_card (F : SimpleGraph V) : F.edgeFinset.card = F.edgeSet.ncard :=
  (Set.ncard_eq_toFinset_card' F.edgeSet).symm

open scoped Classical in
private lemma sum_edgeDev (F : SimpleGraph V) (b eqIdx : Bool) (c : V → Palette) :
    (∑ e ∈ F.edgeFinset, edgeDev b eqIdx c e) =
      (countPat F c b eqIdx : ℝ) - F.edgeSet.ncard * linkRate eqIdx := by
  simp only [edgeDev, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    link_card, countPat]

open scoped Classical in
private lemma link_secondMoment (F : SimpleGraph V) (b eqIdx : Bool) (L : ℕ)
    (hdeg : ∀ v, (F.neighborSet v).ncard ≤ L) :
    (𝔼 c, ((countPat F c b eqIdx : ℝ) - F.edgeSet.ncard * linkRate eqIdx) ^ 2) ≤
      (F.edgeSet.ncard : ℝ) * (2 * L) := by
  calc
    _ = ∑ e ∈ F.edgeFinset, ∑ f ∈ F.edgeFinset,
          𝔼 c, edgeDev b eqIdx c e * edgeDev b eqIdx c f := by
      simp_rw [← sum_edgeDev, sq, Finset.sum_mul_sum, Finset.expect_sum_comm]
    _ ≤ ∑ _e ∈ F.edgeFinset, 2 * (L : ℝ) :=
      Finset.sum_le_sum (fun _ he => edgeDev_row_le F b eqIdx L hdeg he)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, link_card]

private lemma sq_lower_of_bad (m k : ℕ) (eqIdx : Bool)
    (h : if eqIdx then m < 10 * k else 8 * k < m) :
    ((m : ℝ) / 60) ^ 2 ≤ ((k : ℝ) - m * linkRate eqIdx) ^ 2 := by
  rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) / 60)]
  cases eqIdx with
  | false =>
    change 8 * k < m at h
    have hk : 8 * (k : ℝ) < m := by exact_mod_cast h
    refine le_trans ?_ (neg_le_abs _)
    norm_num [linkRate]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  | true =>
    change m < 10 * k at h
    have hk : (m : ℝ) < 10 * k := by exact_mod_cast h
    refine le_trans ?_ (le_abs_self _)
    norm_num [linkRate]
    linarith

/-- For a uniform six-coloring, the proportion violating the prescribed bound
(same-index count at most `m/10` when `eqIdx`, different-index count at least `m/8` otherwise)
is at most `10^5 (L+1) / m`, where `m` is the number of edges. -/
theorem countPat_tail (F : SimpleGraph V) (b eqIdx : Bool) (L : ℕ) (hm : 0 < F.edgeSet.ncard)
    (hdeg : ∀ v, (F.neighborSet v).ncard ≤ L) :
    frac (fun c => if eqIdx then F.edgeSet.ncard < 10 * countPat F c b eqIdx
      else 8 * countPat F c b eqIdx < F.edgeSet.ncard) ≤
        (10 ^ 5 : ℝ) * (L + 1) / (F.edgeSet.ncard : ℝ) := by
  classical
  let m := F.edgeSet.ncard
  let bad (c : V → Palette) : Prop := if eqIdx then m < 10 * countPat F c b eqIdx
    else 8 * countPat F c b eqIdx < m
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmark : frac bad * ((m : ℝ) / 60) ^ 2 ≤ (m : ℝ) * (2 * L) := by
    calc
      _ = 𝔼 c, (if bad c then (1 : ℝ) else 0) * ((m : ℝ) / 60) ^ 2 := by
        rw [← Finset.expect_mul, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
        unfold frac
        congr
      _ ≤ 𝔼 c, ((countPat F c b eqIdx : ℝ) - m * linkRate eqIdx) ^ 2 := by
        refine Finset.expect_le_expect (fun c _ => ?_)
        split_ifs with hc
        · rw [one_mul]
          exact sq_lower_of_bad m (countPat F c b eqIdx) eqIdx hc
        · rw [zero_mul]
          exact sq_nonneg _
      _ ≤ _ := link_secondMoment F b eqIdx L hdeg
  change frac bad ≤ (10 ^ 5 : ℝ) * (L + 1) / m
  calc
    _ ≤ (m : ℝ) * (2 * L) / ((m : ℝ) / 60) ^ 2 := (le_div_iff₀ (by positivity)).mpr hmark
    _ = 7200 * (L : ℝ) / m := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hm'.le
      linarith [Nat.cast_nonneg (α := ℝ) L]

end

end Erdos184.Dense
