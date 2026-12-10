import Submission.Core

/-!
# Score estimates for a minimum violation

We minimize first the number of vertices (including isolates), then the number of
edges. All degree thresholds refer to the graph *before* deleting a cycle.
The long-cycle argument is parameterized by the short-circumference separator
statement; this module does not import a construction of separators.
-/

namespace EG

open SimpleGraph

/- ### The scalar score and its secants -/

noncomputable def h (x : ℝ) : ℝ := 1 - 1 / Real.log (Real.exp 1 + x)
noncomputable def w (x : ℝ) : ℝ := (Real.exp 1 + x) * Real.log (Real.exp 1 + x) ^ 2

lemma one_le_log_exp_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (Real.exp 1 + x) := by
  simpa using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hx)

lemma h_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ h x := by
  simpa [h] using (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_log_exp_add hx)) : 0 ≤ 1 / (1 : ℝ) - 1 / Real.log (Real.exp 1 + x))

lemma h_lt_one {x : ℝ} (hx : 0 ≤ x) : h x < 1 := by
  have := one_le_log_exp_add hx
  exact sub_lt_self _ (one_div_pos.mpr (by linarith))

lemma h_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : h x ≤ h y := by
  have hlog := one_le_log_exp_add hx
  exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith)
    (Real.log_le_log (by positivity) (add_le_add (le_refl (Real.exp 1)) hxy))) _

lemma w_pos {x : ℝ} (hx : 0 ≤ x) : 0 < w x := by
  have hlog : 0 < Real.log (Real.exp 1 + x) := zero_lt_one.trans_le (one_le_log_exp_add hx)
  unfold w; positivity

lemma w_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : w x ≤ w y := by
  have he := add_le_add (le_refl (Real.exp 1)) hxy
  have hl := Real.log_le_log (by positivity) he
  have hn := zero_le_one.trans (one_le_log_exp_add hx)
  exact mul_le_mul he (pow_le_pow_left₀ hn hl 2) (sq_nonneg _) (by linarith [Real.exp_pos 1])

lemma hasDerivAt_h {x : ℝ} (hx : 0 ≤ x) : HasDerivAt h (1 / w x) x := by
  have hp : 0 < Real.exp 1 + x := by positivity
  have hlog : 0 < Real.log (Real.exp 1 + x) := zero_lt_one.trans_le (one_le_log_exp_add hx)
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp 1 + t) 1 x := (hasDerivAt_id x).const_add _
  have hh := HasDerivAt.const_sub (1 : ℝ) ((hd.log hp.ne').inv hlog.ne')
  change HasDerivAt (fun t : ℝ ↦ 1 - 1 / Real.log (Real.exp 1 + t)) _ x
  simp only [one_div]
  convert hh using 1 <;> try rfl
  unfold w; field_simp

lemma h_concaveOn : ConcaveOn ℝ (Set.Ici 0) h := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
  · exact fun x hx ↦ (hasDerivAt_h hx).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (hasDerivAt_h (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : 0 ≤ x := interior_subset hx
    have hy' : 0 ≤ y := interior_subset hy
    rw [(hasDerivAt_h hx').deriv, (hasDerivAt_h hy').deriv]
    exact one_div_le_one_div_of_le (w_pos hx') (w_mono hx' hxy)

/-- A lower secant bound with the derivative taken at the larger argument. -/
lemma h_sub_ge {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : (y - x) / w y ≤ h y - h x := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) := hasDerivAt_h (hx.trans ht.1)
  have hh := (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (C := 1 / w y) (fun t ht ↦ by
      have hI : t ∈ Set.Icc x y := interior_subset ht
      rw [(hd t hI).deriv]
      exact one_div_le_one_div_of_le (w_pos (hx.trans hI.1)) (w_mono (hx.trans hI.1) hI.2))
    x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using hh

noncomputable def P (S : VS) (E : ES) : ℝ :=
  S.card + (S.card : ℝ) * h S.card + ∑ x ∈ S, h (deg E x)

lemma sum_h_le_card (S : VS) (E : ES) : ∑ x ∈ S, h (deg E x) ≤ (S.card : ℝ) := by
  simpa using Finset.sum_le_sum (s := S) (fun x _ ↦ (h_lt_one (Nat.cast_nonneg (deg E x))).le)

lemma card_le_P (S : VS) (E : ES) : (S.card : ℝ) ≤ P S E := by
  have hh := h_nonneg (Nat.cast_nonneg S.card : (0 : ℝ) ≤ _)
  have := Finset.sum_nonneg (s := S) (fun x _ ↦ h_nonneg (Nat.cast_nonneg (deg E x)))
  unfold P; linarith [mul_nonneg (Nat.cast_nonneg S.card) hh]

lemma P_le_three_card (S : VS) (E : ES) : P S E ≤ 3 * S.card := by
  have hh := mul_le_mul_of_nonneg_left (h_lt_one (Nat.cast_nonneg S.card)).le (Nat.cast_nonneg S.card)
  unfold P; linarith [sum_h_le_card S E]

/- ### Minimum violations -/

/-- The strict lexicographic order on (order, size), ignoring vertex labels. -/
def ScoreSmaller (T : VS) (F : ES) (S : VS) (E : ES) : Prop :=
  T.card < S.card ∨ T.card = S.card ∧ F.card < E.card

/-- A lexicographically minimal counterexample to the `K * P` bound. -/
structure Critical (K : ℝ) (S : VS) (E : ES) : Prop where
  valid : Valid S E
  violation : K * P S E < cost E
  minimal : ∀ {T F}, Valid T F → ScoreSmaller T F S E → (cost F : ℝ) ≤ K * P T F

theorem exists_critical {K : ℝ}
    (fail : ¬∀ S E, Valid S E → (cost E : ℝ) ≤ K * P S E) : ∃ S E, Critical K S E := by
  classical
  push Not at fail
  let bad (S : VS) (E : ES) := Valid S E ∧ K * P S E < cost E
  have hn : ∃ n : ℕ, ∃ S E, bad S E ∧ S.card = n := by
    obtain ⟨S, E, hv, hb⟩ := fail
    exact ⟨_, S, E, ⟨hv, hb⟩, rfl⟩
  have hm : ∃ m : ℕ, ∃ S E, bad S E ∧ S.card = Nat.find hn ∧ E.card = m := by
    obtain ⟨S, E, hb, hs⟩ := Nat.find_spec hn
    exact ⟨_, S, E, hb, hs, rfl⟩
  obtain ⟨S, E, hb, hs, he⟩ := Nat.find_spec hm
  refine ⟨S, E, hb.1, hb.2, ?_⟩
  intro T F hv hlt
  by_contra! hbad
  rcases hlt with h | ⟨h, h'⟩
  · exact (Nat.find_min' hn ⟨T, F, ⟨hv, hbad⟩, rfl⟩).not_gt (h.trans_eq hs)
  · exact (Nat.find_min' hm ⟨T, F, ⟨hv, hbad⟩, h.trans hs, rfl⟩).not_gt (h'.trans_eq he)

/-- Failure of *every* linear cost bound supplies such a violation for each `K ≥ 0`. -/
theorem exists_critical_of_no_linear_bound
    (fail : ¬∃ c : ℝ, ∀ S E, Valid S E → (cost E : ℝ) ≤ c * S.card)
    (K : ℝ) (hK : 0 ≤ K) : ∃ S E, Critical K S E := by
  apply exists_critical
  intro bound
  apply fail
  refine ⟨3 * K, fun S E hv ↦ (bound S E hv).trans ?_⟩
  calc K * P S E ≤ K * (3 * S.card) := mul_le_mul_of_nonneg_left (P_le_three_card S E) hK
       _ = _ := by ring

lemma Valid.cost_le_card_sq {S : VS} {E : ES} (hv : Valid S E) : cost E ≤ S.card ^ 2 := by
  have hsub : E ⊆ S.sym2 := fun e he ↦ Finset.mem_sym2_iff.mpr fun _ hx ↦
    hv.1 (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩)
  apply (cost_le_card E).trans ((Finset.card_le_card hsub).trans ?_)
  rw [Finset.sym2_eq_image, sq, ← Finset.card_product]
  exact Finset.card_image_le

lemma Critical.order_gt {K : ℝ} {S : VS} {E : ES} (hc : Critical K S E) (hK : 0 ≤ K) :
    K < S.card := by
  have h₁ := mul_le_mul_of_nonneg_left (card_le_P S E) hK
  have h₂ : (cost E : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hc.valid.cost_le_card_sq
  by_contra! hn
  have h₃ := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg S.card : (0 : ℝ) ≤ _)
  linarith [hc.violation]

/- ### Degrees and score loss on simple cycles -/

private lemma incidence_count {u v : ℕ} (p : Full.Walk u v) (x : ℕ) :
    p.edges.countP (fun e ↦ decide (x ∈ e)) + (if x = u then 1 else 0) +
      (if x = v then 1 else 0) = 2 * p.support.count x := by
  induction p with
  | @nil u => by_cases he : x = u <;> simp [he, eq_comm]
  | @cons a b c e p ih =>
    have hab := e.ne
    simp only [Walk.edges_cons, Walk.support_cons, List.countP_cons, decide_eq_true_eq,
      Sym2.mem_iff, List.count_cons, beq_iff_eq]
    by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [eq_comm]
    all_goals omega

/-- In the edge finset of a Mathlib simple cycle, every vertex present has degree two. -/
lemma Cycle.deg_eq_two {C : ES} (hc : Cycle C) {x : ℕ} (hx : x ∈ verts C) : deg C x = 2 := by
  obtain ⟨v, p, hp, rfl⟩ := hc
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  have hsup := Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he) (Sym2.mem_toFinset.mp hxe)
  rw [deg, List.filter_toFinset, List.toFinset_card_of_nodup (hp.isTrail.edges_nodup.filter _),
    ← List.countP_eq_length_filter]
  have hh := incidence_count p x
  by_cases hxv : x = v
  · subst x; simp [hp.count_support] at hh; omega
  · simp [hxv, hp.count_support_of_mem hsup hxv] at hh; omega

lemma Cycle.three_le_card {C : ES} (hc : Cycle C) : 3 ≤ C.card := by
  obtain ⟨v, p, hp, rfl⟩ := hc
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
  exact hp.three_le_length

lemma Cycle.card_verts {C : ES} (hc : Cycle C) : (verts C).card = C.card := by
  obtain ⟨v, p, hp, rfl⟩ := hc
  have he : verts p.edges.toFinset = p.support.tail.toFinset := by
    ext x
    have hs : x ∈ p.support ↔ x ∈ p.support.tail := by
      constructor
      · intro hx
        rw [← p.cons_tail_support, List.mem_cons] at hx
        exact hx.elim (fun h ↦ h ▸ p.end_mem_tail_support hp.not_nil) id
      · exact List.mem_of_mem_tail
    simpa [verts, Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil] using hs
  rw [he, List.toFinset_card_of_nodup hp.support_nodup,
    List.toFinset_card_of_nodup hp.isTrail.edges_nodup]
  simp

lemma deg_mono {F E : ES} (hs : F ⊆ E) (x : ℕ) : deg F x ≤ deg E x :=
  Finset.card_le_card (Finset.filter_subset_filter _ hs)

lemma verts_mono {F E : ES} (hs : F ⊆ E) : verts F ⊆ verts E := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨e, hs he, hxe⟩

lemma Valid.edge_subset {S : VS} {F E : ES} (hv : Valid S E) (hs : F ⊆ E) : Valid S F :=
  ⟨(verts_mono hs).trans hv.1, fun e he ↦ hv.2 e (hs he)⟩

lemma deg_sdiff_add {C E : ES} (hs : C ⊆ E) (x : ℕ) : deg (E \ C) x + deg C x = deg E x := by
  have hf : (E \ C).filter (x ∈ ·) = E.filter (x ∈ ·) \ C.filter (x ∈ ·) := by
    ext e; simp; tauto
  simpa only [deg, hf] using Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter (x ∈ ·) hs)

/-- Score-drop lower bound at fixed order. -/
theorem cycle_score_drop {S : VS} {C E : ES} (hv : Valid S E) (hc : Cycle C) (hs : C ⊆ E) :
    2 * ∑ x ∈ verts C, 1 / w (deg E x) ≤ P S E - P S (E \ C) := by
  have hdeg (x : ℕ) : deg (E \ C) x ≤ deg E x := deg_mono Finset.sdiff_subset x
  calc
    _ = ∑ x ∈ verts C, 2 / w (deg E x) := by simp [Finset.mul_sum, div_eq_mul_inv]
    _ ≤ ∑ x ∈ verts C, (h (deg E x) - h (deg (E \ C) x)) := by
      apply Finset.sum_le_sum; intro x hx
      have heq := deg_sdiff_add hs x
      rw [hc.deg_eq_two hx] at heq
      have he : (deg (E \ C) x : ℝ) + 2 = deg E x := by exact_mod_cast heq
      simpa only [show (deg E x : ℝ) - deg (E \ C) x = 2 by linarith] using
        h_sub_ge (Nat.cast_nonneg _) (Nat.cast_le.mpr (hdeg x))
    _ ≤ ∑ x ∈ S, (h (deg E x) - h (deg (E \ C) x)) :=
      Finset.sum_le_sum_of_subset_of_nonneg ((verts_mono hs).trans hv.1) fun x _ _ ↦
        sub_nonneg.mpr (h_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr (hdeg x)))
    _ = _ := by rw [Finset.sum_sub_distrib]; unfold P; ring

/-- Minimality in the *edge* coordinate, combined with `cost_del_cycle`. -/
lemma Critical.cycle_drop_lt_one {K : ℝ} {S : VS} {E C : ES} (H : Critical K S E)
    (hc : Cycle C) (hs : C ⊆ E) : K * (P S E - P S (E \ C)) < 1 := by
  have hsmall : (E \ C).card < E.card := by
    have := Finset.card_sdiff_add_card_eq_card hs
    have := hc.three_le_card
    omega
  have hm := H.minimal (H.valid.edge_subset (show E \ C ⊆ E from Finset.sdiff_subset))
    (Or.inr ⟨rfl, hsmall⟩)
  have hcost : (cost E : ℝ) ≤ 1 + cost (E \ C) := by exact_mod_cast cost_del_cycle hc hs
  linarith [H.violation]

/-- The marked vertices on the specified cycle; the degree is measured in `E`, not `C`. -/
noncomputable def lowCycleVerts (C E : ES) (z : ℝ) : VS :=
  (verts C).filter (fun x ↦ (deg E x : ℝ) ≤ z)

/-- In fact the marked-vertex count is strictly less than `w z / (2 * K)` for `K > 0`. -/
theorem Critical.marked_cycle_strict {K z : ℝ} {S : VS} {E C : ES} (H : Critical K S E)
    (hK : 0 ≤ K) (hc : Cycle C) (hs : C ⊆ E) (hz : 0 ≤ z) :
    2 * K * (lowCycleVerts C E z).card < w z := by
  have hl : (lowCycleVerts C E z).card * (1 / w z) ≤ ∑ x ∈ verts C, 1 / w (deg E x) := by
    calc
      _ = ∑ _x ∈ lowCycleVerts C E z, 1 / w z := by simp
      _ ≤ ∑ x ∈ lowCycleVerts C E z, 1 / w (deg E x) := Finset.sum_le_sum fun x hx ↦
        one_div_le_one_div_of_le (w_pos (Nat.cast_nonneg _))
          (w_mono (Nat.cast_nonneg _) (Finset.mem_filter.mp hx).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
        (one_div_pos.mpr (w_pos (Nat.cast_nonneg _))).le
  have hd := cycle_score_drop H.valid hc hs
  have hl₂ := (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 2)).trans hd
  have hh : K * (2 * ((lowCycleVerts C E z).card * (1 / w z))) < 1 :=
    (mul_le_mul_of_nonneg_left hl₂ hK).trans_lt (H.cycle_drop_lt_one hc hs)
  have ht : (2 * K * (lowCycleVerts C E z).card) / w z < 1 := by
    convert hh using 1; ring
  simpa using (div_lt_iff₀ (w_pos hz)).mp ht

/-- Every simple cycle satisfies the degree-threshold bound, not just longest cycles. -/
theorem Critical.marked_cycle {K z : ℝ} {S : VS} {E C : ES} (H : Critical K S E)
    (hK : 1 ≤ K) (hc : Cycle C) (hs : C ⊆ E) (hz : 0 ≤ z) :
    ((lowCycleVerts C E z).card : ℝ) ≤ w z := by
  have hh := H.marked_cycle_strict (zero_le_one.trans hK) hc hs hz
  have := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * K by linarith)
    (Nat.cast_nonneg (lowCycleVerts C E z).card : (0 : ℝ) ≤ _)
  linarith

/-- Natural-degree version, with no sign condition on the threshold to discharge. -/
theorem Critical.marked_cycle_nat {K : ℝ} {S : VS} {E C : ES} (H : Critical K S E)
    (hK : 1 ≤ K) (hc : Cycle C) (hs : C ⊆ E) (z : ℕ) :
    (((verts C).filter (fun x ↦ deg E x ≤ z)).card : ℝ) ≤ w z := by
  simpa only [lowCycleVerts, Nat.cast_le] using H.marked_cycle hK hc hs (Nat.cast_nonneg z)

/-- The edges touching a marked vertex are charged to its two cycle incidences. -/
theorem Critical.marked_cycle_edges {K z : ℝ} {S : VS} {E C : ES} (H : Critical K S E)
    (hK : 1 ≤ K) (hc : Cycle C) (hs : C ⊆ E) (hz : 0 ≤ z) :
    ((C.filter (fun e ↦ ∃ x ∈ e.toFinset, (deg E x : ℝ) ≤ z)).card : ℝ) ≤ 2 * w z := by
  classical
  have hsub : C.filter (fun e ↦ ∃ x ∈ e.toFinset, (deg E x : ℝ) ≤ z) ⊆
      (lowCycleVerts C E z).biUnion (fun x ↦ C.filter (x ∈ ·)) := by
    intro e he
    obtain ⟨he, x, hxe, hx⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨e, he, hxe⟩, hx⟩, Finset.mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hxe⟩⟩
  have hh := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ 2
    (fun x hx ↦ (hc.deg_eq_two (Finset.mem_filter.mp hx).1).le))
  calc
    _ ≤ ((lowCycleVerts C E z).card : ℝ) * 2 := by exact_mod_cast hh
    _ ≤ _ := by linarith [H.marked_cycle hK hc hs hz]

/-- A cycle with many edges forces a correspondingly large high-degree population
in the parent vertex set. -/
theorem Critical.cycle_high_degree_count {K z : ℝ} {S : VS} {E C : ES} (H : Critical K S E)
    (hK : 1 ≤ K) (hc : Cycle C) (hs : C ⊆ E) (hz : 0 ≤ z) :
    (C.card : ℝ) - w z ≤ (S.filter (fun x ↦ z < (deg E x : ℝ))).card := by
  let M := lowCycleVerts C E z
  have hm : M ⊆ verts C := Finset.filter_subset _ _
  have he := Finset.card_sdiff_add_card_eq_card hm
  rw [hc.card_verts] at he
  have hsub : verts C \ M ⊆ S.filter (fun x ↦ z < (deg E x : ℝ)) := by
    intro x hx
    obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_filter.mpr ⟨H.valid.1 (verts_mono hs hv),
      lt_of_not_ge (fun hd ↦ hn (Finset.mem_filter.mpr ⟨hv, hd⟩))⟩
  have hsum : ((verts C \ M).card : ℝ) + M.card = C.card := by exact_mod_cast he
  have hcard := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  have hmarked : (M.card : ℝ) ≤ w z := H.marked_cycle hK hc hs hz
  linarith only [hsum, hcard, hmarked]

/- ### Existence of a cycle -/

/-- An acyclic graph on the specified vertex set cannot have more edges than vertices.
Embed it in a spanning tree of the complete graph on `S`. -/
lemma exists_cycle_of_card_lt_edges {S : VS} {E : ES} (hv : Valid S E) (hsize : S.card < E.card) :
    ∃ C ⊆ E, Cycle C := by
  classical
  have hS : S.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp ((Nat.zero_le S.card).trans_lt hsize)
    exact ⟨_, hv.1 (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)⟩)⟩
  have : Nonempty S := hS.to_subtype
  let G := (fromEdgeSet (E : Set _)).induce (S : Set ℕ)
  let f : G →g Full := ⟨Subtype.val, fun h ↦ (induce_adj.mp h).ne⟩
  have himg : E ⊆ G.edgeFinset.image (Sym2.map f) := by
    intro e
    induction e using Sym2.inductionOn with | hf x y =>
      intro he
      have ends := Finset.biUnion_subset.mp hv.1 _ he
      simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at ends
      refine Finset.mem_image.mpr ⟨s(⟨x, ends.1⟩, ⟨y, ends.2⟩), mem_edgeFinset.mpr ?_, rfl⟩
      exact (fromEdgeSet_adj _).mpr ⟨he, fun h ↦ hv.2 _ he (Sym2.mk_isDiag_iff.mpr h)⟩
  by_contra! hno
  have ha : G.IsAcyclic := by
    intro v p hp
    apply hno (p.map f).edges.toFinset ?_ ⟨_, p.map f, hp.map (f := f) Subtype.val_injective, rfl⟩
    intro e he
    rw [List.mem_toFinset, Walk.edges_map] at he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    have hg := p.edges_subset_edgeSet hd
    induction d using Sym2.inductionOn with | hf x y =>
      exact ((fromEdgeSet_adj _).mp hg).1
  have htop : (⊤ : SimpleGraph S).Connected := connected_top
  obtain ⟨T, hGT, _, ht⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top ha
  have h₁ := ((Finset.card_le_card himg).trans Finset.card_image_le).trans
    (Finset.card_le_card (edgeFinset_mono hGT))
  have h₂ := ht.card_edgeFinset
  rw [Fintype.card_coe] at h₂
  omega

lemma Critical.exists_cycle {K : ℝ} {S : VS} {E : ES} (H : Critical K S E) (hK : 1 ≤ K) :
    ∃ C ⊆ E, Cycle C := by
  apply exists_cycle_of_card_lt_edges H.valid
  have hn : 0 ≤ P S E := (Nat.cast_nonneg S.card).trans (card_le_P S E)
  have h₁ := mul_le_mul_of_nonneg_right hK hn
  have h₂ : (cost E : ℝ) ≤ E.card := by exact_mod_cast cost_le_card E
  exact_mod_cast (show (S.card : ℝ) < E.card by linarith [card_le_P S E, H.violation])

lemma Critical.three_le_order {K : ℝ} {S : VS} {E : ES} (H : Critical K S E) (hK : 1 ≤ K) :
    3 ≤ S.card := by
  obtain ⟨C, hs, hc⟩ := H.exists_cycle hK
  exact hc.three_le_card.trans (hc.card_verts ▸ Finset.card_le_card ((verts_mono hs).trans H.valid.1))

/- ### Balanced separators and long cycles -/

/-- The interface used by the score argument. `A` and `B` are the exclusive sides,
and `k` is the set duplicated in the two children. -/
structure ScoreTripartition (S : VS) (E : ES) (A B k : VS) : Prop where
  cover : A ∪ B ∪ k = S
  disjointAB : Disjoint A B
  disjointAk : Disjoint A k
  disjointBk : Disjoint B k
  largeA : S.card ≤ 4 * A.card
  largeB : S.card ≤ 4 * B.card
  noCross : ∀ x ∈ A, ∀ y ∈ B, s(x,y) ∉ E

private theorem ScoreTripartition.edge_partition {S A B k : VS} {E : ES}
    (b : ScoreTripartition S E A B k) (hv : Valid S E) :
    ∃ F G : ES, Disjoint F G ∧ F ∪ G = E ∧ Valid (A ∪ k) F ∧ Valid (B ∪ k) G := by
  classical
  let F := E.filter (fun e ↦ e.toFinset ⊆ A ∪ k)
  have hs : F ⊆ E := Finset.filter_subset _ _
  refine ⟨F, E \ F, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs,
    ⟨Finset.biUnion_subset.mpr (fun _ he ↦ (Finset.mem_filter.mp he).2), (hv.edge_subset hs).2⟩,
    Finset.biUnion_subset.mpr ?_, (hv.edge_subset Finset.sdiff_subset).2⟩
  intro e
  induction e using Sym2.inductionOn with | hf x y =>
    intro he
    obtain ⟨heE, heF⟩ := Finset.mem_sdiff.mp he
    have hn : ¬ s(x,y).toFinset ⊆ A ∪ k := fun h ↦ heF (Finset.mem_filter.mpr ⟨heE, h⟩)
    have hends := Finset.biUnion_subset.mp hv.1 _ heE
    rw [← b.cover] at hends
    simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_union] at hn hends ⊢
    have hxy := fun hx hy ↦ b.noCross x hx y hy heE
    have hyx := fun hy hx ↦ b.noCross y hy x hx (Sym2.eq_swap ▸ heE)
    tauto

private lemma ScoreTripartition.orders {S A B k : VS} {E : ES} (b : ScoreTripartition S E A B k) :
    A.card + B.card + k.card = S.card := by
  rw [← b.cover,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨b.disjointAk, b.disjointBk⟩),
    Finset.card_union_of_disjoint b.disjointAB]

/-- The secant estimate on *each* child saves at least `n / (4*w n)` per child
vertex; the `k` duplicated order bonuses cost at most `k`. -/
private lemma order_bonus_loss {n a b k : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hs : a + b = n + k) (hA : 4 * a ≤ 3 * n) (hB : 4 * b ≤ 3 * n) :
    a * h a + b * h b + n ^ 2 / (4 * w n) ≤ n * h n + k := by
  have hw := w_pos hn
  have hh (x : ℝ) (hx : 0 ≤ x) (hbal : 4 * x ≤ 3 * n) : n / (4 * w n) ≤ h n - h x := by
    calc
      _ = (n / 4) / w n := by ring
      _ ≤ (n - x) / w n := div_le_div_of_nonneg_right (by linarith) hw.le
      _ ≤ _ := h_sub_ge hx (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left (hh a ha hA) ha
  have h₂ := mul_le_mul_of_nonneg_left (hh b hb hB) hb
  have h₃ := mul_le_mul_of_nonneg_right (show n ≤ a + b by linarith)
    (show 0 ≤ n / (4 * w n) by positivity)
  have h₄ := congrArg (fun y ↦ y * h n) hs
  have h₅ := mul_le_mul_of_nonneg_left (h_lt_one hn).le hk
  rw [show n ^ 2 / (4 * w n) = n * (n / (4 * w n)) by ring]
  linarith only [h₁, h₂, h₃, h₄, h₅]

lemma sum_h_mono_edges {S : VS} {E F : ES} (hs : F ⊆ E) :
    ∑ x ∈ S, h (deg F x) ≤ ∑ x ∈ S, h (deg E x) :=
  Finset.sum_le_sum fun x _ ↦ h_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr (deg_mono hs x))

/-- A quantitative estimate even without minimality. It applies to any assignment
of the side edges which only decreases degrees, including either choice for edges
internal to the separator. -/
theorem ScoreTripartition.score_bound {S A B k : VS} {E F G : ES}
    (b : ScoreTripartition S E A B k) (hf : F ⊆ E) (hg : G ⊆ E) :
    P (A ∪ k) F + P (B ∪ k) G + (S.card : ℝ) ^ 2 / (4 * w S.card) ≤ P S E + 3 * k.card := by
  have ha := Finset.card_union_of_disjoint b.disjointAk
  have hb := Finset.card_union_of_disjoint b.disjointBk
  have hs := b.orders
  have hA := b.largeA
  have hB := b.largeB
  have heq : ((A ∪ k).card : ℝ) + (B ∪ k).card = S.card + (k.card : ℝ) := by
    exact_mod_cast (show (A ∪ k).card + (B ∪ k).card = S.card + k.card by omega)
  have ho := order_bonus_loss (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) heq
    (by exact_mod_cast (show 4 * (A ∪ k).card ≤ 3 * S.card by omega))
    (by exact_mod_cast (show 4 * (B ∪ k).card ≤ 3 * S.card by omega))
  have hlocal : (∑ x ∈ A ∪ k, h (deg F x)) + (∑ x ∈ B ∪ k, h (deg G x)) ≤
      (∑ x ∈ S, h (deg E x)) + k.card := by
    apply (add_le_add (sum_h_mono_edges hf) (sum_h_mono_edges hg)).trans
    rw [← b.cover, Finset.sum_union b.disjointAk, Finset.sum_union b.disjointBk,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨b.disjointAk, b.disjointBk⟩),
      Finset.sum_union b.disjointAB]
    linarith only [sum_h_le_card k E]
  unfold P; linarith only [ho, heq, hlocal]

/-- On a critical graph the cost of the disjoint edge union is at most the sum
of the two smaller costs. Hence the score drop on this split must be negative. -/
theorem Critical.separator_sq {K : ℝ} {S A B k : VS} {E : ES} (H : Critical K S E)
    (hK : 0 < K) (b : ScoreTripartition S E A B k) : (S.card : ℝ) ^ 2 / (12 * w S.card) < k.card := by
  obtain ⟨F, G, hd, hu, hF, hG⟩ := b.edge_partition H.valid
  have hs := b.orders
  have hn : 0 < S.card := by exact_mod_cast hK.trans (H.order_gt hK.le)
  have hA := b.largeA
  have hB := b.largeB
  have ha := Finset.card_union_of_disjoint b.disjointAk
  have hb := Finset.card_union_of_disjoint b.disjointBk
  have hmF := H.minimal hF (Or.inl (by omega))
  have hmG := H.minimal hG (Or.inl (by omega))
  have hc : (cost E : ℝ) ≤ cost F + (cost G : ℝ) := by rw [← hu]; exact_mod_cast cost_union hd
  have hscore : P S E < P (A ∪ k) F + P (B ∪ k) G := lt_of_mul_lt_mul_left
    (a := K) (by linarith only [H.violation, hc, hmF, hmG]) hK.le
  have bound := b.score_bound (hu ▸ Finset.subset_union_left (s₁ := F) (s₂ := G))
    (hu ▸ Finset.subset_union_right (s₁ := F) (s₂ := G))
  rw [show (S.card : ℝ) ^ 2 / (12 * w S.card) = ((S.card : ℝ) ^ 2 / (4 * w S.card)) / 3 by ring]
  linarith only [hscore, bound]

/-- Replacing the regularized logarithm by the ordinary logarithm loses only a
constant from order three onwards. -/
lemma w_le_eight_mul_log_sq {x : ℝ} (hx : 3 ≤ x) : w x ≤ 8 * x * Real.log x ^ 2 := by
  have he := Real.exp_one_lt_three
  have hx0 : 0 ≤ x := by linarith
  have h₁ : Real.exp 1 + x ≤ 2 * x := by linarith
  have h₂ : Real.exp 1 + x ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2)]
  have h₃ := Real.log_le_log (show 0 < Real.exp 1 + x by positivity) h₂
  rw [Real.log_pow, Nat.cast_ofNat] at h₃
  have h₄ := pow_le_pow_left₀ (zero_le_one.trans (one_le_log_exp_add hx0)) h₃ 2
  calc
    _ ≤ (2 * x) * (2 * Real.log x) ^ 2 := mul_le_mul h₁ h₄ (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- Explicit `Ω(n / log² n)` lower bound for the number of duplicated separator vertices. -/
theorem Critical.separator_bound {K : ℝ} {S A B k : VS} {E : ES} (H : Critical K S E)
    (hK : 1 ≤ K) (b : ScoreTripartition S E A B k) :
    (S.card : ℝ) / (96 * Real.log S.card ^ 2) < k.card := by
  have hn : 3 ≤ (S.card : ℝ) := by exact_mod_cast H.three_le_order hK
  have hw := w_le_eight_mul_log_sq hn
  have hl : 0 < Real.log S.card := Real.log_pos (by linarith)
  have hp := w_pos (Nat.cast_nonneg S.card)
  calc
    _ ≤ (S.card : ℝ) ^ 2 / (12 * w S.card) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg S.card)]
    _ < _ := H.separator_sq (zero_lt_one.trans_le hK) b

/-- Precisely the conditional input concerning short circumference. The assumption
is needed only at the length of a longest cycle, when `8 * t ≤ S.card`. -/
def ShortCycleSeparator (S : VS) (E : ES) : Prop :=
  ∀ t : ℕ, (∀ C ⊆ E, Cycle C → C.card ≤ t) → 3 ≤ t → 8 * t ≤ S.card →
    ∃ A B k, ScoreTripartition S E A B k ∧ k.card ≤ t

/-- Under the short-cycle separator theorem there is a long *actual* simple cycle.
There is no asymptotic size assumption and no reliance on a formal circumference
of an acyclic graph. -/
theorem Critical.exists_long_cycle_of_separator {K : ℝ} {S : VS} {E : ES} (H : Critical K S E)
    (hK : 1 ≤ K) (sep : ShortCycleSeparator S E) :
    ∃ C ⊆ E, Cycle C ∧ (S.card : ℝ) / (96 * Real.log S.card ^ 2) < C.card := by
  classical
  let cycles := E.powerset.filter Cycle
  have hmem (C : ES) : C ∈ cycles ↔ C ⊆ E ∧ Cycle C := by simp [cycles]
  obtain ⟨C₀, hs₀, hc₀⟩ := H.exists_cycle hK
  obtain ⟨C, hm, hmax⟩ := cycles.exists_max_image Finset.card ⟨C₀, (hmem _).mpr ⟨hs₀, hc₀⟩⟩
  obtain ⟨hs, hc⟩ := (hmem _).mp hm
  refine ⟨C, hs, hc, ?_⟩
  by_cases hsmall : 8 * C.card ≤ S.card
  · obtain ⟨A, B, k, b, hk⟩ := sep C.card (fun D hD hd ↦ hmax D ((hmem D).mpr ⟨hD, hd⟩))
      hc.three_le_card hsmall
    exact (H.separator_bound hK b).trans_le (Nat.cast_le.mpr hk)
  · have hn : 3 ≤ (S.card : ℝ) := by exact_mod_cast H.three_le_order hK
    have hl : 1 ≤ Real.log S.card := by
      simpa using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hn)
    have he : (S.card : ℝ) < 8 * C.card := by exact_mod_cast lt_of_not_ge hsmall
    calc
      _ ≤ (S.card : ℝ) / 8 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
        (by nlinarith [sq_nonneg (Real.log S.card - 1)])
      _ < C.card := by linarith only [he]

/- ### The final two-child score payment -/

/-- `O₁` and `O₂` are the ordinary vertices in the respective children. They come
from disjoint sets of old vertices, with nonincreasing degrees. Every other child
vertex costs at most one local term; every unused old term is credited in full. -/
theorem P_children_le {S T U O₁ O₂ : VS} {E F G : ES} (horder : T.card + U.card ≤ S.card)
    (h₁ : O₁ ⊆ T) (h₂ : O₂ ⊆ U) (hs : O₁ ∪ O₂ ⊆ S) (hd : Disjoint O₁ O₂)
    (hd₁ : ∀ x ∈ O₁, deg F x ≤ deg E x) (hd₂ : ∀ x ∈ O₂, deg G x ≤ deg E x) :
    P T F + P U G + ((S.card : ℝ) - T.card - U.card) + (∑ x ∈ S \ (O₁ ∪ O₂), h (deg E x)) ≤
      P S E + (T \ O₁).card + (U \ O₂).card := by
  have hT : T.card ≤ S.card := by omega
  have hU : U.card ≤ S.card := by omega
  have hR : (T.card : ℝ) + U.card ≤ S.card := by exact_mod_cast horder
  have hB₁ := mul_le_mul_of_nonneg_left (h_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr hT))
    (Nat.cast_nonneg T.card)
  have hB₂ := mul_le_mul_of_nonneg_left (h_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr hU))
    (Nat.cast_nonneg U.card)
  have hB := mul_le_mul_of_nonneg_right hR (h_nonneg (Nat.cast_nonneg S.card))
  have local_le {O V : VS} {D : ES} (hO : O ⊆ V) (hdeg : ∀ x ∈ O, deg D x ≤ deg E x) :
      ∑ x ∈ V, h (deg D x) ≤ (∑ x ∈ O, h (deg E x)) + (V \ O).card := by
    have ho := Finset.sum_le_sum (fun x hx ↦ h_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr (hdeg x hx)))
    linarith only [Finset.sum_sdiff (f := fun x ↦ h (deg D x)) hO, ho, sum_h_le_card (V \ O) D]
  have hloc := Finset.sum_sdiff (f := fun x ↦ h (deg E x)) hs
  rw [Finset.sum_union hd] at hloc
  unfold P
  linarith only [hB₁, hB₂, hB, local_le h₁ hd₁, local_le h₂ hd₂, hloc]

/-- The form for `t` proxies and an independent second child: the old terms removed
from the first child pay for its new vertices. The second child's local terms are
charged in full, even if its degrees are unrelated to the first child's. -/
theorem P_shrink {S T U O : VS} {E F G : ES} {t : ℕ}
    (hT : T.card + t = S.card) (hU : U.card ≤ t) (hO : O ⊆ T) (hS : O ⊆ S)
    (hd : ∀ x ∈ O, deg F x ≤ deg E x)
    (paid : ((T \ O).card : ℝ) ≤ ∑ x ∈ S \ O, h (deg E x)) :
    P T F + P U G + ((t : ℝ) - 2 * U.card) ≤ P S E := by
  have he := P_children_le (S := S) (E := E) (G := G) (T := T) (U := U) (O₁ := O) (O₂ := ∅)
    (by omega) hO (Finset.empty_subset _) (by simpa using hS) (by simp) hd (by simp)
  simp only [Finset.union_empty, Finset.sdiff_empty] at he
  have ht : (T.card : ℝ) + t = S.card := by exact_mod_cast hT
  linarith only [he, paid, ht]

/-- A version with only cardinal bounds on proxies and high-degree terminals:
`2 * t` retired local terms of size at least `1 / 2` cover `t` new vertices. -/
theorem P_shrink_pairs {S T U O R : VS} {E F G : ES} {t : ℕ}
    (hT : T.card + t = S.card) (hU : U.card ≤ t) (hO : O ⊆ T) (hS : O ⊆ S)
    (hd : ∀ x ∈ O, deg F x ≤ deg E x) (hnew : (T \ O).card ≤ t)
    (hR : R ⊆ S \ O) (hsize : 2 * t ≤ R.card) (high : ∀ x ∈ R, 1 / 2 ≤ h (deg E x)) :
    P T F + P U G + ((t : ℝ) - 2 * U.card) ≤ P S E := by
  apply P_shrink hT hU hO hS hd
  have ht : (T \ O).card ≤ (t : ℝ) := by exact_mod_cast hnew
  have hsz : 2 * (t : ℝ) ≤ R.card := by exact_mod_cast hsize
  have hhalf : (R.card : ℝ) * (1 / 2) ≤ ∑ x ∈ R, h (deg E x) := by simpa using Finset.sum_le_sum high
  have hpay := Finset.sum_le_sum_of_subset_of_nonneg hR (fun x _ _ ↦ h_nonneg (Nat.cast_nonneg (deg E x)))
  linarith only [ht, hsz, hhalf, hpay]

/-- The numerical half-unit threshold for a retired local term. -/
lemma half_le_h {x : ℝ} (hx : Real.exp 2 - Real.exp 1 ≤ x) : 1 / 2 ≤ h x := by
  have hl : 2 ≤ Real.log (Real.exp 1 + x) := by
    simpa using Real.log_le_log (Real.exp_pos 2) (show Real.exp 2 ≤ Real.exp 1 + x by linarith)
  unfold h; linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hl]

/-- Interface for the last application of minimality. The cost comparison can
come from lifting partitions; the children need not be edge subgraphs here. -/
theorem Critical.no_paid_children {K bill gap : ℝ} {S T U : VS} {E F G : ES} (H : Critical K S E)
    (hK : 0 ≤ K) (hF : Valid T F) (hG : Valid U G) (ht : T.card < S.card) (hu : U.card < S.card)
    (hcost : (cost E : ℝ) ≤ cost F + (cost G : ℝ) + bill)
    (hsave : P T F + P U G + gap ≤ P S E) (hpay : bill ≤ K * gap) : False := by
  linarith only [H.minimal hF (Or.inl ht), H.minimal hG (Or.inl hu), H.violation,
    hcost, mul_le_mul_of_nonneg_left hsave hK, hpay]

end EG
