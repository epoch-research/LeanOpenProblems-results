import Submission.Cover

/-! # Pulling a cutting back to the incidence graph

Trim the right forms by degree before applying the cutting. For the resulting
cells, charge both a fixed cost and a cost proportional to the number of left
labels assigned to the cell. This pays for thinning within the chosen cell.
-/

noncomputable section
namespace Erdos1083.Cut
open Module Finset

variable {E X Y D : Type} [AddCommGroup D] [Module ℝ D]

private lemma count_pos {s : Finset E} : 0 < count s ↔ s.Nonempty := by
  rw [count, Nat.cast_pos, card_pos]

private lemma count_mono {s t : Finset E} (h : t ⊆ s) : count t ≤ count s :=
  Nat.cast_le.mpr (card_le_card h)

private lemma sum_count_const (s : Finset E) (r : ℝ) : (∑ _ ∈ s, r) = count s * r := by
  simp only [count, sum_const, nsmul_eq_mul]

open scoped Classical in
private lemma count_fibers (s : Finset E) (f : E → X) (V : Finset X) :
    (∑ x ∈ V, count (s.filter fun e => f e = x)) = count (s.filter fun e => f e ∈ V) := by
  simp only [count, ← Nat.cast_sum]
  exact congrArg (Nat.cast : ℕ → ℝ) (sum_card_fiberwise_eq_card_filter s V f)

open scoped Classical in
private lemma total_fibers (s : Finset E) (f : E → X) (V : Finset X)
    (h : ∀ e ∈ s, f e ∈ V) : (∑ x ∈ V, count (s.filter fun e => f e = x)) = count s := by
  rw [count_fibers, filter_eq_self.mpr h]

/-- All right forms incident to a fixed left label vanish at a common nonzero point. -/
private lemma many_left {s : Finset E} (α : E → X) (z : X → D) (g : E → Dual ℝ D)
    {B : LinearMap.BilinForm ℝ D} {N ρ : ℝ} (hs : s.Nonempty) (hρ : 0 < ρ) (hN : N * ρ ≤ 1)
    (hneg : ∀ e ∈ s, B (z (α e)) (z (α e)) < 0)
    (hinc : ∀ e ∈ s, g e (z (α e)) = 0)
    (hdual : ∀ v : D, v ≠ 0 → count (s.filter fun e => g e v = 0) ≤ ρ * count s) :
    N ≤ occ α s := by
  classical
  have hsum : count s ≤ occ α s * (ρ * count s) := calc
    _ = ∑ x ∈ s.image α, count (s.filter fun e => α e = x) :=
      (total_fibers s α _ (fun _ he => mem_image_of_mem _ he)).symm
    _ ≤ ∑ _ ∈ s.image α, ρ * count s := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨e, he, rfl⟩ := mem_image.mp hx
      have hz : z (α e) ≠ 0 := by
        intro hz
        have := hneg e he
        simp [hz] at this
      refine (count_mono ?_).trans (hdual _ hz)
      intro e' he'
      obtain ⟨hes, ha⟩ := mem_filter.mp he'
      exact mem_filter.mpr ⟨hes, by rw [← ha]; exact hinc e' hes⟩
    _ = _ := sum_count_const _ _
  apply le_of_mul_le_mul_right _ hρ
  refine hN.trans (le_of_mul_le_mul_right ?_ (count_pos.mpr hs))
  rwa [one_mul, mul_assoc]

open scoped Classical in
/-- Discard light forms. On the retained forms a hyperplane's cardinality
is controlled by the edge mass in that hyperplane. -/
private lemma trim_forms {s : Finset E} (g : E → Dual ℝ D) {ρ : ℝ} (hs : s.Nonempty)
    (hdual : ∀ v : D, v ≠ 0 → count (s.filter fun e => g e v = 0) ≤ ρ * count s) :
    ∃ W ⊆ s.image g, 3 * count s ≤ 4 * count (s.filter fun e => g e ∈ W) ∧
      ∀ v : D, v ≠ 0 → count (W.filter fun y => y v = 0) ≤ 4 * ρ * occ g s := by
  let L := s.image g
  let d := fun y => count (s.filter fun e => g e = y)
  let W := L.filter fun y => count s ≤ 4 * count L * d y
  have hW : W ⊆ L := filter_subset _ _
  have hL : 0 < count L := count_pos.mpr (hs.image g)
  have hS := count_pos.mpr hs
  refine ⟨W, hW, ?_, ?_⟩
  · have hlight : 4 * count L * (∑ y ∈ L \ W, d y) ≤ count L * count s := calc
      _ = ∑ y ∈ L \ W, 4 * count L * d y := mul_sum _ _ _
      _ ≤ ∑ _ ∈ L \ W, count s := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨hyL, hyW⟩ := mem_sdiff.mp hy
        exact le_of_not_ge fun h => hyW (mem_filter.mpr ⟨hyL, h⟩)
      _ = count (L \ W) * count s := sum_count_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (count_mono sdiff_subset) hS.le
    have hl : 4 * (∑ y ∈ L \ W, d y) ≤ count s := by
      apply le_of_mul_le_mul_left _ hL
      rwa [← mul_assoc, mul_comm (count L)]
    have hall : (∑ y ∈ L \ W, d y) + (∑ y ∈ W, d y) = count s :=
      (sum_sdiff hW).trans (total_fibers s g L (fun _ he => mem_image_of_mem _ he))
    have hw : (∑ y ∈ W, d y) = count (s.filter fun e => g e ∈ W) := count_fibers s g W
    linarith only [hl, hall, hw]
  · intro v hv
    let V := W.filter fun y => y v = 0
    have hsub : (s.filter fun e => g e ∈ V) ⊆ (s.filter fun e => g e v = 0) := by
      intro e he
      obtain ⟨hes, hev⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hes, (mem_filter.mp hev).2⟩
    apply le_of_mul_le_mul_right _ hS
    calc
      _ = ∑ _ ∈ V, count s := (sum_count_const _ _).symm
      _ ≤ ∑ y ∈ V, 4 * count L * d y :=
        sum_le_sum fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).2
      _ = 4 * count L * count (s.filter fun e => g e ∈ V) := by
        rw [← mul_sum, ← count_fibers]
      _ ≤ 4 * count L * (ρ * count s) := mul_le_mul_of_nonneg_left
        ((count_mono hsub).trans (hdual _ hv)) (by positivity)
      _ = _ := by change _ = 4 * ρ * count L * count s; ring

open scoped Classical in
/-- Assign each left label to one cell. The total charge for thinning to
`L` labels is at most the number of cells plus `N`, since each left label
is charged only once. Pick a cell by comparing this charge to its edge count. -/
private lemma pick_thinned {I : Type} {s u : Finset E} (α : E → X) (f : X → I)
    (C : Finset I) {N H : ℝ} (hs : s.Nonempty) (hN : 0 < N) (hH : 64 ≤ H)
    (hA : N ≤ occ α s) (hu : u ⊆ s) (hmass : count s ≤ 2 * count u)
    (hC : 64 * count C ≤ N * H) (hf : ∀ e ∈ u, f (α e) ∈ C) :
    ∃ i ∈ C, ∃ t ⊆ u.filter (fun e => f (α e) = i),
      count s ≤ N * H * count t ∧ N * occ α t ≤ occ α s := by
  let L := occ α s / N
  have hL : 1 ≤ L := (one_le_div hN).mpr hA
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let U := fun i => u.filter fun e => f (α e) = i
  let Q := fun i => (s.image α).filter fun x => f x = i
  let M := fun i => 1 + count (Q i) / L
  have hsum : (∑ i ∈ C, M i) ≤ count C + N := by
    simp only [M, sum_add_distrib, sum_count_const, mul_one, ← sum_div]
    refine add_le_add le_rfl ?_
    rw [div_le_iff₀ hL', show N * L = occ α s from mul_div_cancel₀ _ hN.ne']
    unfold Q
    rw [count_fibers]
    exact count_mono (filter_subset _ _)
  have hNH : 0 < N * H := mul_pos hN (by linarith only [hH])
  have hcharge : 8 * (∑ i ∈ C, M i) < N * H := by
    linarith only [hsum, hC, hNH, mul_le_mul_of_nonneg_left hH hN.le]
  have hS := count_pos.mpr hs
  have hall : (∑ i ∈ C, count (U i)) = count u := total_fibers u (fun e => f (α e)) C hf
  have hscore : (∑ i ∈ C, 4 * M i * count s) < ∑ i ∈ C, N * H * count (U i) := by
    rw [← sum_mul, ← mul_sum, ← mul_sum, hall]
    calc
      _ < N * H / 2 * count s := mul_lt_mul_of_pos_right (by linarith only [hcharge]) hS
      _ = N * H * (count s / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hmass]) hNH.le
  obtain ⟨i, hi, hwin⟩ := exists_lt_of_sum_lt hscore
  have hM : 1 ≤ M i := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hL'.le)
  have hcost : 0 < 4 * M i := by linarith only [hM]
  have hU : (U i).Nonempty := count_pos.mp
    ((mul_pos_iff_of_pos_left hNH).mp ((mul_pos hcost hS).trans hwin))
  have hlabels : (U i).image α ⊆ Q i := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    obtain ⟨heu, hei⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hu heu), hei⟩
  have hbound : occ α (U i) ≤ L * M i := calc
    _ ≤ count (Q i) := count_mono hlabels
    _ ≤ L + count (Q i) := le_add_of_nonneg_left hL'.le
    _ = _ := by unfold M; rw [mul_add, mul_one, mul_div_cancel₀ _ hL'.ne']
  obtain ⟨t, ht, ha, he⟩ := thin_image (U i) α L (M i) hU hL hM hbound
  refine ⟨i, hi, t, ht, le_of_mul_le_mul_left ?_ hcost, (le_div_iff₀' hN).mp ha⟩
  calc
    _ ≤ N * H * count (U i) := hwin.le
    _ ≤ N * H * (4 * M i * count t) := mul_le_mul_of_nonneg_left he hNH.le
    _ = _ := by ac_rfl

private lemma right_saving {n : ℕ} {m δ b r : ℝ} (hn : 2 ≤ n) (hm : 0 < m)
    (h : r ≤ b / m ^ (1 - δ)) : m ^ (n - 1) * r ≤ m ^ (n - 2) * m ^ δ * b := by
  have hpow : m ^ (n - 1) = m ^ (n - 2) * m ^ δ * m ^ (1 - δ) := by
    rw [mul_assoc, ← Real.rpow_add hm, add_sub_cancel, Real.rpow_one, ← pow_succ,
      show n - 2 + 1 = n - 1 by omega]
  rw [hpow, mul_assoc (m ^ (n - 2) * m ^ δ)]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (Real.rpow_pos_of_pos hm _)).mp h)
    (by positivity)

open scoped Classical in
/-- If the retained right support already fits the target, take a single
cell. Otherwise its size converts the absolute concentration bound to the
relative bound needed for `Covering`. -/
private lemma trimmed_cover {n m k : ℕ} {δ η ρ : ℝ} (hm : (1 : ℝ) ≤ m)
    (hd : 64 ≤ (m : ℝ) ^ δ) (he : 0 < η) (hr : 4 * ρ ≤ η / (m : ℝ) ^ (1 - δ))
    (h : Covering n m δ η k) [FiniteDimensional ℝ D] (hdim : finrank ℝ D = n + 1)
    (B : LinearMap.BilinForm ℝ D) (hsym : B.IsSymm) (hnd : B.Nondegenerate)
    (W : Finset (Dual ℝ D)) (b : ℝ) (hW : count W ≤ b) (h0 : ∀ y ∈ W, y ≠ 0)
    (hcon : ∀ v : D, v ≠ 0 → count (W.filter fun y => y v = 0) ≤ 4 * ρ * b) :
    ∃ C T : Finset (Set D), 64 * count C ≤ (m : ℝ) ^ (n - 1) * (m : ℝ) ^ δ ∧
      T.card ≤ k ∧ (∀ R ∈ T, Toxic n B R) ∧
      (∀ x, B x x < 0 → (∃ R ∈ T, x ∈ R) ∨ ∃ R ∈ C, x ∈ R) ∧
      ∀ R ∈ C, count (W.filter fun y => ∃ x ∈ R, y x = 0) ≤ b / (m : ℝ) ^ (1 - δ) := by
  have hm' : 0 < (m : ℝ) := zero_lt_one.trans_le hm
  have hF := Real.rpow_pos_of_pos hm' (1 - δ)
  by_cases hsmall : count W ≤ b / (m : ℝ) ^ (1 - δ)
  · refine ⟨{Set.univ}, ∅, ?_, by simp, by simp, ?_,
      fun _ _ => (count_mono (filter_subset _ _)).trans hsmall⟩
    · have hN : (1 : ℝ) ≤ (m : ℝ) ^ (n - 1) := one_le_pow₀ hm
      simpa [count] using hd.trans (le_mul_of_one_le_left (by positivity) hN)
    · exact fun _ _ => Or.inr ⟨Set.univ, mem_singleton_self _, Set.mem_univ _⟩
  have hb : 0 ≤ b := (show 0 ≤ count W from Nat.cast_nonneg _).trans hW
  have hbig := lt_of_not_ge hsmall
  have hne : W.Nonempty := count_pos.mp ((div_nonneg hb hF.le).trans_lt hbig)
  have hrel (v : D) (hv : v ≠ 0) : count (W.filter fun y => y v = 0) ≤ η * count W := calc
    _ ≤ 4 * ρ * b := hcon v hv
    _ ≤ η / (m : ℝ) ^ (1 - δ) * b := mul_le_mul_of_nonneg_right hr hb
    _ = η * (b / (m : ℝ) ^ (1 - δ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbig.le he.le
  obtain ⟨C, T, hC, hT, ht, hc, hR⟩ := h hdim B hsym hnd W hne h0 hrel
  exact ⟨C, T, hC, hT, ht, hc, fun R hmem =>
    (hR R hmem).trans (div_le_div_of_nonneg_right hW hF.le)⟩

open scoped Classical in
private lemma mass_after_discard {s t : Finset E} {ρ : ℝ} (T : Finset X) (Z : X → Finset E)
    (ht : 3 * count s ≤ 4 * count t) (hT : count T * ρ ≤ 1 / 4)
    (hZ : ∀ i ∈ T, count (Z i) ≤ ρ * count s) :
    count s ≤ 2 * count (t \ T.biUnion Z) := by
  have hbad : count (T.biUnion Z) ≤ 1 / 4 * count s := calc
    _ ≤ ((∑ i ∈ T, (Z i).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ i ∈ T, count (Z i) := Nat.cast_sum _ _
    _ ≤ ∑ _ ∈ T, ρ * count s := sum_le_sum hZ
    _ = count T * ρ * count s := by rw [sum_count_const, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)
  have hdiff : count t ≤ count (t \ T.biUnion Z) + count (T.biUnion Z) := by
    unfold count
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr card_le_card_sdiff_add_card
  linarith only [ht, hbad, hdiff]

private lemma pull_threshold {N F η : ℝ} (k : ℕ) (hN : 0 < N) (hF : 0 < F) (he : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ N * ρ ≤ 1 ∧ 4 * ρ ≤ η / F ∧ (k : ℝ) * ρ ≤ 1 / 4 := by
  let ρ := min (1 / N) (min (η / F / 4) (1 / 4 / ((k : ℝ) + 1)))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr : ρ ≤ min (η / F / 4) (1 / 4 / ((k : ℝ) + 1)) := min_le_right _ _
  refine ⟨ρ, hρ, (le_div_iff₀' hN).mp (min_le_left _ _),
    (le_div_iff₀' (by norm_num)).mp (hr.trans (min_le_left _ _)), ?_⟩
  calc
    _ ≤ ((k : ℝ) + 1) * ρ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρ.le
    _ ≤ _ := (le_div_iff₀' (by positivity)).mp (hr.trans (min_le_right _ _))

/-- Pull the cutting back through the two endpoint maps, with a concentration
threshold depending only on the parameters of the cutting. -/
lemma zone_pull {n m : ℕ} {δ η : ℝ} {k : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hd : 64 ≤ (m : ℝ) ^ δ) (he : 0 < η) (h : Covering n m δ η k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ZonePull n m δ ρ := by
  classical
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := zero_lt_one.trans_le hm'
  have hN : 0 < (m : ℝ) ^ (n - 1) := pow_pos hm0 _
  obtain ⟨ρ, hρ, hl, hr, hk⟩ := pull_threshold k hN (Real.rpow_pos_of_pos hm0 (1 - δ)) he
  refine ⟨ρ, hρ, ?_⟩
  intro D _ _ _ hdim B hsym hnd E X Y α β z p s hs hp hp0 hneg hinc htox hdual
  let g := p ∘ β
  have hA := many_left α z g hs hρ hl hneg hinc hdual
  obtain ⟨W, hW, htrim, hcon⟩ := trim_forms g hs hdual
  have h0 : ∀ y ∈ W, y ≠ 0 := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp (hW hy)
    exact hp0 e he
  obtain ⟨C, T, hC, hT, ht, hcov, hconf⟩ := trimmed_cover hm' hd he hr h hdim B hsym hnd
    W (occ g s) (count_mono hW) h0 hcon
  let heavy := s.filter fun e => g e ∈ W
  let bad := fun R : Set D => s.filter fun e => z (α e) ∈ R
  let u := heavy \ T.biUnion bad
  have hu : u ⊆ s := sdiff_subset.trans (filter_subset _ _)
  have hsmall : count T * ρ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) hρ.le).trans hk
  have hmass : count s ≤ 2 * count u :=
    mass_after_discard T bad htrim hsmall (fun R hR => htox R (ht R hR))
  have hall : ∀ x ∈ u.image α, ∃ R ∈ C, z x ∈ R := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    rcases hcov _ (hneg e (hu he)) with ⟨R, hR, hz⟩ | hgood
    · exact False.elim ((mem_sdiff.mp he).2
        (mem_biUnion.mpr ⟨R, hR, mem_filter.mpr ⟨hu he, hz⟩⟩))
    · exact hgood
  choose! f hf hzf using hall
  obtain ⟨R, hR, t, htR, hedges, hleft⟩ := pick_thinned α f C hs hN hd hA hu hmass hC
    (fun _ he => hf _ (mem_image_of_mem _ he))
  have htu : t ⊆ u := htR.trans (filter_subset _ _)
  have hts := htu.trans hu
  have hsub : t.image g ⊆ W.filter fun y => ∃ x ∈ R, y x = 0 := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    have hw : g e ∈ W := (mem_filter.mp (mem_sdiff.mp (htu he)).1).2
    have hz : z (α e) ∈ R := by
      rw [← (mem_filter.mp (htR he)).2]
      exact hzf _ (mem_image_of_mem _ (htu he))
    exact mem_filter.mpr ⟨hw, z (α e), hz, hinc e (hts he)⟩
  have hb : occ g t ≤ occ g s / (m : ℝ) ^ (1 - δ) := (count_mono hsub).trans (hconf R hR)
  have hocc (v : Finset E) (hv : v ⊆ s) : occ g v = occ β v := by
    have hvp : Set.InjOn p ↑(v.image β) := hp.mono (coe_subset.mpr (image_subset_image hv))
    unfold occ g
    rw [← image_image, card_image_iff.mpr hvp]
  rw [hocc _ hts, hocc _ (Finset.Subset.refl _)] at hb
  refine ⟨t, hts, hedges, ?_, right_saving hn hm0 hb⟩
  rw [pow_zero, one_mul]
  exact hleft.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hd]))

end Erdos1083.Cut
