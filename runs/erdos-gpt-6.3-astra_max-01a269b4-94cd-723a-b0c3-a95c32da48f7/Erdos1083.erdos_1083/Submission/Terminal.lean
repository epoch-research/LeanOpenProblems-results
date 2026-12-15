import Submission.Caps
/-! # Terminal levels, containment, and symmetry of incidence bounds -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset
variable {I : Type} [Fintype I] {Q : Form I} {A B C T : Family I} {d a b k : ℕ} {L D ε : ℝ}

/-- For each `X ∈ A`, take all the labels of `B` contained in `f X`. -/
private def rows (A B : Family I) (f : P I → P I) : Edges I :=
  A.biUnion fun X => (occupants B (f X)).image (Prod.mk X)

omit [Fintype I] in
private lemma in_rows {e : Pair I} {f : P I → P I}
    (hx : e.1 ∈ A) (hy : e.2 ∈ B) (hl : e.2 ≤ f e.1) : e ∈ rows A B f :=
  mem_biUnion.mpr ⟨e.1, hx, mem_image.mpr ⟨e.2, mem_occupants.mpr ⟨hy, hl⟩, rfl⟩⟩

private lemma shallow_rows (hs : Q.IsSymm) (hA : Reg Q d a L A) (hB : Reg Q d b L B)
    {U : Family I} {f : P I → P I} (hu : U ⊆ A)
    (hr : ∀ X ∈ U, finrank ℝ (f X) ≤ d ∨ (finrank ℝ (f X) ≤ d+1 ∧ ¬IsoPlane Q (f X))) :
    count (rows U B f) ≤ 2 * L^(a+b-1) := by
  have hL := hA.Lpos
  calc
    _ ≤ ∑ X ∈ U, count ((occupants B (f X)).image (Prod.mk X)) := cnt_biUnion _ _
    _ ≤ ∑ _X ∈ U, 2 * L^(b-1) := sum_le_sum fun X hx =>
      (cnt_image _ _).trans (hB.shallow_one hs (hr X hx))
    _ = count U * (2 * L^(b-1)) := cnt_sum _ _
    _ ≤ L^a * (2 * L^(b-1)) :=
      mul_le_mul_of_nonneg_right ((cnt_mono hu).trans hA.size) (by positivity)
    _ = _ := by
      have := hB.pos
      rw [mul_left_comm, ← pow_add, show a + (b-1) = a+b-1 by omega]

/-- Take the union of the two-component covers for all null first labels. -/
private lemma null_cover (sp : Split Q d) (hA : Reg Q d 1 L A) :
    ∃ T : Family I, (∀ M ∈ T, MaxIso Q d M) ∧ count T ≤ 2*L ∧
      ∀ X ∈ A, IsoPlane Q X → ∀ (Y : P I) (s : ℕ), Label Q Y s → Perp Q X Y →
        ∃ M ∈ T, X ≤ M ∧ Y ≤ M := by
  classical
  let U := A.filter (IsoPlane Q)
  have cov (X : P I) (hx : X ∈ U) := terminal_cover sp (mem_filter.mp hx).2 (by
    have := (hA.labels X (mem_filter.mp hx).1).null (mem_filter.mp hx).2
    have := hA.low
    omega)
  choose! t ht hm hc using cov
  refine ⟨U.biUnion t, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨X, hx, hM⟩ := mem_biUnion.mp hM
    exact (hm X hx M hM).1
  · have hu : count U ≤ L := (cnt_mono (filter_subset ..)).trans (by simpa using hA.size)
    calc
      _ ≤ ∑ X ∈ U, count (t X) := cnt_biUnion _ _
      _ ≤ ∑ _X ∈ U, (2 : ℝ) := by
        refine sum_le_sum fun X hx => ?_
        unfold count
        exact_mod_cast ht X hx
      _ ≤ 2 * L := by
        rw [cnt_sum, mul_comm]
        exact mul_le_mul_of_nonneg_left hu (by norm_num)
  · intro X hx hi Y s hy hp
    have hX : X ∈ U := mem_filter.mpr ⟨hx, hi⟩
    obtain ⟨M, hM, hY⟩ := hc X hX Y s hy hp
    exact ⟨M, mem_biUnion.mpr ⟨X, hX, hM⟩, (hm X hX M hM).2, hY⟩

lemma terminal (sp : Split Q d) (he : 0 < ε) (b : ℕ) : Bound Q d 1 b ε := by
  classical
  refine ⟨802, by norm_num, ?_⟩
  intro L A B hA hB
  obtain ⟨T, hm, ht, hc⟩ := null_cover sp hA
  let U := A.filter (fun X => ¬IsoPlane Q X)
  have hu : count (rows U B (ann Q)) ≤ 2 * L^(1+b-1) := by
    refine shallow_rows sp.sym hA hB (filter_subset ..) ?_
    intro X hx
    obtain ⟨hx, hi⟩ := mem_filter.mp hx
    have hr := ((hA.labels X hx).quad hi).2
    have := hA.low
    have hd : finrank ℝ (ann Q X) = d+1 := by
      have := sp.dim
      have := ann_finrank sp.nd X
      omega
    refine Or.inr ⟨hd.le, fun hn => hi ?_⟩
    -- A null annihilator of this dimension would equal its own annihilator `X`.
    have hl : ann Q X ≤ X := by
      exact (show ann Q X ≤ ann Q (ann Q X) from hn).trans (ann_ann sp.nd sp.sym X).le
    exact hn.sub (Submodule.eq_of_le_of_finrank_le hl (by omega)).ge
  let s := clean Q d 1 b L A B
  have sub : s ⊆ rows U B (ann Q) ∪ covered T s := by
    intro e he
    obtain ⟨hx, hy, hp, _⟩ := mem_clean.mp he
    by_cases hi : IsoPlane Q e.1
    · exact mem_union_right _ (mem_covered.mpr ⟨he, hc _ hx hi _ _ (hB.labels _ hy) hp⟩)
    exact mem_union_left _ (in_rows (mem_filter.mpr ⟨hx, hi⟩) hy (hp.swap sp.sym))
  refine (((cnt_mono sub).trans (cnt_union _ _)).trans (add_le_add hu (charge sp hA hB hm ht))).trans ?_
  rw [← add_mul, show 2 + 20 * (20 + 10 * 2) = (802 : ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_left (fee_le hA.one he 1 b) (by norm_num)

private lemma containment_rows (hs : Q.IsSymm) (hA : Reg Q d a L A) (hB : Reg Q d b L B) :
    count (rows A B id) ≤ 2 * L^(a+b-1) := by
  refine shallow_rows hs hA hB (Subset.refl _) ?_
  intro X hx
  simp only [id_eq]
  have := hA.pos
  have := hA.low
  by_cases hi : IsoPlane Q X
  · have := (hA.labels X hx).null hi
    exact Or.inl (by omega)
  · have := (hA.labels X hx).size
    exact Or.inr ⟨by omega, hi⟩

lemma with_containment (sp : Split Q d) (he : 0 < ε)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (A B : Family I), Reg Q d a L A → Reg Q d b L B →
      count (main Q d a b L A B) ≤ C * fee L a b ε) : Bound Q d a b ε := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c + 4, by positivity, ?_⟩
  intro L A B hA hB
  have sub : clean Q d a b L A B ⊆ main Q d a b L A B ∪
      (rows A B id ∪ (rows B A id).image Prod.swap) := by
    intro e he
    obtain ⟨hx, hy, _⟩ := mem_clean.mp he
    rw [mem_union, mem_union]
    by_cases hxy : e.1 ≤ e.2
    · exact .inr (.inr (mem_image.mpr ⟨e.swap, in_rows hy hx hxy, rfl⟩))
    by_cases hyx : e.2 ≤ e.1
    · exact .inr (.inl (in_rows hx hy hyx))
    exact .inl (mem_main.mpr ⟨he, hxy, hyx⟩)
  have hr := (cnt_image Prod.swap (rows B A id)).trans (containment_rows sp.sym hB hA)
  rw [add_comm b a] at hr
  have hl := (cnt_union _ _).trans (add_le_add (containment_rows sp.sym hA hB) hr)
  rw [← add_mul, show (2 : ℝ) + 2 = 4 by norm_num] at hl
  rw [add_mul]
  exact ((cnt_mono sub).trans (cnt_union _ _)).trans (add_le_add (h L A B hA hB)
    (hl.trans (mul_le_mul_of_nonneg_left (fee_le hA.one he a b) (by norm_num))))

lemma Bound.swap (sp : Split Q d) (h : Bound Q d a b ε) : Bound Q d b a ε := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  intro L B A hB hA
  have sub : clean Q d b a L B A ⊆ (clean Q d a b L A B).image Prod.swap := by
    intro e he
    exact mem_image.mpr ⟨e.swap, (clean_swap sp.sym).mpr he, rfl⟩
  rw [fee_symm L b a]
  exact ((cnt_mono sub).trans (cnt_image _ _)).trans (h L A B hA hB)

end Erdos1083.Inc
