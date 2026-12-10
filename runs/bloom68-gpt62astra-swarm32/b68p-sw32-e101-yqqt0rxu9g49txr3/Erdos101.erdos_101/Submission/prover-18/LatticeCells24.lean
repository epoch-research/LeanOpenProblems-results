import Submission.MaskedCut24

/-! # Sampling intersections of two masked rosters from lattice observers

A cell counts **ordered pairs of live line names**, not marked events or distinct points.
The observer at `g` sees the old half-open tile `g + [0,1)²`. Pulling both names back
by the genuine roster permutation makes these tiles disjoint even for crossings on an
integer grid line. No ergodicity, moment assumption on the pairs, or independence is used.
-/

noncomputable section
namespace E101LatticeCells24
open Set MeasureTheory Erdos101.Ordinary29 E101MaskedCut24 Classical

/-- Euclidean crossing in the slope/intercept chart. Only used for unequal slopes. -/
def intersection (a b c d : ℝ) : Plane :=
  let u := (b - d) / (c - a)
  (u, a*u + b)

theorem eq_intersection_iff {a b c d : ℝ} (h : c ≠ a) (p : Plane) :
    p = intersection a b c d ↔ OnLine (a,b) p ∧ OnLine (c,d) p := by
  constructor
  · rintro rfl
    refine ⟨rfl,?_⟩
    dsimp [OnLine, intersection]
    field_simp [sub_ne_zero.mpr h]
    ring
  · rintro ⟨h₁, h₂⟩
    change a*p.1 + b = p.2 at h₁
    change c*p.1 + d = p.2 at h₂
    have hu : p.1 = (b-d)/(c-a) := (eq_div_iff (sub_ne_zero.mpr h)).2 (by linarith)
    exact Prod.ext hu (by simpa only [intersection, ← hu] using h₁.symm)

variable {X : Type*} [MeasurableSpace X]

/-- The two coordinates of an ordered pair stay attached to their names. -/
def crossing (L : Layout X) (x : X) (ij : ℕ × ℕ) : Plane :=
  intersection (L.m x ij.1) (L.b x ij.1) (L.m x ij.2) (L.b x ij.2)

lemma measurable_crossing (L : Layout X) (ij : ℕ × ℕ) : Measurable (crossing L · ij) := by
  have hu := ((L.hb ij.1).sub (L.hb ij.2)).div ((L.hm ij.2).sub (L.hm ij.1))
  exact hu.prodMk (((L.hm ij.1).mul hu).add (L.hb ij.1))

private abbrev tile : Set Plane := Ico (0:ℝ) 1 ×ˢ Ico 0 1

private lemma tile_shift (p : Plane) (g : Site) :
    p - lattice g ∈ tile ↔ E101Ord24.floorSite p = g := by
  change (0 ≤ p.1 - g.1 ∧ p.1 - g.1 < 1) ∧ (0 ≤ p.2 - g.2 ∧ p.2 - g.2 < 1) ↔
    (⌊p.1⌋,⌊p.2⌋) = g
  rw [Prod.ext_iff]
  change _ ↔ ⌊p.1⌋ = g.1 ∧ ⌊p.2⌋ = g.2
  simp only [Int.floor_eq_iff]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private lemma intercept_bound {m b u v M r : ℝ} (hl : m*u + b = v) (hm : |m| ≤ M)
    (hu : |u| ≤ r) (hv : |v| ≤ r) : |b| ≤ (M+1)*r := by
  calc |b| = |v - m*u| := by rw [← hl, add_sub_cancel_left]
       _ ≤ |v| + |m*u| := abs_sub _ _
       _ ≤ _ := by rw [abs_mul]; linarith only [hv, mul_le_mul hm hu (abs_nonneg _) ((abs_nonneg _).trans hm)]

private lemma unit_bound {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) : |u| ≤ 1 :=
  (abs_of_nonneg hu.1).le.trans hu.2.le

variable [AddAction Site X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable (O : OrdinaryModel lattice μ)

/-- Finite enumeration of root crossings. Both cutoffs here are redundant for any crossing
in the half-open unit square: see `mem_cellPairs`. -/
def cellPairs (P Q : X → ℕ → Prop) (x : X) : Finset (ℕ × ℕ) :=
  (ids O.layout P (O.M+1) x ×ˢ ids O.layout Q (O.M+1) x).filter fun ij =>
    O.layout.m x ij.2 ≠ O.layout.m x ij.1 ∧ crossing O.layout x ij ∈ tile

/-- Number of ordered masked pairs whose unique intersection is in `[0,1)²`. -/
def cell (P Q : X → ℕ → Prop) (x : X) : ℕ := (cellPairs O P Q x).card

variable {P Q : X → ℕ → Prop}

lemma mem_cellPairs {x : X} {ij : ℕ × ℕ} : ij ∈ cellPairs O P Q x ↔
    ij.1 ∈ O.layout.line x ∧ P x ij.1 ∧ ij.2 ∈ O.layout.line x ∧ Q x ij.2 ∧
      O.layout.m x ij.2 ≠ O.layout.m x ij.1 ∧ crossing O.layout x ij ∈ Ico (0:ℝ) 1 ×ˢ Ico 0 1 := by
  simp only [cellPairs, Finset.mem_filter, Finset.mem_product, mem_ids]
  constructor
  · rintro ⟨⟨⟨hi,_,hp⟩,hj,_,hq⟩,hne,ht⟩
    exact ⟨hi,hp,hj,hq,hne,ht⟩
  · rintro ⟨hi,hp,hj,hq,hne,ht⟩
    have hl := (eq_intersection_iff (b := O.layout.b x ij.1) (d := O.layout.b x ij.2) hne _).mp rfl
    have h₁ := intercept_bound hl.1 (O.bound _ _ hi) (unit_bound ht.1) (unit_bound ht.2)
    have h₂ := intercept_bound hl.2 (O.bound _ _ hj) (unit_bound ht.1) (unit_bound ht.2)
    exact ⟨⟨⟨hi,by simpa only [mul_one] using h₁,hp⟩,hj,by simpa only [mul_one] using h₂,hq⟩,hne,ht⟩

lemma measurable_cell (mP : ∀ i, MeasurableSet {x | P x i}) (mQ : ∀ j, MeasurableSet {x | Q x j}) :
    Measurable (cell O P Q) := by
  have hm : Measurable (cellPairs O P Q) := by
    apply measurable_finset_iff.mpr
    intro ij
    simp only [mem_cellPairs]
    exact measurableSet_setOfPred.mp <| (O.layout.hline _).inter <| (mP _).inter <|
      (O.layout.hline _).inter <| (mQ _).inter <| (measurableSet_eq_fun (O.layout.hm _) (O.layout.hm _)).compl.inter
        (measurable_crossing O.layout ij (measurableSet_Ico.prod measurableSet_Ico))
  exact (measurable_of_countable Finset.card).comp hm

/-- Every deterministic finite sampling sum is measurable, in particular at every scale
of either stencil. This needs measurability of the masks but not covariance or a slope gap. -/
lemma measurable_sum_cell (mP : ∀ i, MeasurableSet {x | P x i}) (mQ : ∀ j, MeasurableSet {x | Q x j})
    (s : Finset Site) : Measurable (fun x : X => ∑ g ∈ s, cell O P Q (g +ᵥ x)) :=
  s.measurable_sum fun g _ => (measurable_cell O mP mQ).comp (O.preserving g).measurable

/-- Both true names move old-to-new. The intersection moves by the opposite displacement,
as befits a change of observer. -/
lemma crossing_move (g : Site) (x : X) (ij : ℕ × ℕ) (hi : ij.1 ∈ O.layout.line x)
    (hj : ij.2 ∈ O.layout.line x) (hne : O.layout.m x ij.2 ≠ O.layout.m x ij.1) :
    crossing O.layout (g +ᵥ x) (O.lineMove.perm g x ij.1, O.lineMove.perm g x ij.2) =
      crossing O.layout x ij - lattice g := by
  let p := crossing O.layout x ij
  have hp := (eq_intersection_iff (b := O.layout.b x ij.1) (d := O.layout.b x ij.2) hne p).mp rfl
  change O.layout.m x ij.1 * p.1 + O.layout.b x ij.1 = p.2 ∧
    O.layout.m x ij.2 * p.1 + O.layout.b x ij.2 = p.2 at hp
  dsimp only [crossing, Prod.fst, Prod.snd]
  rw [O.m_cov _ _ _ hi, O.m_cov _ _ _ hj, O.b_cov _ _ _ hi, O.b_cov _ _ _ hj]
  symm
  apply (eq_intersection_iff hne _).mpr
  change _ * (p.1 - (lattice g).1) + _ = p.2 - (lattice g).2 ∧
    _ * (p.1 - (lattice g).1) + _ = p.2 - (lattice g).2
  constructor <;> linarith only [hp.1,hp.2]

/-- Pull the shifted finite list back to the **old** names. Do not compare the raw natural
indices of two different observers. -/
private def oldPairs (P Q : X → ℕ → Prop) (x : X) (g : Site) : Finset (ℕ × ℕ) :=
  let e := O.lineMove.perm g x
  (cellPairs O P Q (g +ᵥ x)).map (e.prodCongr e).symm.toEmbedding

private def Correct (P Q : X → ℕ → Prop) (x : X) : Prop :=
  ∀ g ij, ij ∈ oldPairs O P Q x g ↔
    ij.1 ∈ O.layout.line x ∧ P x ij.1 ∧ ij.2 ∈ O.layout.line x ∧ Q x ij.2 ∧
    O.layout.m x ij.2 ≠ O.layout.m x ij.1 ∧ E101Ord24.floorSite (crossing O.layout x ij) = g

private theorem correct_ae (cP : Cov O P) (cQ : Cov O Q) : ∀ᵐ x ∂μ, Correct O P Q x := by
  apply ae_all_iff.mpr
  intro g
  filter_upwards [cP g, cQ g] with x hp hq ij
  rw [oldPairs, Finset.mem_map_equiv]
  change (O.lineMove.perm g x ij.1,O.lineMove.perm g x ij.2) ∈ cellPairs O P Q (g +ᵥ x) ↔ _
  rw [mem_cellPairs]
  simp only [O.lineMove.live]
  by_cases hi : ij.1 ∈ O.layout.line x
  · by_cases hj : ij.2 ∈ O.layout.line x
    · simp only [hi, hj, true_and, hp _ hi, hq _ hj, O.m_cov _ _ _ hi, O.m_cov _ _ _ hj]
      by_cases hne : O.layout.m x ij.2 ≠ O.layout.m x ij.1
      · rw [crossing_move O _ _ _ hi hj hne, tile_shift]
      · simp [hne]
    · simp [hj]
  · simp [hi]

/-- The sum is a cardinality with no multiplicity beyond the ordered line names. In
particular, if several different pairs share a crossing, all of those pairs are retained. -/
private lemma stencil_count {x : X} (hx : Correct O P Q x) (s : Finset Site) :
    (∑ g ∈ s, cell O P Q (g +ᵥ x)) = (s.biUnion (oldPairs O P Q x)).card := by
  have hd : (s : Set Site).PairwiseDisjoint (oldPairs O P Q x) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro ij ha hb
    obtain ⟨_,_,_,_,_,h₁⟩ := (hx a ij).mp ha
    obtain ⟨_,_,_,_,_,h₂⟩ := (hx b ij).mp hb
    exact hab (h₁.symm.trans h₂)
  simp only [Finset.card_biUnion hd, oldPairs, Finset.card_map, cell]

/-- The two embedded copies of `Finset.range n`, written as integer half-open intervals. -/
def lowerStencil (n : ℕ) : Finset Site :=
  Finset.Ico (0:ℤ) n ×ˢ Finset.Ico (0:ℤ) n

lemma lowerStencil_card (n : ℕ) : (lowerStencil n).card = n^2 := by
  simp [lowerStencil, pow_two]

private lemma lower_coords {n : ℕ} {p : Plane} (h : E101Ord24.floorSite p ∈ lowerStencil n) :
    |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ) := by
  have aux {u : ℝ} (hu : ⌊u⌋ ∈ Finset.Ico (0:ℤ) n) : |u| ≤ (n : ℝ) := by
    obtain ⟨h0, hn⟩ := Finset.mem_Ico.mp hu
    have h0' : 0 ≤ u := by simpa only [Int.cast_zero] using Int.le_floor.mp h0
    rw [abs_of_nonneg h0']
    simpa only [Int.cast_natCast] using (Int.floor_lt.mp hn).le
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
  exact ⟨aux h₁,aux h₂⟩

private lemma count_lower {C : ℕ} (hC : O.M+1 ≤ (C:ℝ)) {x : X} (hx : Correct O P Q x) (n : ℕ) :
    (∑ g ∈ lowerStencil n, cell O P Q (g +ᵥ x)) ≤ cnt O.layout P (C*n) x * cnt O.layout Q (C*n) x := by
  simp only [stencil_count O hx, cnt, ← Finset.card_product]
  apply Finset.card_le_card
  intro ij h
  obtain ⟨g,hg,hij⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hi,hp,hj,hq,hne,hs⟩ := (hx g ij).mp hij
  obtain ⟨hu,hv⟩ := lower_coords (hs ▸ hg : E101Ord24.floorSite (crossing O.layout x ij) ∈ lowerStencil n)
  have hl := (eq_intersection_iff hne (crossing O.layout x ij)).mp rfl
  have hW : (O.M+1)*(n:ℝ) ≤ (C*n : ℕ) := by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
  exact Finset.mem_product.mpr ⟨mem_ids.mpr ⟨hi,(intercept_bound hl.1 (O.bound _ _ hi) hu hv).trans hW,hp⟩,
    mem_ids.mpr ⟨hj,(intercept_bound hl.2 (O.bound _ _ hj) hu hv).trans hW,hq⟩⟩

/-- A closed square of observing sites. It covers all crossings of two lines in the
radius-`n` intercept window when `k` bounds their rescaled Euclidean coordinates. -/
def upperStencil (k n : ℕ) : Finset Site :=
  let r : ℤ := ↑(k*n)
  Finset.Icc (-r) r ×ˢ Finset.Icc (-r) r

lemma upperStencil_card_le (k n : ℕ) (hn : 0 < n) : (upperStencil k n).card ≤ (2*k+1)^2 * n^2 := by
  have side (r : ℕ) : (Finset.Icc (-(r:ℤ)) (r:ℤ)).card = 2*r+1 := by rw [Int.card_Icc]; omega
  calc (upperStencil k n).card = (2*(k*n)+1)^2 := by simp only [upperStencil,Finset.card_product,side,pow_two]
       _ ≤ ((2*k+1)*n)^2 := by
         apply Nat.pow_le_pow_left
         rw [add_mul, one_mul, mul_assoc]; omega
       _ = _ := mul_pow ..

private lemma upper_floor {p : Plane} {k n : ℕ} (hu : |p.1| ≤ (k*n : ℕ)) (hv : |p.2| ≤ (k*n : ℕ)) :
    E101Ord24.floorSite p ∈ upperStencil k n := by
  have aux {u : ℝ} {r : ℕ} (h : |u| ≤ (r:ℝ)) : ⌊u⌋ ∈ Finset.Icc (-(r:ℤ)) (r:ℤ) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa only [Int.cast_neg,Int.cast_natCast] using h₁),
      by simpa only [Int.floor_natCast] using Int.floor_le_floor h₂⟩
  exact Finset.mem_product.mpr ⟨aux hu,aux hv⟩

private lemma cross_bounds {a b c d M δ r : ℝ} (hδ : 0 < δ) (hgap : δ ≤ c-a)
    (hm : |a| ≤ M) (hb : |b| ≤ r) (hd : |d| ≤ r) :
    |(intersection a b c d).1| ≤ (2/δ)*r ∧ |(intersection a b c d).2| ≤ (M*(2/δ)+1)*r := by
  have hr := (abs_nonneg b).trans hb
  have hpos := hδ.trans_le hgap
  have hu : |(b-d)/(c-a)| ≤ (2/δ)*r := by
    rw [abs_div,abs_of_pos hpos]
    calc |b-d| / (c-a) ≤ (r+r)/(c-a) := div_le_div_of_nonneg_right ((abs_sub b d).trans (add_le_add hb hd)) hpos.le
         _ ≤ (r+r)/δ := div_le_div_of_nonneg_left (add_nonneg hr hr) hδ hgap
         _ = _ := by ring
  refine ⟨hu,?_⟩
  change |a*((b-d)/(c-a))+b| ≤ _
  apply (abs_add_le ..).trans
  rw [abs_mul]
  calc |a| * |(b-d)/(c-a)| + |b| ≤ M*((2/δ)*r) + r := add_le_add (mul_le_mul hm hu (abs_nonneg _) ((abs_nonneg _).trans hm)) hb
       _ = _ := by ring

private lemma count_upper {δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ x i, i ∈ O.layout.line x → P x i → ∀ j, j ∈ O.layout.line x → Q x j →
      δ ≤ O.layout.m x j - O.layout.m x i)
    {k : ℕ} (h₁ : 2/δ ≤ (k:ℝ)) (h₂ : O.M*(2/δ)+1 ≤ (k:ℝ))
    {x : X} (hx : Correct O P Q x) (n : ℕ) :
    cnt O.layout P n x * cnt O.layout Q n x ≤ ∑ g ∈ upperStencil k n, cell O P Q (g +ᵥ x) := by
  simp only [stencil_count O hx, cnt, ← Finset.card_product]
  apply Finset.card_le_card
  intro ij hij
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  obtain ⟨hi,hb,hp⟩ := mem_ids.mp hi
  obtain ⟨hj,hd,hq⟩ := mem_ids.mp hj
  have hg := gap x ij.1 hi hp ij.2 hj hq
  have hne : O.layout.m x ij.2 ≠ O.layout.m x ij.1 := sub_ne_zero.mp (hδ.trans_le hg).ne'
  have hbounds := cross_bounds hδ hg (O.bound x ij.1 hi) hb hd
  have wk {w : ℝ} (hw : w ≤ k) : w*n ≤ (k*n : ℕ) := by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg n)
  let p := crossing O.layout x ij
  exact Finset.mem_biUnion.mpr ⟨E101Ord24.floorSite p,
    upper_floor (hbounds.1.trans (wk h₁)) (hbounds.2.trans (wk h₂)),
    (hx _ ij).mpr ⟨hi,hp,hj,hq,hne,rfl⟩⟩

/-- Two finite-stencil estimates for the **same** measurable cell count. The constants and
stencils are deterministic. Each original ordered pair is assigned to its integer floor
site; separated slopes give a uniform linear coordinate bound in the upper estimate. -/
theorem stencils
    (mP : ∀ i, MeasurableSet {x | P x i}) (mQ : ∀ i, MeasurableSet {x | Q x i})
    (cP : Cov O P) (cQ : Cov O Q) {δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ x i, i ∈ O.layout.line x → P x i → ∀ j, j ∈ O.layout.line x → Q x j →
      δ ≤ O.layout.m x j - O.layout.m x i) :
    Measurable (cell O P Q) ∧
    ∃ (C D : ℕ) (T U : ℕ → Finset Site), 0 < C ∧ 0 < D ∧
      (∀ n, (T n).card = n^2) ∧ (∀ n > 0, (U n).card ≤ D*n^2) ∧
      (∀ n > 0, ∀ᵐ x ∂μ, (∑ g ∈ T n, cell O P Q (g +ᵥ x)) ≤
        cnt O.layout P (C*n) x * cnt O.layout Q (C*n) x) ∧
      (∀ n > 0, ∀ᵐ x ∂μ, cnt O.layout P n x * cnt O.layout Q n x ≤
        ∑ g ∈ U n, cell O P Q (g +ᵥ x)) := by
  let C := ⌈O.M+1⌉₊ + 1
  have hC : O.M+1 ≤ (C:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  let k := ⌈max (2/δ) (O.M*(2/δ)+1)⌉₊
  have hk : max (2/δ) (O.M*(2/δ)+1) ≤ (k:ℝ) := Nat.le_ceil _
  refine ⟨measurable_cell O mP mQ,C,(2*k+1)^2,lowerStencil,upperStencil k,Nat.succ_pos _,
    by positivity,lowerStencil_card,upperStencil_card_le k,?_,?_⟩
  · intro n _
    filter_upwards [correct_ae O cP cQ] with x hx
    exact count_lower O hC hx n
  · intro n _
    filter_upwards [correct_ae O cP cQ] with x hx
    exact count_upper O hδ gap ((le_max_left ..).trans hk) ((le_max_right ..).trans hk) hx n

end E101LatticeCells24
