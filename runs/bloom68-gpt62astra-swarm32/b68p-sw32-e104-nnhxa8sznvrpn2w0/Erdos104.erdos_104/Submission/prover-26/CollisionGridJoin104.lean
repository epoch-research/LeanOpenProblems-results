import Submission.CollisionRelationInput104
import Submission.ClassTrim104
import Submission.RankCurve20
import Mathlib.Data.Finset.Sort

/-!
# Rank boxes and trimmed collisions on real scalar supports

A box is determined by the two sorted ranks in the data alphabet, not by the input's
old box map. Curve visits count only boxes hit by actual witnesses at the fixed query;
box populations count distinct data, not witnesses. Neither the size of the witness
type nor the multiplicity of a coordinate representation affects these two bounds.
-/

namespace Erdos104.CollisionFactors.Input

noncomputable section
variable {W K B B' : Type*} [Field K] {D : ℕ} (J : Input W K B D)

/-- Replace only the box map, allowing even its target type to change. -/
@[simps] def rebox (b : Plane K → B') : Input W K B' D := { J with box := b }

@[simp] theorem rebox_label (b : Plane K → B') : (J.rebox b).label = J.label := rfl

/-- The very same witness and the same two polynomials certify the companion. -/
theorem rebox_companionAt_iff (b : Plane K → B') (l : Poly K) (w : W) :
    (J.rebox b).CompanionAt l w ↔ J.CompanionAt l w := by
  constructor <;> intro h <;> exact ⟨h.hit, h.label_eq, h.component, h.datum_zero,
    h.right_ne_zero, h.right_degree_le, h.query_zero⟩

/-- Transport the extracted finset and its particular anchors, without reselecting any
factors or recounting anything. -/
theorem rank3Result_of_rebox [DecidableEq (Poly K)] {n A e : ℕ} {b : Plane K → B'}
    (h : (J.rebox b).Rank3Result n A e) : J.Rank3Result n A e := by
  obtain ⟨s, hs, hh, hd, hl, hf⟩ := h
  refine ⟨s, hs, hh, hd, hl, fun l hls => ?_⟩
  obtain ⟨hfreq, a, ha, hc⟩ := hf l hls
  exact ⟨hfreq, a, ha, (J.rebox_companionAt_iff b l a).mp hc⟩

end
end Erdos104.CollisionFactors.Input

namespace Erdos104.CollisionGridJoin

open CollisionFactors Rank3Popular Finset MvPolynomial
noncomputable section

/-- Both coordinates of an actual sample are complex casts from `X`. -/
abbrev OnGrid (X : Finset ℝ) (p : Plane ℂ) : Prop := ∀ j, ∃ r ∈ X, p j = (r : ℂ)

private theorem re_mem {X : Finset ℝ} {z : ℂ} (h : ∃ r ∈ X, z = (r : ℂ)) : z.re ∈ X := by
  obtain ⟨r, hr, rfl⟩ := h
  exact hr

/-- Zero-based sorted rank; the default outside the real-part alphabet is never used
at any of the true data. No inhabitant of the alphabet is required. -/
def axisRank (X : Finset ℝ) (z : ℂ) : ℕ :=
  if h : z.re ∈ X then ((X.orderIsoOfFin rfl).symm ⟨z.re, h⟩).val else X.card

private def index {X : Finset ℝ} {z : ℂ} (h : ∃ r ∈ X, z = (r : ℂ)) : Fin X.card :=
  (X.orderIsoOfFin rfl).symm ⟨z.re, re_mem h⟩

private theorem index_val {X : Finset ℝ} {z : ℂ} (h : ∃ r ∈ X, z = (r : ℂ)) :
    (index h).val = axisRank X z := by simp only [index, axisRank, dif_pos (re_mem h)]

private theorem value_index {X : Finset ℝ} {z : ℂ} (h : ∃ r ∈ X, z = (r : ℂ)) :
    ((X.orderEmbOfFin rfl (index h) : ℝ) : ℂ) = z := by
  obtain ⟨r, hr, rfl⟩ := h
  apply congrArg Complex.ofReal
  change (((X.orderIsoOfFin rfl) ((X.orderIsoOfFin rfl).symm ⟨r, hr⟩)) : ℝ) = r
  rw [OrderIso.apply_symm_apply]

private theorem eq_of_axisRank_eq {X : Finset ℝ} {z z' : ℂ} (h : ∃ r ∈ X, z = (r : ℂ))
    (h' : ∃ r ∈ X, z' = (r : ℂ)) (he : axisRank X z = axisRank X z') : z = z' := by
  have hix : index h = index h' := Fin.ext ((index_val h).trans (he.trans (index_val h').symm))
  rw [← value_index h, ← value_index h', hix]

/-- Two rank quotients. A point of rank exactly a multiple of `k` is in the new box. -/
def box (X : Finset ℝ) (k : ℕ) (p : Plane ℂ) : ℕ × ℕ :=
  (axisRank X (p 0) / k, axisRank X (p 1) / k)

private def indices {X : Finset ℝ} {p : Plane ℂ} (h : OnGrid X p) : Fin X.card × Fin X.card :=
  (index (h 0), index (h 1))

private theorem box_indices {X : Finset ℝ} {p : Plane ℂ} (h : OnGrid X p) (k : ℕ) :
    RankCurve20.rankBox k k (indices h) = box X k p := by
  simp only [RankCurve20.rankBox, indices, index_val, box]

private theorem point_indices {X : Finset ℝ} {p : Plane ℂ} (h : OnGrid X p) :
    ![algebraMap ℝ ℂ (X.orderEmbOfFin rfl (indices h).1),
      algebraMap ℝ ℂ (X.orderEmbOfFin rfl (indices h).2)] = p := by
  funext j
  fin_cases j
  · exact value_index (h 0)
  · exact value_index (h 1)

private theorem eq_of_div_mod {k x y : ℕ} (hd : x / k = y / k) (hm : x % k = y % k) : x = y :=
  calc x = x % k + k * (x / k) := (Nat.mod_add_div ..).symm
       _ = y % k + k * (y / k) := by rw [hd, hm]
       _ = y := Nat.mod_add_div ..

/-- Even a partial final box holds at most `k²` distinct supported plane points. The
pair of remainders is injective on this one box, not on the whole sample. -/
theorem card_le_of_box_eq {X : Finset ℝ} {k : ℕ} (hk : 0 < k) (s : Finset (Plane ℂ))
    (b : ℕ × ℕ) (hs : ∀ p ∈ s, OnGrid X p) (hb : ∀ p ∈ s, box X k p = b) : s.card ≤ k ^ 2 := by
  classical
  let off (p : Plane ℂ) := (axisRank X (p 0) % k, axisRank X (p 1) % k)
  calc s.card ≤ (range k ×ˢ range k).card := by
        apply card_le_card_of_injOn off
        · intro p _
          exact mk_mem_product (mem_range.mpr (Nat.mod_lt _ hk)) (mem_range.mpr (Nat.mod_lt _ hk))
        · intro p hp p' hp' he
          have hd := (hb p hp).trans (hb p' hp').symm
          funext j
          fin_cases j
          · exact eq_of_axisRank_eq (hs p hp 0) (hs p' hp' 0)
              (eq_of_div_mod (congrArg Prod.fst hd) (congrArg Prod.fst he))
          · exact eq_of_axisRank_eq (hs p hp 1) (hs p' hp' 1)
              (eq_of_div_mod (congrArg Prod.snd hd) (congrArg Prod.snd he))
       _ = _ := by simp [pow_two]

/-- Distinct supported plane values, regardless of how many witnesses realize them. -/
theorem card_le_of_onGrid {X : Finset ℝ} (s : Finset (Plane ℂ)) (hs : ∀ p ∈ s, OnGrid X p) :
    s.card ≤ X.card ^ 2 := by
  classical
  let pack (r : ℝ × ℝ) : Plane ℂ := ![(r.1 : ℂ), (r.2 : ℂ)]
  calc s.card ≤ ((X ×ˢ X).image pack).card := by
        apply card_le_card
        intro p hp
        obtain ⟨x, hx, h0⟩ := hs p hp 0
        obtain ⟨y, hy, h1⟩ := hs p hp 1
        refine mem_image.mpr ⟨(x, y), mk_mem_product hx hy, ?_⟩
        funext j
        fin_cases j
        · exact h0.symm
        · exact h1.symm
       _ ≤ (X ×ˢ X).card := card_image_le
       _ = _ := by simp [pow_two]

/-- Bounding an image does not bound the number of records in `s`. -/
theorem image_card_le_sq {W : Type*} [DecidableEq (Plane ℂ)] (s : Finset W) (f : W → Plane ℂ)
    {X : Finset ℝ} {n : ℕ} (hX : X.card ≤ n) (hf : ∀ w ∈ s, OnGrid X (f w)) :
    (s.image f).card ≤ n ^ 2 := by
  apply (card_le_of_onGrid _ ?_).trans (Nat.pow_le_pow_left hX 2)
  intro p h
  obtain ⟨w, hw, rfl⟩ := mem_image.mp h
  exact hf w hw

variable {W B : Type*} {D : ℕ} (J : Input W ℂ B D)

/-- The box population in the reboxed finite family is a count of *distinct points*.
The ambient witness type may be infinite. -/
theorem boxData_card_le (X : Finset ℝ) {k : ℕ} (hk : 0 < k)
    (hp : ∀ w ∈ J.hits, OnGrid X (J.point w)) (b : ℕ × ℕ) :
    ((J.rebox (box X k)).family.boxData b).card ≤ k ^ 2 := by
  apply card_le_of_box_eq hk _ b
  · intro p h
    obtain ⟨w, hw, _, rfl⟩ := mem_row.mp h
    exact hp w hw
  · intro p h
    obtain ⟨w, _, hb, rfl⟩ := mem_row.mp h
    exact hb

/-- The square-grid visit bound for an alphabet of length `m`. -/
def visits (D m k : ℕ) := D * (D + 2 + 4 * (m / k))

/-- Apply the real rank-curve bound to the *true query fiber*. Attached witnesses
supply rank indices only where scalars are known to be in the alphabet; no padding
or nonempty samples are needed. The left section need only be nonzero at used queries. -/
theorem visits_card_le (X : Finset ℝ) {k : ℕ} (hk : 0 < k)
    (hp : ∀ w ∈ J.hits, OnGrid X (J.point w)) (q : Plane ℂ) :
    ((J.rebox (box X k)).family.visits q).card ≤ visits D X.card k := by
  classical
  let F := (J.rebox (box X k)).family
  obtain he | ⟨b, hb⟩ := (F.visits q).eq_empty_or_nonempty
  · change (F.visits q).card ≤ _
    simp [he]
  obtain ⟨a, ha, haq, _⟩ := mem_row.mp hb
  have hn : J.left q ≠ 0 := haq ▸ J.left_ne_zero a ha
  have hd : (J.left q).totalDegree ≤ D := haq ▸ J.left_degree_le a ha
  let s := J.hits.filter fun w => J.query w = q
  have H (w : {w // w ∈ s}) : w.val ∈ J.hits ∧ J.query w.val = q := mem_filter.mp w.prop
  let ij (w : {w // w ∈ s}) := indices (hp w.val (H w).1)
  have hu (w : {w // w ∈ s}) (_ : w ∈ s.attach) : eval
      ![algebraMap ℝ ℂ (X.orderEmbOfFin rfl (ij w).1), algebraMap ℝ ℂ (X.orderEmbOfFin rfl (ij w).2)]
      (J.left q) = 0 := by
    rw [show ![algebraMap ℝ ℂ (X.orderEmbOfFin rfl (ij w).1),
      algebraMap ℝ ℂ (X.orderEmbOfFin rfl (ij w).2)] = J.point w.val from point_indices (hp _ (H w).1),
      ← (H w).2]
    exact J.hit_zero w.val (H w).1
  have hc := RankCurve20.hitLabels_card_le (X.orderEmbOfFin rfl) (X.orderEmbOfFin rfl)
    hk hk hn hd s.attach ij hu
  apply (card_le_card (t := s.attach.image fun w => RankCurve20.rankBox k k (ij w)) ?_).trans
    (hc.trans_eq (by unfold visits; ring))
  intro b h
  obtain ⟨w, hw, hq, hb⟩ := mem_row.mp h
  let t : {w // w ∈ s} := ⟨w, mem_filter.mpr ⟨hw, hq⟩⟩
  exact mem_image.mpr ⟨t, mem_attach _ _, (box_indices (hp _ (H t).1) k).trans hb⟩

/-- Uniform coefficient in `k * visits ≤ C * n` when `k ≤ n`. -/
def visitConst (D : ℕ) := D * (D + 6)

theorem width_mul_visits_le {m n k : ℕ} (hm : m ≤ n) (hk : k ≤ n) :
    k * visits D m k ≤ visitConst D * n := by
  calc k * visits D m k = D * ((D + 2) * k + 4 * (k * (m / k))) := by unfold visits; ring
       _ ≤ D * ((D + 2) * n + 4 * n) := Nat.mul_le_mul_left _ <|
         Nat.add_le_add (Nat.mul_le_mul_left _ hk) (Nat.mul_le_mul_left _ ((Nat.mul_div_le m k).trans hm))
       _ = visitConst D * n := by unfold visitConst; ring

/-- Choose the width first, then the popularity cutoff. Neither varies with sample size. -/
def width (A D M : ℕ) := 4 * A * visitConst D * D * (D ^ 2 * M) + 1

def denominator (A D M : ℕ) := Family.popDen A ((width A D M) ^ 2) M

/-- Useful in the small-sample case: below `width`, popularity asks for just one query. -/
theorem width_le_denominator (A D M : ℕ) : width A D M ≤ denominator A D M := by
  by_cases hA : A = 0
  · simp [hA, denominator, width, Family.popDen]
  by_cases hM : M = 0
  · simp [hM, denominator, width, Family.popDen]
  let k := width A D M
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have h1 : 1 ≤ 4 * A := by omega
  have h2 : 1 ≤ 2 ^ (k ^ 2) := Nat.pow_pos (by decide)
  calc k = k * 1 := (Nat.mul_one k).symm
       _ ≤ k ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_left k hk
       _ = 1 * (1 * (k ^ 2 * 1)) := by simp
       _ ≤ 4 * A * (2 ^ (k ^ 2) * (k ^ 2 * M)) := Nat.mul_le_mul h1 <|
         Nat.mul_le_mul h2 (Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hM))
       _ ≤ denominator A D M := Nat.le_succ _

def paletteConst (A D M : ℕ) := D * denominator A D M

def mixedCap (A D M : ℕ) := M * ClassTrim.Batch.cutoff A M (paletteConst A D M) (D * 2)

/-- A complete pair is in particular constrained by a coordinate triad. This counts
actual records, including repeats; there is no bound on `W`. -/
theorem pairMultiplicity_le {M : ℕ} (hc : (J.batch J.hits).TriCap M) (q p : Plane ℂ) :
    (J.hits.filter fun w => J.query w = q ∧ J.point w = p).card ≤ M := by
  classical
  apply (card_le_card ?_).trans (hc.query 0 (p 0) q)
  intro w hw
  obtain ⟨hw, hq, hp⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw, congrFun hp 0, hq⟩

end
end Erdos104.CollisionGridJoin

namespace Erdos104.CollisionFactors.Input

open Finset CollisionGridJoin Rank3Popular
noncomputable section
variable {W B : Type*} {D : ℕ} (J : Input W ℂ B D)

open scoped Classical in
/-- Uniform rank-three extraction from just real support, cubic density and triad
multiplicity. The reboxing is internal: the label, retained witnesses, and anchors
belong to `J`, with no hypothesis on its original box type or map. -/
theorem rank3Result_of_realGrid_of_width_le {n A M : ℕ} (X Y : Finset ℝ)
    (hn : width A D M ≤ n) (hX : X.card ≤ n) (hY : Y.card ≤ n)
    (hp : ∀ w ∈ J.hits, OnGrid X (J.point w)) (hq : ∀ w ∈ J.hits, OnGrid Y (J.query w))
    (hd : n ^ 3 ≤ A * J.hits.card) (hc : (J.batch J.hits).TriCap M) :
    J.Rank3Result n A (denominator A D M) := by
  classical
  let k := width A D M
  have hk : 0 < k := Nat.zero_lt_succ _
  have hcut : 4 * A * visitConst D * D * (D ^ 2 * M) < k := Nat.lt_succ_self _
  let J' := J.rebox (CollisionGridJoin.box X k)
  have npts : (J'.hits.image J'.point).card ≤ n ^ 2 := image_card_le_sq _ _ hX hp
  have nqs : J'.family.queries.card ≤ n ^ 2 := by
    rw [J'.queries_eq_image]
    exact image_card_le_sq _ _ hY hq
  apply J.rank3Result_of_rebox (b := CollisionGridJoin.box X k)
  exact J'.extract_rank3 (visits_card_le J X hk hp) (boxData_card_le J X hk hp)
    (pairMultiplicity_le J hc) (hk.trans_le hn) nqs npts hd hcut (width_mul_visits_le hX hn)

open scoped Classical in
private theorem rank3Result_of_lt_den {n A e : ℕ} (hne : n < e)
    (hq : J.family.queries.card ≤ n ^ 2) (hd : n ^ 3 ≤ A * J.hits.card) : J.Rank3Result n A e := by
  classical
  refine ⟨J.hits, Subset.rfl, by omega, hd.trans (by rw [Nat.mul_assoc]; omega), ?_, ?_⟩
  · calc (J.hits.image J.label).card ≤ (J.family.queries.biUnion J.family.labels).card := by
           apply card_le_card
           intro l hl
           obtain ⟨w, hw, rfl⟩ := mem_image.mp hl
           refine mem_biUnion.mpr ⟨J.query w, ?_, mem_row.mpr ⟨w, hw, rfl, rfl⟩⟩
           rw [J.queries_eq_image]
           exact mem_image_of_mem _ hw
         _ ≤ ∑ q ∈ J.family.queries, (J.family.labels q).card := card_biUnion_le
         _ ≤ ∑ _ ∈ J.family.queries, D := sum_le_sum fun q _ => J.labels_le q
         _ = J.family.queries.card * D := by simp
         _ ≤ n ^ 2 * D := Nat.mul_le_mul_right _ hq
         _ = D * n * n := by ring
         _ ≤ D * e * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left D hne.le)
  · intro l hl
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hl
    refine ⟨?_, w, hw, J.companionAt hw⟩
    rw [Nat.div_eq_of_lt hne]
    exact card_pos.mpr ⟨J.query w, mem_row.mpr ⟨w, hw, rfl, rfl⟩⟩

open scoped Classical in
/-- All sample sizes, with the same large-stage constants. For `n < width` all hits
can be retained: the palette costs at most `D*n² ≤ D*e*n` and `n/e = 0`. -/
theorem rank3Result_of_realGrid {n A M : ℕ} (X Y : Finset ℝ)
    (hX : X.card ≤ n) (hY : Y.card ≤ n)
    (hp : ∀ w ∈ J.hits, OnGrid X (J.point w)) (hq : ∀ w ∈ J.hits, OnGrid Y (J.query w))
    (hd : n ^ 3 ≤ A * J.hits.card) (hc : (J.batch J.hits).TriCap M) :
    J.Rank3Result n A (denominator A D M) := by
  by_cases hn : width A D M ≤ n
  · exact J.rank3Result_of_realGrid_of_width_le X Y hn hX hY hp hq hd hc
  · apply J.rank3Result_of_lt_den ((Nat.lt_of_not_ge hn).trans_le (width_le_denominator A D M)) _ hd
    rw [J.queries_eq_image]
    exact image_card_le_sq _ _ hY hq

/-- Trimmed cubic family with at most `paletteConst A D M * n` occurring normalized
factors and `mixedCap A D M` original witnesses in each mixed-coordinate fiber. Each
occurring label has a retained anchor with its *actual*, nonzero companion on `J`.
These constants do not involve the input box and apply also when `n < width A D M`. -/
theorem exists_trimResult_of_realGrid {n A M : ℕ} (X Y : Finset ℝ)
    (hX : X.card ≤ n) (hY : Y.card ≤ n)
    (hp : ∀ w ∈ J.hits, OnGrid X (J.point w)) (hq : ∀ w ∈ J.hits, OnGrid Y (J.query w))
    (hd : n ^ 3 ≤ A * J.hits.card) (hc : (J.batch J.hits).TriCap M) :
    Nonempty (J.TrimResult n (4 * A) (paletteConst A D M) (mixedCap A D M)) := by
  classical
  let V := (X ∪ Y).image (fun r : ℝ => (r : ℂ))
  have hv : V.card ≤ 2 * n := card_image_le.trans <|
    (card_union_le X Y).trans ((Nat.add_le_add hX hY).trans_eq (by omega))
  apply J.exists_trimResult (v := 2) (J.rank3Result_of_realGrid X Y hX hY hp hq hd hc) hc V hv
  · intro w hw j
    obtain ⟨r, hr, he⟩ := hp w hw j
    exact mem_image.mpr ⟨r, mem_union_left _ hr, he.symm⟩
  · intro w hw j
    obtain ⟨r, hr, he⟩ := hq w hw j
    exact mem_image.mpr ⟨r, mem_union_right _ hr, he.symm⟩

end
end Erdos104.CollisionFactors.Input

namespace Erdos104.CollisionRelation.DenseSections

open CollisionGridJoin

/-- Stage-level adapter. Support hypotheses use the original coordinate maps `p,q`;
there is no need to supply a box map when constructing a dense-section input. -/
theorem exists_trimResult_of_realGrid {I W : Type*} {U : Ultrafilter I}
    {N : I → ℕ} {w : I → Finset W} {p q : I × W → Plane ℂ} (S : DenseSections U N w p q)
    (i : I) {n A M : ℕ} (X Y : Finset ℝ)
    (hX : X.card ≤ n) (hY : Y.card ≤ n)
    (hp : ∀ a ∈ S.hits i, ∀ j, ∃ r ∈ X, p (i, a) j = (r : ℂ))
    (hq : ∀ a ∈ S.hits i, ∀ j, ∃ r ∈ Y, q (i, a) j = (r : ℂ))
    (hd : n ^ 3 ≤ A * (S.hits i).card) (hc : ((S.factorInput i (fun _ => ())).batch (S.hits i)).TriCap M) :
    Nonempty ((S.factorInput i (fun _ => ())).TrimResult n (4 * A) (paletteConst A S.D M) (mixedCap A S.D M)) :=
  (S.factorInput i (fun _ => ())).exists_trimResult_of_realGrid X Y hX hY hp hq hd hc

open Filter in
/-- With cubic base scale, `DenseSections.large` supplies density automatically. All
constants are fixed on the ultrafilter; the alphabets may change at every stage. -/
theorem eventually_exists_trimResult_of_realGrid {I W : Type*} {U : Ultrafilter I}
    {n : I → ℕ} {w : I → Finset W} {p q : I × W → Plane ℂ}
    (S : DenseSections U (fun i => n i ^ 3) w p q) {M : ℕ} (X Y : I → Finset ℝ)
    (hX : ∀ᶠ i in U, (X i).card ≤ n i) (hY : ∀ᶠ i in U, (Y i).card ≤ n i)
    (hp : ∀ᶠ i in U, ∀ a ∈ S.hits i, ∀ j, ∃ r ∈ X i, p (i, a) j = (r : ℂ))
    (hq : ∀ᶠ i in U, ∀ a ∈ S.hits i, ∀ j, ∃ r ∈ Y i, q (i, a) j = (r : ℂ))
    (hc : ∀ᶠ i in U, ((S.factorInput i (fun _ => ())).batch (S.hits i)).TriCap M) :
    ∀ᶠ i in U, Nonempty ((S.factorInput i (fun _ => ())).TrimResult (n i) (4 * S.multiplier)
      (paletteConst S.multiplier S.D M) (mixedCap S.multiplier S.D M)) := by
  filter_upwards [hX, hY, hp, hq, S.large, hc] with i hx hy hp' hq' hd hc'
  exact S.exists_trimResult_of_realGrid i (X i) (Y i) hx hy hp' hq' hd hc'

end Erdos104.CollisionRelation.DenseSections
