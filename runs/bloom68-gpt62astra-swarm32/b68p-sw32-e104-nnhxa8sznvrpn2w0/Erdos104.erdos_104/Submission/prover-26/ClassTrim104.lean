import Submission.CollisionFactors104
import Submission.GridSZ104

/-! # Uniform thinning of labeled collision witnesses

Both coordinate projections have one-dimensional cardinal bounds *within a class*. Removing
records over high multiplicity scalar values in the first projection gives bounded multiplicities
on all mixed coordinate pairs. This does not require that the class curves have finite morphisms
to either coordinate axis (vertical components are allowed). -/

namespace Erdos104.ClassTrim

open Finset MvPolynomial Erdos104.Rank3Popular
noncomputable section

/-- An actual family of labeled collisions. `point` holds `(x,x')`, `query` holds `(y,y')`. -/
structure Batch (W K L : Type*) where
  hits : Finset W
  label : W → L
  point : W → Fin 2 → K
  query : W → Fin 2 → K

namespace Batch
variable {W K L : Type*} (B : Batch W K L)

abbrev points := row B.hits B.label B.point
abbrev queries := row B.hits B.label B.query

open scoped Classical in
/-- Number of distinct in-class data over the specified scalar coordinate. -/
def slice (l : L) (i : Fin 2) (x : K) : Finset (Fin 2 → K) :=
  (B.points l).filter fun a => a i = x

open scoped Classical in
/-- Uniform cap on each of the four coordinate-triad fibers. -/
structure TriCap (M : ℕ) : Prop where
  query : ∀ i x q, (B.hits.filter fun w => B.point w i = x ∧ B.query w = q).card ≤ M
  point : ∀ i y p, (B.hits.filter fun w => B.query w i = y ∧ B.point w = p).card ≤ M

open scoped Classical in
/-- No coordinate choice is excluded on the second side. -/
def trim (H : ℕ) : Finset W := B.hits.filter fun w =>
  ∀ i, (B.slice (B.label w) i (B.point w i)).card ≤ H

theorem trim_subset (H : ℕ) : B.trim H ⊆ B.hits := filter_subset _ _

theorem mem_trim {H : ℕ} {w : W} : w ∈ B.trim H ↔ w ∈ B.hits ∧
    ∀ i, (B.slice (B.label w) i (B.point w i)).card ≤ H := mem_filter

open scoped Classical in
/-- After thinning, class and one coordinate from each side have a uniformly bounded true
witness fiber. -/
theorem trim_fiber {M : ℕ} (h : B.TriCap M) (H : ℕ) (l : L) (i j : Fin 2) (x y : K) :
    ((B.trim H).filter fun w => B.label w = l ∧ B.point w i = x ∧ B.query w j = y).card ≤ M * H := by
  classical
  let s := (B.trim H).filter fun w => B.label w = l ∧ B.point w i = x ∧ B.query w j = y
  have hs (w : W) (hw : w ∈ s) := mem_filter.mp (show w ∈ (B.trim H).filter _ from hw)
  obtain he | ⟨a, ha⟩ := s.eq_empty_or_nonempty
  · change s.card ≤ _; simp [he]
  have hv : (B.slice l i x).card ≤ H := by
    have ht := (B.mem_trim.mp (hs a ha).1).2 i
    rwa [(hs a ha).2.1, (hs a ha).2.2.1] at ht
  calc
    s.card ≤ M * (B.slice l i x).card := by
      apply card_le_mul_card_image_of_maps_to (f := B.point)
      · intro w hw
        exact mem_filter.mpr ⟨mem_row.mpr ⟨w, B.trim_subset H (hs w hw).1, (hs w hw).2.1, rfl⟩,
          (hs w hw).2.2.1⟩
      · intro p _
        refine (card_le_card ?_).trans (h.point j y p)
        intro w hw
        obtain ⟨hw,hp⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨B.trim_subset H (hs w hw).1, (hs w hw).2.2.2, hp⟩
    _ ≤ M * H := Nat.mul_le_mul_left _ hv

open scoped Classical in
private def heavy (H : ℕ) (l : L) (i : Fin 2) : Finset K :=
  ((B.points l).image (fun p => p i)).filter fun x => H < (B.slice l i x).card

private theorem heavy_bound (H : ℕ) (l : L) (i : Fin 2) :
    H * (B.heavy H l i).card ≤ (B.points l).card := by
  classical
  calc
    H * (B.heavy H l i).card = ∑ _x ∈ B.heavy H l i, H := by simp [mul_comm]
    _ ≤ ∑ x ∈ B.heavy H l i, (B.slice l i x).card := by
      exact sum_le_sum fun x hx => (mem_filter.mp hx).2.le
    _ = ((B.points l).filter fun p => p i ∈ B.heavy H l i).card :=
      sum_card_fiberwise_eq_card_filter (B.points l) (B.heavy H l i) (fun p => p i)
    _ ≤ (B.points l).card := card_filter_le ..

open scoped Classical in
private def bad (H : ℕ) (i : Fin 2) := B.hits.filter fun w =>
  B.point w i ∈ B.heavy H (B.label w) i

open scoped Classical in
private theorem bad_at_bound {M : ℕ} (h : B.TriCap M) (H : ℕ) (l : L) (i : Fin 2) :
    H * (((B.bad H i).filter fun w => B.label w = l).card) ≤
      M * (B.points l).card * (B.queries l).card := by
  classical
  let t := (B.bad H i).filter fun w => B.label w = l
  have ht {w : W} (hw : w ∈ t) : w ∈ B.hits ∧ B.point w i ∈ B.heavy H l i ∧ B.label w = l := by
    obtain ⟨hw,hl⟩ := mem_filter.mp hw
    obtain ⟨hw,hb⟩ := mem_filter.mp hw
    exact ⟨hw, hl ▸ hb, hl⟩
  have hcard : t.card ≤ M * (B.heavy H l i ×ˢ B.queries l).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun w => (B.point w i, B.query w))
    · intro w hw
      exact mk_mem_product (ht hw).2.1 (mem_row.mpr ⟨w,(ht hw).1,(ht hw).2.2,rfl⟩)
    · rintro ⟨x,q⟩ _
      refine (card_le_card ?_).trans (h.query i x q)
      intro w hw
      obtain ⟨hw,hh⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(ht hw).1, Prod.mk.inj hh⟩
  rw [card_product] at hcard
  calc
    H * t.card ≤ H * (M * ((B.heavy H l i).card * (B.queries l).card)) := Nat.mul_le_mul_left _ hcard
    _ = M * (H * (B.heavy H l i).card) * (B.queries l).card := by ac_rfl
    _ ≤ M * (B.points l).card * (B.queries l).card := by
      gcongr; exact B.heavy_bound ..

open scoped Classical in
/-- Global loss estimate. Both curve-fiber population bounds need only count distinct values. -/
theorem loss_bound {M : ℕ} (h : B.TriCap M) (H P Q : ℕ)
    (hp : ∀ l ∈ B.hits.image B.label, (B.points l).card ≤ P)
    (hq : ∀ l ∈ B.hits.image B.label, (B.queries l).card ≤ Q) :
    H * (B.hits \ B.trim H).card ≤ 2 * (B.hits.image B.label).card * M * P * Q := by
  classical
  let labs := B.hits.image B.label
  have hb (i : Fin 2) : H * (B.bad H i).card ≤ labs.card * (M * P * Q) := by
    have hm : ∀ w ∈ B.bad H i, B.label w ∈ labs := fun w hw =>
      mem_image_of_mem _ (mem_filter.mp hw).1
    rw [card_eq_sum_card_fiberwise hm, mul_sum]
    exact (sum_le_sum fun l (hl : l ∈ labs) => (B.bad_at_bound h H l i).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hp l hl)) (hq l hl))).trans_eq (by simp)
  have hs : B.hits \ B.trim H ⊆ B.bad H 0 ∪ B.bad H 1 := by
    intro w hw
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
    have h := mt B.mem_trim.mpr hn
    simp only [hw, true_and, not_forall, not_le] at h
    obtain ⟨i,hi⟩ := h
    have hb : w ∈ B.bad H i := mem_filter.mpr ⟨hw,
      mem_filter.mpr ⟨mem_image.mpr ⟨B.point w, mem_row.mpr ⟨w,hw,rfl,rfl⟩, rfl⟩,hi⟩⟩
    fin_cases i
    · exact mem_union_left _ hb
    · exact mem_union_right _ hb
  have hl := (card_le_card hs).trans (card_union_le ..)
  have h0 := hb 0; have h1 := hb 1
  calc
    _ ≤ H * ((B.bad H 0).card + (B.bad H 1).card) := Nat.mul_le_mul_left _ hl
    _ = _ + _ := Nat.mul_add ..
    _ ≤ _ := (Nat.add_le_add h0 h1).trans_eq (by dsimp [labs]; ring)

/-- Actual number of distinct `V`-grid points on one bounded-degree equation. -/
theorem support_card_le [Field K] {s : Finset (Fin 2 → K)} (V : Finset K)
    (p : MvPolynomial (Fin 2) K) (hp : p ≠ 0) (hV : ∀ a ∈ s, ∀ i, a i ∈ V)
    (hzero : ∀ a ∈ s, eval a p = 0) : s.card ≤ p.totalDegree * V.card := by
  classical
  exact (card_le_card fun a (ha : a ∈ s) => mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr (hV a ha), hzero a ha⟩).trans
      (by simpa using Erdos104.Sampling.grid_root_card_le (m := 1) V p hp)

/-- The constant in the thinning tail once the number of used classes is ≤ `C*n` and
each in-class projection has size at most `d*n`. -/
def lossConst (M C d : ℕ) := 2 * C * M * d * d

def cutoff (A M C d : ℕ) := 4 * A * lossConst M C d + 1

open scoped Classical in
/-- Cubic mass, a linear palette, and linear in-class projections give a uniformly
bounded mixed fiber after discarding at most half the actual records. -/
theorem trim_half {n A M C d : ℕ} (h : B.TriCap M) (hd : n^3 ≤ 2*A*B.hits.card)
    (hl : (B.hits.image B.label).card ≤ C*n)
    (hp : ∀ l ∈ B.hits.image B.label, (B.points l).card ≤ d*n)
    (hq : ∀ l ∈ B.hits.image B.label, (B.queries l).card ≤ d*n) :
    let H := cutoff A M C d
    B.hits.card ≤ 2 * (B.trim H).card ∧ n^3 ≤ 4 * A * (B.trim H).card := by
  classical
  let H := cutoff A M C d
  let Z := B.hits \ B.trim H
  have hLoss := B.loss_bound h H _ _ hp hq
  have hm : H*Z.card ≤ lossConst M C d * n^3 := by
    apply hLoss.trans
    calc
      _ ≤ 2 * (C*n) * M * (d*n)*(d*n) := by gcongr
      _ = _ := by unfold lossConst; ring
  have h2 : 2 * Z.card ≤ B.hits.card := by
    refine Nat.le_of_mul_le_mul_left (c := H) ?_ (by simp [H, cutoff])
    calc
      H * (2*Z.card) = 2*(H*Z.card) := by ring
      _ ≤ 2*(lossConst M C d * (2*A*B.hits.card)) := Nat.mul_le_mul_left _
        (hm.trans (Nat.mul_le_mul_left _ hd))
      _ ≤ H * B.hits.card := by simp [H, cutoff]; ring_nf; omega
  have hh : B.hits.card ≤ 2 * (B.trim H).card := by
    have := card_sdiff_add_card_eq_card (B.trim_subset H)
    dsimp [Z] at h2; omega
  exact ⟨hh, hd.trans <| (Nat.mul_le_mul_left _ hh).trans_eq (by ring)⟩

end Batch
end
end Erdos104.ClassTrim

namespace Erdos104.CollisionFactors.Input

open Finset MvPolynomial ClassTrim Rank3Popular
noncomputable section
variable {W K B : Type*} [Field K] {D : ℕ} (I : Input W K B D)

/-- The data consumed by witness thinning. For subfamilies, the label assignments are
unchanged from `I`. -/
abbrev batch (t : Finset W) : ClassTrim.Batch W K (Poly K) :=
  ⟨t, I.label, I.point, I.query⟩

theorem triCap_of_subset {M : ℕ} (hc : (I.batch I.hits).TriCap M)
    {t : Finset W} (ht : t ⊆ I.hits) : (I.batch t).TriCap M := by
  classical
  exact ⟨fun i x q => (card_le_card (filter_subset_filter _ ht)).trans (hc.query i x q),
    fun i y p => (card_le_card (filter_subset_filter _ ht)).trans (hc.point i y p)⟩

open scoped Classical in
/-- Output family for the second rank-three sampler. All constant inputs to the bounds
are independent of the stage. The available bivariate for each second slot is the
companion at one *retained* genuine record. -/
structure TrimResult (n A C cap : ℕ) where
  kept : Finset W
  sub : kept ⊆ I.hits
  large : n^3 ≤ A * kept.card
  palette : (kept.image I.label).card ≤ C*n
  mixed : ∀ l i j x y, (kept.filter (fun w => I.label w = l ∧
    I.point w i = x ∧ I.query w j = y)).card ≤ cap
  anchor : ∀ l ∈ kept.image I.label, ∃ a ∈ kept, I.CompanionAt l a

open scoped Classical in
/-- Conversion of the actual extracted labels and their companion equations. The only
additional hypotheses are an alphabet bound for all scalar coordinates, and triple
multiplicities on the original records. -/
theorem exists_trimResult {M n A e v : ℕ}
    (hr : I.Rank3Result n A e) (hc : (I.batch I.hits).TriCap M) (V : Finset K)
    (hv : V.card ≤ v*n) (hpoint : ∀ w ∈ I.hits, ∀ j, I.point w j ∈ V)
    (hquery : ∀ w ∈ I.hits, ∀ j, I.query w j ∈ V) :
    Nonempty (I.TrimResult n (4*A) (D*e) (M * Batch.cutoff A M (D*e) (D*v))) := by
  classical
  obtain ⟨t,ht,_,hd,hl,_⟩ := hr
  let B' := I.batch t
  let H := Batch.cutoff A M (D*e) (D*v)
  have hp : ∀ l ∈ t.image I.label, (B'.points l).card ≤ (D*v)*n := by
    intro l h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    have he := I.label_component (ht ha)
    apply (Batch.support_card_le V _ he.ne_zero _ _).trans
    · exact (Nat.mul_le_mul he.degree_le hv).trans_eq (by ring)
    · intro p hp j
      obtain ⟨w, hw, _, rfl⟩ := mem_row.mp hp
      exact hpoint w (ht hw) j
    · intro p hp
      obtain ⟨w, hw, hl, rfl⟩ := mem_row.mp hp
      rw [← hl]; exact I.eval_label (ht hw)
  have hq : ∀ l ∈ t.image I.label, (B'.queries l).card ≤ (D*v)*n := by
    intro l h
    obtain ⟨a,ha,hl⟩ := mem_image.mp h
    have hc := I.companionAt (ht ha)
    apply (Batch.support_card_le V _ hc.right_ne_zero _ _).trans
    · exact (Nat.mul_le_mul hc.right_degree_le hv).trans_eq (by ring)
    · intro q hq j
      obtain ⟨w,hw,_,rfl⟩ := mem_row.mp hq
      exact hquery w (ht hw) j
    · intro q hq
      obtain ⟨w,hw,hl',rfl⟩ := mem_row.mp hq
      exact hc.query_zero w (ht hw) (hl'.trans hl.symm)
  have hc' := I.triCap_of_subset hc ht
  have hIm : @Finset.image W (Poly K) (fun a b => Classical.propDecidable (a = b)) B'.label B'.hits = t.image I.label := by
    ext; simp [B']
  obtain ⟨_, hlarge⟩ := B'.trim_half hc' hd (hIm ▸ hl) (hIm ▸ hp) (hIm ▸ hq)
  refine ⟨⟨B'.trim H, (B'.trim_subset H).trans ht, hlarge, ?_,
      ?_, fun _ h => I.exists_companionAt ((B'.trim_subset H).trans ht) h⟩⟩
  · exact (card_le_card (image_subset_image (B'.trim_subset H))).trans hl
  · intro l i j x y
    convert B'.trim_fiber hc' H l i j x y using 1
    exact congrArg Finset.card (Finset.ext fun _ => by simp [B'])

end
end Erdos104.CollisionFactors.Input
