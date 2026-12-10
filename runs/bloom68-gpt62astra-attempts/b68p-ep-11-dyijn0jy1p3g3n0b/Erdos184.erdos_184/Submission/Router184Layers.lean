import Submission.ClusterDefs

/-!
# Rooted layers in an expanding pool

`layer` is the cumulative set reached so far. Its first set is the closed
neighborhood of the root. Subsequently only vertices with a prescribed
number of neighbors in the previous set are added. All these sets are
constructed before either vertex labels or forbidden edges are known.
-/

namespace EG184.Routing.RouterConstruction

noncomputable section

set_option exponentiation.threshold 4100

variable {V : Type*}

open scoped Classical in
/-- Neighbors of `w` in the specified set (used only across distinct vertices
when producing edges of a walk). -/
def earlier (H : Finset (Sym2 V)) (Z : Finset V) (w : V) : Finset V :=
  Z.filter fun v ↦ s(w,v) ∈ H

open scoped Classical in
/-- The new vertices, disjoint from the previous cumulative layer `Z`. -/
def added (H : Finset (Sym2 V)) (C Z : Finset V) (s : ℕ) : Finset V :=
  (C \ Z).filter fun w ↦ s^875 ≤ (earlier H Z w).card

open scoped Classical in
def layer (H : Finset (Sym2 V)) (C : Finset V) (s : ℕ) (x : V) : ℕ → Finset V
  | 0 => insert x (earlier H C x)
  | k + 1 => let Z := layer H C s x k; Z ∪ added H C Z s

section Cut

variable {H : Finset (Sym2 V)} {C Z R : Finset V}

private theorem cut_swap (H : Finset (Sym2 V)) (Z R : Finset V) : cut H Z R = cut H R Z := by
  classical
  ext e
  simp only [cut, Finset.mem_filter, and_comm (a := ∃ v ∈ e, v ∈ Z) (b := ∃ v ∈ e, v ∈ R)]

/-- Count a cut at its `R` ends. Disjointness lets us reconstruct the
unordered pair from the two endpoint witnesses in the definition of `cut`. -/
private theorem cut_le_neighbors (H : Finset (Sym2 V)) (hd : Disjoint Z R) :
    (cut H Z R).card ≤ ∑ w ∈ R, (earlier H Z w).card := by
  classical
  let stars (w : V) := (earlier H Z w).image fun v ↦ s(w,v)
  have hsub : cut H Z R ⊆ R.biUnion stars := by
    intro e he
    obtain ⟨heH, ⟨v, hve, hv⟩, w, hwe, hw⟩ := Finset.mem_filter.mp he
    have hne : w ≠ v := fun h ↦ Finset.disjoint_left.mp hd hv (h ▸ hw)
    have heq := (Sym2.mem_and_mem_iff hne).mp ⟨hwe,hve⟩
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr
      ⟨v, Finset.mem_filter.mpr ⟨hv, heq ▸ heH⟩, heq.symm⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))

open scoped Classical in
private theorem cut_lower {d : ℕ} (h : expands H C d) (hZ : Z ⊆ C) :
    d * min Z.card (C \ Z).card ≤ (cut H Z (C \ Z)).card := by
  classical
  have hc := Finset.card_sdiff_add_card_eq_card hZ
  by_cases hle : Z.card ≤ (C \ Z).card
  · rw [min_eq_left hle]
    exact_mod_cast h Z hZ (by omega)
  · rw [min_eq_right (by omega : (C \ Z).card ≤ Z.card), cut_swap]
    have hr := h (C \ Z) Finset.sdiff_subset (by omega)
    rw [Finset.sdiff_sdiff_eq_self hZ] at hr
    exact_mod_cast hr

/-- The singleton cut gives the minimum degree inside the core. -/
private theorem min_degree {d : ℕ} (h : expands H C d) (hC : 2 ≤ C.card) {x : V} (hx : x ∈ C) :
    d ≤ (earlier H C x).card := by
  classical
  have hcut := h {x} (Finset.singleton_subset_iff.mpr hx) (by simpa)
  have hlow : d ≤ (cut H {x} (C \ {x})).card := by
    simpa only [Finset.card_singleton, Nat.cast_one, mul_one, Nat.cast_le] using hcut
  rw [cut_swap] at hlow
  have hup := cut_le_neighbors H (Finset.disjoint_sdiff (s := {x}) (t := C)).symm
  simp only [Finset.sum_singleton] at hup
  exact hlow.trans (hup.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)))

open scoped Classical in
/-- Nonqualifying vertices receive at most `s^875` edges apiece; every
qualifying vertex receives at most `|Z|`. -/
private theorem cut_upper (H : Finset (Sym2 V)) (C Z : Finset V) (s : ℕ) :
    (cut H Z (C \ Z)).card ≤ (C \ Z).card * s^875 + (added H C Z s).card * Z.card := by
  classical
  let R := C \ Z
  let Q := added H C Z s
  let f (w : V) := (earlier H Z w).card
  have hQ : Q ⊆ R := Finset.filter_subset ..
  have hnon (w : V) (hw : w ∈ R \ Q) : f w ≤ s^875 := by
    obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hw
    exact le_of_not_ge fun h ↦ hn (Finset.mem_filter.mpr ⟨hr, h⟩)
  calc
    _ ≤ ∑ w ∈ R, f w := cut_le_neighbors H Finset.disjoint_sdiff
    _ = (∑ w ∈ R \ Q, f w) + ∑ w ∈ Q, f w := (Finset.sum_sdiff hQ).symm
    _ ≤ (R \ Q).card * s^875 + Q.card * Z.card :=
      add_le_add ((R \ Q).sum_le_card_nsmul _ _ hnon)
        (Q.sum_le_card_nsmul _ _ (fun _ _ ↦ Finset.card_filter_le ..))
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)) _

end Cut

/-- A factor strictly smaller than the scale can be absorbed by one power. -/
theorem mul_pow_lt {s a b m : ℕ} (hs : 1 ≤ s) (hm : m < s) (hab : a < b) :
    m * s^a < s^b := by
  calc
    m * s^a < s * s^a := Nat.mul_lt_mul_of_pos_right hm (pow_pos (by omega) _)
    _ = s^(a+1) := (pow_succ' _ _).symm
    _ ≤ s^b := Nat.pow_le_pow_right (by omega) hab

section Growth

variable {H : Finset (Sym2 V)} {C Z : Finset V} {s : ℕ}

open scoped Classical in
/-- A step finishes the core or adds at least `s^878` vertices. -/
private theorem growth (hs : 10 ≤ s) (hN : C.card ≤ s^1001) (hC : 2 ≤ C.card)
    (h : expands H C (s^940 : ℕ)) (hZ : Z ⊆ C) (hstart : s^940 ≤ Z.card) :
    Z ∪ added H C Z s = C ∨ s^878 ≤ (added H C Z s).card := by
  classical
  let R := C \ Z
  let Q := added H C Z s
  by_cases hsmall : 2 * R.card < s^940
  · left
    suffices hQR : Q = R by
      change Z ∪ Q = C
      rw [hQR, Finset.union_sdiff_of_subset hZ]
    apply Finset.Subset.antisymm (Finset.filter_subset ..)
    intro w hw
    apply Finset.mem_filter.mpr
    refine ⟨hw, ?_⟩
    have hdeg := min_degree h hC (Finset.mem_sdiff.mp hw).1
    have hsub : earlier H C w ⊆ earlier H Z w ∪ R := by
      intro v hv
      obtain ⟨hvC, he⟩ := Finset.mem_filter.mp hv
      by_cases hvZ : v ∈ Z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvZ, he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvC,hvZ⟩)
    have hcnt := hdeg.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le ..))
    have hslack : 2 * s^875 < s^940 := mul_pow_lt (by omega) (by omega) (by decide)
    omega
  · right
    have hmin : s^940 ≤ 2 * min Z.card R.card := by omega
    have hlow : s^1880 ≤ 2 * (cut H Z R).card := calc
      _ = s^940 * s^940 := pow_add s 940 940
      _ ≤ s^940 * (2 * min Z.card R.card) := Nat.mul_le_mul_left _ hmin
      _ = 2 * (s^940 * min Z.card R.card) := mul_left_comm ..
      _ ≤ _ := Nat.mul_le_mul_left _ (cut_lower h hZ)
    have hr : R.card ≤ s^1001 := (Finset.card_le_card (Finset.sdiff_subset : R ⊆ C)).trans hN
    have hz := (Finset.card_le_card hZ).trans hN
    change s^878 ≤ Q.card
    by_contra! hlt
    have hpow : s^875 ≤ s^878 := Nat.pow_le_pow_right (by omega) (by decide)
    have hu : (cut H Z R).card ≤ s^1879 + s^1879 := calc
      _ ≤ R.card * s^875 + Q.card * Z.card := cut_upper H C Z s
      _ ≤ s^1001 * s^878 + s^878 * s^1001 := add_le_add (Nat.mul_le_mul hr hpow) (Nat.mul_le_mul hlt.le hz)
      _ = _ := congrArg₂ (· + ·) (pow_add s 1001 878).symm (pow_add s 878 1001).symm
    have hslack : 4 * s^1879 < s^1880 := mul_pow_lt (by omega) (by omega) (by decide)
    omega

theorem layer_sub {x : V} (hx : x ∈ C) (k : ℕ) : layer H C s x k ⊆ C := by
  classical
  induction k with
  | zero => exact Finset.insert_subset hx (Finset.filter_subset ..)
  | succ k ih => exact Finset.union_subset ih ((Finset.filter_subset ..).trans Finset.sdiff_subset)

private theorem layer_large (hC : 2 ≤ C.card) (h : expands H C (s^940 : ℕ)) {x : V} (hx : x ∈ C)
    (k : ℕ) : s^940 ≤ (layer H C s x k).card := by
  classical
  induction k with
  | zero => exact (min_degree h hC hx).trans (Finset.card_le_card (Finset.subset_insert ..))
  | succ k ih => exact ih.trans (Finset.card_le_card Finset.subset_union_left)

/-- The number of steps is bounded independently of the labeling. -/
theorem layer_exhaust (hs : 10 ≤ s) (hN : C.card ≤ s^1001) (hC : 2 ≤ C.card)
    (h : expands H C (s^940 : ℕ)) {x : V} (hx : x ∈ C) : layer H C s x (s^125) = C := by
  classical
  let L := layer H C s x
  have hprogress (k : ℕ) : L k = C ∨ k * s^878 ≤ (L k).card := by
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      have hsub := layer_sub (H := H) (s := s) hx k
      rcases ih with heq | hcnt
      · left
        exact Finset.Subset.antisymm (layer_sub hx _) (heq ▸ (Finset.subset_union_left : L k ⊆ L (k+1)))
      rcases growth hs hN hC h hsub (layer_large hC h hx k) with hf | hg
      · exact Or.inl hf
      · right
        change (k + 1) * s^878 ≤ (L k ∪ added H C (L k) s).card
        have hd : Disjoint (L k) (added H C (L k) s) :=
          Finset.disjoint_sdiff.mono_right (Finset.filter_subset ..)
        rw [Finset.card_union_of_disjoint hd, Nat.succ_mul]
        exact Nat.add_le_add hcnt hg
  rcases hprogress (s^125) with heq | hcnt
  · exact heq
  · have hbound := hcnt.trans ((Finset.card_le_card (layer_sub hx _)).trans hN)
    rw [← pow_add] at hbound
    have hlt : s^1001 < s^(125+878) := Nat.pow_lt_pow_right (by omega) (by decide)
    omega

end Growth
end
end EG184.Routing.RouterConstruction
