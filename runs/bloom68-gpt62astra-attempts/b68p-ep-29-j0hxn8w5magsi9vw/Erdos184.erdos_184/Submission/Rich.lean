import Mathlib

/-!
# Finding and preserving expanding vertex sets

A set maximizing a dyadically penalized internal density expands across every cut.
The rich-order lemma extends this property to sets built up by adding vertices with
many earlier neighbours. The cut-retention lemma accounts for edges used by routes.
-/

namespace EG184Rich

open Finset
open scoped BigOperators

/-- The `k` least elements of `S`: existential interface without a sorting API. -/
theorem initial_segment {V : Type*} [LinearOrder V] (S : Finset V) (k : ℕ) (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ ∀ x ∈ T, ∀ y ∈ S, y < x → y ∈ T := by
  classical
  induction k with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    obtain ⟨T, hTS, hT, hinit⟩ := ih (by omega)
    have hne : (S \ T).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hTS, hT]; omega
    let x := (S \ T).min' hne
    have hx : x ∈ S \ T := min'_mem _ _
    have hxT := (mem_sdiff.mp hx).2
    refine ⟨insert x T, insert_subset ((mem_sdiff.mp hx).1) hTS, by simp [hxT, hT], ?_⟩
    intro v hv y hy hylt
    rcases mem_insert.mp hv with rfl | hv
    · apply mem_insert_of_mem
      by_contra hyT
      have := min'_le (S \ T) y (mem_sdiff.mpr ⟨hy,hyT⟩)
      exact (not_le_of_gt hylt) this
    · exact mem_insert_of_mem (hinit v hv y hy hylt)

open scoped Classical in
/-- Left-to-right crossing count, evaluated only on disjoint shores for cuts. -/
noncomputable def cut {V : Type*} (G : SimpleGraph V) (X Y : Finset V) : ℕ :=
  ∑ x ∈ X, (Y.filter (G.Adj x)).card

lemma cut_comm {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    cut G X Y = cut G Y X := by
  classical
  have key (S T : Finset V) : cut G S T = ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then (1:ℕ) else 0 := by
    unfold cut
    apply sum_congr rfl
    intro x _
    simp
  rw [key X Y, key Y X, sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [G.adj_comm]

section Score
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

lemma cut_union_left (X Y Z : Finset V) (h : Disjoint X Y) :
    cut G (X ∪ Y) Z = cut G X Z + cut G Y Z := by
  classical
  exact sum_union h

lemma cut_union_right (X Y Z : Finset V) (h : Disjoint X Y) :
    cut G Z (X ∪ Y) = cut G Z X + cut G Z Y := by
  rw [cut_comm G Z, cut_union_left G _ _ _ h, cut_comm G X, cut_comm G Y]

/-- The number of internal (unoriented) edges, as a rational. -/
noncomputable def mass (S : Finset V) : ℚ := (cut G S S : ℚ) / 2

lemma mass_union (Y Z : Finset V) (h : Disjoint Y Z) :
    mass G (Y ∪ Z) = mass G Y + mass G Z + (cut G Y Z : ℚ) := by
  unfold mass
  rw [cut_union_left G _ _ _ h, cut_union_right G _ _ _ h, cut_union_right G _ _ _ h, cut_comm G Z Y]
  push_cast; ring

noncomputable def score (u : ℚ) (X : Finset V) : ℚ :=
  mass G X / X.card - u * X.card.log2

omit [DecidableEq V] in
lemma score_mul_card (u : ℚ) (X : Finset V) (h : X.Nonempty) :
    score G u X * X.card = mass G X - u * X.card.log2 * X.card := by
  unfold score
  rw [sub_mul, div_mul_cancel₀ _ (by exact_mod_cast (card_pos.mpr h).ne')]

/-- Any bipartition of a maximizing set satisfies the smaller-shore bound. -/
theorem score_cut (u : ℚ) (hu : 0 ≤ u) (Y Z : Finset V) (hy : Y.Nonempty) (hz : Z.Nonempty)
    (hd : Disjoint Y Z) (hsmall : Y.card ≤ Z.card)
    (hY : score G u Y ≤ score G u (Y ∪ Z)) (hZ : score G u Z ≤ score G u (Y ∪ Z)) :
    u * Y.card ≤ (cut G Y Z : ℚ) := by
  have hc := card_union_of_disjoint hd
  have hcast : ((Y ∪ Z).card : ℚ) = (Y.card : ℚ) + Z.card := by exact_mod_cast hc
  have h : score G u Y * Y.card + score G u Z * Z.card ≤ score G u (Y ∪ Z) * (Y ∪ Z).card := by
    rw [hcast, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg _))
  rw [score_mul_card G u _ hy, score_mul_card G u _ hz, score_mul_card G u _ (hy.mono subset_union_left),
    mass_union G _ _ hd, hcast] at h
  have mono {a b : ℕ} (hh : a ≤ b) : a.log2 ≤ b.log2 := by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) hh)
  have h1 : Y.card.log2 + 1 ≤ (Y ∪ Z).card.log2 := by
    rw [← Nat.log2_two_mul (card_pos.mpr hy).ne']
    apply mono; omega
  have h2 : Z.card.log2 ≤ (Y ∪ Z).card.log2 := mono (by omega)
  have h1' : (Y.card.log2 : ℚ) + 1 ≤ ((Y ∪ Z).card.log2 : ℚ) := by exact_mod_cast h1
  have h2' : (Z.card.log2 : ℚ) ≤ ((Y ∪ Z).card.log2 : ℚ) := by exact_mod_cast h2
  nlinarith only [h, mul_le_mul_of_nonneg_left h1' (mul_nonneg hu (Nat.cast_nonneg Y.card)),
    mul_le_mul_of_nonneg_left h2' (mul_nonneg hu (Nat.cast_nonneg Z.card))]

/-- A single maximum gives a seed of at least the initial penalized density,
with cut expansion `u`. Cuts are listed with the smaller side first. -/
theorem exists_scored_seed (u : ℚ) (hu : 0 ≤ u) (B : Finset V) (hB : B.Nonempty) :
    ∃ A ⊆ B, A.Nonempty ∧ score G u B ≤ score G u A ∧
      ∀ Y Z : Finset V, Y.Nonempty → Z.Nonempty → Disjoint Y Z → Y ∪ Z = A → Y.card ≤ Z.card →
        u * Y.card ≤ (cut G Y Z : ℚ) := by
  classical
  let F := B.powerset.filter Finset.Nonempty
  have hmem (X : Finset V) : X ∈ F ↔ X ⊆ B ∧ X.Nonempty := by simp [F]
  have hBF := (hmem B).mpr ⟨by rfl, hB⟩
  obtain ⟨A,hAF,hmax⟩ := exists_max_image F (score G u) ⟨B,hBF⟩
  obtain ⟨hAB,hA⟩ := (hmem A).mp hAF
  refine ⟨A,hAB,hA,hmax B hBF,?_⟩
  intro Y Z hy hz hd hYZ hs
  subst A
  exact score_cut G u hu Y Z hy hz hd hs
    (hmax Y ((hmem Y).mpr ⟨subset_union_left.trans hAB,hy⟩))
    (hmax Z ((hmem Z).mpr ⟨subset_union_right.trans hAB,hz⟩))

end Score

section
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (A : Finset V) (d : ℕ)

open scoped Classical in
/-- On the shore with fewer seed vertices the prefix method bounds the cut
regardless of which shore has fewer total vertices. -/
theorem rich_side (X : Finset V)
    (hseed : d * (X ∩ A).card ≤ cut G (X ∩ A) (A \ X))
    (hrich : ∀ x ∉ A, 2*d ≤ (univ.filter fun y => y < x ∧ G.Adj x y).card) :
    d * min X.card d ≤ cut G X Xᶜ := by
  classical
  obtain ⟨T,hTX,hT,hinit⟩ := initial_segment X (min X.card d) (min_le_left _ _)
  have hsmall : T.card ≤ d := hT ▸ min_le_right _ _
  have hlow (x) (hx : x ∈ T \ A) : d ≤ (Xᶜ.filter (G.Adj x)).card := by
    let P := univ.filter fun y => y < x ∧ G.Adj x y
    have hPX : P ∩ X ⊆ T := by
      intro y hy
      exact hinit x (mem_sdiff.mp hx).1 y (mem_inter.mp hy).2
        ((mem_filter.mp (mem_inter.mp hy).1).2.1)
    have hPY : P \ X ⊆ Xᶜ.filter (G.Adj x) := by
      intro y hy
      exact mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp hy).2, (mem_filter.mp (mem_sdiff.mp hy).1).2.2⟩
    have hp : 2*d ≤ P.card := hrich x (mem_sdiff.mp hx).2
    have := card_sdiff_add_card_inter P X
    have := (card_le_card hPX).trans hsmall
    have := card_le_card hPY
    omega
  have hnew : d * (T \ A).card ≤ cut G (X \ A) Xᶜ := calc
    _ = ∑ _x ∈ T \ A, d := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ T \ A, (Xᶜ.filter (G.Adj x)).card := sum_le_sum hlow
    _ ≤ _ := sum_le_sum_of_subset (fun _ hv => mem_sdiff.mpr ⟨hTX (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩)
  have hold : d * (T ∩ A).card ≤ cut G (X ∩ A) Xᶜ := calc
    _ ≤ d * (X ∩ A).card := Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter hTX (by rfl)))
    _ ≤ _ := hseed.trans (sum_le_sum fun x _ => card_le_card fun y hy =>
      mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp (mem_filter.mp hy).1).2, (mem_filter.mp hy).2⟩)
  calc
    d * min X.card d = d * (T \ A).card + d * (T ∩ A).card := by
      rw [← Nat.mul_add, card_sdiff_add_card_inter, hT]
    _ ≤ _ := Nat.add_le_add hnew hold
    _ = cut G X Xᶜ := by
      unfold cut
      rw [← sum_union (disjoint_sdiff_inter X A), sdiff_union_inter]

/-- `d * min(z,d)` in a domain of size `n` gives expansion `d²/n`.
The integer output is scaled to avoid division, rounding and small-order exceptions. -/
lemma scale_cut {z e n d : ℕ} (hz : z ≤ n) (hd : d ≤ n) (he : d * min z d ≤ e) :
    d^2 * z ≤ n * e := by
  apply le_trans _ (Nat.mul_le_mul_left n he)
  rcases le_total z d with h | h
  · rw [min_eq_left h]; calc
      d^2 * z = d * (d*z) := by ring
      _ ≤ _ := Nat.mul_le_mul_right (d*z) hd
  · rw [min_eq_right h]; calc
      d^2 * z = z * (d*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_right (d*d) hz

open scoped Classical in
/-- Main rich-order lemma. A finite linear order witnesses the predecessor order.
Enlargements of richness `2d` of a `d`-expanding seed expand at `d² / |V|`.
`hseed` is stated in ambient-shore form and only counts edges internal to the seed. -/
theorem rich_order_cut (hd : d ≤ Fintype.card V)
    (hseed : ∀ X : Finset V, d * min (X ∩ A).card (A \ X).card ≤ cut G (X ∩ A) (A \ X))
    (hrich : ∀ x ∉ A, 2*d ≤ (univ.filter fun y => y < x ∧ G.Adj x y).card)
    (X : Finset V) :
    d^2 * min X.card Xᶜ.card ≤ Fintype.card V * cut G X Xᶜ := by
  classical
  have orient (S : Finset V) (h : (S ∩ A).card ≤ (A \ S).card) :
      d^2 * S.card ≤ Fintype.card V * cut G S Sᶜ := by
    have hs := hseed S
    rw [min_eq_left h] at hs
    exact scale_cut (card_le_univ S) hd (rich_side G A d S hs hrich)
  rcases le_total (X ∩ A).card (A \ X).card with h | h
  · exact (Nat.mul_le_mul_left _ (min_le_left ..)).trans (orient X h)
  · have h₁ : Xᶜ ∩ A = A \ X := by ext v; simp [and_comm]
    have h₂ : A \ Xᶜ = X ∩ A := by ext v; simp [and_comm]
    have h' := orient Xᶜ (by simpa only [h₁,h₂] using h)
    rw [compl_compl, cut_comm] at h'
    exact (Nat.mul_le_mul_left _ (min_le_right ..)).trans h'

end

section Retain
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma cut_mono (G : SimpleGraph V) {X X' Y Y' : Finset V} (hx : X ⊆ X') (hy : Y ⊆ Y') :
    cut G X Y ≤ cut G X' Y' := by
  classical
  calc cut G X Y ≤ cut G X Y' := sum_le_sum (fun x _ => card_le_card (filter_subset_filter _ hy))
       _ ≤ _ := sum_le_sum_of_subset hx

omit [Fintype V] in
lemma cut_sdiff_add (G R : SimpleGraph V) (hle : R ≤ G) (X Y : Finset V) :
    cut (G \ R) X Y + cut R X Y = cut G X Y := by
  classical
  unfold cut
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  let : DecidablePred ((G \ R).Adj x) := fun _ => Classical.propDecidable _
  have hset : Y.filter ((G \ R).Adj x) = Y.filter (G.Adj x) \ Y.filter (R.Adj x) := by
    ext y; simp [SimpleGraph.sdiff_adj]; tauto
  calc _ = (Y.filter (G.Adj x) \ Y.filter (R.Adj x)).card + (Y.filter (R.Adj x)).card :=
        congrArg (fun U : Finset V => U.card + (Y.filter (R.Adj x)).card) hset
       _ = _ := card_sdiff_add_card_eq_card (fun y hy =>
          mem_filter.mpr ⟨(mem_filter.mp hy).1, hle (mem_filter.mp hy).2⟩)

open scoped Classical in
/-- A router supported on A, used at degree ≤d, erodes a cut of the larger
host by at most an eighth if the *inner* cut expands at 8d. -/
theorem cut_retention (G R : SimpleGraph V) (hle : R ≤ G) (A X Y : Finset V) (d : ℕ)
    (hsupp : ∀ {x y}, R.Adj x y → x ∈ A)
    (hdeg : ∀ x, (univ.filter (R.Adj x)).card ≤ d)
    (hinner : 8*d * min (X ∩ A).card (Y ∩ A).card ≤ cut G (X ∩ A) (Y ∩ A)) :
    7 * cut G X Y ≤ 8 * cut (G \ R) X Y := by
  classical
  have bound (S T : Finset V) : cut R S T ≤ d * (S ∩ A).card := by
    have hz : cut R (S ∩ A) T = cut R S T := by
      apply sum_subset inter_subset_left
      intro x hx hxa
      have he : T.filter (R.Adj x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hxa (mem_inter.mpr ⟨hx,hsupp (mem_filter.mp hy).2⟩)
      rw [he, card_empty]
    rw [← hz]
    calc cut R (S ∩ A) T ≤ ∑ _x ∈ S ∩ A, d := sum_le_sum fun x _ =>
          (card_le_card (filter_subset_filter _ (subset_univ T))).trans (hdeg x)
         _ = _ := by simp [Nat.mul_comm]
  have hp : cut R X Y ≤ d * min (X ∩ A).card (Y ∩ A).card := by
    rcases le_total (X ∩ A).card (Y ∩ A).card with h|h
    · rw [min_eq_left h]; exact bound X Y
    · rw [min_eq_right h, cut_comm R]; exact bound Y X
  have h₁ := Nat.mul_le_mul_left 8 hp
  rw [← Nat.mul_assoc] at h₁
  have h₂ := h₁.trans (hinner.trans (cut_mono G inter_subset_left inter_subset_left))
  have h₃ := cut_sdiff_add G R hle X Y
  omega

end Retain

end EG184Rich
