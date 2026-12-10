import Submission.PathCountingLight

/-! Finite counts for long paths and for extensions of a specified short segment. -/

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

namespace OrderedPath

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

@[simp] theorem init_extend {j : ℕ} (p : OrderedPath G j) (v : V)
    (hadj : G.Adj p.last v) (hv : v ∉ p.support) : (p.extend v hadj hv).init = p := by
  ext i
  simp

@[simp] theorem reverse_reverse {j : ℕ} (p : OrderedPath G j) : p.reverse.reverse = p := by
  ext i
  simp

theorem reverse_injective {j : ℕ} : Function.Injective (reverse (G := G) (j := j)) := by
  intro p q hh
  have := congrArg reverse hh
  simpa using this

theorem segment_segment {L : ℕ} (p : OrderedPath G L) (a j : ℕ) (h : a + j ≤ L)
    (b m : ℕ) (hm : b + m ≤ j) :
    (p.segment a j h).segment b m hm = p.segment (a + b) m (by omega) := by
  ext i
  apply congrArg p
  apply Fin.ext
  simp [segment, Nat.add_assoc]

/-- Three consecutive, overlapping-at-endpoints segments determine a path. -/
theorem three_segments_injective (L a j : ℕ) (h : a + j ≤ L) :
    Function.Injective (fun p : OrderedPath G L =>
      (p.segment 0 a (by omega), p.segment a j h,
        p.segment (a + j) (L - (a + j)) (by omega))) := by
  intro p q hh
  apply ext
  intro i
  by_cases hi : i.val ≤ a
  · have he := congrArg (fun r : OrderedPath G a => r ⟨i.val, by omega⟩)
      (congrArg Prod.fst hh)
    simpa [segment] using he
  · by_cases hi' : i.val ≤ a + j
    · have he := congrArg (fun r : OrderedPath G j => r ⟨i.val - a, by omega⟩)
        (congrArg (fun t => t.2.1) hh)
      have hv : a + (i.val - a) = i.val := by omega
      simpa [segment, hv] using he
    · have he := congrArg (fun r : OrderedPath G (L - (a + j)) =>
        r ⟨i.val - (a + j), by omega⟩) (congrArg (fun t => t.2.2) hh)
      have hv : a + j + (i.val - (a + j)) = i.val := by omega
      simpa [segment, hv] using he

end OrderedPath

/-- Greedy extension lower bound, with an arbitrary fixed path-length budget.
It also holds when `d < L`, in which case the right lower bound is trivial. -/
theorem card_orderedPaths_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d L : ℕ)
    (hmin : ∀ v, d ≤ G.degree v) :
    Fintype.card V * (d - L) ^ L ≤ Fintype.card (OrderedPath G L) := by
  classical
  have haux (j : ℕ) (hj : j ≤ L) :
      Fintype.card V * (d - L) ^ j ≤ Fintype.card (OrderedPath G j) := by
    induction j with
    | zero =>
      simp only [pow_zero, mul_one]
      let f : V → OrderedPath G 0 := fun v =>
        ⟨fun _ => v, (fun i j _ => by apply Fin.ext; omega), fun i => Fin.elim0 i⟩
      apply Fintype.card_le_of_injective f
      intro v w hh
      exact congrArg (fun p => p.first) hh
    | succ j ih =>
      have hfib (p : OrderedPath G j) : d - L ≤
          ((univ : Finset (OrderedPath G (j + 1))).filter (fun q => q.init = p)).card := by
        let N := G.neighborFinset p.last \ p.support
        have hN : d - L ≤ N.card := by
          have hd := hmin p.last
          have hi : (p.support ∩ G.neighborFinset p.last).card ≤ p.support.card :=
            card_le_card inter_subset_left
          have hs := p.card_support
          dsimp only [N]
          rw [Finset.card_sdiff]
          rw [SimpleGraph.card_neighborFinset_eq_degree] at *
          omega
        have hn (v : N) : G.Adj p.last v.val :=
          (G.mem_neighborFinset p.last v.val).mp (mem_sdiff.mp v.property).1
        have hf (v : N) : v.val ∉ p.support := (mem_sdiff.mp v.property).2
        have hcard : N.attach.card ≤
            ((univ : Finset (OrderedPath G (j + 1))).filter (fun q => q.init = p)).card := by
          apply Finset.card_le_card_of_injOn (fun v : N => p.extend v.val (hn v) (hf v))
          · intro v _
            simp
          · intro v hv w hw hh
            apply Subtype.ext
            have he := congrArg OrderedPath.last hh
            simpa using he
        exact hN.trans (by simpa using hcard)
      have ht := card_restrict_ge_mul_of_fibres
        (univ : Finset (OrderedPath G (j + 1))) (univ : Finset (OrderedPath G j))
        OrderedPath.init (d - L) (fun p _ => hfib p)
      simp only [mem_univ, filter_true, card_univ] at ht
      calc
        Fintype.card V * (d - L) ^ (j + 1) = (Fintype.card V * (d - L) ^ j) * (d - L) := by
          rw [pow_succ, mul_assoc]
        _ ≤ Fintype.card (OrderedPath G j) * (d - L) := Nat.mul_le_mul_right _ (ih (by omega))
        _ ≤ Fintype.card (OrderedPath G (j + 1)) := ht
  exact haux L le_rfl

/-- A specified segment of length `j`, in a specified position, extends to at
most `Δ^(L-j)` long paths. Extensions on the two sides are counted separately. -/
theorem segment_extension_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (L a j : ℕ) (h : a + j ≤ L) (q : OrderedPath G j) :
    ((univ : Finset (OrderedPath G L)).filter (fun p => p.segment a j h = q)).card ≤ Δ ^ (L - j) := by
  classical
  let X := pathsFrom G a {q.first}
  let Y := pathsFrom G (L - (a + j)) {q.last}
  have hc : ((univ : Finset (OrderedPath G L)).filter (fun p => p.segment a j h = q)).card ≤
      (X ×ˢ Y).card := by
    apply Finset.card_le_card_of_injOn (fun p =>
      ((p.segment 0 a (by omega)).reverse, p.segment (a + j) (L - (a + j)) (by omega)))
    · intro p hp
      have hpq := (mem_filter.mp hp).2
      apply mem_product.mpr
      constructor
      · change (p.segment 0 a (by omega)).reverse ∈ pathsFrom G a {q.first}
        simp only [mem_pathsFrom, mem_singleton, OrderedPath.first_reverse]
        have hh := congrArg OrderedPath.first hpq
        simpa [OrderedPath.first, OrderedPath.last, OrderedPath.segment] using hh
      · change p.segment (a + j) (L - (a + j)) (by omega) ∈
          pathsFrom G (L - (a + j)) {q.last}
        simp only [mem_pathsFrom, mem_singleton]
        have hh := congrArg OrderedPath.last hpq
        simpa [OrderedPath.first, OrderedPath.last, OrderedPath.segment] using hh
    · intro p hp p' hp' hh
      have hl : p.segment 0 a (by omega) = p'.segment 0 a (by omega) :=
        OrderedPath.reverse_injective (congrArg Prod.fst hh)
      have hr : p.segment (a + j) (L - (a + j)) (by omega) =
          p'.segment (a + j) (L - (a + j)) (by omega) := congrArg Prod.snd hh
      apply OrderedPath.three_segments_injective L a j h
      exact Prod.ext hl (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) hr)
  have hX : X.card ≤ Δ ^ a := by simpa [X] using card_pathsFrom_le G Δ hΔ a {q.first}
  have hY : Y.card ≤ Δ ^ (L - (a + j)) := by
    simpa [Y] using card_pathsFrom_le G Δ hΔ (L - (a + j)) {q.last}
  calc
    _ ≤ X.card * Y.card := hc.trans_eq (card_product X Y)
    _ ≤ Δ ^ a * Δ ^ (L - (a + j)) := Nat.mul_le_mul hX hY
    _ = Δ ^ (L - j) := by rw [← pow_add]; congr 1; omega

/-- Union bound over an arbitrary short-path family in one fixed position. -/
theorem segment_family_extension_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (L a j : ℕ) (h : a + j ≤ L) (Q : Finset (OrderedPath G j)) :
    ((univ : Finset (OrderedPath G L)).filter (fun p => p.segment a j h ∈ Q)).card ≤
      Q.card * Δ ^ (L - j) := by
  classical
  apply card_le_mul_of_fibres _ Q (fun p => p.segment a j h) (Δ ^ (L - j))
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro q hq
    apply le_trans (Finset.card_le_card ?_) (segment_extension_bound G Δ hΔ L a j h q)
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩

/-- Contamination in a specified length/position slot. Invalid slots are empty. -/
noncomputable def badAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (k L : ℕ) (i : Fin (k + 1) × Fin (L + 1)) :
    Finset (OrderedPath G L) :=
  if h : 2 ≤ i.1.val ∧ i.2.val + i.1.val ≤ L then
    univ.filter (fun p => p.segment i.2.val i.1.val h.2 ∈
      heavyPaths (admissiblePaths G f i.1.val) (f i.1.val)) else ∅

noncomputable def contaminatedPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (k L : ℕ) : Finset (OrderedPath G L) :=
  univ.biUnion (badAt G f k L)

noncomputable def cleanPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (k L : ℕ) : Finset (OrderedPath G L) :=
  univ \ contaminatedPaths G f k L

/-- Summing all extension bounds costs only the number of length/position slots. -/
theorem contaminated_card_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → ℕ) (k L t Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ)
    (htail : ∀ j, 2 ≤ j → j ≤ k →
      t * (heavyPaths (admissiblePaths G f j) (f j)).card ≤ Fintype.card V * Δ ^ j) :
    t * (contaminatedPaths G f k L).card ≤
      (k + 1) * (L + 1) * (Fintype.card V * Δ ^ L) := by
  classical
  have hi (i : Fin (k + 1) × Fin (L + 1)) :
      t * (badAt G f k L i).card ≤ Fintype.card V * Δ ^ L := by
    by_cases h : 2 ≤ i.1.val ∧ i.2.val + i.1.val ≤ L
    · rw [badAt, dif_pos h]
      calc
        _ ≤ t * ((heavyPaths (admissiblePaths G f i.1.val) (f i.1.val)).card * Δ ^ (L - i.1.val)) :=
          Nat.mul_le_mul_left _ (segment_family_extension_bound G Δ hΔ L i.2.val i.1.val h.2 _)
        _ = (t * (heavyPaths (admissiblePaths G f i.1.val) (f i.1.val)).card) * Δ ^ (L - i.1.val) := by ring
        _ ≤ (Fintype.card V * Δ ^ i.1.val) * Δ ^ (L - i.1.val) :=
          Nat.mul_le_mul_right _ (htail i.1.val h.1 (by omega))
        _ = Fintype.card V * Δ ^ L := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : i.1.val ≤ L)]
    · simp [badAt, h]
  calc
    t * (contaminatedPaths G f k L).card ≤ t * ∑ i, (badAt G f k L i).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i, t * (badAt G f k L i).card := Finset.mul_sum ..
    _ ≤ ∑ _i : Fin (k + 1) × Fin (L + 1), Fintype.card V * Δ ^ L :=
      Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp

/-- Every short subpath of a clean path is light: otherwise a shortest nonlight
subpath would be admissible and heavy. -/
theorem clean_segment_light {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (k L : ℕ) (p : OrderedPath G L)
    (hp : p ∈ cleanPaths G f k L) (a j : ℕ) (hj : j ≤ k) (h : a + j ≤ L) :
    p.segment a j h ∈ lightPaths G f j := by
  classical
  have hnot : p ∉ contaminatedPaths G f k L := (mem_sdiff.mp hp).2
  have hn (a j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) (h : a + j ≤ L) :
      p.segment a j h ∉ heavyPaths (admissiblePaths G f j) (f j) := by
    intro hh
    apply hnot
    apply mem_biUnion.mpr
    refine ⟨(⟨j, by omega⟩, ⟨a, by omega⟩), mem_univ _, ?_⟩
    simp only [badAt, dif_pos (show 2 ≤ j ∧ a + j ≤ L from ⟨hj, h⟩),
      mem_filter, mem_univ, true_and]
    exact hh
  have haux (j : ℕ) : ∀ a, j ≤ k → ∀ h : a + j ≤ L, p.segment a j h ∈ lightPaths G f j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro a hjk h
      by_cases hj₁ : j ≤ 1
      · simp [lightPaths_small G f j hj₁]
      · have hadm : p.segment a j h ∈ admissiblePaths G f j := by
          simp only [admissiblePaths, mem_filter, mem_univ, true_and]
          intro b m hm hmj hb
          simpa only [OrderedPath.segment_segment] using ih m hmj (a + b) (by omega) (by omega)
        exact (admissible_light_or_heavy G f j _ hadm).resolve_right (hn a j (by omega) hjk h)
  exact haux j a hj h

/-- Endpoint fibres of all short segments in a long-path family. -/
def ShortSegmentBound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {L : ℕ} (P : Finset (OrderedPath G L)) (k M : ℕ) : Prop :=
  ∀ a j (h : a + j ≤ L), 0 < j → j ≤ k → ∀ x y,
    ((P.image (fun p => p.segment a j h)).filter (fun q => q.first = x ∧ q.last = y)).card ≤ M

theorem ShortSegmentBound.mono {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L k M : ℕ} {P Q : Finset (OrderedPath G L)}
    (hP : ShortSegmentBound G P k M) (hQP : Q ⊆ P) : ShortSegmentBound G Q k M := by
  intro a j h hj hjk x y
  apply le_trans (Finset.card_le_card ?_) (hP a j h hj hjk x y)
  exact Finset.filter_subset_filter _ (Finset.image_subset_image hQP)

theorem clean_shortSegmentBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (hf : Monotone f) (hfpos : ∀ j, 0 < f j)
    (k L : ℕ) : ShortSegmentBound G (cleanPaths G f k L) k (f k) := by
  intro a j h hj hjk x y
  apply le_trans (Finset.card_le_card ?_)
    ((light_endpoint_fibre_le G f j hj (hfpos j) x y).trans (hf hjk))
  apply Finset.filter_subset_filter
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  exact clean_segment_light G f k L p hp a j hjk h

/-- A positive proportion of the greedy long paths remain clean in an
almost-regular host. All factors are finite integers. -/
theorem many_clean_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → ℕ) (k L t d K : ℕ)
    (hK : 0 < K) (hd : 2 * L ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K * d)
    (ht : 2 ^ (L + 1) * ((k + 1) * (L + 1) * K ^ L) ≤ t)
    (htail : ∀ j, 2 ≤ j → j ≤ k →
      t * (heavyPaths (admissiblePaths G f j) (f j)).card ≤ Fintype.card V * (K * d) ^ j) :
    Fintype.card V * d ^ L ≤ 2 ^ (L + 1) * (cleanPaths G f k L).card := by
  classical
  let C := (k + 1) * (L + 1) * K ^ L
  have hC : 0 < C := by dsimp [C]; positivity
  have hbad := contaminated_card_bound G f k L t (K * d) hmax htail
  have hbad' : 2 ^ (L + 1) * (contaminatedPaths G f k L).card ≤ Fintype.card V * d ^ L := by
    apply Nat.le_of_mul_le_mul_left (c := C) _ hC
    calc
      C * (2 ^ (L + 1) * (contaminatedPaths G f k L).card) =
          (2 ^ (L + 1) * C) * (contaminatedPaths G f k L).card := by ring
      _ ≤ t * (contaminatedPaths G f k L).card := Nat.mul_le_mul_right _ ht
      _ ≤ (k + 1) * (L + 1) * (Fintype.card V * (K * d) ^ L) := hbad
      _ = C * (Fintype.card V * d ^ L) := by dsimp [C]; rw [mul_pow]; ring
  have hall : Fintype.card V * d ^ L ≤ 2 ^ L * Fintype.card (OrderedPath G L) := by
    calc
      Fintype.card V * d ^ L ≤ Fintype.card V * (2 * (d - L)) ^ L :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) L)
      _ = 2 ^ L * (Fintype.card V * (d - L) ^ L) := by rw [mul_pow]; ring
      _ ≤ 2 ^ L * Fintype.card (OrderedPath G L) :=
        Nat.mul_le_mul_left _ (card_orderedPaths_lower G d L hmin)
  have hsum : (cleanPaths G f k L).card + (contaminatedPaths G f k L).card =
      Fintype.card (OrderedPath G L) := by
    rw [cleanPaths, card_sdiff_of_subset (subset_univ _), card_univ]
    exact Nat.sub_add_cancel (Finset.card_le_univ _)
  rw [pow_succ] at hbad' ⊢
  rw [← hsum] at hall
  nlinarith only [hbad', hall]

end Turan.PathCounting
