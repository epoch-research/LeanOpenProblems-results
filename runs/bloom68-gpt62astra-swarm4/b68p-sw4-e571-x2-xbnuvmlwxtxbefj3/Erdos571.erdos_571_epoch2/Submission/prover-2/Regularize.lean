import FormalConjecturesUtil

/-!
# Almost-regular hosts suffice for upper bounds on extremal numbers

For a fixed `0 < y < 1`, a graph with positive edge count has an almost-regular
induced subgraph whose minimum degree divided by the `y`th power of its order
is at least a constant times the original edge count divided by the
`(1 + y)`th power of the original order. The regularity factor depends only on `y`.
No bipartiteness assumption is used.
-/

noncomputable section

namespace Erdos571.Regularize

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

variable {W : Type*}

/-- Among the `h`-subsets there is one which captures at least its proportionate
share of any real weight. Remove a vertex of minimum weight at each step. -/
private lemma select_weight (s : Finset W) (f : W → ℝ) (h : ℕ) (hh : h ≤ s.card) :
    ∃ t ⊆ s, t.card = h ∧ (h : ℝ) * (∑ v ∈ s, f v) ≤ s.card * ∑ v ∈ t, f v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_or_lt_of_le hh with he | hl
    · exact ⟨s, Subset.rfl, he.symm, by rw [he]⟩
    have hs := Finset.card_pos.mp (Nat.zero_le h |>.trans_lt hl)
    obtain ⟨v, hv, hmin⟩ := s.exists_min_image f hs
    have hc := Finset.card_erase_add_one hv
    obtain ⟨t, hts, htc, hsum⟩ := ih (s.erase v) (Finset.erase_ssubset hv) (by omega)
    have hts' : t ⊆ s := hts.trans (Finset.erase_subset _ _)
    have hlow : (h : ℝ) * f v ≤ ∑ w ∈ t, f w := by
      calc
        _ = ∑ _w ∈ t, f v := by simp [htc]
        _ ≤ _ := sum_le_sum fun w hw ↦ hmin w (hts' hw)
    have hadd := s.sum_erase_add f hv
    refine ⟨t, hts', htc, ?_⟩
    rw [← hadd, ← hc, Nat.cast_add, Nat.cast_one, mul_add, add_mul, one_mul]
    linarith only [hsum, hlow]

variable (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Number of neighbors in a specified vertex set, as a real weight. -/
private def into (s : Finset W) (v : W) : ℝ := ∑ w ∈ s, if G.Adj v w then 1 else 0

/-- Number of ordered adjacent pairs in two finite sets. -/
private def mass (s t : Finset W) : ℝ := ∑ v ∈ s, into G t v

private lemma into_nonneg (s : Finset W) (v : W) : 0 ≤ into G s v := by
  unfold into
  exact sum_nonneg fun _ _ ↦ by split <;> norm_num

private lemma mass_nonneg (s t : Finset W) : 0 ≤ mass G s t :=
  sum_nonneg fun v _ ↦ into_nonneg G t v

private lemma into_mono {s t : Finset W} (hst : s ⊆ t) (v : W) : into G s v ≤ into G t v := by
  unfold into
  exact sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ by split <;> norm_num

private lemma mass_comm (s t : Finset W) : mass G s t = mass G t s := by
  unfold mass into
  rw [sum_comm]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ if_congr (G.adj_comm w v) rfl rfl

private lemma mass_mono {s t a b : Finset W} (hsa : s ⊆ a) (htb : t ⊆ b) :
    mass G s t ≤ mass G a b := by
  exact (sum_le_sum fun v _ ↦ into_mono G htb v).trans
    (sum_le_sum_of_subset_of_nonneg hsa fun v _ _ ↦ into_nonneg G b v)

/-- Deleting `a` loses at most twice its incidences in the ordered edge count. -/
private lemma mass_delete {s a : Finset W} (has : a ⊆ s) :
    mass G s s ≤ mass G (s \ a) (s \ a) + 2 * mass G a s := by
  have splitMass (t : Finset W) : mass G (s \ a) t + mass G a t = mass G s t :=
    sum_sdiff has
  have h₁ := splitMass s
  have h₂ := splitMass (s \ a)
  rw [mass_comm G s (s \ a)] at h₂
  linarith [mass_mono G (Subset.rfl : a ⊆ a) (sdiff_subset : s \ a ⊆ s)]

private lemma into_eq_degree (s : Finset W) (v : s) :
    into G s v = ((G.induce (s : Set W)).degree v : ℝ) := by
  rw [degree_eq_sum_if_adj]
  unfold into
  exact (sum_coe_sort s (fun w : W ↦ if G.Adj v w then (1 : ℝ) else 0)).symm

private lemma mass_univ [Fintype W] :
    mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  have hi (v : W) : into G univ v = (G.degree v : ℝ) := (G.degree_eq_sum_if_adj v).symm
  simp_rw [mass, hi, ← Nat.cast_sum]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma card_pos_of_mass_pos {s : Finset W} (hs : 0 < mass G s s) : 0 < s.card := by
  by_contra! hc
  have := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
  simp [this, mass] at hs

/-- Select a maximizer of ordered edge count divided by `|s| * |s|^y`. -/
private lemma densest (s₀ : Finset W) (y : ℝ) (h₀ : 0 < mass G s₀ s₀) :
    ∃ s ⊆ s₀, 0 < s.card ∧ ∃ M : ℝ, 0 < M ∧
      mass G s s = M * (s.card * (s.card : ℝ) ^ y) ∧
      ∀ t ⊆ s₀, mass G t t ≤ M * (t.card * (t.card : ℝ) ^ y) := by
  let score (s : Finset W) := mass G s s / (s.card * (s.card : ℝ) ^ y)
  obtain ⟨s, hs, htop⟩ := s₀.powerset.exists_max_image score s₀.powerset_nonempty
  have hc₀ : 0 < (s₀.card : ℝ) := by exact_mod_cast card_pos_of_mass_pos G h₀
  have hpos : 0 < score s := lt_of_lt_of_le (show 0 < score s₀ by
    dsimp [score]; positivity) (htop s₀ (by simp))
  have hs' : s ≠ ∅ := by rintro rfl; simp [score, mass] at hpos
  have hc := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs')
  have hc' : 0 < (s.card : ℝ) := by exact_mod_cast hc
  refine ⟨s, mem_powerset.mp hs, hc, score s, hpos, ?_, ?_⟩
  · exact (div_eq_iff (by positivity : (s.card : ℝ) * (s.card : ℝ) ^ y ≠ 0)).mp rfl
  · intro t ht
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp [mass]
    have ht' : 0 < (t.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    exact (div_le_iff₀ (by positivity)).mp (htop t (mem_powerset.mpr ht))

/-- In a density maximizer, if `|a| q ≤ |s|` and `q^y ≥ 16`, then at most a
quarter of the total ordered incidences start in `a`. Sample `|a|` vertices
from *all* of `s` with weight given by degree into `a`. Their union with `a`
has size at most `2 |a|`, so maximality bounds its mass. -/
private lemma small_set_mass {s a : Finset W} (has : a ⊆ s) {M q y : ℝ}
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hy : 0 ≤ y) (hy' : y ≤ 1) (hqpow : 16 ≤ q ^ y)
    (hsize : (a.card : ℝ) * q ≤ s.card)
    (hmax : ∀ u ⊆ s, mass G u u ≤ M * (u.card * (u.card : ℝ) ^ y)) :
    4 * mass G a s ≤ M * (s.card * (s.card : ℝ) ^ y) := by
  rcases a.eq_empty_or_nonempty with rfl | ha
  · simp only [mass, sum_empty, mul_zero]
    positivity
  have hc : 0 < (a.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  obtain ⟨t, hts, ht, havg⟩ := select_weight s (into G a) a.card (card_le_card has)
  change (a.card : ℝ) * mass G s a ≤ s.card * mass G t a at havg
  rw [mass_comm G s a] at havg
  have hcard : ((a ∪ t).card : ℝ) ≤ 2 * a.card := by
    exact_mod_cast (card_union_le a t |>.trans_eq (by rw [ht, two_mul]))
  have hdbl : (2 : ℝ) ^ y ≤ 2 := by simpa using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hy'
  have hta : mass G t a ≤ M * ((2 * a.card) * ((2 : ℝ) * a.card ^ y)) := by
    calc
      _ ≤ mass G (a ∪ t) (a ∪ t) := mass_mono G subset_union_right subset_union_left
      _ ≤ _ := hmax _ (union_subset has hts)
      _ ≤ M * ((2 * a.card) * ((2 : ℝ) * a.card) ^ y) := by
        gcongr
      _ ≤ _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; gcongr
  have hbound : mass G a s ≤ 4 * s.card * M * (a.card : ℝ) ^ y := by
    apply (mul_le_mul_iff_right₀ hc).mp
    calc
      _ ≤ _ := havg
      _ ≤ (s.card : ℝ) * (M * ((2 * a.card) * ((2 : ℝ) * a.card ^ y))) := by gcongr
      _ = _ := by ring
  have hpow : 16 * (a.card : ℝ) ^ y ≤ (s.card : ℝ) ^ y := by
    calc
      _ ≤ (a.card : ℝ) ^ y * q ^ y := by rw [mul_comm]; gcongr
      _ = ((a.card : ℝ) * q) ^ y := (Real.mul_rpow (by positivity) hq).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hsize hy
  calc
    _ ≤ 4 * (4 * s.card * M * (a.card : ℝ) ^ y) := by gcongr
    _ = M * (s.card * (16 * (a.card : ℝ) ^ y)) := by ring
    _ ≤ _ := by gcongr

/-- Maximize a linear potential on subsets of `b`. This is the finite
low-degree stripping argument: erasing any vertex cannot improve the optimum. -/
private lemma trim (b : Finset W) (D : ℝ) (hpos : 0 < mass G b b - (D / 4) * b.card) :
    ∃ t ⊆ b, 0 < t.card ∧ ∀ v ∈ t, D / 8 ≤ into G t v := by
  let value (u : Finset W) := mass G u u - (D / 4) * u.card
  obtain ⟨t, ht, hopt⟩ := b.powerset.exists_max_image value b.powerset_nonempty
  have htb := mem_powerset.mp ht
  have htpos : 0 < value t := hpos.trans_le (hopt b (by simp))
  have htne : t ≠ ∅ := by rintro rfl; simp [value, mass] at htpos
  refine ⟨t, htb, card_pos.mpr (nonempty_iff_ne_empty.mpr htne), ?_⟩
  intro v hv
  have hlow := hopt (t.erase v) (mem_powerset.mpr ((erase_subset _ _).trans htb))
  have hdel := mass_delete G (singleton_subset_iff.mpr hv)
  simp only [sdiff_singleton_eq_erase, show mass G {v} t = into G t v by simp [mass]] at hdel
  have hcard : ((t.erase v).card : ℝ) + 1 = t.card := by exact_mod_cast card_erase_add_one hv
  dsimp only [value] at hlow
  rw [← hcard, mul_add, mul_one] at hlow
  linarith only [hlow, hdel]

/-- Remove high-degree vertices from a density maximizer, then strip low-degree
vertices. The natural lower degree parameter is rounded *up*. -/
private lemma regularize_finset (s₀ : Finset W) {y : ℝ} (hy : 0 < y) (hy' : y < 1)
    (q : ℕ) (hq : 16 ≤ (q : ℝ) ^ y) (h₀ : 0 < mass G s₀ s₀) :
    ∃ t ⊆ s₀, 0 < t.card ∧ ∃ d : ℕ, 0 < d ∧
      (∀ v : t, d ≤ (G.induce (t : Set W)).degree v ∧
        (G.induce (t : Set W)).degree v ≤ (8 * q) * d) ∧
      mass G s₀ s₀ * (t.card : ℝ) ^ y ≤ (8 * (d : ℝ)) * (s₀.card * (s₀.card : ℝ) ^ y) := by
  obtain ⟨s, hss₀, hc, M, hM, hms, hmax⟩ := densest G s₀ y h₀
  let D : ℝ := M * (s.card : ℝ) ^ y
  have hc' : 0 < (s.card : ℝ) := by exact_mod_cast hc
  have hD : 0 < D := by dsimp [D]; positivity
  have hmass : mass G s s = s.card * D := by rw [hms]; dsimp [D]; ring
  let a := s.filter fun v ↦ q * D < into G s v
  have has : a ⊆ s := filter_subset _ _
  have hsize : (a.card : ℝ) * q ≤ s.card := by
    apply (mul_le_mul_iff_left₀ hD).mp
    calc
      _ = ∑ _v ∈ a, q * D := by simp [mul_assoc]
      _ ≤ mass G a s := sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le
      _ ≤ mass G s s := mass_mono G has Subset.rfl
      _ = _ := hmass
  have hsmall := small_set_mass G has hM.le (Nat.cast_nonneg q) hy.le hy'.le hq hsize
    (fun u hu ↦ hmax u (hu.trans hss₀))
  rw [← hms] at hsmall
  let b := s \ a
  have hrem : mass G s s / 2 ≤ mass G b b := by
    dsimp only [b]; linarith only [hsmall, mass_delete G has]
  have hbs : b ⊆ s := sdiff_subset
  have hbsize : (D / 4) * b.card ≤ (D / 4) * s.card := by
    gcongr
  have hpos : 0 < mass G b b - (D / 4) * b.card := by
    rw [hmass] at hrem
    nlinarith only [hbsize, hrem, mul_pos hc' hD]
  obtain ⟨t, htb, htc, hmin⟩ := trim G b D hpos
  have hts := htb.trans hbs
  let d := ⌈D / 8⌉₊
  have hd : 0 < d := Nat.one_le_ceil_iff.mpr (by positivity)
  have hd' : D ≤ 8 * (d : ℝ) := by linarith only [Nat.le_ceil (D / 8)]
  refine ⟨t, hts.trans hss₀, htc, d, hd, ?_, ?_⟩
  · intro v
    refine ⟨Nat.ceil_le.mpr ((hmin v v.2).trans_eq (into_eq_degree G t v)), ?_⟩
    have hna : (v : W) ∉ a := (mem_sdiff.mp (htb v.2)).2
    have hhi : into G s v ≤ q * D := le_of_not_gt fun h ↦
      hna (mem_filter.mpr ⟨hts v.2, h⟩)
    have hdeg : ((G.induce (t : Set W)).degree v : ℝ) ≤ (8 * (q : ℝ)) * d := calc
      _ = into G t v := (into_eq_degree G t v).symm
      _ ≤ into G s v := into_mono G hts _
      _ ≤ (q : ℝ) * D := hhi
      _ ≤ (q : ℝ) * (8 * d) := by gcongr
      _ = _ := by ring
    exact_mod_cast hdeg
  · have htM : M * (t.card : ℝ) ^ y ≤ 8 * (d : ℝ) := by
      apply le_trans _ hd'
      dsimp only [D]
      gcongr
    calc
      _ ≤ (M * (s₀.card * (s₀.card : ℝ) ^ y)) * (t.card : ℝ) ^ y := by
        gcongr; exact hmax _ Subset.rfl
      _ = (M * (t.card : ℝ) ^ y) * (s₀.card * (s₀.card : ℝ) ^ y) := by ring
      _ ≤ _ := by gcongr

/-- **Almost-regular extraction.** The factor `K` depends only on `y`. From any
nonempty edge set on `N` vertices one can extract an induced subgraph on `n`
vertices, named by `Fin n`, with all degrees between `d` and `K*d`. Its
`d / n^y` is at least one fourth of the original `e / N^(1+y)`.
The cross-multiplied conclusion does not require division conventions. -/
theorem exists_dense_almostRegular {y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      0 < G.edgeFinset.card →
        ∃ (n d : ℕ) (B : SimpleGraph (Fin n)), 0 < n ∧ n ≤ N ∧ 0 < d ∧ B ⊴ G ∧
          (∀ v, d ≤ B.degree v ∧ B.degree v ≤ K * d) ∧
          (G.edgeFinset.card : ℝ) * (n : ℝ) ^ y ≤ 4 * (d : ℝ) * (N : ℝ) ^ (1 + y) := by
  obtain ⟨q, hq⟩ := exists_nat_gt ((16 : ℝ) ^ y⁻¹)
  have hqpos : 0 < q := by exact_mod_cast (Real.rpow_pos_of_pos (by norm_num) _).trans hq
  have hqpow : 16 ≤ (q : ℝ) ^ y := calc
    _ = ((16 : ℝ) ^ y⁻¹) ^ y := (Real.rpow_inv_rpow (by norm_num) hy.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hq.le hy.le
  refine ⟨8 * q, by positivity, ?_⟩
  intro N G _ hG
  have hmass : 0 < mass G univ univ := by rw [mass_univ]; positivity
  obtain ⟨t, _, htc, d, hd, hdeg, hmain⟩ := regularize_finset G univ hy hy' q hqpow hmass
  let T := G.induce (t : Set (Fin N))
  let f : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let B := T.comap f
  let _ : DecidableRel B.Adj := fun _ _ ↦ Classical.propDecidable _
  let i : B ≃g T := Iso.comap f T
  have htN : t.card ≤ N := by simpa using t.card_le_univ
  refine ⟨t.card, d, B, htc, htN, hd, i.isIndContained.trans ⟨Embedding.induce _⟩, ?_, ?_⟩
  · intro v
    have h := hdeg (i v)
    change d ≤ T.degree (i v) ∧ T.degree (i v) ≤ _ at h
    simpa only [i.degree_eq] using h
  · have hN : 0 < (N : ℝ) := by exact_mod_cast htc.trans_le htN
    rw [mass_univ, card_univ, Fintype.card_fin] at hmain
    rw [Real.rpow_add hN, Real.rpow_one]
    linarith only [hmain]

/-- **Upper-bound regularizer.** It suffices, for each almost-regularity factor
`K`, to bound `d` on `H`-free hosts with `d` above some `K`-dependent threshold.
Only nonempty hosts are queried, and all hosts in the hypothesis are on `Fin n`.
One does not need `H` to contain an edge, or even to have nonempty vertex type. -/
theorem extremalNumber_isBigO_of_almostRegular_pos {V : Type*} (H : SimpleGraph V) {y : ℝ}
    (hy : 0 < y) (hy' : y < 1)
    (hreg : ∀ K : ℕ, 0 < K → ∃ C : ℝ, ∃ d₀ : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        0 < n → 0 < d → d₀ ≤ d → H.Free G → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K * d) →
        (d : ℝ) ≤ C * (n : ℝ) ^ y) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (1 + y)) := by
  obtain ⟨K, hK, extract⟩ := exists_dense_almostRegular hy hy'
  obtain ⟨C, d₀, h⟩ := hreg K hK
  let A := max C (d₀ : ℝ)
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans (le_max_right _ _)
  apply isBigO_iff.mpr
  refine ⟨4 * A, .of_forall fun N ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hnneg : 0 ≤ 4 * A * (N : ℝ) ^ (1 + y) := by positivity
  rw [← Fintype.card_fin N] at ⊢
  apply (extremalNumber_le_iff_of_nonneg H (by simpa using hnneg)).mpr
  intro G _ hfree
  rw [Fintype.card_fin]
  by_cases he : 0 < G.edgeFinset.card
  · obtain ⟨n, d, B, hn, _, hd, hBG, hdegs, hmain⟩ := extract N G he
    have hB : H.Free B := fun hHB ↦ hfree (hHB.trans hBG.isContained)
    have hny : 1 ≤ (n : ℝ) ^ y := Real.one_le_rpow (by exact_mod_cast hn) hy.le
    have hdn : (d : ℝ) ≤ A * (n : ℝ) ^ y := by
      by_cases h₀ : d₀ ≤ d
      · exact (h n B d hn hd h₀ hB hdegs).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · calc
          _ ≤ (d₀ : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge h₀))
          _ ≤ A := le_max_right _ _
          _ ≤ _ := le_mul_of_one_le_right hA hny
    apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le hny)).mp
    calc
      _ ≤ _ := hmain
      _ ≤ 4 * (A * (n : ℝ) ^ y) * (N : ℝ) ^ (1 + y) := by gcongr
      _ = _ := by ring
  · simpa [show G.edgeFinset.card = 0 by omega] using hnneg

/-- Convenient version when the estimate on almost-regular hosts is stated
for every natural regularity factor. -/
theorem extremalNumber_isBigO_of_almostRegular {V : Type*} (H : SimpleGraph V) {y : ℝ}
    (hy : 0 < y) (hy' : y < 1)
    (hreg : ∀ K : ℕ, ∃ C : ℝ, ∃ d₀ : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        0 < n → 0 < d → d₀ ≤ d → H.Free G → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K * d) →
        (d : ℝ) ≤ C * (n : ℝ) ^ y) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (1 + y)) :=
  extremalNumber_isBigO_of_almostRegular_pos H hy hy' fun K _ ↦ hreg K

/- Optional bipartite host reduction. -/

/-- Moving a vertex from one side of an optimal cut to the other does not help. -/
private lemma cut_balance [Fintype W] {a : Finset W} {v : W} (hv : v ∈ a)
    (hmove : mass G (a.erase v) (a.erase v)ᶜ ≤ mass G a aᶜ) :
    into G a v ≤ into G aᶜ v := by
  have hdel : mass G (a.erase v) aᶜ + into G aᶜ v = mass G a aᶜ := a.sum_erase_add _ hv
  have hself : into G (a.erase v) v = into G a v := by
    simpa [into] using a.sum_erase_add (fun w ↦ if G.Adj v w then (1 : ℝ) else 0) hv
  rw [compl_erase, mass_comm G (a.erase v) (insert v aᶜ)] at hmove
  have hadd : mass G (insert v aᶜ) (a.erase v) =
      into G (a.erase v) v + mass G aᶜ (a.erase v) := sum_insert (by simpa using hv)
  rw [hadd, mass_comm G aᶜ (a.erase v), hself] at hmove
  linarith

/-- For a graph giving the cross edges of `G`, degree on one side counts the
neighbors in `G` on the other side. -/
private lemma degree_across [Fintype W] {B : SimpleGraph W} [DecidableRel B.Adj]
    {a b : Finset W} (hb : B.IsBipartiteWith a b)
    (hedge : ∀ v ∈ a, ∀ w ∈ b, B.Adj v w ↔ G.Adj v w) {v : W} (hv : v ∈ a) :
    (B.degree v : ℝ) = into G b v := by
  rw [← card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset hb hv, into, sum_boole]
  exact congrArg (fun u : Finset W ↦ (u.card : ℝ)) (filter_congr (hedge v hv))

/-- A maximum cut is a spanning bipartite subgraph which retains at least half
the degree of every vertex, and hence at least half the edges. This optional
lemma is independent of the almost-regular extraction. -/
theorem exists_bipartite_half [Fintype W] :
    ∃ B : SimpleGraph W, B ≤ G ∧ B.IsBipartite ∧ (∀ v, G.degree v ≤ 2 * B.degree v) ∧
      G.edgeFinset.card ≤ 2 * B.edgeFinset.card := by
  let cut (a : Finset W) := mass G a aᶜ
  obtain ⟨a, _, hmax⟩ := (univ : Finset (Finset W)).exists_max_image cut univ_nonempty
  have hopt (t : Finset W) : cut t ≤ cut a := hmax t (mem_univ _)
  have hopt' (t : Finset W) : cut t ≤ cut aᶜ := by simpa [cut, mass_comm G aᶜ a] using hopt t
  let B := G.between (a : Set W) (aᶜ : Finset W)
  let _ : DecidableRel B.Adj := fun _ _ ↦ Classical.propDecidable _
  have hb : B.IsBipartiteWith a (aᶜ : Finset W) :=
    between_isBipartiteWith (disjoint_coe.mpr disjoint_compl_right)
  have hhalf (v : W) : G.degree v ≤ 2 * B.degree v := by
    have hpart : into G a v + into G aᶜ v = (G.degree v : ℝ) := by
      rw [G.degree_eq_sum_if_adj]; exact sum_add_sum_compl _ _
    suffices (G.degree v : ℝ) ≤ 2 * (B.degree v : ℝ) by exact_mod_cast this
    by_cases hv : v ∈ a
    · have h := cut_balance G hv (hopt _)
      rw [degree_across G hb (fun _ h₁ _ h₂ ↦ ⟨And.left, fun h ↦ ⟨h, Or.inl ⟨h₁, h₂⟩⟩⟩) hv]
      linarith
    · have hv' : v ∈ aᶜ := mem_compl.mpr hv
      have h := cut_balance G hv' (hopt' _)
      rw [compl_compl] at h
      rw [degree_across G hb.symm (fun _ h₁ _ h₂ ↦ ⟨And.left, fun h ↦ ⟨h, Or.inr ⟨h₁, h₂⟩⟩⟩) hv']
      linarith
  refine ⟨B, between_le, hb.isBipartite, hhalf, ?_⟩
  have hs := sum_le_sum (s := (univ : Finset W)) fun v _ ↦ hhalf v
  rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, B.sum_degrees_eq_twice_card_edges] at hs
  omega

/-- Optional variant: the degree estimate need only be verified on bipartite
almost-regular hosts. Passing to the maximum cut doubles the regularity factor. -/
theorem extremalNumber_isBigO_of_bipartite_almostRegular {V : Type*} (H : SimpleGraph V) {y : ℝ}
    (hy : 0 < y) (hy' : y < 1)
    (hreg : ∀ K : ℕ, 0 < K → ∃ C : ℝ, ∃ d₀ : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        0 < n → 0 < d → d₀ ≤ d → H.Free G → G.IsBipartite →
        (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K * d) → (d : ℝ) ≤ C * (n : ℝ) ^ y) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (1 + y)) := by
  apply extremalNumber_isBigO_of_almostRegular_pos H hy hy'
  intro K hK
  obtain ⟨C, d₀, h⟩ := hreg (2 * K) (by positivity)
  refine ⟨2 * C, 2 * d₀, ?_⟩
  intro n G _ d hn hd h₀ hfree hdeg
  obtain ⟨B, hBG, hbi, hhalf, _⟩ := exists_bipartite_half G
  let d' := (d + 1) / 2
  have hd' : d ≤ 2 * d' := by dsimp [d']; omega
  have hfree' : H.Free B := fun hHB ↦ hfree (hHB.trans (Copy.ofLE B G hBG).isContained)
  have hdegs (v : Fin n) : d' ≤ B.degree v ∧ B.degree v ≤ (2 * K) * d' := by
    constructor
    · have hh := (hdeg v).1.trans (hhalf v); dsimp [d']; omega
    · calc
        _ ≤ G.degree v := degree_le_of_le hBG
        _ ≤ K * d := (hdeg v).2
        _ ≤ K * (2 * d') := Nat.mul_le_mul_left _ hd'
        _ = _ := by ring
  have hres := h n B d' hn (by dsimp [d']; omega) (by dsimp [d']; omega) hfree' hbi hdegs
  calc
    (d : ℝ) ≤ 2 * (d' : ℝ) := by exact_mod_cast hd'
    _ ≤ 2 * (C * (n : ℝ) ^ y) := by gcongr
    _ = _ := by ring

end Erdos571.Regularize
