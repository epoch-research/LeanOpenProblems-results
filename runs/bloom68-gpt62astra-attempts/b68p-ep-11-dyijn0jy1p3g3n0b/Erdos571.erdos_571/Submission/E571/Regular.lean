import Submission.E571.FamilyUpper
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Logic.Equiv.Bool

/-!
# Almost-regular reduction for Turán upper bounds

For `0 < β < 1` put `K = regularK β = 8 * 16^(1/β)`.
* `exists_regular_bipartite` extracts from `e(G) > 8 C n^(1+β)` a bipartite
  subgraph on `m` vertices with degrees in `[d, K*d]` and `d > C m^β`.
* `upper_of_regular` and `isBigO_of_regular` give the resulting bounds for
  Mathlib's `extremalNumber`. `countersequence_of_not_isBigO` is the version with
  `m → ∞` and `d / m^β → ∞`.
* `exists_parts_of_almostRegular` gives explicit, not necessarily equal, parts.

We take a random cut first, so every subsequent subgraph is bipartite. Inside
the cut we maximize the ordered internal edge count (twice the ordinary edge
count) divided by the `(1 + β)`-power of the order. Sampling endpoints shows a
small set cannot carry more than half the edges. After discarding high degrees,
`FamilyUpper.exists_minDegree_core` peels low degrees. No lower bound on the
fraction of surviving vertices is needed.
-/

set_option autoImplicit false

namespace Erdos571.Regular

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

/-- The high-degree cutoff is `16^(1/β)` times the average degree; the final
minimum-degree threshold is one eighth of the average degree. -/
noncomputable def regularK (β : ℝ) : ℝ := 8 * (16 : ℝ) ^ β⁻¹

theorem one_le_regularK {β : ℝ} (hβ : 0 < β) : 1 ≤ regularK β := by
  unfold regularK
  linarith only [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 16) (inv_nonneg.mpr hβ.le)]

private noncomputable def row (G : SimpleGraph V) (t : Finset V) (x : V) : ℝ :=
  ∑ y ∈ t, if G.Adj x y then 1 else 0

private noncomputable def mass (G : SimpleGraph V) (s t : Finset V) : ℝ :=
  ∑ x ∈ s, row G t x

private lemma row_nonneg (G : SimpleGraph V) (t : Finset V) (x : V) : 0 ≤ row G t x := by
  unfold row
  exact sum_nonneg fun y _ => by split <;> norm_num

private lemma row_mono (G : SimpleGraph V) {s t : Finset V} (h : s ⊆ t) (x : V) :
    row G s x ≤ row G t x :=
  sum_le_sum_of_subset_of_nonneg h fun y _ _ => by split <;> norm_num

private lemma mass_comm (G : SimpleGraph V) (s t : Finset V) : mass G s t = mass G t s := by
  unfold mass row
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl

private lemma mass_mono (G : SimpleGraph V) {s t u w : Finset V} (hs : s ⊆ u) (ht : t ⊆ w) :
    mass G s t ≤ mass G u w :=
  (sum_le_sum fun x _ => row_mono G ht x).trans
    (sum_le_sum_of_subset_of_nonneg hs fun x _ _ => row_nonneg G w x)

private lemma row_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    row G univ x = G.degree x := by
  classical
  rw [row, SimpleGraph.degree, G.neighborFinset_eq_filter]
  convert! sum_boole (R := ℝ) (G.Adj x) univ using 1
  exact sum_congr rfl fun y _ => by by_cases h : G.Adj x y <;> simp [h]

private lemma degree_induce (G : SimpleGraph V) (s : Finset V) (v : s) :
    ((G.induce (s : Set V)).degree v : ℝ) = row G s v := by
  rw [← row_univ]
  exact sum_finset_coe (fun y => if G.Adj v y then (1 : ℝ) else 0) s

private lemma mass_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    mass G univ univ = 2 * G.edgeFinset.card := by
  simp only [mass, row_univ]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma mass_self (G : SimpleGraph V) (s : Finset V) :
    mass G s s = 2 * (G.induce (s : Set V)).edgeFinset.card := by
  rw [mass, ← sum_finset_coe, ← mass_univ]
  exact sum_congr rfl fun v _ => (degree_induce G s v).symm.trans (row_univ _ v).symm

/-- Averaging without probability machinery: a sample of *any* prescribed size
can have at least the mean weight of the population. Discard a lightest vertex. -/
private lemma exists_sample (s : Finset V) (f : V → ℝ) (a : ℝ)
    (ha : (s.card : ℝ) * a ≤ ∑ x ∈ s, f x) (k : ℕ) (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ (k : ℝ) * a ≤ ∑ x ∈ t, f x := by
  classical
  by_cases he : k = s.card
  · exact ⟨s, Subset.rfl, he.symm, he ▸ ha⟩
  have hs : 0 < s.card := by omega
  obtain ⟨v, hv, hmin⟩ := s.exists_min_image f (card_pos.mp hs)
  have hcard := card_erase_of_mem hv
  have hmean : ((s.erase v).card : ℝ) * a ≤ ∑ x ∈ s.erase v, f x := by
    by_cases hw : f v ≤ a
    · rw [hcard, Nat.cast_sub hs, Nat.cast_one]
      linarith only [hw, ha, s.sum_erase_add f hv]
    · simpa only [nsmul_eq_mul] using (s.erase v).card_nsmul_le_sum f a
        (fun x hx => (le_of_not_ge hw).trans (hmin x (mem_of_mem_erase hx)))
  obtain ⟨t, ht, hc, hw⟩ := exists_sample (s.erase v) f a hmean k (by omega)
  exact ⟨t, ht.trans (erase_subset _ _), hc, hw⟩
termination_by s.card
decreasing_by omega

/-- Select an induced set maximizing normalized mass, including the empty set
with score zero. A positive score ensures the maximizer is nonempty. -/
private lemma exists_peak [Fintype V] (G : SimpleGraph V) (β : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : C * (Fintype.card V : ℝ) ^ (1 + β) < mass G univ univ) :
    ∃ (s : Finset V) (D : ℝ), s.Nonempty ∧ C < D ∧
      mass G s s = D * (s.card : ℝ) ^ (1 + β) ∧
      ∀ t : Finset V, mass G t t ≤ D * (t.card : ℝ) ^ (1 + β) := by
  classical
  let score (s : Finset V) := mass G s s / (s.card : ℝ) ^ (1 + β)
  have iden (s : Finset V) : score s * (s.card : ℝ) ^ (1 + β) = mass G s s := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [score, mass]
    · exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hs.card_pos) _).ne'
  obtain ⟨s, _, hmax⟩ := (univ : Finset (Finset V)).exists_max_image score univ_nonempty
  have hD : C < score s := by
    apply lt_of_not_ge
    intro hle
    have hu := mul_le_mul_of_nonneg_right ((hmax univ (mem_univ _)).trans hle)
      (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (univ : Finset V).card) (1 + β))
    rw [iden, card_univ] at hu
    exact h.not_ge hu
  refine ⟨s, score s, ?_, hD, (iden s).symm, fun t => ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [score, mass] at hD
      linarith
    · exact hs
  · rw [← iden t]
    exact mul_le_mul_of_nonneg_right (hmax t (mem_univ _)) (Real.rpow_nonneg (by positivity) _)

/-- A set occupying at most a `1 / 16^(1/β)` fraction accounts for at most a
quarter of the ordered mass (counting its first endpoints). Indeed, adjoin to it
an equally large sample of second endpoints. The union has size at most `2h`
and its internal mass is bounded by maximality. -/
private lemma small_set_mass (G : SimpleGraph V) {β D : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    (hD : 0 ≤ D) (hmax : ∀ t : Finset V, mass G t t ≤ D * (t.card : ℝ) ^ (1 + β))
    {s b : Finset V} (hs : s.Nonempty) (hb : b ⊆ s)
    (hsize : (b.card : ℝ) * (16 : ℝ) ^ β⁻¹ ≤ s.card) :
    mass G b s ≤ D * (s.card : ℝ) ^ β * s.card / 4 := by
  classical
  rcases b.eq_empty_or_nonempty with rfl | hne
  · simp only [mass, sum_empty]
    positivity
  have hpos : 0 < (b.card : ℝ) := by exact_mod_cast hne.card_pos
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  let a := mass G s b / s.card
  have ha : (s.card : ℝ) * a = mass G s b := by dsimp [a]; field_simp
  obtain ⟨t, _, ht, hsample⟩ := exists_sample s (row G b) a ha.le b.card (card_le_card hb)
  have hcap : ((t ∪ b).card : ℝ) ≤ 2 * b.card := by
    have h := card_union_le t b
    rw [ht] at h
    exact_mod_cast (by omega : (t ∪ b).card ≤ 2 * b.card)
  have hsample' : (b.card : ℝ) * a ≤ D * (2 * b.card : ℝ) ^ (1 + β) := calc
    _ ≤ mass G t b := hsample
    _ ≤ mass G (t ∪ b) (t ∪ b) := mass_mono G subset_union_left subset_union_right
    _ ≤ _ := (hmax _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hcap (by linarith)) hD)
  have htwo : (2 : ℝ) ^ (1 + β) ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hsmall := Real.rpow_le_rpow (by positivity) hsize hβ.le
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_inv_rpow (by norm_num) hβ.ne'] at hsmall
  rw [Real.mul_rpow (by norm_num) hpos.le, add_comm 1 β, Real.rpow_add_one hpos.ne'] at hsample'
  have hA : a ≤ D * (4 * (b.card : ℝ) ^ β) := by
    apply le_of_mul_le_mul_left (a := (b.card : ℝ)) _ hpos
    calc
      _ ≤ _ := hsample'
      _ ≤ D * (4 * ((b.card : ℝ) ^ β * b.card)) := by gcongr; rwa [add_comm]
      _ = _ := by ring
  have hA' : a ≤ D * ((s.card : ℝ) ^ β / 4) :=
    hA.trans (mul_le_mul_of_nonneg_left (by linarith only [hsmall]) hD)
  rw [mass_comm, ← ha]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hA' hn.le
    _ = _ := by ring

/-! ### Pruning the maximizer -/

/-- All degrees, on both sides when the graph is bipartite, are in `[d, K*d]`. -/
def AlmostRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K d : ℝ) : Prop :=
  ∀ v, d ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ K * d

/-- Trim degrees above `L*a` in a maximizer of average degree `a`. At least half
its edges survive, more than enough to peel at slope `a/8`. -/
private lemma core_of_peak [Fintype V] (G : SimpleGraph V) {β D : ℝ} (hβ : 0 < β)
    (hβ' : β ≤ 1) (hD : 0 < D) {s : Finset V} (hs : s.Nonempty)
    (hpeak : mass G s s = D * (s.card : ℝ) ^ (1 + β))
    (hmax : ∀ t : Finset V, mass G t t ≤ D * (t.card : ℝ) ^ (1 + β)) :
    ∃ (m : ℕ) (B : SimpleGraph (Fin m)), 0 < m ∧ m ≤ s.card ∧ B.IsIndContained G ∧
      D * (m : ℝ) ^ β / 8 ≤ B.minDegree ∧ AlmostRegular B (regularK β) B.minDegree := by
  classical
  let a := D * (s.card : ℝ) ^ β
  let L := (16 : ℝ) ^ β⁻¹
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have hsum : mass G s s = a * s.card := by
    rw [hpeak, add_comm 1 β, Real.rpow_add_one hn.ne', mul_assoc]
  let b := s.filter fun v => L * a < row G s v
  have hb : b ⊆ s := filter_subset _ _
  have hsize : (b.card : ℝ) * L ≤ s.card := by
    apply le_of_mul_le_mul_right (a := a) _ ha
    calc
      _ = (b.card : ℝ) * (L * a) := by ring
      _ ≤ mass G b s := by
        simpa only [mass, nsmul_eq_mul] using b.card_nsmul_le_sum (row G s) (L * a)
          (fun v hv => (mem_filter.mp hv).2.le)
      _ ≤ mass G s s := mass_mono G hb Subset.rfl
      _ = _ := by rw [hsum, mul_comm]
  have hsmall : mass G b s ≤ a * s.card / 4 := small_set_mass G hβ hβ' hD.le hmax hs hb hsize
  let t := s \ b
  have ht : t ⊆ s := sdiff_subset
  have hclean : mass G s s ≤ mass G t t + 2 * mass G b s := by
    have h₁ : mass G t s + mass G b s = mass G s s := sum_sdiff hb
    have h₂ : mass G t t + mass G b t = mass G s t := sum_sdiff hb
    rw [mass_comm G s t] at h₂
    linarith only [h₁, h₂, mass_mono G (Subset.rfl : b ⊆ b) ht]
  let X := G.induce (t : Set V)
  have hcard : Fintype.card ↥t = t.card := Fintype.card_coe _
  have hcount : (Fintype.card ↥t : ℝ) * (a / 8) < X.edgeFinset.card := by
    have hle : (t.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card ht
    rw [hcard]
    rw [mass_self G t, hsum] at hclean
    change _ < ((G.induce (t : Set V)).edgeFinset.card : ℝ)
    nlinarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ a / 8 by positivity),
      hclean, hsmall, mul_pos ha hn]
  obtain ⟨m, B, hm, ⟨i⟩, hmin⟩ := FamilyUpper.exists_minDegree_core X (a / 8) hcount
  have hmt : m ≤ t.card := by
    simpa using Fintype.card_le_of_injective i i.injective
  have hms := hmt.trans (card_le_card ht)
  refine ⟨m, B, hm, hms, i.isIndContained.trans (SimpleGraph.Embedding.induce _).isIndContained,
    le_trans ?_ hmin, fun v => ⟨by exact_mod_cast B.minDegree_le_degree v, ?_⟩⟩
  · dsimp only [a]
    gcongr
  · have hv := mem_sdiff.mp (i v).prop
    have hle : row G s (i v) ≤ L * a := le_of_not_gt fun h => hv.2 (mem_filter.mpr ⟨hv.1, h⟩)
    calc
      (B.degree v : ℝ) ≤ (X.degree (i v) : ℝ) := by exact_mod_cast i.toCopy.degree_le v
      _ = row G t (i v) := degree_induce G t (i v)
      _ ≤ row G s (i v) := row_mono G ht _
      _ ≤ L * a := hle
      _ = regularK β * (a / 8) := by unfold regularK L; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by unfold regularK; positivity)

/-! ### A random cut -/

private def cutGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ c v ≠ c w
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩

/-- Flipping the bit at one end of an edge pairs the crossing cuts with the
noncrossing cuts. -/
private lemma cut_average [Fintype V] (G : SimpleGraph V) (x y : V) :
    (∑ c : V → Bool, if (cutGraph G c).Adj x y then (1 : ℝ) else 0) =
      (Fintype.card (V → Bool) : ℝ) / 2 * (if G.Adj x y then 1 else 0) := by
  classical
  by_cases h : G.Adj x y
  · let flip : (V → Bool) ≃ (V → Bool) := Equiv.piCongrRight fun i =>
      if i = x then Equiv.boolNot else Equiv.refl Bool
    let w (c : V → Bool) : ℝ := if c x ≠ c y then 1 else 0
    have pair (c : V → Bool) : w c + w (flip c) = 1 := by
      have hx : flip c x = !(c x) := by simp [flip, Pi.map_apply]
      have hy : flip c y = c y := by simp [flip, Pi.map_apply, h.ne.symm]
      dsimp only [w]
      rw [hx, hy]
      cases c x <;> cases c y <;> norm_num
    have hsum : (∑ c, w c) + (∑ c, w (flip c)) = Fintype.card (V → Bool) := by
      simp only [← sum_add_distrib, pair, sum_const, card_univ, nsmul_one]
    rw [Equiv.sum_comp] at hsum
    simp only [cutGraph, h, true_and, if_true, mul_one]
    change ∑ c, w c = _
    linarith
  · simp [cutGraph, h]

/-- A spanning bipartite subgraph keeping at least half of the edges. -/
theorem exists_bipartite_cut [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧ G.edgeFinset.card ≤ 2 * B.edgeFinset.card := by
  classical
  let w (c : V → Bool) := mass (cutGraph G c) univ univ
  have mean : (∑ c, w c) = (Fintype.card (V → Bool) : ℝ) / 2 * mass G univ univ := by
    unfold w mass row
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun y _ => cut_average G x y
  obtain ⟨c, _, hc⟩ := (univ : Finset (V → Bool)).exists_max_image w univ_nonempty
  have hle : (∑ b, w b) ≤ (Fintype.card (V → Bool) : ℝ) * w c := by
    simpa only [card_univ, nsmul_eq_mul] using univ.sum_le_card_nsmul w (w c) hc
  have hn : (0 : ℝ) < Fintype.card (V → Bool) := by exact_mod_cast Fintype.card_pos
  have hhalf : mass G univ univ / 2 ≤ w c := by
    apply le_of_mul_le_mul_left (a := (Fintype.card (V → Bool) : ℝ)) _ hn
    rw [mean] at hle
    linarith only [hle]
  refine ⟨cutGraph G c, fun _ _ h => h.1, ⟨Coloring.mk (fun x => finTwoEquiv.symm (c x))
    (fun h => finTwoEquiv.symm.injective.ne h.2)⟩, ?_⟩
  dsimp only [w] at hhalf
  simp only [mass_univ] at hhalf
  exact_mod_cast (by linarith only [hhalf] : (G.edgeFinset.card : ℝ) ≤
    2 * ((cutGraph G c).edgeFinset.card : ℝ))

/-! ### The reduction -/

/-- From more than `8 C n^(1+β)` edges, extract an ordinary subgraph of order
`m > 0` and minimum degree `d > C m^β`. It is bipartite, and *every* degree is
at most `regularK β * d`. In particular no copy of a forbidden graph is created.
The density comparison is on the extracted graph's own order. -/
theorem exists_regular_bipartite [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β C : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hC : 0 ≤ C)
    (he : 8 * C * (Fintype.card V : ℝ) ^ (1 + β) < G.edgeFinset.card) :
    ∃ (m : ℕ) (B : SimpleGraph (Fin m)), 0 < m ∧ m ≤ Fintype.card V ∧ B.IsContained G ∧
      B.IsBipartite ∧ C * (m : ℝ) ^ β < B.minDegree ∧ AlmostRegular B (regularK β) B.minDegree := by
  classical
  obtain ⟨X, hXG, hbip, hcut⟩ := exists_bipartite_cut G
  have hX : 8 * C * (Fintype.card V : ℝ) ^ (1 + β) < mass X univ univ := by
    rw [mass_univ]
    exact he.trans_le (by exact_mod_cast hcut)
  obtain ⟨s, D, hs, hD, hpeak, hmax⟩ := exists_peak X β (by positivity : 0 ≤ 8 * C) hX
  obtain ⟨m, B, hm, hms, ⟨i⟩, hmin, hreg⟩ := core_of_peak X hβ hβ'.le (by linarith) hs hpeak hmax
  have hpow : 0 < (m : ℝ) ^ β := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  refine ⟨m, B, hm, hms.trans (card_le_univ s), i.isContained.trans (.of_le hXG),
    Colorable.of_hom i.toHom hbip, lt_of_lt_of_le ?_ hmin, hreg⟩
  linarith only [mul_lt_mul_of_pos_right hD hpow]

/-- The test on the restricted class: a bound on `d / m^β` for nonempty bipartite
`H`-free graphs with degree window `[d, regularK β * d]`. There is **no**
restriction on the two part sizes. It suffices to test integral `d`. -/
def RegularBound {W : Type*} (H : SimpleGraph W) (β C : ℝ) : Prop :=
  ∀ {m : ℕ} (B : SimpleGraph (Fin m)) [DecidableRel B.Adj] (d : ℕ), 0 < m →
    B.IsBipartite → H.Free B → AlmostRegular B (regularK β) d → (d : ℝ) ≤ C * (m : ℝ) ^ β

/-- Quantitative almost-regular reduction, including `n = 0` and edgeless `H`:
a bound with constant `C` in the restricted class gives the ordinary extremal
upper bound with constant `8 C`. Freeness means exclusion of a (not necessarily
induced) injective copy. -/
theorem upper_of_regular {W : Type*} (H : SimpleGraph W) {β C : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (hC : 0 ≤ C) (h : RegularBound H β C) (n : ℕ) :
    (extremalNumber n H : ℝ) ≤ 8 * C * (n : ℝ) ^ (1 + β) := by
  classical
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg H (by positivity)).mpr
  intro G _ hfree
  apply le_of_not_gt
  intro he
  obtain ⟨m, B, hm, _, hBG, hB, hd, hreg⟩ := exists_regular_bipartite G hβ hβ' hC
    (by simpa only [Fintype.card_fin] using he)
  exact hd.not_ge (h B B.minDegree hm hB (fun hi => hfree (hi.trans hBG)) hreg)

open Filter Asymptotics

/-- Asymptotic form of `upper_of_regular`. Applies in particular to every
rational exponent `1 < 1+β < 2`, with no integrality assumptions on the power. -/
theorem isBigO_of_regular {W : Type*} (H : SimpleGraph W) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (h : ∃ C ≥ (0 : ℝ), RegularBound H β C) :
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + β)) := by
  obtain ⟨C, hC, h⟩ := h
  refine isBigO_iff.mpr ⟨8 * C, Filter.Eventually.of_forall fun n => ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using upper_of_regular H hβ hβ' hC h n

/-- If the desired upper bound fails, there are `H`-free bipartite graphs of
growing orders `m i`, with degrees in `[d i, regularK β * d i]`, for which
`d i / (m i)^β` actually tends to infinity (not merely along a limsup). -/
theorem countersequence_of_not_isBigO {W : Type*} (H : SimpleGraph W) {β : ℝ}
    (hβ : 0 < β) (hβ' : β < 1)
    (hbad : ¬ (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + β))) :
    ∃ (m d : ℕ → ℕ) (B : (i : ℕ) → SimpleGraph (Fin (m i))),
      (∀ i, 0 < m i ∧ 0 < d i ∧ (B i).IsBipartite ∧ H.Free (B i) ∧
        AlmostRegular (B i) (regularK β) (d i)) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun i => (d i : ℝ) / (m i : ℝ) ^ β) atTop atTop := by
  classical
  have witness (i : ℕ) : ∃ (m : ℕ) (B : SimpleGraph (Fin m)) (d : ℕ),
      0 < m ∧ B.IsBipartite ∧ H.Free B ∧ AlmostRegular B (regularK β) d ∧
      (i : ℝ) * (m : ℝ) ^ β < d := by
    by_contra h
    refine hbad (isBigO_of_regular H hβ hβ' ⟨i, Nat.cast_nonneg _, ?_⟩)
    intro m B inst d hm hbip hfree hr
    apply le_of_not_gt
    intro hd
    cases Subsingleton.elim inst (fun v w => Classical.propDecidable (B.Adj v w))
    exact h ⟨m, B, d, hm, hbip, hfree, hr, hd⟩
  choose m B d hm hbip hfree hreg hd using witness
  have hdi (i : ℕ) : i < d i := by
    have hp := Real.one_le_rpow (by exact_mod_cast hm i : 1 ≤ (m i : ℝ)) hβ.le
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) i) hp).trans_lt (hd i)
  refine ⟨m, d, B, fun i => ⟨hm i, (Nat.zero_le _).trans_lt (hdi i), hbip i, hfree i, hreg i⟩,
    tendsto_atTop_mono (f := id) (fun i => ?_) tendsto_id,
    tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ)) (fun i => ?_) tendsto_natCast_atTop_atTop⟩
  · let v : Fin (m i) := ⟨0, hm i⟩
    have hdeg : d i ≤ (B i).degree v := by exact_mod_cast (hreg i v).1
    have hlt : (B i).degree v < m i := by simpa using (B i).degree_lt_card_verts v
    exact (hdi i).le.trans (hdeg.trans hlt.le)
  · exact ((lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hm i) _)).mpr (hd i)).le

/-- No balanced-cut assumption: there is a full bipartition and each side has
size at most `K` times the other. This uses the same degree window on both sides. -/
theorem exists_parts_of_almostRegular [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {K d : ℝ} (hd : 0 < d) (hreg : AlmostRegular G K d) :
    ∃ s : Finset V, G.IsBipartiteWith (s : Set V) (↑(sᶜ) : Set V) ∧
      (s.card : ℝ) ≤ K * sᶜ.card ∧ (sᶜ.card : ℝ) ≤ K * s.card := by
  classical
  obtain ⟨p, q, hpq⟩ := hbip.exists_isBipartiteWith
  have hq : q ⊆ pᶜ := hpq.disjoint.subset_compl_left
  have hp : G.IsBipartiteWith p pᶜ := ⟨disjoint_compl_right, fun _ _ h =>
    (hpq.mem_of_adj h).imp (fun ⟨hv, hw⟩ => ⟨hv, hq hw⟩) (fun ⟨hv, hw⟩ => ⟨hq hv, hw⟩)⟩
  let s := p.toFinset
  have hpart : G.IsBipartiteWith (s : Set V) (↑(sᶜ) : Set V) := by simpa [s] using hp
  have side {u v : Finset V} (h : G.IsBipartiteWith (u : Set V) (v : Set V)) :
      (u.card : ℝ) ≤ K * v.card := by
    apply le_of_mul_le_mul_right (a := d) _ hd
    calc
      _ ≤ ∑ x ∈ u, (G.degree x : ℝ) := by
        simpa only [nsmul_eq_mul] using u.card_nsmul_le_sum (fun x => (G.degree x : ℝ)) d
          (fun x _ => (hreg x).1)
      _ = ∑ x ∈ v, (G.degree x : ℝ) := by exact_mod_cast isBipartiteWith_sum_degrees_eq h
      _ ≤ (v.card : ℝ) * (K * d) := by
        simpa only [nsmul_eq_mul] using v.sum_le_card_nsmul (fun x => (G.degree x : ℝ)) (K * d)
          (fun x _ => (hreg x).2)
      _ = _ := by ring
  exact ⟨s, hpart, side hpart, side hpart.symm⟩

end Erdos571.Regular
