import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Tactic

/-!
# Almost-regular induced subgraphs for extremal number upper bounds

This is an Erdős–Simonovits / Jiang–Seiver type regularization for the big-O upper
bound problem (cf. arXiv:1903.10631, §2). We count oriented edges, so the internal edge count of a vertex set is twice its usual
edge count. Maximizing this count divided by `|U| ^ (1 + β)` controls **every** small
induced subgraph. An equipartition then controls the edges from a small exceptional
set to the entire maximizer. Finally, a linear edge-minus-vertices potential trims low
degrees without losing the upper degree bound.

* `Regularize.exists_almostRegular_induce` gives an actual vertex subset of the host.
* `Regularize.exists_large_almostRegular_free` additionally gives a polynomial size
  bound and an `H.Free` graph on `Fin m` embedded as an induced subgraph of the host.
* `Regularize.isBigO_extremalNumber_of_almostRegular` reduces a Turán upper bound
  to a minimum-degree estimate on sufficiently large almost-regular free hosts.
-/

namespace Erdos571

open Finset SimpleGraph
open scoped BigOperators

namespace Regularize

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Oriented edges from `s` to `t`, counted in `ℝ` for the density comparisons. -/
private def arcs (s t : Finset V) : ℝ := (G.interedges s t).card

/-- Number of neighbors of `x` in `s`. The vertex `x` need not belong to `s`. -/
private def degTo (s : Finset V) (x : V) : ℝ := (s.filter (G.Adj x)).card

private lemma arcs_sum (s t : Finset V) : arcs G s t = ∑ x ∈ s, degTo G t x := by
  simp only [arcs, interedges_def, degTo, card_filter, sum_product, Nat.cast_sum]

private lemma arcs_comm (s t : Finset V) : arcs G s t = arcs G t s := by
  unfold arcs
  have := G.symm
  exact_mod_cast Rel.card_interedges_comm (r := G.Adj) s t

private lemma arcs_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    arcs G s t ≤ arcs G s' t' := by
  unfold arcs
  exact_mod_cast card_le_card (G.interedges_mono hs ht)

private lemma arcs_nonneg (s t : Finset V) : 0 ≤ arcs G s t := Nat.cast_nonneg _

private lemma degTo_mono {s t : Finset V} (h : s ⊆ t) (x : V) : degTo G s x ≤ degTo G t x := by
  unfold degTo
  exact_mod_cast card_le_card (filter_subset_filter (G.Adj x) h)

private lemma arcs_univ [Fintype V] : arcs G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  have h (x : V) : degTo G univ x = (G.degree x : ℝ) := by
    simp only [degTo, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  rw [arcs_sum]
  simp_rw [h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma degTo_induce [Fintype V] [DecidableEq V] (s : Finset V) (x : s) :
    degTo G s x = ((G.induce (s : Set V)).degree x : ℝ) := by
  unfold degTo
  rw [← card_neighborFinset_eq_degree]
  apply congrArg (Nat.cast : ℕ → ℝ)
  symm
  apply card_bij (fun (y : s) _ ↦ (y : V))
  · intro y hy
    exact mem_filter.mpr ⟨y.2, ((G.induce (s : Set V)).mem_neighborFinset x y).mp hy⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro v hv
    obtain ⟨hv, ha⟩ := mem_filter.mp hv
    exact ⟨⟨v, hv⟩, ((G.induce (s : Set V)).mem_neighborFinset x _).mpr ha, rfl⟩

/-- Splitting off `b` in one coordinate of the oriented edge count. -/
private lemma arcs_sdiff [DecidableEq V] {b u : Finset V} (hb : b ⊆ u) (t : Finset V) :
    arcs G (u \ b) t + arcs G b t = arcs G u t := by
  simp only [arcs_sum, sum_sdiff hb]

private lemma loss_bound [DecidableEq V] {b u : Finset V} (hb : b ⊆ u) :
    arcs G u u ≤ arcs G (u \ b) (u \ b) + 2 * arcs G b u := by
  have h₁ := arcs_sdiff G hb u
  have h₂ := arcs_sdiff G hb (u \ b)
  rw [arcs_comm G u (u \ b)] at h₂
  have h₃ := arcs_mono G (s := b) Subset.rfl (sdiff_subset : u \ b ⊆ u)
  linarith

/-- A vertex set of maximum normalized induced edge count. -/
private lemma density_witness [DecidableEq V] {s : Finset V} (hs : s.Nonempty)
    {β c : ℝ} (hc : 0 < c) (he : c * (s.card : ℝ) ^ (1 + β) < arcs G s s) :
    ∃ u ⊆ s, u.Nonempty ∧ ∃ r : ℝ, c < r ∧ arcs G u u = r * (u.card : ℝ) ^ (1 + β) ∧
      ∀ t ⊆ u, arcs G t t ≤ r * (t.card : ℝ) ^ (1 + β) := by
  let rate (t : Finset V) := arcs G t t / (t.card : ℝ) ^ (1 + β)
  obtain ⟨u, hu, hm⟩ := exists_max_image s.powerset rate ⟨s, mem_powerset.mpr Subset.rfl⟩
  have hr : c < rate u := by
    apply lt_of_lt_of_le _ (hm s (mem_powerset.mpr Subset.rfl))
    have hp : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr he
  have hne : u.Nonempty := by
    by_contra! h
    simp [h, rate, arcs] at hr
    linarith
  have hp : (0 : ℝ) < u.card := by exact_mod_cast hne.card_pos
  refine ⟨u, mem_powerset.mp hu, hne, rate u, hr, ?_, ?_⟩
  · exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne').symm
  · intro t ht
    obtain rfl | h := t.eq_empty_or_nonempty
    · simpa [arcs] using mul_nonneg (hc.trans hr).le (Real.rpow_nonneg (x := 0) le_rfl (1 + β))
    have htp : (0 : ℝ) < t.card := by exact_mod_cast h.card_pos
    exact (div_le_iff₀ (Real.rpow_pos_of_pos htp _)).mp
      (hm t (mem_powerset.mpr (ht.trans (mem_powerset.mp hu))))

/-- Number of blocks used to control edges incident to the exceptional vertices. -/
noncomputable def partitionCount (β : ℝ) : ℕ := ⌈(4 * (3 : ℝ) ^ (1 + β)) ^ β⁻¹⌉₊ + 1

private lemma partitionCount_pos (β : ℝ) : 0 < partitionCount β := Nat.succ_pos _

private lemma partitionCount_large {β : ℝ} (hβ : 0 < β) :
    4 * (3 : ℝ) ^ (1 + β) ≤ (partitionCount β : ℝ) ^ β := by
  let a : ℝ := 4 * (3 : ℝ) ^ (1 + β)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  change a ≤ _
  calc
    a = (a ^ β⁻¹) ^ β := (Real.rpow_inv_rpow ha hβ.ne').symm
    _ ≤ (partitionCount β : ℝ) ^ β := Real.rpow_le_rpow (Real.rpow_nonneg ha _) (by
      dsimp [partitionCount, a]
      push_cast
      linarith [Nat.le_ceil ((4 * (3 : ℝ) ^ (1 + β)) ^ β⁻¹)]) hβ.le

/-- The scaling estimate: summing the density bound over the blocks costs at most a
quarter of the original edge count. -/
private lemma block_scaling {β n r p : ℝ} (hn : 0 ≤ n) (hr : 0 ≤ r) (hp : 0 < p)
    (hlarge : 4 * (3 : ℝ) ^ (1 + β) ≤ p ^ β) :
    p * (r * (3 * n / p) ^ (1 + β)) ≤ r * n ^ (1 + β) / 4 := by
  have hpow := Real.rpow_pos_of_pos hp β
  rw [Real.div_rpow (by positivity) hp.le, Real.mul_rpow (by norm_num) hn,
    Real.rpow_add hp, Real.rpow_one]
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hr (Real.rpow_nonneg hn (1 + β)))
      (sub_nonneg.mpr hlarge)]

/-- In a density maximizer, a set of at most `|u| / p` vertices sends at most one
quarter of the oriented edges into `u`. Here `p = partitionCount β`. -/
private lemma small_set_bound [DecidableEq V] {b u : Finset V} (hb : b ⊆ u)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r)
    (he : arcs G u u = r * (u.card : ℝ) ^ (1 + β))
    (hm : ∀ t ⊆ u, arcs G t t ≤ r * (t.card : ℝ) ^ (1 + β))
    (hsmall : (b.card : ℝ) ≤ (u.card : ℝ) / partitionCount β) :
    arcs G b u ≤ arcs G u u / 4 := by
  obtain rfl | hbne := b.eq_empty_or_nonempty
  · simpa [arcs] using div_nonneg (arcs_nonneg G u u) (by norm_num : (0 : ℝ) ≤ 4)
  let p := partitionCount β
  have hp : (0 : ℝ) < p := by exact_mod_cast partitionCount_pos β
  have h₁ : 1 ≤ (u.card : ℝ) / p := le_trans (by exact_mod_cast hbne.card_pos) hsmall
  have hpu : p ≤ u.card := by exact_mod_cast (one_le_div hp).mp h₁
  obtain ⟨P, hP, hk⟩ := Finpartition.exists_equipartition_card_eq u (partitionCount_pos β).ne' hpu
  have hsplit : arcs G b u = ∑ t ∈ P.parts, arcs G b t := by
    unfold arcs SimpleGraph.interedges
    exact_mod_cast Rel.card_interedges_finpartition_right G.Adj b P
  have hpart (t : Finset V) (ht : t ∈ P.parts) :
      (t.card : ℝ) ≤ (u.card : ℝ) / p + 1 := by
    have h := hP.card_part_le_average_add_one ht
    rw [hk] at h
    calc (t.card : ℝ) ≤ ((u.card / p : ℕ) : ℝ) + 1 := by exact_mod_cast h
         _ ≤ _ := add_le_add_left Nat.cast_div_le _
  have hpiece (t : Finset V) (ht : t ∈ P.parts) :
      arcs G b t ≤ r * (3 * u.card / p) ^ (1 + β) := by
    have hsize : ((b ∪ t).card : ℝ) ≤ 3 * u.card / p := by
      have hcap : ((b ∪ t).card : ℝ) ≤ b.card + (t.card : ℝ) := by exact_mod_cast card_union_le b t
      change (b.card : ℝ) ≤ u.card / (p : ℝ) at hsmall
      rw [mul_div_assoc]
      linarith only [hcap, hsmall, h₁, hpart t ht]
    calc arcs G b t ≤ arcs G (b ∪ t) (b ∪ t) := arcs_mono G subset_union_left subset_union_right
         _ ≤ _ := hm _ (union_subset hb (P.le ht))
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize (by linarith)) hr
  calc arcs G b u = ∑ t ∈ P.parts, arcs G b t := hsplit
       _ ≤ ∑ _t ∈ P.parts, r * (3 * u.card / p) ^ (1 + β) := sum_le_sum hpiece
       _ = p * (r * (3 * u.card / p) ^ (1 + β)) := by simp [hk, p]
       _ ≤ arcs G u u / 4 := by
         rw [he]
         exact block_scaling (Nat.cast_nonneg _) hr hp (partitionCount_large hβ)

/-- Delete vertices above `p` times the average degree. By the small-set estimate,
at least half of the original oriented edges remain. -/
private lemma trim_high [DecidableEq V] {u : Finset V} (hu : u.Nonempty)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (he : arcs G u u = r * (u.card : ℝ) ^ (1 + β))
    (hm : ∀ t ⊆ u, arcs G t t ≤ r * (t.card : ℝ) ^ (1 + β)) :
    ∃ l ⊆ u, arcs G u u / 2 ≤ arcs G l l ∧
      ∀ x ∈ l, degTo G u x ≤ partitionCount β * (arcs G u u / u.card) := by
  classical
  let p := partitionCount β
  let D := arcs G u u / u.card
  have hp : (0 : ℝ) < p := by exact_mod_cast partitionCount_pos β
  have hn : (0 : ℝ) < u.card := by exact_mod_cast hu.card_pos
  have hD : 0 < D := by dsimp [D]; rw [he]; positivity
  have hcount : (u.card : ℝ) * D = arcs G u u := by dsimp [D]; field_simp
  let b := u.filter fun x ↦ (p : ℝ) * D < degTo G u x
  have hb : b ⊆ u := filter_subset _ _
  have hsum : (b.card : ℝ) * ((p : ℝ) * D) ≤ arcs G u u := by
    calc (b.card : ℝ) * ((p : ℝ) * D) = ∑ _x ∈ b, (p : ℝ) * D := by simp
         _ ≤ ∑ x ∈ b, degTo G u x := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2.le
         _ = arcs G b u := (arcs_sum G b u).symm
         _ ≤ _ := arcs_mono G hb Subset.rfl
  have hsmall : (b.card : ℝ) ≤ (u.card : ℝ) / p := by
    apply (le_div_iff₀ hp).mpr
    apply (mul_le_mul_iff_left₀ hD).mp
    simpa only [mul_assoc, hcount] using hsum
  have hcut := small_set_bound G hb hβ hr.le he hm hsmall
  refine ⟨u \ b, sdiff_subset, ?_, ?_⟩
  · linarith [loss_bound G hb]
  · intro x hx
    exact le_of_not_gt fun h ↦ (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)

/-- A positive linear edge surplus survives low-degree pruning. Equivalently, maximize
`arcs(w,w) - 2 d |w|` over all subsets; deleting one vertex cannot improve it. -/
private lemma min_core [DecidableEq V] {l : Finset V} {d : ℝ}
    (he : 2 * d * l.card < arcs G l l) :
    ∃ s ⊆ l, s.Nonempty ∧ ∀ x ∈ s, d ≤ degTo G s x := by
  let surplus (s : Finset V) := arcs G s s - 2 * d * s.card
  obtain ⟨s, hsl, hm⟩ := exists_max_image l.powerset surplus ⟨l, mem_powerset.mpr Subset.rfl⟩
  have hpos : 0 < surplus s := (sub_pos.mpr he).trans_le (hm l (mem_powerset.mpr Subset.rfl))
  have hne : s.Nonempty := by
    by_contra! h
    simp [h, surplus, arcs] at hpos
  refine ⟨s, mem_powerset.mp hsl, hne, ?_⟩
  intro x hx
  have hsub : {x} ⊆ s := singleton_subset_iff.mpr hx
  have hdrop := loss_bound G hsub
  rw [arcs_sum G {x} s, sum_singleton] at hdrop
  have hdel := hm (s \ {x}) (mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hsl)))
  dsimp [surplus] at hdel
  have hc : ((s \ {x}).card : ℝ) + 1 = s.card := by
    rw [sdiff_singleton_eq_erase]
    exact_mod_cast card_erase_add_one hx
  linarith only [hdel, hdrop, congrArg (fun a : ℝ ↦ 2 * d * a) hc]

/-- Uniform maximum-to-minimum degree ratio. It depends only on the exponent,
not on the input density, the forbidden graph, or the number of vertices. -/
noncomputable def degreeRatio (β : ℝ) : ℕ := 8 * partitionCount β

/-- **Almost-regularization.** A graph with more than `4 c n^(1+β)` edges has a
nonempty induced subgraph on `m` vertices of minimum degree strictly greater than
`c m^β` and maximum degree at most `degreeRatio β` times its minimum degree.
There is no lower cutoff on the input size. -/
theorem exists_almostRegular_induce [Fintype V] [DecidableEq V] {β c : ℝ}
    (hβ : 0 < β) (hc : 0 < c)
    (he : 4 * c * (Fintype.card V : ℝ) ^ (1 + β) < G.edgeFinset.card) :
    ∃ s : Finset V, s.Nonempty ∧ c * (s.card : ℝ) ^ β < (G.induce (s : Set V)).minDegree ∧
      (G.induce (s : Set V)).maxDegree ≤ degreeRatio β * (G.induce (s : Set V)).minDegree := by
  have hmass : 8 * c * ((univ : Finset V).card : ℝ) ^ (1 + β) < arcs G univ univ := by
    rw [arcs_univ, card_univ]
    linarith only [he]
  have hs : (univ : Finset V).Nonempty := by
    have hpos : 0 < arcs G univ univ := lt_of_le_of_lt (by positivity) hmass
    by_contra! hempty
    simp [hempty, arcs] at hpos
  obtain ⟨u, _, hu, r, hr, heq, hm⟩ := density_witness G hs (by positivity) hmass
  have hrpos : 0 < r := lt_trans (by positivity) hr
  obtain ⟨l, hlu, hleft, hupper⟩ := trim_high G hu hβ hrpos heq hm
  let D := arcs G u u / u.card
  have hn : (0 : ℝ) < u.card := by exact_mod_cast hu.card_pos
  have hD : D = r * (u.card : ℝ) ^ β := by
    dsimp [D]
    rw [heq, Real.rpow_add hn, Real.rpow_one]
    field_simp
  have hpos : 0 < D := by rw [hD]; positivity
  have hcount : D * u.card = arcs G u u := div_mul_cancel₀ _ hn.ne'
  have hl : 2 * (D / 8) * l.card < arcs G l l := by
    calc 2 * (D / 8) * l.card ≤ 2 * (D / 8) * u.card := by
           gcongr
         _ < arcs G u u / 2 := by rw [← hcount]; nlinarith [mul_pos hpos hn]
         _ ≤ _ := hleft
  obtain ⟨s, hsl, hsne, hlow⟩ := min_core G hl
  let J := G.induce (s : Set V)
  have : Nonempty (s : Set V) := hsne.to_subtype
  obtain ⟨v, hv⟩ := J.exists_minimal_degree_vertex
  have hmin : D / 8 ≤ (J.minDegree : ℝ) := by
    rw [hv]
    exact (hlow v v.2).trans_eq (degTo_induce G s v)
  have hsu := hsl.trans hlu
  refine ⟨s, hsne, ?_, ?_⟩
  · calc c * (s.card : ℝ) ^ β ≤ c * (u.card : ℝ) ^ β := by gcongr
         _ < D / 8 := by
           rw [hD]
           linarith only [mul_lt_mul_of_pos_right hr (Real.rpow_pos_of_pos hn β)]
         _ ≤ _ := hmin
  · change J.maxDegree ≤ degreeRatio β * J.minDegree
    obtain ⟨w, hw⟩ := J.exists_maximal_degree_vertex
    rw [hw]
    have hmax : (J.degree w : ℝ) ≤ (degreeRatio β : ℝ) * J.minDegree := by
      calc (J.degree w : ℝ) = degTo G s w := (degTo_induce G s w).symm
           _ ≤ degTo G u w := degTo_mono G hsu w
           _ ≤ partitionCount β * D := hupper w (hsl w.2)
           _ = (degreeRatio β : ℝ) * (D / 8) := by simp [degreeRatio]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg _)
    exact_mod_cast hmax

/-- The almost-regular subgraph relabeled on `Fin m`, ready to use in a forbidden-
subgraph argument. `J ⊴ G` means induced containment, so no freeness assumption was
lost in the reduction. -/
theorem exists_almostRegular_free [Fintype V] {W : Type*} {H : SimpleGraph W}
    (hfree : H.Free G) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (he : 4 * c * (Fintype.card V : ℝ) ^ (1 + β) < G.edgeFinset.card) :
    ∃ m > 0, ∃ J : SimpleGraph (Fin m), ∃ _ : DecidableRel J.Adj,
      J ⊴ G ∧ H.Free J ∧ c * (m : ℝ) ^ β < J.minDegree ∧ J.maxDegree ≤ degreeRatio β * J.minDegree := by
  classical
  obtain ⟨s, hs, hlo, hhi⟩ := exists_almostRegular_induce G hβ hc he
  let L := G.induce (s : Set V)
  let J := L.overFin (Fintype.card_coe s)
  let e : L ≃g J := L.overFinIso (Fintype.card_coe s)
  have hind : J ⊴ G := e.isIndContained'.trans (Embedding.induce (s : Set V)).isIndContained
  refine ⟨s.card, hs.card_pos, J, inferInstance, hind, fun h ↦ hfree (h.trans hind.isContained), ?_, ?_⟩
  · rw [← e.minDegree_eq]
    exact hlo
  · rw [← e.maxDegree_eq, ← e.minDegree_eq]
    exact hhi

/-- Size-sensitive regularization. Using `β/2` for the density maximization forces
the output order to exceed `c n^(β/2)`, while still giving minimum degree `> c m^β`.
In particular, for fixed positive `c` the outputs grow with the inputs. -/
theorem exists_large_almostRegular_free [Fintype V] {W : Type*} {H : SimpleGraph W}
    (hfree : H.Free G) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (he : 4 * c * (Fintype.card V : ℝ) ^ (1 + β) < G.edgeFinset.card) :
    ∃ m > 0, ∃ J : SimpleGraph (Fin m), ∃ _ : DecidableRel J.Adj,
      J ⊴ G ∧ H.Free J ∧ c * (Fintype.card V : ℝ) ^ (β / 2) < m ∧
      c * (m : ℝ) ^ β < J.minDegree ∧ J.maxDegree ≤ degreeRatio (β / 2) * J.minDegree := by
  let n := Fintype.card V
  let γ := β / 2
  have hγ : 0 < γ := half_pos hβ
  have hn : (0 : ℝ) < n := by
    have hp : (0 : ℝ) < G.edgeFinset.card := lt_of_le_of_lt (by positivity) he
    by_contra! h
    have hnz : n = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
    have hz : G.edgeFinset.card ≤ 0 := by
      simpa only [← show n = Fintype.card V from rfl, hnz, Nat.choose_zero_succ] using
        G.card_edgeFinset_le_card_choose_two
    exact (Nat.cast_pos.mp hp).not_ge hz
  have he' : 4 * (c * (n : ℝ) ^ γ) * (n : ℝ) ^ (1 + γ) < G.edgeFinset.card := by
    calc 4 * (c * (n : ℝ) ^ γ) * (n : ℝ) ^ (1 + γ) = 4 * c * (n : ℝ) ^ (1 + β) := by
           rw [show 1 + β = γ + (1 + γ) by dsimp [γ]; ring, Real.rpow_add hn γ (1 + γ)]
           ring
         _ < _ := he
  obtain ⟨m, hm, J, inst, hind, hf, hmin, hmax⟩ := exists_almostRegular_free G hfree hγ
    (show 0 < c * (n : ℝ) ^ γ by positivity) he'
  have hmn : m ≤ n := by
    obtain ⟨f⟩ := hind
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 := Real.one_le_rpow (show (1 : ℝ) ≤ m by exact_mod_cast hm) hγ.le
  refine ⟨m, hm, J, inst, hind, hf, ?_, ?_, hmax⟩
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hmdeg : J.minDegree < m := by simpa only [Fintype.card_fin] using J.minDegree_lt_card
    exact ((le_mul_of_one_le_right (by positivity) hm1).trans_lt hmin).trans (by exact_mod_cast hmdeg)
  · apply lt_of_le_of_lt _ hmin
    calc c * (m : ℝ) ^ β = c * (m : ℝ) ^ γ * (m : ℝ) ^ γ := by
           rw [mul_assoc c, ← Real.rpow_add hmp, show γ + γ = β by dsimp [γ]; ring]
         _ ≤ _ := by gcongr

/-- Pointwise upper-bound reduction. It is enough to bound the minimum degree of
`H`-free graphs in the single almost-regular class associated to `β`. -/
theorem extremalNumber_le_of_almostRegular {W : Type*} (H : SimpleGraph W)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hreg : ∀ (m : ℕ), 0 < m → ∀ (J : SimpleGraph (Fin m)) [DecidableRel J.Adj],
      H.Free J → J.maxDegree ≤ degreeRatio β * J.minDegree →
      (J.minDegree : ℝ) ≤ c * (m : ℝ) ^ β) (n : ℕ) :
    (extremalNumber n H : ℝ) ≤ 4 * c * (n : ℝ) ^ (1 + β) := by
  suffices h : (extremalNumber (Fintype.card (Fin n)) H : ℝ) ≤ 4 * c * (n : ℝ) ^ (1 + β) by
    simpa only [Fintype.card_fin] using h
  apply (extremalNumber_le_iff_of_nonneg H (by positivity)).mpr
  intro G _ hfree
  by_contra! he
  obtain ⟨m, hm, J, _, _, hf, hmin, hmax⟩ := exists_almostRegular_free G hfree hβ hc
    (by simpa only [Fintype.card_fin] using he)
  exact hmin.not_ge (hreg m hm J hf hmax)

open Filter Asymptotics

/-- Big-O upper-bound reduction in the form used for Turán exponents. The degree
bound need only be proved on sufficiently large almost-regular `H`-free graphs. -/
theorem isBigO_extremalNumber_of_almostRegular {W : Type*} (H : SimpleGraph W)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hreg : ∀ᶠ m : ℕ in atTop, ∀ (J : SimpleGraph (Fin m)) [DecidableRel J.Adj],
      H.Free J → J.maxDegree ≤ degreeRatio β * J.minDegree →
      (J.minDegree : ℝ) ≤ c * (m : ℝ) ^ β) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 + β)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hreg
  let C : ℝ := max c N
  have hC : 0 < C := hc.trans_le (le_max_left _ _)
  apply IsBigO.of_bound (4 * C)
  apply Eventually.of_forall
  intro n
  have hn := Real.rpow_nonneg (n.cast_nonneg (α := ℝ)) (1 + β)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (extremalNumber n H)), abs_of_nonneg hn]
  apply extremalNumber_le_of_almostRegular H hβ hC _ n
  intro m hm J _ hf hmax
  by_cases hNm : N ≤ m
  · exact (hN m hNm J hf hmax).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hmin : J.minDegree < m := by simpa only [Fintype.card_fin] using J.minDegree_lt_card
    have hsmall : (J.minDegree : ℝ) ≤ N := by exact_mod_cast (hmin.le.trans (le_of_not_ge hNm))
    exact hsmall.trans ((le_max_right c (N : ℝ)).trans (le_mul_of_one_le_right hC.le
      (Real.one_le_rpow (by exact_mod_cast hm) hβ.le)))

/-- Contrapositive of the big-O reduction: failure of the Turán bound gives
arbitrarily large almost-regular `H`-free graphs for **each** positive density
coefficient `c`, with the same degree ratio for all `c`. -/
theorem frequently_almostRegular_free_of_not_isBigO {W : Type*} (H : SimpleGraph W)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hnot : ¬ (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 + β))) :
    ∃ᶠ m : ℕ in atTop, 0 < m ∧ ∃ J : SimpleGraph (Fin m), ∃ _ : DecidableRel J.Adj,
      H.Free J ∧ J.maxDegree ≤ degreeRatio β * J.minDegree ∧ c * (m : ℝ) ^ β < J.minDegree := by
  intro h
  apply hnot
  apply isBigO_extremalNumber_of_almostRegular H hβ hc
  filter_upwards [h, eventually_gt_atTop 0] with m hm hmpos J inst hf hmax
  exact le_of_not_gt fun hlo ↦ hm ⟨hmpos, J, inst, hf, hmax, hlo⟩

end Regularize

end Erdos571
