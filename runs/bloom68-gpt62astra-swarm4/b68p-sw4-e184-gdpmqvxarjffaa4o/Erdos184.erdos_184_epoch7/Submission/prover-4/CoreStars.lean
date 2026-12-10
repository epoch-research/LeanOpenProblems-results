import FormalConjecturesUtil

/-!
# Trimming stars and selecting balanced bipartite connector families

An edge is a pair in `A × B`; a center is in the tagged sum `A ⊕ B`, so both
sides are handled together. Only the edge families (not the ambient types)
need to be finite. All budgets and counting estimates are integers.
-/

namespace Erdos184.Core

open Finset
open scoped Classical BigOperators

variable {A B : Type*}

/-- Incidence between a tagged center and a bipartite edge. -/
def StarIncident (c : A ⊕ B) (e : A × B) : Prop := Sum.inl e.1 = c ∨ Sum.inr e.2 = c

/-- All edges of `E` incident to `c`. -/
noncomputable def starEdges (E : Finset (A × B)) (c : A ⊕ B) : Finset (A × B) :=
  E.filter (StarIncident c)

@[simp] theorem mem_starEdges {E : Finset (A × B)} {c : A ⊕ B} {e : A × B} :
    e ∈ starEdges E c ↔ e ∈ E ∧ StarIncident c e := mem_filter

/-- The degree on either side of a bipartite edge family. -/
noncomputable def starDegree (E : Finset (A × B)) (c : A ⊕ B) : ℕ := (starEdges E c).card

theorem starDegree_inl (E : Finset (A × B)) (a : A) [DecidableEq A] :
    starDegree E (.inl a) = (E.filter fun e ↦ e.1 = a).card := by
  unfold starDegree
  congr 1
  ext e
  simp [StarIncident]

theorem starDegree_inr (E : Finset (A × B)) (b : B) [DecidableEq B] :
    starDegree E (.inr b) = (E.filter fun e ↦ e.2 = b).card := by
  unfold starDegree
  congr 1
  ext e
  simp [StarIncident]

theorem starDegree_mono {H E : Finset (A × B)} (h : H ⊆ E) (c : A ⊕ B) :
    starDegree H c ≤ starDegree E c := card_le_card (filter_subset_filter _ h)

/-- Maximum degree times `k` is at most the number of surviving edges.
This includes the empty family without any division by zero. -/
def StarBalanced (E : Finset (A × B)) (k : ℕ) : Prop :=
  ∀ c, starDegree E c * k ≤ E.card

/-- A trimming is *exactly* deletion of all stars centered in `C`. The first
field prevents unused or off-cluster vertices from being included in `C`. -/
structure StarTrimming (E : Finset (A × B)) (k : ℕ) (C : Finset (A ⊕ B))
    (F : Finset (A × B)) : Prop where
  center_used : ∀ c ∈ C, ∃ e ∈ E, StarIncident c e
  mem_iff : ∀ e, e ∈ F ↔ e ∈ E ∧ Sum.inl e.1 ∉ C ∧ Sum.inr e.2 ∉ C
  balanced : StarBalanced F k

/-- Across dyadic scales use an offset of `2*k` per scale; within a scale
use a normalized linear potential. Both terms are natural numbers. -/
private def starPotential (k m : ℕ) : ℕ := 2 * k * m.log2 + m * k / 2 ^ m.log2

private lemma starPotential_lt {k : ℕ} (hk : 0 < k) (m : ℕ) :
    starPotential k m < 2 * k * (m.log2 + 1) := by
  rw [starPotential, Nat.mul_succ]
  apply Nat.add_lt_add_left
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  calc
    m * k < (2 ^ m.log2 * 2) * k :=
      Nat.mul_lt_mul_of_pos_right (by simpa only [pow_succ] using Nat.lt_log2_self (n := m)) hk
    _ = _ := by ring

/-- Deleting `d` of `m` edges, with `d*k > m`, pays for at least one center. -/
private lemma starPotential_drop {m m' d k : ℕ} (hcard : m' + d = m) (hh : m < d * k) :
    starPotential k m' < starPotential k m := by
  have hk : 0 < k := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hh)
  have hm : m ≠ 0 := by
    rintro rfl
    have hd : d = 0 := by omega
    simp [hd] at hh
  by_cases hj : m'.log2 = m.log2
  · have hstep : m' * k + 2 ^ m.log2 ≤ m * k := calc
      _ ≤ m' * k + d * k := Nat.add_le_add_left ((Nat.log2_self_le hm).trans hh.le) _
      _ = _ := by rw [← Nat.add_mul, hcard]
    unfold starPotential
    rw [hj]
    apply Nat.add_lt_add_left
    have hdiv := Nat.div_le_div_right (c := 2 ^ m.log2) hstep
    rwa [Nat.add_div_right _ (by positivity)] at hdiv
  · have hle : m'.log2 ≤ m.log2 := by
      simpa only [Nat.log2_eq_log_two] using (Nat.log_monotone (b := 2) (show m' ≤ m by omega))
    calc
      _ < 2 * k * (m'.log2 + 1) := starPotential_lt hk m'
      _ ≤ 2 * k * m.log2 := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_add_right ..

private theorem exists_star_trimming_aux (E : Finset (A × B)) (k : ℕ) :
    ∃ C F, StarTrimming E k C F ∧ C.card ≤ starPotential k E.card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : StarBalanced E k
    · exact ⟨∅, E, ⟨by simp, by simp, h⟩, by simp⟩
    · unfold StarBalanced at h
      push Not at h
      obtain ⟨c, hc⟩ := h
      let R := E \ starEdges E c
      have hs : starEdges E c ⊆ E := filter_subset ..
      have hpos : 0 < (starEdges E c).card := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hc)
      have hne := card_pos.mp hpos
      obtain ⟨C, F, htrim, hcount⟩ := ih R (sdiff_ssubset hs hne)
      refine ⟨insert c C, F, ⟨?_, ?_, htrim.balanced⟩, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · obtain ⟨e, he⟩ := hne
          exact ⟨e, mem_starEdges.mp he⟩
        · obtain ⟨e, he, hze⟩ := htrim.center_used z hz
          exact ⟨e, (mem_sdiff.mp he).1, hze⟩
      · intro e
        simp only [htrim.mem_iff, R, mem_sdiff, mem_starEdges, StarIncident, mem_insert]
        tauto
      · have hdrop := starPotential_drop (card_sdiff_add_card_eq_card hs) hc
        exact (card_insert_le c C).trans ((Nat.succ_le_succ hcount).trans hdrop)

/-- Delete stars until every surviving degree is at most `|F|/k`. This costs
at most `2*k` centers per dyadic scale of the original edge count. -/
theorem exists_star_trimming (E : Finset (A × B)) (k : ℕ) :
    ∃ C F, StarTrimming E k C F ∧ C.card ≤ 2 * k * (E.card.log2 + 1) := by
  obtain ⟨C, F, h, hc⟩ := exists_star_trimming_aux E k
  refine ⟨C, F, h, hc.trans ?_⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [starPotential]
  · exact (starPotential_lt hk E.card).le

/-- When `|E| ≤ n²`, `4*k*(log₂ n + 1)` centers suffice. -/
theorem exists_star_trimming_of_card_le_sq (E : Finset (A × B)) (k : ℕ) {n : ℕ}
    (hsize : E.card ≤ n ^ 2) :
    ∃ C F, StarTrimming E k C F ∧ C.card ≤ 4 * k * (n.log2 + 1) := by
  obtain ⟨C, F, h, hc⟩ := exists_star_trimming E k
  have hlog : E.card.log2 + 1 ≤ 2 * (n.log2 + 1) := by
    by_cases hz : E.card = 0
    · simp [hz]; omega
    · apply (Nat.log2_lt hz).mpr
      calc
        E.card ≤ n ^ 2 := hsize
        _ < (2 ^ (n.log2 + 1)) ^ 2 := by
          have hn := Nat.lt_log2_self (n := n)
          nlinarith
        _ = 2 ^ (2 * (n.log2 + 1)) := by rw [mul_comm 2, pow_mul]
  refine ⟨C, F, h, hc.trans ?_⟩
  calc
    _ ≤ 2 * k * (2 * (n.log2 + 1)) := Nat.mul_le_mul_left _ hlog
    _ = _ := by ring

variable {E F : Finset (A × B)} {C : Finset (A ⊕ B)} {k : ℕ}

theorem StarTrimming.subset (h : StarTrimming E k C F) : F ⊆ E :=
  fun e he ↦ ((h.mem_iff e).mp he).1

/-- The two (untagged) center sets both lie in the corresponding projections
of `E`. In particular, for an inter-cluster family they lie in the clusters. -/
theorem StarTrimming.centers_subset [DecidableEq A] [DecidableEq B] (h : StarTrimming E k C F) :
    C.toLeft ⊆ E.image Prod.fst ∧ C.toRight ⊆ E.image Prod.snd := by
  constructor
  · intro a ha
    obtain ⟨e, he, hinc⟩ := h.center_used (.inl a) (mem_toLeft.mp ha)
    exact mem_image.mpr ⟨e, he, by simpa [StarIncident] using hinc⟩
  · intro b hb
    obtain ⟨e, he, hinc⟩ := h.center_used (.inr b) (mem_toRight.mp hb)
    exact mem_image.mpr ⟨e, he, by simpa [StarIncident] using hinc⟩

/-- Break ties consistently in favor of the left endpoint. -/
noncomputable def starOwner (C : Finset (A ⊕ B)) (e : A × B) : A ⊕ B :=
  if Sum.inl e.1 ∈ C then .inl e.1 else .inr e.2

theorem starOwner_incident (C : Finset (A ⊕ B)) (e : A × B) : StarIncident (starOwner C e) e := by
  unfold starOwner
  split <;> simp [StarIncident]

/-- Every edge that was deleted has an assigned incident center in `C`. -/
theorem StarTrimming.owner_mem [DecidableEq (A × B)] (h : StarTrimming E k C F)
    {e : A × B} (he : e ∈ E \ F) :
    starOwner C e ∈ C := by
  obtain ⟨heE, heF⟩ := mem_sdiff.mp he
  unfold starOwner
  split_ifs with hl
  · exact hl
  · by_contra hr
    exact heF ((h.mem_iff e).mpr ⟨heE, hl, hr⟩)

/-- A disjoint star piece in the removed part (not necessarily an entire
original star if there were edges between two chosen centers). -/
noncomputable def assignedStar (E F : Finset (A × B)) (C : Finset (A ⊕ B))
    (c : A ⊕ B) : Finset (A × B) := (E \ F).filter fun e ↦ starOwner C e = c

@[simp] theorem mem_assignedStar {c : A ⊕ B} {e : A × B} :
    e ∈ assignedStar E F C c ↔ e ∈ E ∧ e ∉ F ∧ starOwner C e = c := by
  simp [assignedStar, and_assoc]

theorem assignedStar_subset (E F : Finset (A × B)) (C : Finset (A ⊕ B)) (c : A ⊕ B) :
    assignedStar E F C c ⊆ starEdges E c := by
  intro e he
  obtain ⟨hem, rfl⟩ := mem_filter.mp he
  exact mem_starEdges.mpr ⟨(mem_sdiff.mp hem).1, starOwner_incident C e⟩

theorem assignedStar_pairwiseDisjoint (E F : Finset (A × B)) (C : Finset (A ⊕ B)) :
    (C : Set (A ⊕ B)).PairwiseDisjoint (assignedStar E F C) := by
  intro x _ y _ hxy
  exact disjoint_left.mpr fun e hx hy ↦ hxy ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

theorem StarTrimming.biUnion_assignedStar [DecidableEq (A × B)] (h : StarTrimming E k C F) :
    C.biUnion (assignedStar E F C) = E \ F := by
  ext e
  constructor
  · intro he
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp he
    obtain ⟨heE, heF, _⟩ := mem_assignedStar.mp hc
    exact mem_sdiff.mpr ⟨heE, heF⟩
  · intro he
    exact mem_biUnion.mpr ⟨_, h.owner_mem he,
      mem_assignedStar.mpr ⟨(mem_sdiff.mp he).1, (mem_sdiff.mp he).2, rfl⟩⟩

/-- A smaller concentration parameter (for instance an integer polylogarithm)
inherits the same relative-degree bound. -/
theorem StarBalanced.degree_mul_le_of_le (h : StarBalanced E k) {s : ℕ} (hs : s ≤ k)
    (c : A ⊕ B) : starDegree E c * s ≤ E.card :=
  (Nat.mul_le_mul_left _ hs).trans (h c)

/-- The small-family degree cutoff when `n ≤ k*D`. -/
theorem StarBalanced.degree_le_small (h : StarBalanced E k) {D n : ℕ} (hk : 0 < k)
    (hn : n ≤ k * D) (hsmall : E.card ≤ n) (c : A ⊕ B) : starDegree E c ≤ D :=
  Nat.le_of_mul_le_mul_right ((h c).trans (hsmall.trans (hn.trans_eq (Nat.mul_comm k D)))) hk

/-- A division-free large-family degree cutoff; in fact it holds at every size. -/
theorem StarBalanced.degree_mul_size_le (h : StarBalanced E k) {D n : ℕ} (hn : n ≤ k * D)
    (c : A ⊕ B) : starDegree E c * n ≤ D * E.card := calc
  _ ≤ starDegree E c * (k * D) := Nat.mul_le_mul_left _ hn
  _ = D * (starDegree E c * k) := by ring
  _ ≤ _ := Nat.mul_le_mul_left _ (h c)

/-- The real-valued degree bound for arbitrary real proxy `D` and sampling
scale `s`, assuming `n ≤ k*D` and `s ≤ k`. -/
theorem StarBalanced.degree_le_min_of_real_scale (h : StarBalanced E k) {D s : ℝ} {n : ℕ}
    (hs : 0 < s) (hsk : s ≤ k) (hn : 0 < n) (hD : 0 ≤ D) (hnD : (n : ℝ) ≤ k * D) (c : A ⊕ B) :
    (starDegree E c : ℝ) ≤ min ((E.card : ℝ) / s) (D * max 1 ((E.card : ℝ) / n)) := by
  have hdeg : (starDegree E c : ℝ) * k ≤ E.card := by exact_mod_cast h c
  apply le_min
  · apply (le_div_iff₀ hs).mpr
    exact (mul_le_mul_of_nonneg_left hsk (by positivity)).trans hdeg
  · calc
      _ ≤ D * E.card / n := (le_div_iff₀ (by exact_mod_cast hn)).mpr <| calc
        _ ≤ (starDegree E c : ℝ) * (k * D) := mul_le_mul_of_nonneg_left hnD (by positivity)
        _ = D * ((starDegree E c : ℝ) * k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdeg hD
      _ = D * ((E.card : ℝ) / n) := mul_div_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) hD

/-- The real-valued minimum bound, with no floor loss: use `s = L * log n`
whenever this is positive and at most `k`. -/
theorem StarBalanced.degree_le_min (h : StarBalanced E k) {D n : ℕ}
    {s : ℝ} (hs : 0 < s) (hsk : s ≤ k) (hn : 0 < n) (hnD : n ≤ k * D) (c : A ⊕ B) :
    (starDegree E c : ℝ) ≤ min ((E.card : ℝ) / s) ((D : ℝ) * max 1 ((E.card : ℝ) / n)) :=
  h.degree_le_min_of_real_scale hs hsk hn (Nat.cast_nonneg D) (by exact_mod_cast hnD) c

/- Greedy selection avoiding saturated centers -/

/-- The finite set of all tagged endpoints, even in infinite ambient types. -/
noncomputable def starCenters (E : Finset (A × B)) : Finset (A ⊕ B) :=
  (E.image Prod.fst).disjSum (E.image Prod.snd)

theorem StarIncident.mem_starCenters {e : A × B} {c : A ⊕ B} (hc : StarIncident c e)
    (he : e ∈ E) : c ∈ starCenters E := by
  rcases hc with rfl | rfl
  · exact inl_mem_disjSum.mpr (mem_image_of_mem _ he)
  · exact inr_mem_disjSum.mpr (mem_image_of_mem _ he)

/-- Handshaking restricted to any set of centers: each edge contributes at most twice. -/
theorem sum_starDegree_le (E : Finset (A × B)) (C : Finset (A ⊕ B)) :
    (∑ c ∈ C, starDegree E c) ≤ 2 * E.card := by
  calc
    _ = ∑ e ∈ E, (C.filter fun c ↦ StarIncident c e).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow StarIncident
    _ ≤ ∑ _e ∈ E, 2 := by
      refine sum_le_sum fun e _ ↦ ?_
      calc
        _ ≤ ({Sum.inl e.1, Sum.inr e.2} : Finset (A ⊕ B)).card := by
          refine card_le_card fun z hz ↦ ?_
          rcases (mem_filter.mp hz).2 with rfl | rfl <;> simp
        _ = 2 := card_pair (by simp)
    _ = _ := by simp [Nat.mul_comm]

/-- A deterministic sum-of-squares proxy for bounded differences. -/
theorem StarBalanced.sum_sq_degree_mul_le (h : StarBalanced E k) (C : Finset (A ⊕ B)) :
    (∑ c ∈ C, starDegree E c ^ 2) * k ≤ 2 * E.card ^ 2 := by
  rw [sum_mul]
  calc
    _ ≤ ∑ c ∈ C, starDegree E c * E.card := sum_le_sum fun c _ ↦ by
      rw [pow_two, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (h c)
    _ = (∑ c ∈ C, starDegree E c) * E.card := (sum_mul ..).symm
    _ ≤ (2 * E.card) * E.card := Nat.mul_le_mul_right _ (sum_starDegree_le E C)
    _ = _ := by ring

/-- The test for a greedy extension. Vertices of load at least `b` account
for at most `2*|T|/b` centers. The union of their stars costs at most `μ/k`
edges per center, in addition to the `|T|` previously used edges. -/
private theorem exists_edge_avoiding_saturated {H T : Finset (A × B)} {μ b : ℕ}
    (hdeg : ∀ c, starDegree H c * k ≤ μ)
    (hroom : T.card * (b * k + 2 * μ) < H.card * (b * k)) :
    ∃ e ∈ H, e ∉ T ∧ ∀ c, StarIncident c e → starDegree T c < b := by
  let S := (starCenters H).filter fun c ↦ b ≤ starDegree T c
  let U := S.biUnion (starEdges H)
  have hS : S.card * b ≤ 2 * T.card := calc
    _ = ∑ _c ∈ S, b := by simp
    _ ≤ ∑ c ∈ S, starDegree T c := sum_le_sum fun _ hc ↦ (mem_filter.mp hc).2
    _ ≤ _ := sum_starDegree_le T S
  have hU : U.card * k ≤ S.card * μ := calc
    _ ≤ (∑ c ∈ S, starDegree H c) * k := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ c ∈ S, starDegree H c * k := sum_mul ..
    _ ≤ ∑ _c ∈ S, μ := sum_le_sum fun c _ ↦ hdeg c
    _ = _ := by simp
  have hblock : U.card * (b * k) ≤ 2 * T.card * μ := calc
    _ = (U.card * k) * b := by ring
    _ ≤ (S.card * μ) * b := Nat.mul_le_mul_right _ hU
    _ = (S.card * b) * μ := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hS
  have hlt : (T ∪ U).card < H.card := by
    by_contra! hl
    exact hroom.not_ge <| calc
      _ ≤ (T.card + U.card) * (b * k) := Nat.mul_le_mul_right _ (hl.trans (card_union_le ..))
      _ = T.card * (b * k) + U.card * (b * k) := Nat.add_mul ..
      _ ≤ T.card * (b * k) + 2 * T.card * μ := Nat.add_le_add_left hblock _
      _ = _ := by ring
  obtain ⟨e, he, hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_union, not_or] at hout
  refine ⟨e, he, hout.1, fun c hce ↦ ?_⟩
  by_contra! hb
  exact hout.2 (mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨hce.mem_starCenters he, hb⟩,
    mem_starEdges.mpr ⟨he, hce⟩⟩)

/-- Select exactly `t` distinct candidate edges under the general greedy
capacity inequality. The degree reference `μ` need not equal `H.card`:
for instance, it can be the size of a family containing `H`. -/
theorem exists_bounded_degree_subset_of_capacity (H : Finset (A × B)) {μ b t : ℕ}
    (hk : 0 < k) (hb : 0 < b) (hdeg : ∀ c, starDegree H c * k ≤ μ)
    (hroom : t * (b * k + 2 * μ) ≤ H.card * (b * k)) :
    ∃ T ⊆ H, T.card = t ∧ ∀ c, starDegree T c ≤ b := by
  induction t with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp [starDegree, starEdges]⟩
  | succ i ih =>
    have hi : i * (b * k + 2 * μ) < H.card * (b * k) :=
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)).trans_le hroom
    obtain ⟨T, hTH, hTi, hTb⟩ := ih hi.le
    obtain ⟨e, heH, heT, hfresh⟩ := exists_edge_avoiding_saturated hdeg (by rwa [hTi])
    refine ⟨insert e T, insert_subset heH hTH, by simp [heT, hTi], fun c ↦ ?_⟩
    by_cases hce : StarIncident c e
    · have hn : e ∉ starEdges T c := fun hz ↦ heT (mem_starEdges.mp hz).1
      have hstep : starDegree (insert e T) c = starDegree T c + 1 := by
        simp only [starDegree, starEdges, filter_insert, if_pos hce]
        exact card_insert_of_notMem hn
      rw [hstep]
      exact hfresh c hce
    · simpa only [starDegree, starEdges, filter_insert, if_neg hce] using hTb c

/-- A large candidate subfamily always admits an exact-size balanced selection.
Here `r` is the inverse density, e.g. `r = 10`. There is *no half-size
restriction*: for `2*t > |H|`, all of `H` already meets the load budget. -/
theorem StarBalanced.exists_balanced_subset (h : StarBalanced F k) {H : Finset (A × B)}
    {r b t : ℕ} (hk : 0 < k) (hHF : H ⊆ F) (hfrac : F.card ≤ r * H.card)
    (ht : t ≤ H.card) (hbudget : 4 * r * t ≤ b * k) :
    ∃ T ⊆ H, T.card = t ∧ ∀ c, starDegree T c ≤ b := by
  rcases t.eq_zero_or_pos with rfl | htpos
  · exact ⟨∅, empty_subset _, rfl, by simp [starDegree, starEdges]⟩
  have hdeg : ∀ c, starDegree H c * k ≤ F.card := fun c ↦
    (Nat.mul_le_mul_right _ (starDegree_mono hHF c)).trans (h c)
  by_cases hs : 2 * t ≤ H.card
  · have hr : 0 < r :=
      Nat.pos_of_mul_pos_right (htpos.trans_le (ht.trans ((card_le_card hHF).trans hfrac)))
    have hb : 0 < b := Nat.pos_of_mul_pos_right ((by positivity : 0 < 4 * r * t).trans_le hbudget)
    apply exists_bounded_degree_subset_of_capacity H hk hb hdeg
    have h₁ := Nat.mul_le_mul_right (b * k) hs
    have h₂ : 4 * t * F.card ≤ H.card * (b * k) := calc
      _ ≤ (4 * t) * (r * H.card) := Nat.mul_le_mul_left _ hfrac
      _ = H.card * (4 * r * t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hbudget
    nlinarith only [h₁, h₂]
  · obtain ⟨T, hTH, hT⟩ := exists_subset_card_eq ht
    refine ⟨T, hTH, hT, fun c ↦ Nat.le_of_mul_le_mul_right ?_ hk⟩
    calc
      starDegree T c * k ≤ starDegree H c * k := Nat.mul_le_mul_right _ (starDegree_mono hTH c)
      _ ≤ F.card := hdeg c
      _ ≤ r * H.card := hfrac
      _ ≤ r * (2 * t) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4 * r * t := by nlinarith
      _ ≤ b * k := hbudget

/-- Packaged budget for demands of size `t ≤ M`; set `M = n*C` and `r = 10`
to obtain load at most `40*(n*C)/k + 1` on both sides. -/
theorem StarBalanced.exists_balanced_connectors (h : StarBalanced F k) {H : Finset (A × B)}
    {r t M : ℕ} (hk : 0 < k) (hHF : H ⊆ F) (hfrac : F.card ≤ r * H.card)
    (ht : t ≤ H.card) (hM : t ≤ M) :
    ∃ T ⊆ H, T.card = t ∧ ∀ c, starDegree T c ≤ 4 * r * M / k + 1 := by
  apply h.exists_balanced_subset hk hHF hfrac ht
  calc
    _ ≤ 4 * r * M := Nat.mul_le_mul_left _ hM
    _ ≤ k * (4 * r * M / k + 1) := (Nat.lt_mul_div_succ _ hk).le
    _ = _ := Nat.mul_comm ..

/-- Integer power-scale version: if `n ≤ k*D` and `t ≤ n*C₀`, the simple
budget `4*r*C₀*D` suffices, with no rounding term. -/
theorem StarBalanced.exists_balanced_connectors_of_scale (h : StarBalanced F k)
    {H : Finset (A × B)} {r t n C₀ D : ℕ} (hk : 0 < k) (hHF : H ⊆ F)
    (hfrac : F.card ≤ r * H.card) (ht : t ≤ H.card) (hdemand : t ≤ n * C₀) (hnD : n ≤ k * D) :
    ∃ T ⊆ H, T.card = t ∧ ∀ c, starDegree T c ≤ 4 * r * C₀ * D := by
  apply h.exists_balanced_subset hk hHF hfrac ht
  calc
    _ ≤ 4 * r * (n * C₀) := Nat.mul_le_mul_left _ hdemand
    _ ≤ 4 * r * ((k * D) * C₀) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnD)
    _ = _ := by ring

open Filter

private lemma eventually_const_mul_log_le_rpow (L : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, L * Real.log n ≤ (n : ℝ) ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).const_mul_left L
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h.bound (c := 1) (by norm_num))]
    with n hn
  refine (le_abs_self _).trans ?_
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)] using hn

private lemma eventually_star_log_factor :
    ∀ᶠ n : ℕ in atTop, 8 * ((n.log2 : ℝ) + 1) ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_const_mul_log_le_rpow (16 / Real.log 2) (a := 1/100) (by norm_num)] with n hn hg
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn₁ : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog := Real.log2_le_logb n
  rw [Real.logb] at hlog
  calc
    _ ≤ 8 * (Real.log n / Real.log 2 + 1) := by linarith
    _ ≤ (16 / Real.log 2) * Real.log n := by field_simp; linarith
    _ ≤ _ := hg

/-- For all sufficiently large `n` one may take `k = ⌈n^(2/5)⌉`. The
threshold is uniform in both vertex types and the edge family: the number
of centers is at most `n^(41/100)` and the real degree cutoff has exactly
`D = n^(3/5)` (without rounding `D`). -/
theorem eventually_exists_star_trimming (L : ℝ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y : Type*} (E : Finset (X × Y)), E.card ≤ n ^ 2 →
      ∃ C F, StarTrimming E ⌈(n : ℝ) ^ (2 / 5 : ℝ)⌉₊ C F ∧
        (C.card : ℝ) ≤ (n : ℝ) ^ (41 / 100 : ℝ) ∧
        ∀ c, (starDegree F c : ℝ) ≤ min ((F.card : ℝ) / (L * Real.log n))
          ((n : ℝ) ^ (3 / 5 : ℝ) * max 1 ((F.card : ℝ) / n)) := by
  filter_upwards [eventually_ge_atTop 2, eventually_const_mul_log_le_rpow L (a := 2/5) (by norm_num),
    eventually_star_log_factor] with n hn hscale hlog
  intro X Y E hE
  let k := ⌈(n : ℝ) ^ (2 / 5 : ℝ)⌉₊
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk₁ : (n : ℝ) ^ (2 / 5 : ℝ) ≤ k := Nat.le_ceil _
  have hk₂ : (k : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 5 : ℝ) := by
    have h₁ := Nat.ceil_lt_add_one (Real.rpow_nonneg hn₀.le (2 / 5 : ℝ))
    have h₂ := Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 2 / 5)
    change (⌈_⌉₊ : ℝ) ≤ _
    linarith
  obtain ⟨C, F, h, hC⟩ := exists_star_trimming_of_card_le_sq E k hE
  refine ⟨C, F, h, ?_, ?_⟩
  · have hcount : (C.card : ℝ) ≤ 4 * k * (n.log2 + 1 : ℝ) := by exact_mod_cast hC
    calc
      _ ≤ 4 * (k : ℝ) * (n.log2 + 1 : ℝ) := hcount
      _ ≤ (n : ℝ) ^ (2 / 5 : ℝ) * (8 * (n.log2 + 1 : ℝ)) := by
        nlinarith only [mul_le_mul_of_nonneg_right hk₂ (by positivity : 0 ≤ (n.log2 + 1 : ℝ))]
      _ ≤ (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  · intro c
    apply h.balanced.degree_le_min_of_real_scale (mul_pos hL (Real.log_pos (by exact_mod_cast (show 1 < n by omega))))
      (hscale.trans hk₁) (by omega) (by positivity) _ c
    calc
      (n : ℝ) = (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hn₀]; norm_num
      _ ≤ (k : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_right hk₁ (by positivity)

end Erdos184.Core
