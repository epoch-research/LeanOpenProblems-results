import Submission.ColoredLift.DegreePotential

/-!
# Vertex-degree profiles for colored lifts

Partition original edges by the dyadic level of their minimum **original**
endpoint degree. Each bin is decomposed on its actual vertex support using the
average-degree potential. The lifted edge sets are disjoint even when colors
recur across bins, so their exact decompositions can be assembled. The result
is at most `12 * ∑ a, (Nat.log 2 (H.degree a + 1) + 1)^3` pieces. Main APIs:
`decomposition_degree_profile` and `exists_decomposition_degree_profile`.

The arithmetic accounting follows the finite-incidence and minimum-degree
owner argument of `DegreeProfile21` (shared supporting source). Here the
sharper per-bin weight `(i+1)^2` permits a cubic degree-rank bound without an
additional factor four. No online phase or global linear theorem is asserted.
-/

namespace ColoredLift

open SimpleGraph
open scoped BigOperators

section ColoredSupport

variable {V A B : Type*} {H : SimpleGraph A} {c : Sym2 A → B}

/-- Injectively pull back a proper coloring, keeping the original color type. -/
lemma Proper.comap (hp : Proper H c) (f : V → A) (hf : Function.Injective f) :
    Proper (H.comap f) (fun e => c (Sym2.map f e)) := by
  intro e g he hg x hxe hxg hc
  apply Sym2.map.injective hf
  have he' : Sym2.map f e ∈ H.edgeSet := by
    induction e using Sym2.ind with
    | _ u v => exact he
  have hg' : Sym2.map f g ∈ H.edgeSet := by
    induction g using Sym2.ind with
    | _ u v => exact hg
  exact hp he' hg' (Sym2.mem_map.mpr ⟨x, hxe, rfl⟩)
    (Sym2.mem_map.mpr ⟨x, hxg, rfl⟩) hc

/-- Incidences pull back exactly when the map covers the original edge support. -/
lemma incidence_comap_of_support (H : SimpleGraph A) (c : Sym2 A → B)
    (f : V → A) (hf : Function.Injective f)
    (hs : ∀ u v, H.Adj u v → u ∈ Set.range f) (x : V) (b : B) :
    Incidence (H.comap f) (fun e => c (Sym2.map f e)) x b ↔
      Incidence H c (f x) b := by
  constructor
  · rintro ⟨e, he, hx, hc⟩
    refine ⟨Sym2.map f e, ?_, Sym2.mem_map.mpr ⟨x, hx, rfl⟩, hc⟩
    induction e using Sym2.ind with
    | _ u v => exact he
  · rintro ⟨e, he, hx, hc⟩
    rw [← image_edgeSet_comap H f hs] at he
    obtain ⟨g, hg, rfl⟩ := he
    obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.mp hx
    exact ⟨g, hg, hf hyx ▸ hy, hc⟩

/-- Pullback of a lift is the lift of the support pullback. -/
lemma graph_comap_of_support (H : SimpleGraph A) (c : Sym2 A → B)
    (f : V → A) (hf : Function.Injective f)
    (hs : ∀ u v, H.Adj u v → u ∈ Set.range f) :
    graph (H.comap f) (fun e => c (Sym2.map f e)) =
      (graph H c).comap (Sum.map f id) := by
  ext (u | b) (v | d)
  · rfl
  · exact incidence_comap_of_support H c f hf hs u d
  · exact incidence_comap_of_support H c f hf hs v b
  · rfl

/-- Restricting only original vertices is enough: every color vertex is retained. -/
lemma graph_supported_on_sum (H : SimpleGraph A) (c : Sym2 A → B) (f : V → A)
    (hs : ∀ u v, H.Adj u v → u ∈ Set.range f) :
    ∀ u v, (graph H c).Adj u v → u ∈ Set.range (Sum.map f (id : B → B)) := by
  rintro (u | b) (v | d) huv
  · exact huv.elim
  · obtain ⟨e, he, hue, _⟩ := huv
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue
    obtain ⟨x, rfl⟩ := hs u v he
    exact ⟨Sum.inl x, rfl⟩
  · exact ⟨Sum.inr b, rfl⟩
  · exact huv.elim

/-- Transport a colored-lift decomposition from any injective original-vertex support. -/
lemma HasDecomposition.of_colored_support [Fintype V] [Fintype A] [Fintype B]
    (f : V → A) (hf : Function.Injective f)
    (hs : ∀ u v, H.Adj u v → u ∈ Set.range f) {bound : ℕ}
    (h : HasDecomposition (graph (H.comap f) (fun e => c (Sym2.map f e))) bound) :
    HasDecomposition (graph H c) bound := by
  rw [graph_comap_of_support H c f hf hs] at h
  exact h.map (Hom.comap (Sum.map f id) (graph H c)) (hf.sumMap Function.injective_id)
    (image_edgeSet_comap (graph H c) _ (graph_supported_on_sum H c f hs))

open scoped Classical in
/-- The sparse-level bound on an arbitrary original-vertex support.
The number of ambient vertices and the number of colors do not enter the bound. -/
theorem decomposition_of_support_edge_le_dyadic [Fintype V] [Fintype A] [Fintype B]
    (H : SimpleGraph A) (c : Sym2 A → B) (hp : Proper H c)
    (f : V → A) (hf : Function.Injective f)
    (hs : ∀ u v, H.Adj u v → u ∈ Set.range f) (j : ℕ)
    (hm : H.edgeFinset.card ≤ Fintype.card V * 2 ^ (j + 1)) :
    HasDecomposition (graph H c) (12 * Fintype.card V * (j + 1) ^ 2) := by
  classical
  apply HasDecomposition.of_colored_support f hf hs
  apply decomposition_of_edge_le_dyadic (H.comap f) (fun e => c (Sym2.map f e))
    (hp.comap f hf) j
  have hc := card_edges_comap_of_support H f hf hs
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hc hm ⊢
  exact hc.trans_le hm

end ColoredSupport

section FiniteAssembly

variable {I V A B : Type*}

/-- Lifting commutes with the union of a finite family of original edge sets. -/
lemma graph_finset_sup (s : Finset I) (K : I → SimpleGraph A) (c : Sym2 A → B) :
    graph (s.sup K) c = s.sup (fun i => graph (K i) c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sup_insert, graph_sup, ih]

/-- Exact decompositions of pairwise edge-disjoint graphs combine with additive cost. -/
lemma HasDecomposition.finset_sup [Fintype V] (s : Finset I)
    (K : I → SimpleGraph V) (cost : I → ℕ)
    (hd : Set.PairwiseDisjoint (s : Set I) K)
    (h : ∀ i ∈ s, HasDecomposition (K i) (cost i)) :
    HasDecomposition (s.sup K) (∑ i ∈ s, cost i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.sum_empty]
    exact ⟨∅, by simp, by simp [IsDecomposition], by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have hd' : Set.PairwiseDisjoint (s : Set I) K :=
      fun a ha b hb hab => hd (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
    have h' : ∀ a ∈ s, HasDecomposition (K a) (cost a) :=
      fun a ha => h a (Finset.mem_insert_of_mem ha)
    apply (h i (Finset.mem_insert_self i s)).union (ih hd' h')
      le_sup_left le_sup_right ?_ rfl
    exact Finset.disjoint_sup_right.mpr (fun a ha =>
      hd (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem ha) (by
        intro heq
        exact hi (heq ▸ ha)))

/-- Concatenate lifted partitions; colors may recur in different groups. -/
lemma HasDecomposition.lift_partition [Fintype A] [Fintype B]
    (H : SimpleGraph A) (c : Sym2 A → B) (hp : Proper H c)
    (s : Finset I) (K : I → SimpleGraph A) (cost : I → ℕ)
    (hle : ∀ i ∈ s, K i ≤ H) (hd : Set.PairwiseDisjoint (s : Set I) K)
    (hcover : s.sup K = H)
    (h : ∀ i ∈ s, HasDecomposition (graph (K i) c) (cost i)) :
    HasDecomposition (graph H c) (∑ i ∈ s, cost i) := by
  rw [← hcover, graph_finset_sup]
  apply HasDecomposition.finset_sup s (fun i => graph (K i) c) cost ?_ h
  intro i hi j hj hij
  exact graph_disjoint hp (hle i hi) (hle j hj) (hd hi hj hij)

end FiniteAssembly

end ColoredLift

namespace ColoredLift.DegreeProfile

open scoped BigOperators

variable {V E : Type*}

/-- A positive natural logarithmic rank, including at degree zero. -/
def degreeRank (d : ℕ) : ℕ := Nat.log 2 (d + 1) + 1

/-- A vertex can occupy only levels strictly smaller than its degree rank. -/
lemma level_lt_degreeRank {i d : ℕ} (h : 2 ^ i ≤ d) : i < degreeRank d := by
  have hi : i ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide) h
  have hm : Nat.log 2 d ≤ Nat.log 2 (d + 1) := Nat.log_mono_right (by omega)
  unfold degreeRank
  omega

open scoped Classical in
/-- Double-count the weighted incidences of a finite family of supports. -/
lemma sum_card_weight_eq_sum_incidence [Fintype V]
    (I : Finset ℕ) (S : ℕ → Finset V) (w : ℕ → ℕ) :
    (∑ i ∈ I, (S i).card * w i) =
      ∑ x, ∑ i ∈ I with x ∈ S i, w i := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ x, if x ∈ S i then w i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Finset.sum_ite_mem]
    _ = ∑ x, ∑ i ∈ I, if x ∈ S i then w i else 0 := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_filter]

/-- Support weights `(i+1)^p` sum to at most the `(p+1)`st degree-rank moment. -/
lemma sum_support_weight_le [Fintype V]
    (I : Finset ℕ) (S : ℕ → Finset V) (d : V → ℕ) (p : ℕ)
    (hlevel : ∀ i ∈ I, ∀ x ∈ S i, 2 ^ i ≤ d x) :
    (∑ i ∈ I, (S i).card * (i + 1) ^ p) ≤
      ∑ x, degreeRank (d x) ^ (p + 1) := by
  classical
  rw [sum_card_weight_eq_sum_incidence]
  apply Finset.sum_le_sum
  intro x _
  have hsub : I.filter (fun i => x ∈ S i) ⊆ Finset.range (degreeRank (d x)) := by
    intro i hi
    obtain ⟨hiI, hix⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_range.mpr (level_lt_degreeRank (hlevel i hiI x hix))
  have hcard : (I.filter (fun i => x ∈ S i)).card ≤ degreeRank (d x) := by
    simpa using Finset.card_le_card hsub
  calc
    _ ≤ ∑ _i ∈ I.filter (fun i => x ∈ S i), degreeRank (d x) ^ p := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hiI, hix⟩ := Finset.mem_filter.mp hi
      exact Nat.pow_le_pow_left (level_lt_degreeRank (hlevel i hiI x hix)) p
    _ = (I.filter (fun i => x ∈ S i)).card * degreeRank (d x) ^ p := by simp
    _ ≤ degreeRank (d x) * degreeRank (d x) ^ p := Nat.mul_le_mul_right _ hcard
    _ = degreeRank (d x) ^ (p + 1) := by rw [pow_succ, Nat.mul_comm]

/-- Frozen endpoint data; degree bounds count all original incidences, not bin degrees. -/
structure DegreeData (V E : Type*) [DecidableEq V] [DecidableEq E] where
  edges : Finset E
  left : E → V
  right : E → V
  degree : V → ℕ
  degree_bound : ∀ x, (edges.filter (fun e => left e = x ∨ right e = x)).card ≤ degree x

namespace DegreeData

variable [DecidableEq V] [DecidableEq E]

/-- Dyadic minimum of the two frozen endpoint degrees. -/
def level (D : DegreeData V E) (e : E) : ℕ :=
  Nat.log 2 (min (D.degree (D.left e)) (D.degree (D.right e)))

/-- Only finitely many levels are occupied. -/
def indices (D : DegreeData V E) : Finset ℕ := D.edges.image D.level

/-- The edges at one minimum-degree level. -/
def group (D : DegreeData V E) (i : ℕ) : Finset E := D.edges.filter (D.level · = i)

/-- Actual endpoints of the group, not the global degree bin. -/
def support (D : DegreeData V E) (i : ℕ) : Finset V :=
  (D.group i).biUnion (fun e => {D.left e, D.right e})

/-- Low vertices must be restricted to the group's support. -/
def low (D : DegreeData V E) (i : ℕ) : Finset V :=
  (D.support i).filter (fun x => 2 ^ i ≤ D.degree x ∧ D.degree x < 2 ^ (i + 1))

/-- Charge an edge to an endpoint of minimum original degree. -/
def owner (D : DegreeData V E) (e : E) : V :=
  if D.degree (D.left e) ≤ D.degree (D.right e) then D.left e else D.right e

@[simp] lemma mem_group (D : DegreeData V E) (i : ℕ) (e : E) :
    e ∈ D.group i ↔ e ∈ D.edges ∧ D.level e = i := Finset.mem_filter

@[simp] lemma mem_support (D : DegreeData V E) (i : ℕ) (x : V) :
    x ∈ D.support i ↔ ∃ e ∈ D.group i, x = D.left e ∨ x = D.right e := by
  simp [support]

@[simp] lemma mem_low (D : DegreeData V E) (i : ℕ) (x : V) :
    x ∈ D.low i ↔ x ∈ D.support i ∧ 2 ^ i ≤ D.degree x ∧ D.degree x < 2 ^ (i + 1) := by
  simp [low]

lemma owner_endpoint (D : DegreeData V E) (e : E) :
    D.owner e = D.left e ∨ D.owner e = D.right e := by
  unfold owner
  split_ifs <;> simp

lemma degree_owner (D : DegreeData V E) (e : E) :
    D.degree (D.owner e) = min (D.degree (D.left e)) (D.degree (D.right e)) := by
  unfold owner
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))).symm

/-- Occupied endpoints have positive frozen degree. -/
lemma endpoint_degree_pos (D : DegreeData V E) {e : E} (he : e ∈ D.edges)
    {x : V} (hx : x = D.left e ∨ x = D.right e) : 0 < D.degree x := by
  have hmem : e ∈ D.edges.filter (fun f => D.left f = x ∨ D.right f = x) := by
    exact Finset.mem_filter.mpr ⟨he, hx.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨e, hmem⟩) (D.degree_bound x)

/-- Distinct bins have disjoint original edge-token sets. -/
lemma group_disjoint (D : DegreeData V E) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (D.group i) (D.group j) := by
  apply Finset.disjoint_left.mpr
  intro e hei hej
  exact hij (((D.mem_group i e).mp hei).2.symm.trans ((D.mem_group j e).mp hej).2)

/-- Every original edge occurs in exactly one of the finitely many bins. -/
lemma biUnion_groups (D : DegreeData V E) : D.indices.biUnion D.group = D.edges := by
  ext e
  simp only [Finset.mem_biUnion, mem_group]
  constructor
  · rintro ⟨i, _, he, _⟩
    exact he
  · intro he
    exact ⟨D.level e, Finset.mem_image_of_mem D.level he, he, rfl⟩

lemma owner_mem_low (D : DegreeData V E) {i : ℕ} {e : E} (he : e ∈ D.group i) :
    D.owner e ∈ D.low i := by
  obtain ⟨heE, hei⟩ := (D.mem_group i e).mp he
  have hpos : D.degree (D.owner e) ≠ 0 :=
    Nat.ne_of_gt (D.endpoint_degree_pos heE (D.owner_endpoint e))
  have hlog : Nat.log 2 (D.degree (D.owner e)) = i := by
    rw [D.degree_owner]
    exact hei
  refine (D.mem_low i (D.owner e)).mpr ⟨?_, ?_, ?_⟩
  · exact (D.mem_support i (D.owner e)).mpr ⟨e, he, D.owner_endpoint e⟩
  · rw [← hlog]
    exact Nat.pow_log_le_self 2 hpos
  · rw [← hlog]
    exact Nat.lt_pow_succ_log_self (by decide) _

/-- Both endpoints satisfy the bin's lower cutoff, including the high endpoint. -/
lemma support_degree_lower (D : DegreeData V E) {i : ℕ} {x : V}
    (hx : x ∈ D.support i) : 2 ^ i ≤ D.degree x := by
  obtain ⟨e, he, hx⟩ := (D.mem_support i x).mp hx
  have howner := ((D.mem_low i (D.owner e)).mp (D.owner_mem_low he)).2.1
  rw [D.degree_owner] at howner
  rcases hx with rfl | rfl
  · exact howner.trans (min_le_left _ _)
  · exact howner.trans (min_le_right _ _)

/-- Count each edge once, at its low-degree owner. -/
lemma card_group_le_sum_low_degrees (D : DegreeData V E) (i : ℕ) :
    (D.group i).card ≤ ∑ x ∈ D.low i, D.degree x := by
  have hmaps : Set.MapsTo D.owner (D.group i) (D.low i) := by
    intro e he
    exact D.owner_mem_low he
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_le_sum
  intro x _
  apply le_trans (Finset.card_le_card ?_) (D.degree_bound x)
  intro e he
  obtain ⟨heg, hex⟩ := Finset.mem_filter.mp he
  have heE := ((D.mem_group i e).mp heg).1
  refine Finset.mem_filter.mpr ⟨heE, ?_⟩
  have ho := D.owner_endpoint e
  rw [hex] at ho
  exact ho.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

/-- Every bin has the division-free density needed by the degree potential. -/
lemma card_group_le_pow_mul_card_support (D : DegreeData V E) (i : ℕ) :
    (D.group i).card ≤ 2 ^ (i + 1) * (D.support i).card := by
  calc
    _ ≤ ∑ x ∈ D.low i, D.degree x := D.card_group_le_sum_low_degrees i
    _ ≤ ∑ _x ∈ D.low i, 2 ^ (i + 1) := by
      apply Finset.sum_le_sum
      intro x hx
      exact ((D.mem_low i x).mp hx).2.2.le
    _ = 2 ^ (i + 1) * (D.low i).card := by simp [Nat.mul_comm]
    _ ≤ 2 ^ (i + 1) * (D.support i).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))

/-- The support accounting for the actual minimum-degree partition. -/
lemma weighted_support_le [Fintype V] (D : DegreeData V E) (p : ℕ) :
    (∑ i ∈ D.indices, (D.support i).card * (i + 1) ^ p) ≤
      ∑ x, degreeRank (D.degree x) ^ (p + 1) :=
  sum_support_weight_le D.indices D.support D.degree p
    (fun _ _ _ hx => D.support_degree_lower hx)

end DegreeData
end ColoredLift.DegreeProfile

namespace ColoredLift.DegreeProfile

open SimpleGraph
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

omit [Fintype A] in
/-- The two representatives of an unordered edge are exactly its endpoints. -/
lemma mem_iff_out (e : Sym2 A) (x : A) :
    x ∈ e ↔ x = e.out.1 ∨ x = e.out.2 := by
  have he : s(e.out.1, e.out.2) = e := Quot.out_eq e
  calc
    x ∈ e ↔ x ∈ s(e.out.1, e.out.2) := by rw [he]
    _ ↔ _ := Sym2.mem_iff

variable [DecidableEq A]

open scoped Classical in
/-- Unordered-edge tokens give exactly the usual incidence finset. -/
lemma filter_out_eq_incidence (H : SimpleGraph A) (x : A) :
    (H.edgeFinset.filter (fun e => e.out.1 = x ∨ e.out.2 = x)) = H.incidenceFinset x := by
  classical
  rw [H.incidenceFinset_eq_filter]
  apply Finset.filter_congr
  intro e _
  simpa only [eq_comm] using (mem_iff_out e x).symm

open scoped Classical in
/-- The adapter from a finite simple graph to frozen minimum-degree endpoint data. -/
noncomputable def degreeData (H : SimpleGraph A) : DegreeData A (Sym2 A) where
  edges := H.edgeFinset
  left := fun e => e.out.1
  right := fun e => e.out.2
  degree := fun x => H.degree x
  degree_bound x := by
    rw [filter_out_eq_incidence, H.card_incidenceFinset_eq_degree]

open scoped Classical in
@[simp] lemma degreeData_edges (H : SimpleGraph A) : (degreeData H).edges = H.edgeFinset := rfl

open scoped Classical in
@[simp] lemma degreeData_degree (H : SimpleGraph A) (x : A) :
    (degreeData H).degree x = H.degree x := rfl

open scoped Classical in
/-- The level is the logarithm of the minimum original endpoint degree.
It is independent of the choice of representatives of the unordered pair. -/
lemma degreeData_level_mk (H : SimpleGraph A) (u v : A) :
    (degreeData H).level s(u, v) = Nat.log 2 (min (H.degree u) (H.degree v)) := by
  classical
  change Nat.log 2 (min (H.degree (s(u, v).out.1)) (H.degree (s(u, v).out.2))) = _
  have he : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq _
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, min_comm]

open scoped Classical in
/-- The spanning original subgraph at one frozen minimum-degree level. -/
noncomputable def degreeBin (H : SimpleGraph A) (i : ℕ) : SimpleGraph A :=
  restrictColors H (degreeData H).level {i}

open scoped Classical in
lemma degreeBin_le (H : SimpleGraph A) (i : ℕ) : degreeBin H i ≤ H :=
  restrictColors_le H (degreeData H).level {i}

open scoped Classical in
@[simp] lemma mem_edgeSet_degreeBin (H : SimpleGraph A) (i : ℕ) (e : Sym2 A) :
    e ∈ (degreeBin H i).edgeSet ↔ e ∈ (degreeData H).group i := by
  simp only [degreeBin, mem_edgeSet_restrictColors, Finset.mem_singleton,
    DegreeData.mem_group, degreeData_edges, mem_edgeFinset]

open scoped Classical in
@[simp] lemma edgeFinset_degreeBin (H : SimpleGraph A) (i : ℕ) :
    (degreeBin H i).edgeFinset = (degreeData H).group i := by
  classical
  ext e
  rw [mem_edgeFinset, mem_edgeSet_degreeBin]

/-- The bin subgraphs are pairwise edge-disjoint. -/
lemma degreeBin_disjoint (H : SimpleGraph A) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (degreeBin H i) (degreeBin H j) := by
  classical
  apply disjoint_edgeSet.mp
  apply Set.disjoint_left.mpr
  intro e hei hej
  exact Finset.disjoint_left.mp ((degreeData H).group_disjoint hij)
    ((mem_edgeSet_degreeBin H i e).mp hei) ((mem_edgeSet_degreeBin H j e).mp hej)

open scoped Classical in
/-- Exact original-edge coverage by the finite family of occupied bins. -/
lemma degreeBins_sup (H : SimpleGraph A) :
    (degreeData H).indices.sup (degreeBin H) = H := by
  classical
  apply le_antisymm (Finset.sup_le (fun i _ => degreeBin_le H i))
  intro u v huv
  have he : s(u, v) ∈ (degreeData H).edges := by
    simpa only [degreeData_edges, mem_edgeFinset, mem_edgeSet] using huv
  have hi : (degreeData H).level s(u, v) ∈ (degreeData H).indices :=
    Finset.mem_image_of_mem (degreeData H).level he
  exact (Finset.le_sup (f := degreeBin H) hi)
    ((mem_edgeSet_degreeBin H _ _).mpr (Finset.mem_filter.mpr ⟨he, rfl⟩))

open scoped Classical in
/-- The token support contains every vertex incident to an edge in the bin. -/
lemma degreeBin_supported (H : SimpleGraph A) (i : ℕ) :
    ∀ u v, (degreeBin H i).Adj u v → u ∈ (degreeData H).support i := by
  classical
  intro u v huv
  have he : s(u, v) ∈ (degreeData H).group i := (mem_edgeSet_degreeBin H i _).mp huv
  exact ((degreeData H).mem_support i u).mpr
    ⟨s(u, v), he, (mem_iff_out s(u, v) u).mp (Sym2.mem_mk_left u v)⟩

open scoped Classical in
/-- A bin's lift costs only its actual original-vertex support, at its own level. -/
theorem bin_decomposition (H : SimpleGraph A) (c : Sym2 A → B) (hp : Proper H c) (i : ℕ) :
    HasDecomposition (graph (degreeBin H i) c)
      (12 * ((degreeData H).support i).card * (i + 1) ^ 2) := by
  classical
  have h := decomposition_of_support_edge_le_dyadic (degreeBin H i) c
    (hp.mono (degreeBin_le H i))
    (Subtype.val : ((degreeData H).support i) → A) Subtype.val_injective
    (fun u v huv => ⟨⟨u, degreeBin_supported H i u v huv⟩, rfl⟩) i (by
      simpa only [edgeFinset_degreeBin, Fintype.card_coe, Nat.mul_comm] using
        (degreeData H).card_group_le_pow_mul_card_support i)
  simpa only [Fintype.card_coe] using h

end ColoredLift.DegreeProfile

namespace ColoredLift

open SimpleGraph DegreeProfile
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

open scoped Classical in
/-- **Weighted local colored-lift theorem.** An exact cycle-and-single-edge
decomposition with a cubic original-vertex-degree profile, independent of the
number of colors. Bins are local edge sets, and colors may recur across them. -/
theorem decomposition_degree_profile (H : SimpleGraph A) (c : Sym2 A → B)
    (hp : Proper H c) :
    HasDecomposition (graph H c)
      (12 * ∑ a, (Nat.log 2 (H.degree a + 1) + 1) ^ 3) := by
  classical
  have h := HasDecomposition.lift_partition H c hp (degreeData H).indices (degreeBin H)
    (fun i => 12 * ((degreeData H).support i).card * (i + 1) ^ 2)
    (fun i _ => degreeBin_le H i)
    (fun _ _ _ _ hij => degreeBin_disjoint H hij) (degreeBins_sup H)
    (fun i _ => bin_decomposition H c hp i)
  apply h.mono
  calc
    _ = 12 * ∑ i ∈ (degreeData H).indices,
        ((degreeData H).support i).card * (i + 1) ^ 2 := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ 12 * ∑ a, (Nat.log 2 (H.degree a + 1) + 1) ^ 3 := by
      simpa only [degreeRank, degreeData_degree] using
        Nat.mul_le_mul_left 12 ((degreeData H).weighted_support_le 2)

open scoped Classical in
/-- Any fixed upper bound on the original degrees may replace the degree profile. -/
theorem decomposition_degree_profile_of_degree_le (H : SimpleGraph A) (c : Sym2 A → B)
    (hp : Proper H c) (d : A → ℕ) (hd : ∀ a, H.degree a ≤ d a) :
    HasDecomposition (graph H c) (12 * ∑ a, (Nat.log 2 (d a + 1) + 1) ^ 3) := by
  classical
  apply (decomposition_degree_profile H c hp).mono
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro a _
  exact Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.log_mono_right (Nat.add_le_add_right (hd a) 1)) 1) 3

open scoped Classical in
/-- The full weighted theorem for color maps defined only on actual edges.
Empty original-vertex and color types are allowed. -/
theorem edgeColoring_decomposition_degree_profile (H : SimpleGraph A)
    (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) :
    HasDecomposition (edgeColorGraph H c)
      (12 * ∑ a, (Nat.log 2 (H.degree a + 1) + 1) ^ 3) := by
  classical
  cases isEmpty_or_nonempty B with
  | inl hB =>
    let : IsEmpty B := hB
    rw [edgeColorGraph_eq_bot_of_isEmpty]
    refine ⟨∅, by simp, ?_, by simp⟩
    simp [IsDecomposition]
  | inr hB =>
    let : Nonempty B := hB
    rw [edgeColorGraph_eq_extend]
    exact decomposition_degree_profile H (extendColor H c) (extendColor_proper hp)

open scoped Classical in
/-- Explicit exact-decomposition form of the weighted local theorem. -/
theorem exists_decomposition_degree_profile (H : SimpleGraph A)
    (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) :
    ∃ D : Finset (edgeColorGraph H c).Subgraph,
      (∀ K ∈ D, (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨
        K.coe.edgeFinset.card = 1) ∧
      IsDecomposition (edgeColorGraph H c) D ∧
      D.card ≤ 12 * ∑ a, (Nat.log 2 (H.degree a + 1) + 1) ^ 3 :=
  edgeColoring_decomposition_degree_profile H c hp

end ColoredLift
