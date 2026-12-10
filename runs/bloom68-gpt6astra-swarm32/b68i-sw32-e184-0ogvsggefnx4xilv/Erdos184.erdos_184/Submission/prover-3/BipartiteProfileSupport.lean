import Submission.BipartiteProfile

/-!
# Actual-support and zero-degree interfaces for the bipartite profile theorem

Injective support maps transport exact decompositions back to the original
graph. No ambient isolated vertex needs to occur in either role. The native
`SimpleGraph.IsBipartiteWith` interface handles arbitrary finite vertex types.

Restricting the left role to a chosen support also removes the artificial
positive cost at zero: `logRank 0 = 0`, and the weighted small-cover theorem
holds with `64 * ∑ a, (logRank (D a))^2` and the same single right-side payment.
-/

namespace BipartiteProfile

open SimpleGraph
open scoped BigOperators

variable {A W V U : Type*}

/-- Cardinality of a finset support, independent of the chosen subtype instance. -/
theorem card_finset_subtype (s : Finset V) [Fintype ↥(s : Set V)] :
    Fintype.card ↥(s : Set V) = s.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Subtype sum with an arbitrary finite-instance choice. -/
theorem sum_finset_subtype (s : Finset V) [Fintype ↥(s : Set V)] (w : V → ℕ) :
    (∑ a : ↥(s : Set V), w a.val) = ∑ a ∈ s, w a :=
  (Finset.sum_subtype s (fun _ => Iff.rfl) w).symm


open scoped Classical in
/-- An injective pullback cannot increase any degree. -/
theorem degree_comap_le [Fintype U] [Fintype V]
    (G : SimpleGraph V) (f : U → V) (hf : Function.Injective f) (u : U) :
    (G.comap f).degree u ≤ G.degree (f u) := by
  classical
  let g : (G.comap f).neighborSet u → G.neighborSet (f u) :=
    fun v => ⟨f v.val, v.property⟩
  have hg : Function.Injective g := by
    intro v w h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using Fintype.card_le_of_injective g hg

/-- Exact paid decompositions transport along an injective, edge-surjective
homomorphism. This never projects a cycle through identified vertices. -/
theorem paid_map [Fintype U] [Fintype V] {H : SimpleGraph U} {G : SimpleGraph V}
    {b : ℕ} (h : OnlinePairing.Paid H b) (f : H →g G)
    (hf : Function.Injective f) (he : Sym2.map f '' H.edgeSet = G.edgeSet) :
    OnlinePairing.Paid G b :=
  (paid_iff_hasDecomposition _ _).mpr
    (((paid_iff_hasDecomposition _ _).mp h).map f hf he)

open scoped Classical in
/-- Weighted graph-input theorem on any injectively represented bipartite
support, allowing isolated vertices outside the two roles. -/
theorem paid_of_bipartite_support [Fintype A] [Fintype W] [Fintype V]
    (G : SimpleGraph V) (f : A ⊕ W → V) (hf : Function.Injective f)
    (hs : ∀ u v, G.Adj u v → u ∈ Set.range f)
    (hb : OnlinePairing.BipartiteSides (G.comap f))
    (D : A → ℕ) (hD : ∀ a, G.degree (f (.inl a)) ≤ D a) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (Nat.log2 (D a + 1) + 1) ^ 2) := by
  have h := paid_of_degree_le (G.comap f) hb D
    (fun a => (degree_comap_le G f hf (.inl a)).trans (hD a))
  exact paid_map h (Hom.comap f G) hf (ColoredLift.image_edgeSet_comap G f hs)

/-- The two disjoint physical vertex sets embed injectively in the ambient type. -/
def sidesEmbedding (s t : Set V) (hd : Disjoint s t) : s ⊕ t ↪ V where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    rintro (a | w) (b | z) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have haz : a.val = z.val := h
      exact (Set.disjoint_left.mp hd a.property (haz.symm ▸ z.property)).elim
    · have hwb : w.val = b.val := h
      exact (Set.disjoint_left.mp hd (hwb.symm ▸ b.property) w.property).elim
    · exact congrArg Sum.inr (Subtype.ext h)

/-- Every physical edge endpoint lies in the two indicated roles. -/
theorem sidesEmbedding_support {G : SimpleGraph V} {s t : Set V}
    (hb : G.IsBipartiteWith s t) :
    ∀ u v, G.Adj u v → u ∈ Set.range (sidesEmbedding s t hb.disjoint) := by
  intro u v huv
  rcases hb.mem_of_adj huv with ⟨hu, _⟩ | ⟨hu, _⟩
  · exact ⟨Sum.inl ⟨u, hu⟩, rfl⟩
  · exact ⟨Sum.inr ⟨u, hu⟩, rfl⟩

/-- Pullback to physical disjoint roles has no same-side edges. -/
theorem bipartiteSides_comap_sides {G : SimpleGraph V} {s t : Set V}
    (hb : G.IsBipartiteWith s t) :
    OnlinePairing.BipartiteSides (G.comap (sidesEmbedding s t hb.disjoint)) := by
  constructor
  · intro a b hab
    have hab' : G.Adj a.val b.val := hab
    exact Set.disjoint_left.mp hb.disjoint b.property (hb.mem_of_mem_adj a.property hab')
  · intro w z hwz
    have hwz' : G.Adj w.val z.val := hwz
    exact Set.disjoint_left.mp hb.disjoint (hb.symm.mem_of_mem_adj w.property hwz') z.property

open scoped Classical in
/-- **Native arbitrary-graph interface.** The sets need not exhaust the ambient
vertices, only all edge endpoints, as guaranteed by `IsBipartiteWith`. -/
theorem paid_of_isBipartiteWith [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (hb : G.IsBipartiteWith s t)
    (D : s → ℕ) (hD : ∀ a, G.degree a.val ≤ D a) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card t +
        64 * ∑ a : s, (Nat.log2 (D a + 1) + 1) ^ 2) :=
  paid_of_bipartite_support G (sidesEmbedding s t hb.disjoint)
    (sidesEmbedding s t hb.disjoint).injective (sidesEmbedding_support hb)
    (bipartiteSides_comap_sides hb) D hD

open scoped Classical in
/-- Finset version of the native graph-input theorem. Only vertices in `s`
need degree caps; isolated ambient vertices outside `s ∪ t` cost nothing. -/
theorem paid_of_finset_bipartition [Fintype V]
    (G : SimpleGraph V) (s t : Finset V) (hb : G.IsBipartiteWith (s : Set V) (t : Set V))
    (D : V → ℕ) (hD : ∀ a ∈ s, G.degree a ≤ D a) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * t.card +
        64 * ∑ a ∈ s, (Nat.log2 (D a + 1) + 1) ^ 2) := by
  classical
  apply (paid_of_isBipartiteWith G hb (fun a => D a.val)
    (fun a => hD a.val a.property)).mono
  rw [card_finset_subtype]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact (Finset.sum_subtype s (fun _ => Iff.rfl)
    (fun a => (Nat.log2 (D a + 1) + 1) ^ 2)).symm.le

open scoped Classical in
/-- Restrict the left role to any support containing all its incident vertices.
The right role is retained once, and the profile is summed only over `s`. -/
theorem paid_of_left_support [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G)
    (s : Finset A) (hs : ∀ a w, G.Adj (.inl a) (.inr w) → a ∈ s)
    (D : A → ℕ) (hD : ∀ a ∈ s, G.degree (.inl a) ≤ D a) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a ∈ s, (Nat.log2 (D a + 1) + 1) ^ 2) := by
  classical
  let f : s ⊕ W → A ⊕ W := Sum.map Subtype.val id
  have hf : Function.Injective f := Subtype.val_injective.sumMap Function.injective_id
  have hs' : ∀ u v, G.Adj u v → u ∈ Set.range f := by
    rintro (a | w) (b | z) huv
    · exact (hb.1 a b huv).elim
    · exact ⟨Sum.inl ⟨a, hs a z huv⟩, rfl⟩
    · exact ⟨Sum.inr w, rfl⟩
    · exact ⟨Sum.inr w, rfl⟩
  have hb' : OnlinePairing.BipartiteSides (G.comap f) :=
    ⟨fun a b hab => hb.1 a.val b.val hab, fun w z hwz => hb.2 w z hwz⟩
  apply (paid_of_bipartite_support G f hf hs' hb' (fun a => D a.val)
    (fun a => hD a.val a.property)).mono
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact (Finset.sum_subtype s (fun _ => Iff.rfl)
    (fun a => (Nat.log2 (D a + 1) + 1) ^ 2)).symm.le

/-- A logarithmic rank with no cost at zero. -/
def logRank (d : ℕ) : ℕ := if d = 0 then 0 else Nat.log2 (d + 1) + 1

@[simp] theorem logRank_zero : logRank 0 = 0 := rfl

/-- Positive caps use the same rank as the quadratic cleanup theorem. -/
theorem logRank_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    logRank d = Nat.log2 (d + 1) + 1 := if_neg hd

/-- Frozen caps can be enlarged without decreasing the zero-aware rank. -/
theorem logRank_mono : Monotone logRank := by
  intro d e hde
  by_cases hd : d = 0
  · simp [hd]
  · have he : e ≠ 0 := by omega
    simp only [logRank_of_ne_zero hd, logRank_of_ne_zero he, Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hde 1)) 1

/-- The zero-aware sum is exactly the positive rank summed on nonzero caps. -/
theorem sum_logRank_sq [Fintype A] (D : A → ℕ) :
    (∑ a, (logRank (D a)) ^ 2) =
      ∑ a ∈ Finset.univ.filter (fun a => D a ≠ 0), (Nat.log2 (D a + 1) + 1) ^ 2 := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : D a = 0 <;> simp [logRank, h]

open scoped Classical in
/-- **Zero-aware weighted small-cover theorem.** Zero caps contribute exactly
zero; no hidden `|A|` term is introduced by isolated left vertices. -/
theorem paid_zero_of_degree_le [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G)
    (D : A → ℕ) (hD : ∀ a, G.degree (.inl a) ≤ D a) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (logRank (D a)) ^ 2) := by
  classical
  rw [sum_logRank_sq]
  apply paid_of_left_support G hb (Finset.univ.filter (fun a => D a ≠ 0)) ?_ D
    (fun a _ => hD a)
  intro a w haw
  have ha : 0 < G.degree (.inl a) :=
    (G.degree_pos_iff_exists_adj (.inl a)).mpr ⟨.inr w, haw⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Nat.ne_of_gt (ha.trans_le (hD a))⟩

open scoped Classical in
/-- Zero-aware profile of the actual original left degrees. -/
theorem paid_zero [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (logRank (G.degree (.inl a))) ^ 2) :=
  paid_zero_of_degree_le G hb (fun a => G.degree (.inl a)) (fun _ => le_rfl)

open scoped Classical in
/-- Zero-aware neighborhood-family interface, including empty sides. -/
theorem paid_family_zero_of_degree_le [Fintype A] [Fintype W]
    (N : W → Finset A) (D : A → ℕ)
    (hD : ∀ a, (OnlinePairing.bipartiteGraph N).degree (.inl a) ≤ D a) :
    OnlinePairing.Paid (OnlinePairing.bipartiteGraph N)
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (logRank (D a)) ^ 2) :=
  paid_zero_of_degree_le _ (bipartiteSides_family N) D hD

open scoped Classical in
/-- Explicit exact partition for the zero-aware frozen-cap bound. -/
theorem exists_decomposition_zero_of_degree_le [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G)
    (D : A → ℕ) (hD : ∀ a, G.degree (.inl a) ≤ D a) :
    ∃ P : Finset G.Subgraph,
      (∀ K ∈ P, (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨
        K.coe.edgeFinset.card = 1) ∧
      G.IsDecomposition P ∧
      P.card ≤ (OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (logRank (D a)) ^ 2 :=
  paid_zero_of_degree_le G hb D hD

open scoped Classical in
/-- The zero-aware profile also transports from any injective bipartite support. -/
theorem paid_zero_of_bipartite_support [Fintype A] [Fintype W] [Fintype V]
    (G : SimpleGraph V) (f : A ⊕ W → V) (hf : Function.Injective f)
    (hs : ∀ u v, G.Adj u v → u ∈ Set.range f)
    (hb : OnlinePairing.BipartiteSides (G.comap f))
    (D : A → ℕ) (hD : ∀ a, G.degree (f (.inl a)) ≤ D a) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (logRank (D a)) ^ 2) := by
  have h := paid_zero_of_degree_le (G.comap f) hb D
    (fun a => (degree_comap_le G f hf (.inl a)).trans (hD a))
  exact paid_map h (Hom.comap f G) hf (ColoredLift.image_edgeSet_comap G f hs)

open scoped Classical in
/-- Native arbitrary-graph interface with zero cost at zero caps. -/
theorem paid_zero_of_isBipartiteWith [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (hb : G.IsBipartiteWith s t)
    (D : s → ℕ) (hD : ∀ a, G.degree a.val ≤ D a) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card t +
        64 * ∑ a : s, (logRank (D a)) ^ 2) :=
  paid_zero_of_bipartite_support G (sidesEmbedding s t hb.disjoint)
    (sidesEmbedding s t hb.disjoint).injective (sidesEmbedding_support hb)
    (bipartiteSides_comap_sides hb) D hD

open scoped Classical in
/-- **Finite physical-side interface.** The original graph is decomposed
within a single right-support payment and a zero-aware left-degree profile. -/
theorem paid_zero_of_finset_bipartition [Fintype V]
    (G : SimpleGraph V) (s t : Finset V) (hb : G.IsBipartiteWith (s : Set V) (t : Set V))
    (D : V → ℕ) (hD : ∀ a ∈ s, G.degree a ≤ D a) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * t.card +
        64 * ∑ a ∈ s, (logRank (D a)) ^ 2) := by
  classical
  apply (paid_zero_of_isBipartiteWith G hb (fun a => D a.val)
    (fun a => hD a.val a.property)).mono
  rw [card_finset_subtype]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact (Finset.sum_subtype s (fun _ => Iff.rfl) (fun a => (logRank (D a)) ^ 2)).symm.le

end BipartiteProfile
