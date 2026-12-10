import Submission.TraceCounting
import Submission.BlockerCompression

/-!
# Relabelling actual shifted traces onto the core

The literal trace on the first `r*k-1` vertices of `Fin n` is transported to
`Fin (r*k-1)`. This preserves all rank cardinalities, feasibility and left
compression. Its literal missing top rank is therefore right-compressed, so
`BlockerCompression` applies with no extra vertices in the ground set.
-/

namespace Erdos1020.TraceCore

open BlockerCritical BlockerCompression Shifting TraceReduction TraceCounting

section Pullback

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- Pull a set family back along an embedding of its vertex set. -/
def pullFamily (f : α ↪ β) (T : Finset (Finset β)) : Finset (Finset α) :=
  Finset.univ.filter (fun E => E.map f ∈ T)

@[simp]
theorem mem_pullFamily {f : α ↪ β} {T : Finset (Finset β)} {E : Finset α} :
    E ∈ pullFamily f T ↔ E.map f ∈ T := by
  simp [pullFamily]

/-- No edges are lost when the original family is supported on the embedding's image. -/
theorem image_pullFamily {f : α ↪ β} {T : Finset (Finset β)}
    (hT : ∀ E ∈ T, E ⊆ Finset.univ.map f) :
    (pullFamily f T).image (fun E => E.map f) = T := by
  ext E
  constructor
  · rintro hE
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    exact mem_pullFamily.mp hF
  · intro hE
    have hpow : E ∈ (Finset.univ.map f).powersetCard E.card :=
      Finset.mem_powersetCard.mpr ⟨hT E hE, rfl⟩
    rw [Finset.powersetCard_map] at hpow
    obtain ⟨F, _, hFE⟩ := Finset.mem_map.mp hpow
    change F.map f = E at hFE
    exact Finset.mem_image.mpr ⟨F, mem_pullFamily.mpr (hFE ▸ hE), hFE⟩

omit [Fintype α] in
/-- Vertex embeddings commute with taking a uniform rank. -/
theorem level_image_map (f : α ↪ β) (T : Finset (Finset α)) (d : ℕ) :
    level (T.image (fun E => E.map f)) d = (level T d).image (fun E => E.map f) := by
  simp only [level, Finset.filter_image, Finset.card_map]

/-- Pullback preserves every rank cardinality of a supported family. -/
theorem card_level_pullFamily {f : α ↪ β} {T : Finset (Finset β)}
    (hT : ∀ E ∈ T, E ⊆ Finset.univ.map f) (d : ℕ) :
    (level (pullFamily f T) d).card = (level T d).card := by
  conv_rhs => rw [← image_pullFamily hT, level_image_map]
  rw [Finset.card_image_of_injective _ (Finset.map_injective f)]

theorem weightedProfile_pullFamily {f : α ↪ β} {T : Finset (Finset β)}
    (hT : ∀ E ∈ T, E ⊆ Finset.univ.map f) (t r : ℕ) :
    weightedProfile t r (pullFamily f T) = weightedProfile t r T := by
  unfold weightedProfile
  exact Finset.sum_congr rfl (fun d _ => by rw [card_level_pullFamily hT d])

/-- A matching in a pullback maps to a matching in the original family. -/
theorem noMatching_pullFamily {f : α ↪ β} {T : Finset (Finset β)} {k : ℕ}
    (hT : NoMatching T k) : NoMatching (pullFamily f T) k := by
  rintro ⟨M, hM, hcard, hd⟩
  apply hT
  refine ⟨M.image (fun E => E.map f), ?_, ?_, ?_⟩
  · intro E hE
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    exact mem_pullFamily.mp (hM hF)
  · rwa [Finset.card_image_of_injective _ (Finset.map_injective f)]
  · intro E hE F hF hEF
    obtain ⟨E₀, hE₀, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨F₀, hF₀, rfl⟩ := Finset.mem_image.mp hF
    exact (Finset.disjoint_map f).mpr (hd hE₀ hF₀ (fun h => hEF (congrArg (Finset.map f) h)))

/-- Feasibility is unchanged by removing unused ambient vertices. -/
theorem feasible_pullFamily {f : α ↪ β} {T : Finset (Finset β)} {r k : ℕ}
    (hT : Feasible (Finset.univ.map f) r k T) :
    Feasible Finset.univ r k (pullFamily f T) := by
  refine ⟨?_, ?_, ?_, noMatching_pullFamily hT.noMatching⟩
  · intro E hE
    exact ⟨Finset.subset_univ _, by simpa only [Finset.card_map] using
      (hT.supported _ (mem_pullFamily.mp hE)).2⟩
  · intro h
    exact hT.empty_notMem (by simpa using mem_pullFamily.mp h)
  · intro E hE F hEF _ hFc
    apply mem_pullFamily.mpr
    exact hT.upClosed (mem_pullFamily.mp hE) (Finset.map_subset_map.mpr hEF)
      (Finset.map_subset_map.mpr (Finset.subset_univ _)) (by simpa using hFc)

end Pullback

section Order

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Tracing onto an initial vertex segment preserves left compression. -/
theorem trace_shifted {V : Finset α} {H : Finset (Finset α)}
    (hV : ∀ ⦃i j : α⦄, i < j → j ∈ V → i ∈ V) (hs : Shifted H) :
    Shifted (trace V H) := by
  intro S hS i j hij hj hi
  obtain ⟨E, hE, rfl⟩ := mem_trace.mp hS
  have hiV : i ∈ V := hV hij (Finset.mem_inter.mp hj).2
  have hiE : i ∉ E := fun h => hi (Finset.mem_inter.mpr ⟨h, hiV⟩)
  refine mem_trace.mpr ⟨insert i (E.erase j), hs hE hij (Finset.mem_inter.mp hj).1 hiE, ?_⟩
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
  aesop

/-- Pullback along an order embedding preserves left compression. -/
theorem pullFamily_shifted [Fintype α] (f : α ↪o β) {T : Finset (Finset β)}
    (hT : Shifted T) : Shifted (pullFamily f.toEmbedding T) := by
  intro E hE i j hij hj hi
  apply mem_pullFamily.mpr
  rw [Finset.map_insert, Finset.map_erase]
  exact hT (mem_pullFamily.mp hE) (f.strictMono hij)
    ((Finset.mem_map' f.toEmbedding).mpr hj) (by simpa only [Finset.mem_map'] using hi)

end Order

/-- The actual trace, with its vertices relabelled by `Fin m`. -/
def coreTrace {n m : ℕ} (hm : m ≤ n) (H : Finset (Finset (Fin n))) :
    Finset (Finset (Fin m)) :=
  pullFamily (Fin.castLEEmb hm) (trace (initialSegment n m) H)

@[simp]
theorem mem_coreTrace {n m : ℕ} {hm : m ≤ n} {H : Finset (Finset (Fin n))}
    {S : Finset (Fin m)} :
    S ∈ coreTrace hm H ↔ S.map (Fin.castLEEmb hm) ∈ trace (initialSegment n m) H :=
  mem_pullFamily

theorem coreTrace_shifted {n m : ℕ} (hm : m ≤ n) {H : Finset (Finset (Fin n))}
    (hs : Shifted H) : Shifted (coreTrace hm H) := by
  apply pullFamily_shifted (Fin.castLEOrderEmb hm)
  apply trace_shifted ?_ hs
  intro i j hij hj
  exact mem_initialSegment.mpr (lt_trans hij (mem_initialSegment.mp hj))

theorem coreTrace_feasible {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hr : 0 < r) (hn : r * k ≤ n) (hs : Shifted H)
    (hu : (H : Set (Finset (Fin n))).Sized r) (hm : NoMatching H k) :
    Feasible Finset.univ r k (coreTrace ((Nat.sub_le (r * k) 1).trans hn) H) := by
  apply feasible_pullFamily
  simpa only [← initialSegment_eq_map] using trace_feasible hr hs hu hn hm

/-- Weighted counts are preserved under relabelling onto the core. -/
theorem card_le_weighted_coreTrace {n m r : ℕ} {H : Finset (Finset (Fin n))}
    (hm : m ≤ n) (hu : (H : Set (Finset (Fin n))).Sized r) :
    H.card ≤ weightedProfile (n - m) r (coreTrace hm H) := by
  have hsupport : ∀ E ∈ trace (initialSegment n m) H,
      E ⊆ Finset.univ.map (Fin.castLEEmb hm) := by
    intro E hE
    rw [← initialSegment_eq_map]
    exact (trace_supported hu E hE).1
  rw [coreTrace, weightedProfile_pullFamily hsupport]
  simpa only [Fintype.card_fin, card_initialSegment hm] using
    card_le_weightedProfile (V := initialSegment n m) hu

/-- The missing family of a shifted core trace is genuinely right-compressed
on `Fin m`, not just relatively compressed inside a larger ambient type. -/
theorem coreTrace_missing_rightCompressed {n m r : ℕ} (hm : m ≤ n)
    {H : Finset (Finset (Fin n))} (hs : Shifted H) :
    RightCompressed (missing Finset.univ r (coreTrace hm H)) :=
  allowed_rightCompressed_of_shifted (coreTrace_shifted hm hs)

/-- Actual shifted traces supply exactly the input to a boundary chord on
`Fin (r*k-1)`, together with the weighted bound on the original edge count. -/
theorem shifted_core_trace_reduction {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hr : 0 < r) (hn : r * k ≤ n) (hs : Shifted H)
    (hu : (H : Set (Finset (Fin n))).Sized r) (hm : NoMatching H k) :
    let T := coreTrace ((Nat.sub_le (r * k) 1).trans hn) H
    Feasible Finset.univ r k T ∧ Shifted T ∧
      RightCompressed (missing Finset.univ r T) ∧
      H.card ≤ weightedProfile (n - (r * k - 1)) r T :=
  ⟨coreTrace_feasible hr hn hs hu hm, coreTrace_shifted _ hs,
    coreTrace_missing_rightCompressed _ hs, card_le_weighted_coreTrace _ hu⟩

/-- Compression-safe critical reduction applied to the literal shifted trace.
All its penultimate members remain actual boundary roots at the smaller support. -/
theorem shifted_core_critical_reduction {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hr : 0 < r) (hk : 2 ≤ k) (hn : r * k ≤ n) (hs : Shifted H)
    (hu : (H : Set (Finset (Fin n))).Sized r) (hm : NoMatching H k) :
    let T := coreTrace ((Nat.sub_le (r * k) 1).trans hn) H
    ∃ K, K ⊆ missing Finset.univ r T ∧ RightCompressed K ∧
      FullyCritical Finset.univ r k K ∧ level T (r - 1) ⊆ beta Finset.univ r k K ∧
      blocked Finset.univ r k K = beta Finset.univ r k K := by
  obtain ⟨hT, _, hc, _⟩ := shifted_core_trace_reduction hr hn hs hu hm
  obtain ⟨K, hKD, hKc, hbeta, hcrit, heq, _⟩ :=
    exists_compressed_critical_reduction hr hk (missing_uniform _ _ _) hc
  exact ⟨K, hKD, hKc, hcrit,
    (level_subset_beta hr (by omega) hT.supported hT.upClosed hT.noMatching).trans hbeta, heq⟩

end Erdos1020.TraceCore
