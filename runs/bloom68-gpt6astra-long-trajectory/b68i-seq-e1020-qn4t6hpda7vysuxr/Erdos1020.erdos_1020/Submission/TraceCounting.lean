import Submission.TraceReduction

/-!
# Optional exact weighted trace counting

This module keeps fiber counting separate from the structural blocker reduction.
Every uniform finite family is bounded by its trace profile. For a trace-saturated
family this is an equality. In particular, an inclusion-maximal shifted family
without a `k`-matching is trace-saturated on the first `r*k-1` vertices.
No numerical extremal inequality or shadow theorem is assumed.
-/

namespace Erdos1020.TraceCounting

open BlockerCritical Shifting TraceReduction

variable {α : Type*} [DecidableEq α]

/-- The edges with exactly the specified trace. -/
def fiber (V : Finset α) (H : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  H.filter (fun E => E ∩ V = S)

@[simp]
theorem mem_fiber {V E S : Finset α} {H : Finset (Finset α)} :
    E ∈ fiber V H S ↔ E ∈ H ∧ E ∩ V = S := by
  simp [fiber]

/-- An edge in a fixed trace fiber is determined by its outside part. -/
theorem tail_injective_on_fiber (V S : Finset α) (H : Finset (Finset α)) :
    Set.InjOn (fun E => E \ V) (fiber V H S : Set (Finset α)) := by
  intro E hE F hF hef
  change E \ V = F \ V at hef
  have hEtrace := (mem_fiber.mp hE).2
  have hFtrace := (mem_fiber.mp hF).2
  calc
    E = E \ V ∪ E ∩ V := (Finset.sdiff_union_inter E V).symm
    _ = F \ V ∪ F ∩ V := by rw [hef, hEtrace, hFtrace]
    _ = F := Finset.sdiff_union_inter F V

theorem card_eq_sum_fiber (V : Finset α) (H : Finset (Finset α)) :
    H.card = ∑ S ∈ trace V H, (fiber V H S).card :=
  Finset.card_eq_sum_card_image (fun E => E ∩ V) H

/-- Natural-valued weighted rank profile, including rank zero. The zero term
vanishes for the empty-free traces in the structural reduction. -/
def weightedProfile (t r : ℕ) (T : Finset (Finset α)) : ℕ :=
  ∑ d ∈ Finset.range (r + 1), (level T d).card * t.choose (r - d)

omit [DecidableEq α] in
theorem sum_weights_eq_profile {V : Finset α} {r : ℕ} {T : Finset (Finset α)}
    (hT : Supported V r T) (t : ℕ) :
    (∑ S ∈ T, t.choose (r - S.card)) = weightedProfile t r T := by
  have hmap : ∀ S ∈ T, S.card ∈ Finset.range (r + 1) := fun S hS =>
    Finset.mem_range.mpr (by have := (hT S hS).2; omega)
  rw [weightedProfile, ← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro d _
  exact Finset.sum_const_nat (fun S hS => by rw [(Finset.mem_filter.mp hS).2])

omit [DecidableEq α] in
theorem level_zero_eq_empty {T : Finset (Finset α)} (h0 : ∅ ∉ T) : level T 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hST, hcard⟩ := mem_level.mp hS
  have heq := Finset.card_eq_zero.mp hcard
  exact h0 (heq ▸ hST)

omit [DecidableEq α] in
/-- Conventional sum over ranks `1,...,r` for an empty-free family. -/
theorem weightedProfile_eq_sum_Icc {T : Finset (Finset α)} (h0 : ∅ ∉ T) (t r : ℕ) :
    weightedProfile t r T = ∑ d ∈ Finset.Icc 1 r, (level T d).card * t.choose (r - d) := by
  have hindices : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext d
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [weightedProfile, hindices, Finset.sum_insert (by simp), level_zero_eq_empty h0]
  simp

/-- Saturation only changes tail vertices; every ambient `r`-set with an
already occurring trace is present. -/
def TraceSaturated (V : Finset α) (r : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ E, E.card = r → E ∩ V ∈ trace V H → E ∈ H

section FiniteAmbient

variable [Fintype α]

theorem tail_image_fiber_subset {V S : Finset α} {H : Finset (Finset α)} {r : ℕ}
    (hu : (H : Set (Finset α)).Sized r) :
    (fiber V H S).image (fun E => E \ V) ⊆ edges (Finset.univ \ V) (r - S.card) := by
  intro W hW
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hW
  obtain ⟨hEH, htrace⟩ := mem_fiber.mp hE
  refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  · have hcard := Finset.card_sdiff_add_card_inter E V
    rw [htrace, hu hEH] at hcard
    omega

/-- The finite fiber bound by the number of possible outside parts. -/
theorem card_fiber_le {V S : Finset α} {H : Finset (Finset α)} {r : ℕ}
    (hu : (H : Set (Finset α)).Sized r) :
    (fiber V H S).card ≤ (Fintype.card α - V.card).choose (r - S.card) := by
  calc
    (fiber V H S).card = ((fiber V H S).image (fun E => E \ V)).card :=
      (Finset.card_image_of_injOn (tail_injective_on_fiber V S H)).symm
    _ ≤ (edges (Finset.univ \ V) (r - S.card)).card :=
      Finset.card_le_card (tail_image_fiber_subset hu)
    _ = (Fintype.card α - V.card).choose (r - S.card) := by
      simp [edges, Finset.card_sdiff_of_subset (Finset.subset_univ V)]

/-- Every uniform family is bounded by the exact weighted profile of its
literal trace, with no maximality hypothesis. -/
theorem card_le_weightedProfile {V : Finset α} {H : Finset (Finset α)} {r : ℕ}
    (hu : (H : Set (Finset α)).Sized r) :
    H.card ≤ weightedProfile (Fintype.card α - V.card) r (trace V H) := by
  rw [← sum_weights_eq_profile (trace_supported hu), card_eq_sum_fiber V H]
  exact Finset.sum_le_sum (fun _ _ => card_fiber_le hu)

/-- Saturation realizes all possible tails in every occurring trace fiber.
The size condition for the tail is checked explicitly by `powersetCard`. -/
theorem tail_image_fiber_eq {V S : Finset α} {H : Finset (Finset α)} {r : ℕ}
    (hu : (H : Set (Finset α)).Sized r) (hsat : TraceSaturated V r H)
    (hS : S ∈ trace V H) :
    (fiber V H S).image (fun E => E \ V) = edges (Finset.univ \ V) (r - S.card) := by
  apply Finset.Subset.antisymm (tail_image_fiber_subset hu)
  intro W hW
  obtain ⟨hWV, hWcard⟩ := Finset.mem_powersetCard.mp hW
  obtain ⟨hSV, hScard⟩ := trace_supported hu S hS
  have hnot : ∀ x ∈ W, x ∉ V := fun x hx => (Finset.mem_sdiff.mp (hWV hx)).2
  have hd : Disjoint S W := Finset.disjoint_left.mpr (fun x hxS hxW => hnot x hxW (hSV hxS))
  have hcard : (S ∪ W).card = r := by
    rw [Finset.card_union_of_disjoint hd, hWcard]
    omega
  have htrace : (S ∪ W) ∩ V = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxSW, hxV⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp hxSW with hxS | hxW
      · exact hxS
      · exact (hnot x hxW hxV).elim
    · intro hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hSV hx⟩
  have htail : (S ∪ W) \ V = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxSW, hxV⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp hxSW).resolve_left (fun hxS => hxV (hSV hxS))
    · intro hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx, hnot x hx⟩
  refine Finset.mem_image.mpr ⟨S ∪ W, mem_fiber.mpr ⟨?_, htrace⟩, htail⟩
  apply hsat _ hcard
  rwa [htrace]

/-- Exact fiber count for saturated families. -/
theorem card_fiber_eq {V S : Finset α} {H : Finset (Finset α)} {r : ℕ}
    (hu : (H : Set (Finset α)).Sized r) (hsat : TraceSaturated V r H)
    (hS : S ∈ trace V H) :
    (fiber V H S).card = (Fintype.card α - V.card).choose (r - S.card) := by
  rw [← Finset.card_image_of_injOn (tail_injective_on_fiber V S H),
    tail_image_fiber_eq hu hsat hS]
  simp [edges, Finset.card_sdiff_of_subset (Finset.subset_univ V)]

/-- Exact weighted trace identity; impossible tail sizes automatically have
zero binomial coefficient. -/
theorem card_eq_weightedProfile {V : Finset α} {H : Finset (Finset α)} {r : ℕ}
    (hu : (H : Set (Finset α)).Sized r) (hsat : TraceSaturated V r H) :
    H.card = weightedProfile (Fintype.card α - V.card) r (trace V H) := by
  rw [← sum_weights_eq_profile (trace_supported hu), card_eq_sum_fiber V H]
  exact Finset.sum_congr rfl (fun _ hS => card_fiber_eq hu hsat hS)

end FiniteAmbient

/-- Nonempty disjoint edge traces are distinct. Thus a matching-free,
empty-free trace constraint is also a matching-free ambient edge constraint. -/
theorem noMatching_of_traces_in {V : Finset α} {H T : Finset (Finset α)} {k : ℕ}
    (hHT : ∀ E ∈ H, E ∩ V ∈ T) (h0 : ∅ ∉ T) (hm : NoMatching T k) : NoMatching H k := by
  rintro ⟨M, hM, hcard, hd⟩
  apply hm
  have hI : Fintype.card M = k := by simpa using hcard
  rw [← hI]
  apply hasMatching_of_indexed (fun i : M => i.val ∩ V) (fun i => hHT i.val (hM i.property))
  · intro i
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hzero
    exact h0 (hzero ▸ hHT i.val (hM i.property))
  · intro i j hij
    exact (hd i.property j.property (fun heq => hij (Subtype.ext heq))).mono
      Finset.inter_subset_left Finset.inter_subset_left

/-- Inclusion-maximality forces trace saturation whenever the trace constraint
is itself empty-free and matching-free. No counting or optimization assumption
is hidden in the definition of saturation. -/
theorem traceSaturated_of_maximal {V : Finset α} {H : Finset (Finset α)} {r k : ℕ}
    (hu : (H : Set (Finset α)).Sized r) (h0 : ∅ ∉ trace V H)
    (hm : NoMatching (trace V H) k)
    (hmax : ∀ G, H ⊆ G → (G : Set (Finset α)).Sized r → NoMatching G k → G = H) :
    TraceSaturated V r H := by
  intro E hEcard hEtrace
  have huni : ((insert E H : Finset (Finset α)) : Set (Finset α)).Sized r := by
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF
    · exact hEcard
    · exact hu hF
  have hno : NoMatching (insert E H) k := by
    apply noMatching_of_traces_in (V := V) (T := trace V H) ?_ h0 hm
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF
    · exact hEtrace
    · exact mem_trace.mpr ⟨F, hF, rfl⟩
  have heq := hmax (insert E H) (Finset.subset_insert _ _) huni hno
  rw [← heq]
  exact Finset.mem_insert_self _ _

/-- The optional cardinal-profile bound in the requested shifted range. -/
theorem shifted_card_le_weighted_trace {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hr : 0 < r) (hn : r * k ≤ n) (hs : Shifted H)
    (hu : (H : Set (Finset (Fin n))).Sized r) (hm : NoMatching H k) :
    let T := trace (initialSegment n (r * k - 1)) H
    H.card ≤ ∑ d ∈ Finset.Icc 1 r, (level T d).card * (n - (r * k - 1)).choose (r - d) := by
  have h := card_le_weightedProfile (V := initialSegment n (r * k - 1)) hu
  rw [weightedProfile_eq_sum_Icc (empty_notMem_trace hr hs hu hn hm)] at h
  simpa only [Fintype.card_fin, card_initialSegment ((Nat.sub_le _ _).trans hn)] using h

/-- For an inclusion-maximal shifted matching-free family, the weighted trace
formula is exact. This is the maximality distinction in the independent report. -/
theorem shifted_maximal_card_eq_weighted_trace {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hr : 0 < r) (hn : r * k ≤ n) (hs : Shifted H)
    (hu : (H : Set (Finset (Fin n))).Sized r) (hm : NoMatching H k)
    (hmax : ∀ G, H ⊆ G → (G : Set (Finset (Fin n))).Sized r → NoMatching G k → G = H) :
    let T := trace (initialSegment n (r * k - 1)) H
    H.card = ∑ d ∈ Finset.Icc 1 r, (level T d).card * (n - (r * k - 1)).choose (r - d) := by
  have hsat := traceSaturated_of_maximal hu (empty_notMem_trace hr hs hu hn hm)
    (trace_noMatching hr hs hu hn hm) hmax
  have h := card_eq_weightedProfile hu hsat
  rw [weightedProfile_eq_sum_Icc (empty_notMem_trace hr hs hu hn hm)] at h
  simpa only [Fintype.card_fin, card_initialSegment ((Nat.sub_le _ _).trans hn)] using h

end Erdos1020.TraceCounting
