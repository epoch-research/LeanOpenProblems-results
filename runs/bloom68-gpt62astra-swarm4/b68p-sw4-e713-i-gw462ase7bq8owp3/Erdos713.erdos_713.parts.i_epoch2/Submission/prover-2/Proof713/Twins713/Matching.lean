import Submission.Proof713.Twins713.Common

/-!
# Matching vertices with large codegree

The auxiliary relation joins distinct vertices of codegree at least `t`. Its
isolated edges give a matching. We count the remaining vertices in two classes:
vertices isolated in the auxiliary relation and nonisolated fixed points.
-/

namespace Erdos713.Twins
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- The auxiliary relation of distinct potential partners. -/
def TwinRel (G : SimpleGraph V) (t : ℕ) (u v : V) : Prop :=
  u ≠ v ∧ t ≤ cg G u v

theorem TwinRel.symm {G : SimpleGraph V} {t : ℕ} {u v : V}
    (h : TwinRel G t u v) : TwinRel G t v u :=
  ⟨h.1.symm, (cg_comm G u v) ▸ h.2⟩

/-- An edge of `TwinRel` with no other edge incident to either endpoint. -/
def IsolatedTwinEdge (G : SimpleGraph V) (t : ℕ) (v w : V) : Prop :=
  TwinRel G t v w ∧ (∀ z, TwinRel G t v z → z = w) ∧
    (∀ z, TwinRel G t w z → z = v)

theorem IsolatedTwinEdge.symm {G : SimpleGraph V} {t : ℕ} {v w : V}
    (h : IsolatedTwinEdge G t v w) : IsolatedTwinEdge G t w v :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Swap the endpoints of isolated auxiliary edges and fix every other vertex. -/
def twinMatching (G : SimpleGraph V) (t : ℕ) (v : V) : V :=
  if h : ∃ w, IsolatedTwinEdge G t v w then h.choose else v

theorem twinMatching_of_isolatedTwinEdge {G : SimpleGraph V} {t : ℕ} {v w : V}
    (h : IsolatedTwinEdge G t v w) : twinMatching G t v = w := by
  have hex : ∃ z, IsolatedTwinEdge G t v z := ⟨w, h⟩
  rw [twinMatching, dif_pos hex]
  exact h.2.1 _ hex.choose_spec.1

theorem twinMatching_eq_self_iff (G : SimpleGraph V) (t : ℕ) (v : V) :
    twinMatching G t v = v ↔ ¬ ∃ w, IsolatedTwinEdge G t v w := by
  constructor
  · rintro hv ⟨w, hw⟩
    exact hw.1.1 (hv.symm.trans (twinMatching_of_isolatedTwinEdge hw))
  · intro h
    exact dif_neg h

theorem twinMatching_involutive (G : SimpleGraph V) (t : ℕ) :
    Function.Involutive (twinMatching G t) := by
  intro v
  by_cases h : ∃ w, IsolatedTwinEdge G t v w
  · obtain ⟨w, hw⟩ := h
    rw [twinMatching_of_isolatedTwinEdge hw, twinMatching_of_isolatedTwinEdge hw.symm]
  · simp only [(twinMatching_eq_self_iff G t v).2 h]

theorem twinMatching_codegree (G : SimpleGraph V) (t : ℕ) (v : V)
    (hv : twinMatching G t v ≠ v) : t ≤ cg G v (twinMatching G t v) := by
  by_cases h : ∃ w, IsolatedTwinEdge G t v w
  · obtain ⟨w, hw⟩ := h
    rw [twinMatching_of_isolatedTwinEdge hw]
    exact hw.1.2
  · exact (hv ((twinMatching_eq_self_iff G t v).2 h)).elim

/-- The `I` class: the vertices isolated in `TwinRel G t` (not necessarily in `G`). -/
def isolatedCenters (G : SimpleGraph V) (t : ℕ) : Finset V :=
  univ.filter fun v ↦ ¬ ∃ w, TwinRel G t v w

@[simp] theorem mem_isolatedCenters {G : SimpleGraph V} {t : ℕ} {v : V} :
    v ∈ isolatedCenters G t ↔ ¬ ∃ w, TwinRel G t v w := by
  simp only [isolatedCenters, mem_filter, mem_univ, true_and]

/-- The `J` class: all other fixed vertices of `twinMatching G t`. -/
def nonisolatedFixed (G : SimpleGraph V) (t : ℕ) : Finset V :=
  fixedPoints (twinMatching G t) \ isolatedCenters G t

theorem twinMatching_fixed_split (G : SimpleGraph V) (t : ℕ) :
    #(fixedPoints (twinMatching G t)) = #(isolatedCenters G t) + #(nonisolatedFixed G t) := by
  classical
  have hs : isolatedCenters G t ⊆ fixedPoints (twinMatching G t) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _, (twinMatching_eq_self_iff G t v).2 ?_⟩
    rintro ⟨w, hw⟩
    exact (mem_isolatedCenters.mp hv) ⟨w, hw.1⟩
  rw [add_comm]
  exact (card_sdiff_add_card_eq_card hs).symm

/- Counting ordered wedges by their centers or by their endpoints. -/

/-- Ordered endpoint pairs from `P` whose common neighbors include `v`. -/
private def centerPairs (G : SimpleGraph V) (P : Finset (V × V)) (v : V) : Finset (V × V) :=
  P.filter fun p ↦ v ∈ cn G p.1 p.2

private theorem sum_centerPairs (G : SimpleGraph V) (P : Finset (V × V)) :
    (∑ v, #(centerPairs G P v)) = ∑ p ∈ P, cg G p.1 p.2 := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := univ)
    (fun (p : V × V) (v : V) ↦ v ∈ cn G p.1 p.2)
  simpa only [centerPairs, bipartiteBelow, bipartiteAbove, filter_mem_eq_inter, univ_inter, cg]
    using h.symm

private theorem card_centerPairs_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (V × V)) (v : V) : #(centerPairs G P v) ≤ G.degree v ^ 2 := by
  classical
  calc
    #(centerPairs G P v) ≤ #(G.neighborFinset v ×ˢ G.neighborFinset v) := by
      apply card_le_card
      intro p hp
      obtain ⟨hx, hy⟩ := mem_cn.mp (mem_filter.mp hp).2
      exact mem_product.mpr ⟨(G.mem_neighborFinset v _).mpr hx.symm,
        (G.mem_neighborFinset v _).mpr hy.symm⟩
    _ = _ := by simp only [card_product, card_neighborFinset_eq_degree, pow_two]

private theorem sum_centerPairs_good (G : SimpleGraph V) (t : ℕ) :
    (∑ v, #(centerPairs G (goodPairs G t) v)) = 2 * #(goodPairs G t) := by
  rw [sum_centerPairs]
  calc
    (∑ p ∈ goodPairs G t, cg G p.1 p.2) = ∑ _p ∈ goodPairs G t, 2 :=
      sum_congr rfl fun _ hp ↦ (mem_filter.mp hp).2.2.1
    _ = _ := by simp [Nat.mul_comm]

private theorem centerPairs_good_of_isolated {G : SimpleGraph V} {t : ℕ} {v : V}
    (hv : v ∈ isolatedCenters G t) : centerPairs G (goodPairs G t) v = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hgood, hvc⟩ := mem_filter.mp hp
  obtain ⟨_, hcard, hpartners⟩ := (mem_filter.mp hgood).2
  have htwo : #(cn G p.1 p.2) = 2 := hcard
  obtain ⟨w, hw, hne⟩ := exists_mem_ne (show 1 < #(cn G p.1 p.2) by omega) v
  exact (mem_isolatedCenters.mp hv) ⟨w, hne.symm, hpartners v hvc w hw hne.symm⟩

/-- Every good ordered pair has two centers, both nonisolated; each such center
supports at most `D ^ 2` ordered pairs. -/
theorem isolatedCenters_bound (G : SimpleGraph V) [DecidableRel G.Adj] (t D : ℕ)
    (hd : ∀ v, G.degree v ≤ D) :
    #(isolatedCenters G t) * D ^ 2 + 2 * #(goodPairs G t) ≤ Fintype.card V * D ^ 2 := by
  classical
  have hI : #(isolatedCenters G t) * D ^ 2 =
      ∑ v : V, if v ∈ isolatedCenters G t then D ^ 2 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    simp
  calc
    _ = ∑ v : V, ((if v ∈ isolatedCenters G t then D ^ 2 else 0) +
        #(centerPairs G (goodPairs G t) v)) := by rw [sum_add_distrib, hI, sum_centerPairs_good]
    _ ≤ ∑ _v : V, D ^ 2 := by
      apply sum_le_sum
      intro v _
      by_cases hv : v ∈ isolatedCenters G t
      · simp [hv, centerPairs_good_of_isolated hv]
      · simp only [if_neg hv, zero_add]
        exact (card_centerPairs_le G _ v).trans (Nat.pow_le_pow_left (hd v) 2)
    _ = _ := by simp

/- Charging the other fixed vertices to pairs of codegree at least three. -/

private def heavyPairs (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter fun p ↦ p.1 ≠ p.2 ∧ 2 < cg G p.1 p.2

private theorem sum_centerPairs_heavy (G : SimpleGraph V) :
    (∑ v, #(centerPairs G (heavyPairs G) v)) = heavyMass G 2 := by
  rw [sum_centerPairs, heavyPairs, sum_filter, heavyMass]

/-- A nonisolated fixed vertex lies in a two-edge auxiliary path, possibly
as its middle vertex. We orient both edges out of the middle `a`. -/
private theorem exists_twin_fork {G : SimpleGraph V} {t : ℕ} {v : V}
    (hv : v ∈ nonisolatedFixed G t) :
    ∃ a b c, TwinRel G t a b ∧ TwinRel G t a c ∧ b ≠ c ∧ v ∈ ({a, b, c} : Finset V) := by
  classical
  obtain ⟨hfixed, hnon⟩ := mem_sdiff.mp hv
  have hno := (twinMatching_eq_self_iff G t v).mp (mem_filter.mp hfixed).2
  obtain ⟨w, hw⟩ : ∃ w, TwinRel G t v w := not_not.mp (mt mem_isolatedCenters.mpr hnon)
  by_cases hu : ∀ z, TwinRel G t v z → z = w
  · have hw' : ¬ ∀ z, TwinRel G t w z → z = v := fun h ↦ hno ⟨w, hw, hu, h⟩
    push Not at hw'
    obtain ⟨z, hz, hne⟩ := hw'
    exact ⟨w, v, z, hw.symm, hz, hne.symm, by simp⟩
  · push Not at hu
    obtain ⟨z, hz, hne⟩ := hu
    exact ⟨v, w, z, hw, hz, hne.symm, by simp⟩

/-- Both codegree sets at the middle of the path lie in a single neighborhood
of size at most `D`, so their intersection has at least `2 * t - D` elements. -/
private theorem fork_common_neighbors {G : SimpleGraph V} [DecidableRel G.Adj] {t D : ℕ}
    (hd : ∀ v, G.degree v ≤ D) {a b c : V} (hab : TwinRel G t a b) (hac : TwinRel G t a c) :
    ∃ S : Finset V, 2 * t - D ≤ #S ∧ ∀ x ∈ S, ∀ d ∈ ({a, b, c} : Finset V), G.Adj d x := by
  classical
  let A := cn G a b
  let B := cn G a c
  have hU : A ∪ B ⊆ G.neighborFinset a := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (G.mem_neighborFinset a x).mpr (mem_cn.mp hx).1
    · exact (G.mem_neighborFinset a x).mpr (mem_cn.mp hx).1
  have hD : #(A ∪ B) ≤ D := (card_le_card hU).trans
    (by simpa only [card_neighborFinset_eq_degree] using hd a)
  refine ⟨A ∩ B, ?_, ?_⟩
  · have hA : t ≤ #A := hab.2
    have hB : t ≤ #B := hac.2
    have h := card_union_add_card_inter A B
    omega
  · intro x hx d hdc
    obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
    simp only [mem_insert, mem_singleton] at hdc
    rcases hdc with rfl | rfl | rfl
    · exact (mem_cn.mp hxA).1
    · exact (mem_cn.mp hxA).2
    · exact (mem_cn.mp hxB).2

private theorem fork_heavy_wedges {G : SimpleGraph V} [DecidableRel G.Adj] {t D : ℕ}
    (hd : ∀ v, G.degree v ≤ D) {a b c v : V} (hab : TwinRel G t a b) (hac : TwinRel G t a c)
    (hbc : b ≠ c) (hv : v ∈ ({a, b, c} : Finset V)) :
    (2 * t - D) * (2 * t - D - 1) ≤ #(centerPairs G (heavyPairs G) v) := by
  classical
  obtain ⟨S, hk, hS⟩ := fork_common_neighbors hd hab hac
  have hsub : S.offDiag ⊆ centerPairs G (heavyPairs G) v := by
    intro p hp
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hp
    have hcn : ({a, b, c} : Finset V) ⊆ cn G p.1 p.2 := by
      intro d hd'
      exact mem_cn.mpr ⟨(hS _ hx d hd').symm, (hS _ hy d hd').symm⟩
    have h3 : 3 ≤ cg G p.1 p.2 := calc
      3 = #({a, b, c} : Finset V) := by simp [hab.1, hac.1, hbc]
      _ ≤ _ := card_le_card hcn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne, h3⟩, hcn hv⟩
  calc
    _ ≤ #S * (#S - 1) := Nat.mul_le_mul hk (Nat.sub_le_sub_right hk 1)
    _ = #S.offDiag := by simp only [offDiag_card, Nat.mul_sub, Nat.mul_one]
    _ ≤ _ := card_le_card hsub

/-- Each nonisolated fixed vertex supports many distinct ordered heavy wedges.
Summing over centers gives exactly the mass (not just the number) of heavy pairs. -/
theorem nonisolatedFixed_bound (G : SimpleGraph V) [DecidableRel G.Adj] (t D : ℕ)
    (hd : ∀ v, G.degree v ≤ D) :
    #(nonisolatedFixed G t) * (2 * t - D) * (2 * t - D - 1) ≤ heavyMass G 2 := by
  classical
  calc
    _ = ∑ _v ∈ nonisolatedFixed G t, (2 * t - D) * (2 * t - D - 1) := by simp [mul_assoc]
    _ ≤ ∑ v ∈ nonisolatedFixed G t, #(centerPairs G (heavyPairs G) v) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨a, b, c, hab, hac, hbc, hv'⟩ := exists_twin_fork hv
      exact fork_heavy_wedges hd hab hac hbc hv'
    _ ≤ ∑ v, #(centerPairs G (heavyPairs G) v) := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = _ := sum_centerPairs_heavy G

/-- **Finite matching interface.** The witnesses are the isolated-edge involution
`twinMatching G t`, the number `I` of isolated auxiliary vertices, and the number
`J` of nonisolated fixed vertices. Both subtractions are in `ℕ`; the bounds do
not require positivity hypotheses on `t` or `D`. -/
theorem exists_involutive_matching (G : SimpleGraph V) [DecidableRel G.Adj] (t D : ℕ)
    (hd : ∀ v, G.degree v ≤ D) :
    ∃ f : V → V, Function.Involutive f ∧
      (∀ v, f v ≠ v → t ≤ cg G v (f v)) ∧
      ∃ I J : ℕ, #(fixedPoints f) = I + J ∧
        I * D ^ 2 + 2 * #(goodPairs G t) ≤ Fintype.card V * D ^ 2 ∧
        J * (2 * t - D) * (2 * t - D - 1) ≤ heavyMass G 2 :=
  ⟨twinMatching G t, twinMatching_involutive G t, twinMatching_codegree G t,
    #(isolatedCenters G t), #(nonisolatedFixed G t), twinMatching_fixed_split G t,
    isolatedCenters_bound G t D hd, nonisolatedFixed_bound G t D hd⟩

end
end Erdos713.Twins
