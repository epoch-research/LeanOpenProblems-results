import Submission.RoutingLoads
import Submission.RoutingShort

/-!
# Robust short edge-disjoint routing

Route requests in order. For the next request, delete the earlier routes' edges and forbid
vertices whose internal load has reached the cap (except at the current endpoints). Also
avoid the static forbidden set and the supports of earlier incompatible routes. The latter
supports do not contain the current endpoints because the earlier requests protected them.
-/

namespace Erdos184.Routing

open SimpleGraph CutDense
open scoped BigOperators

variable {V I : Type*} [DecidableEq V]

open scoped Classical in
/-- The earlier requests that are incompatible with request `i`. -/
noncomputable def earlierIncompatible [Fintype I] [LT I] (incompatible : I → I → Prop)
    (i : I) : Finset I :=
  Finset.univ.filter fun j ↦ j < i ∧ incompatible j i

omit [DecidableEq V] in
@[simp] theorem mem_earlierIncompatible [Fintype I] [LT I] {incompatible : I → I → Prop}
    {i j : I} : j ∈ earlierIncompatible incompatible i ↔ j < i ∧ incompatible j i := by
  classical
  simp [earlierIncompatible]

/-- The guarantees of a routing. The degree bound applies to the union of all used edges
(and to its restriction to every finite vertex set). -/
structure IsRouting [Fintype I] [LT I] {H : SimpleGraph V} {x y : I → V} (W : Finset V)
    (forbidden : I → Finset V) (incompatible : I → I → Prop) (L D T : ℕ)
    (P : ∀ i, H.Walk (x i) (y i)) : Prop where
  isPath : ∀ i, (P i).IsPath
  length_le : ∀ i, (P i).length ≤ L
  length_eq_zero_iff : ∀ i, (P i).length = 0 ↔ x i = y i
  support_subset : ∀ i, (P i).support.toFinset ⊆ W
  avoids : ∀ i, Disjoint (P i).support.toFinset (forbidden i)
  edge_disjoint : Pairwise fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet
  incompatible_disjoint : ∀ ⦃i j⦄, i < j → incompatible i j →
    Disjoint (P i).support.toFinset (P j).support.toFinset
  internal_le : ∀ v, internalLoad Finset.univ P v ≤ T
  degree_le : ∀ s v, degreeIn (usedGraph Finset.univ P) s v ≤ D + 2 * T

/-- All the used edges are on the host vertex set. -/
theorem IsRouting.used_on [Fintype I] [LT I] {H : SimpleGraph V} {x y : I → V}
    {W : Finset V} {forbidden : I → Finset V} {incompatible : I → I → Prop} {L D T : ℕ}
    {P : ∀ i, H.Walk (x i) (y i)} (h : IsRouting W forbidden incompatible L D T P) :
    On (usedGraph Finset.univ P) W :=
  usedGraph_on fun i _ ↦ h.support_subset i

/-- For symmetric incompatibility (in particular, equality of batches), the two supports
are disjoint regardless of the order in which the requests are supplied to the lemma. -/
theorem IsRouting.support_disjoint_of_incompatible [Fintype I] [LinearOrder I]
    {H : SimpleGraph V} {x y : I → V} {W : Finset V} {forbidden : I → Finset V}
    {incompatible : I → I → Prop} {L D T : ℕ} {P : ∀ i, H.Walk (x i) (y i)}
    (h : IsRouting W forbidden incompatible L D T P) (hsym : Std.Symm incompatible)
    {i j : I} (hne : i ≠ j) (hij : incompatible i j) :
    Disjoint (P i).support.toFinset (P j).support.toFinset := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h.incompatible_disjoint hlt hij
  · exact (h.incompatible_disjoint hgt (hsym.symm i j hij)).symm

private structure PartialRouting [LT I] {H : SimpleGraph V} {x y : I → V} (W : Finset V)
    (forbidden : I → Finset V) (incompatible : I → I → Prop) (L T : ℕ) (S : Finset I)
    (P : ∀ i, H.Walk (x i) (y i)) : Prop where
  isPath : ∀ i ∈ S, (P i).IsPath
  length_le : ∀ i ∈ S, (P i).length ≤ L
  support_subset : ∀ i ∈ S, (P i).support.toFinset ⊆ W
  avoids : ∀ i ∈ S, Disjoint (P i).support.toFinset (forbidden i)
  edge_disjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet
  incompatible_disjoint : ∀ i ∈ S, ∀ j ∈ S, i < j → incompatible i j →
    Disjoint (P i).support.toFinset (P j).support.toFinset
  internal_le : ∀ v, internalLoad S P v ≤ T

/-- Route a finite ordered family of requests in a cut-dense host. `M` bounds the number of
requests, `D` bounds total endpoint incidences at a vertex, `T` caps internal visits,
`F₀` bounds each static forbidden set, and `b` bounds earlier incompatible requests for any
one request. For ordered incompatible pairs `j < i`, `forbidden j` must contain both endpoints
of `i`. No symmetry assumption on `incompatible` is needed.

The two loss budgets are each at most `Λ / 8`; the length assumption is `L ≥ 8 / α`.
For a sequence of `m` requests, take the index type to be `Fin m`. For batches one can use
`incompatible j i := batch j = batch i`. -/
theorem exists_routing [Fintype I] [LinearOrder I] (H : SimpleGraph V) (W : Finset V)
    {α Λ : ℝ} {L D T F₀ b M : ℕ} (x y : I → V) (forbidden : I → Finset V)
    (incompatible : I → I → Prop) (hdense : IsCutDense H α W) (hα : 0 < α)
    (hΛ : Λ ≤ α * (W.card : ℝ)) (hL : 8 ≤ α * (L : ℝ)) (hT : 0 < T)
    (hM : Fintype.card I ≤ M) (hends : ∀ i, x i ∈ W ∧ y i ∈ W)
    (hD : ∀ v, endpointLoad Finset.univ x y v ≤ D)
    (hF : ∀ i, (forbidden i).card ≤ F₀ ∧ x i ∉ forbidden i ∧ y i ∉ forbidden i)
    (hb : ∀ i, (earlierIncompatible incompatible i).card ≤ b)
    (hprotect : ∀ ⦃j i⦄, j < i → incompatible j i →
      x i ∈ forbidden j ∧ y i ∈ forbidden j)
    (hdegree : ((D + 2 * T : ℕ) : ℝ) ≤ Λ / 8)
    (hsize : (F₀ : ℝ) + (b : ℝ) * ((L : ℝ) + 1) + (M : ℝ) * (L : ℝ) / (T : ℝ) ≤ Λ / 8) :
    ∃ P : ∀ i, H.Walk (x i) (y i), IsRouting W forbidden incompatible L D T P := by
  classical
  have hpartial (S : Finset I) :
      ∃ P : ∀ i, H.Walk (x i) (y i), PartialRouting W forbidden incompatible L T S P := by
    induction S using Finset.induction_on_max with
    | empty =>
      -- Values at unprocessed indices are placeholders, never counted by the invariant.
      have hwalk (i : I) : Nonempty (H.Walk (x i) (y i)) := by
        obtain ⟨p, _⟩ := exists_short_path (L := L) hdense hα (by linarith only [hL])
          (hends i).1 (hends i).2
        exact ⟨p⟩
      exact ⟨fun i ↦ Classical.choice (hwalk i),
        ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp [internalLoad]⟩⟩
    | insert i S hmax ih =>
      obtain ⟨P, hP⟩ := ih
      have hi : i ∉ S := fun hi ↦ (lt_irrefl i) (hmax i hi)
      let B := S.filter fun j ↦ incompatible j i
      let blocked := B.biUnion fun j ↦ (P j).support.toFinset
      let sat := W.filter fun v ↦ T ≤ internalLoad S P v
      let F := (forbidden i ∪ blocked) ∪ (sat \ {x i, y i})
      have hB : B.card ≤ b := by
        apply le_trans (Finset.card_le_card ?_) (hb i)
        intro j hj
        obtain ⟨hjS, hji⟩ := Finset.mem_filter.mp hj
        exact mem_earlierIncompatible.mpr ⟨hmax j hjS, hji⟩
      have hblocked : blocked.card ≤ b * (L + 1) := by
        have hcard : blocked.card ≤ B.card * (L + 1) :=
          Finset.card_biUnion_le_card_mul _ _ _ fun j hj ↦
            (card_support_le_length_add_one (P j)).trans
              (Nat.add_le_add_right (hP.length_le j (Finset.mem_filter.mp hj).1) 1)
        exact hcard.trans (Nat.mul_le_mul_right _ hB)
      have hsat : (sat.card : ℝ) ≤ (M : ℝ) * (L : ℝ) / (T : ℝ) := by
        have hnat : T * sat.card ≤ M * L :=
          (mul_card_filter_internalLoad_le hP.length_le W T).trans
            (Nat.mul_le_mul_right _ ((Finset.card_le_univ S).trans hM))
        apply (le_div_iff₀ (by exact_mod_cast hT : 0 < (T : ℝ))).mpr
        rw [mul_comm]
        exact_mod_cast hnat
      have hcardF : (F.card : ℝ) ≤
          (F₀ : ℝ) + (b : ℝ) * ((L : ℝ) + 1) + (sat.card : ℝ) := by
        have hnat : F.card ≤ F₀ + b * (L + 1) + sat.card :=
          (Finset.card_union_le _ _).trans (add_le_add
            ((Finset.card_union_le _ _).trans (add_le_add (hF i).1 hblocked))
            (Finset.card_le_card Finset.sdiff_subset))
        exact_mod_cast hnat
      have hFend (v : V) (hv : v ∉ forbidden i) (hv' : v ∈ ({x i, y i} : Finset V))
          (hpro : ∀ j ∈ B, v ∈ forbidden j) : v ∉ F := by
        intro hm
        rcases Finset.mem_union.mp hm with hm | hm
        · rcases Finset.mem_union.mp hm with hm | hm
          · exact hv hm
          · obtain ⟨j, hj, hmem⟩ := Finset.mem_biUnion.mp hm
            exact Finset.disjoint_left.mp (hP.avoids j (Finset.mem_filter.mp hj).1) hmem (hpro j hj)
        · exact (Finset.mem_sdiff.mp hm).2 hv'
      have hxF : x i ∈ W \ F := by
        refine Finset.mem_sdiff.mpr ⟨(hends i).1, hFend _ (hF i).2.1 (by simp) ?_⟩
        intro j hj
        obtain ⟨hjS, hji⟩ := Finset.mem_filter.mp hj
        exact (hprotect (hmax j hjS) hji).1
      have hyF : y i ∈ W \ F := by
        refine Finset.mem_sdiff.mpr ⟨(hends i).2, hFend _ (hF i).2.2 (by simp) ?_⟩
        intro j hj
        obtain ⟨hjS, hji⟩ := Finset.mem_filter.mp hj
        exact (hprotect (hmax j hjS) hji).2
      have hloss (v : V) (_ : v ∈ W \ F) :
          (degreeIn (usedGraph S P) W v : ℝ) + (F.card : ℝ) ≤ α * (W.card : ℝ) / 4 := by
        have hend : endpointLoad S x y v ≤ D :=
          (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans (hD v)
        have hδ : degreeIn (usedGraph S P) W v ≤ D + 2 * T :=
          (degreeIn_usedGraph_le hP.isPath W v).trans
            (add_le_add hend (Nat.mul_le_mul_left _ (hP.internal_le v)))
        have hδ' : (degreeIn (usedGraph S P) W v : ℝ) ≤ ((D + 2 * T : ℕ) : ℝ) := by
          exact_mod_cast hδ
        linarith only [hδ', hdegree, hcardF, hsat, hsize, hΛ]
      obtain ⟨p, hp, hlen, hsup, hedge⟩ := exists_short_path_after_loss hdense hα hL hxF hyF hloss
      have hedge' (j : I) (hj : j ∈ S) : Disjoint p.edgeSet (P j).edgeSet :=
        hedge.mono_right fun _ he ↦ mem_edgeSet_usedGraph.mpr ⟨j, hj, he⟩
      have hav : Disjoint p.support.toFinset F :=
        Finset.disjoint_left.mpr fun _ hv hvF ↦ (Finset.mem_sdiff.mp (hsup hv)).2 hvF
      have hdisj (j : I) (hj : j ∈ S) (hji : incompatible j i) :
          Disjoint (P j).support.toFinset p.support.toFinset := by
        have hjB : j ∈ B := Finset.mem_filter.mpr ⟨hj, hji⟩
        have hsub : (P j).support.toFinset ⊆ blocked :=
          Finset.subset_biUnion_of_mem (fun k ↦ (P k).support.toFinset) hjB
        have hbF : blocked ⊆ F := Finset.subset_union_right.trans Finset.subset_union_left
        exact (hav.mono_right (hsub.trans hbF)).symm
      let Q : ∀ j, H.Walk (x j) (y j) := Function.update P i p
      have hself : Q i = p := Function.update_self _ _ _
      have hprev (j : I) (hj : j ∈ S) : Q j = P j :=
        Function.update_of_ne (ne_of_lt (hmax j hj)) _ _
      refine ⟨Q, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [hself]
        · rw [hprev j hj]; exact hP.isPath j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [hself]
        · rw [hprev j hj]; exact hP.length_le j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hself]; exact hsup.trans Finset.sdiff_subset
        · rw [hprev j hj]; exact hP.support_subset j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hself]
          exact hav.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
        · rw [hprev j hj]; exact hP.avoids j hj
      · intro j hj k hk hjk
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          rcases Finset.mem_insert.mp hk with hki | hk
          · exact (hjk hki.symm).elim
          · rw [hself, hprev k hk]; exact hedge' k hk
        · rcases Finset.mem_insert.mp hk with hki | hk
          · subst k
            rw [hprev j hj, hself]; exact (hedge' j hj).symm
          · rw [hprev j hj, hprev k hk]; exact hP.edge_disjoint j hj k hk hjk
      · intro j hj k hk hjk hinc
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          rcases Finset.mem_insert.mp hk with hki | hk
          · subst k
            exact ((lt_irrefl i) hjk).elim
          · exact ((not_lt_of_gt (hmax k hk)) hjk).elim
        · rcases Finset.mem_insert.mp hk with hki | hk
          · subst k
            rw [hprev j hj, hself]; exact hdisj j hj hinc
          · rw [hprev j hj, hprev k hk]; exact hP.incompatible_disjoint j hj k hk hjk hinc
      · intro v
        have hsum : internalLoad (insert i S) Q v =
            (if v ∈ internalVertices p then 1 else 0) + internalLoad S P v := by
          unfold internalLoad
          rw [Finset.sum_insert hi, hself]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ by rw [hprev j hj]
        rw [hsum]
        by_cases hv : v ∈ internalVertices p
        · obtain ⟨hvs, hvx, hvy⟩ := (mem_internalVertices p).mp hv
          obtain ⟨hvW, hvF⟩ := Finset.mem_sdiff.mp (hsup (List.mem_toFinset.mpr hvs))
          have hlt : internalLoad S P v < T := by
            apply lt_of_not_ge
            intro hcap
            have hmem : v ∈ sat \ {x i, y i} :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvW, hcap⟩, by simp [hvx, hvy]⟩
            exact hvF (Finset.mem_union.mpr (Or.inr hmem))
          simpa [hv, Nat.add_comm] using Nat.succ_le_of_lt hlt
        · simpa [hv] using hP.internal_le v
  obtain ⟨P, hP⟩ := hpartial Finset.univ
  have hp (i : I) := hP.isPath i (Finset.mem_univ i)
  refine ⟨P, ⟨hp, fun i ↦ hP.length_le i (Finset.mem_univ i),
    fun i ↦ Walk.length_eq_zero_iff.trans (hp i).nil_iff_eq,
    fun i ↦ hP.support_subset i (Finset.mem_univ i), fun i ↦ hP.avoids i (Finset.mem_univ i),
    fun {i j} ↦ hP.edge_disjoint i (Finset.mem_univ i) j (Finset.mem_univ j),
    fun {i j} ↦ hP.incompatible_disjoint i (Finset.mem_univ i) j (Finset.mem_univ j),
    hP.internal_le, ?_⟩⟩
  intro s v
  exact (degreeIn_usedGraph_le hP.isPath s v).trans
    (add_le_add (hD v) (Nat.mul_le_mul_left _ (hP.internal_le v)))

end Erdos184.Routing
