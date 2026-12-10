import Submission.ExtremalFramework
import Submission.PathCountingSelection

/-!
# Density-preserving almost-regularization

A maximum normalized-density induced subgraph replaces the size iteration in
Erdős–Simonovits/Jiang–Seiver. An equitable partition bounds the mass incident
to high-degree vertices, and maximizing `edges - threshold * vertices` gives
a minimum-degree core. All losses are constants, not logarithms.

The consumer API is `Turan.upperBound_of_almostRegular`. Its almost-regularity
constant depends only on the exponent, never on the leading density constant.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan
namespace Regularization

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Directed edge mass between two finite vertex sets. -/
noncomputable def mass (S T : Finset V) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0

lemma mass_nonneg (S T : Finset V) : 0 ≤ mass G S T := by
  unfold mass
  positivity

lemma mass_symm (S T : Finset V) : mass G S T = mass G T S := by
  unfold mass
  rw [sum_comm]
  simp_rw [G.adj_comm]

lemma mass_mono {S S' T T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') :
    mass G S T ≤ mass G S' T' := by
  unfold mass
  exact (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hT (by intros; positivity)).trans
    (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity))

@[simp] lemma mass_empty_left (T : Finset V) : mass G ∅ T = 0 := by simp [mass]
@[simp] lemma mass_empty_right (S : Finset V) : mass G S ∅ = 0 := by simp [mass]

lemma mass_union_left {S T U : Finset V} (h : Disjoint S T) :
    mass G (S ∪ T) U = mass G S U + mass G T U := by
  exact sum_union h

lemma mass_union_right {S T U : Finset V} (h : Disjoint T U) :
    mass G S (T ∪ U) = mass G S T + mass G S U := by
  rw [mass_symm G S, mass_union_left G h, mass_symm G T, mass_symm G U]

lemma mass_singleton (v : V) (S : Finset V) :
    mass G {v} S = ((S.filter (G.Adj v)).card : ℝ) := by
  simp [mass, sum_boole]

lemma degree_le_mass {S : Finset V} {v : V} (hv : v ∈ S) :
    ((S.filter (G.Adj v)).card : ℝ) ≤ mass G S S := by
  rw [← mass_singleton]
  exact mass_mono G (singleton_subset_iff.mpr hv) Subset.rfl

lemma mass_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    mass G (S.erase v) (S.erase v) + 2 * ((S.filter (G.Adj v)).card : ℝ) =
      mass G S S := by
  have hdis : Disjoint ({v} : Finset V) (S.erase v) := by simp
  have hS : ({v} : Finset V) ∪ S.erase v = S := by simp [hv]
  have hdeg : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
    ext w
    simp only [mem_filter, mem_erase]
    constructor
    · tauto
    · intro h
      exact ⟨⟨(G.ne_of_adj h.2).symm, h.1⟩, h.2⟩
  conv_rhs => rw [← hS]
  rw [mass_union_left G hdis, mass_union_right G hdis, mass_union_right G hdis]
  rw [mass_symm G (S.erase v) {v}, mass_singleton, mass_singleton, hdeg]
  have hz : ({v} : Finset V).filter (G.Adj v) = ∅ := by
    simp [filter_singleton]
  rw [hz]
  simp only [card_empty, Nat.cast_zero, zero_add]
  ring

lemma mass_sdiff_bound (S X : Finset V) (hX : X ⊆ S) :
    mass G S S ≤ mass G (S \ X) (S \ X) + 2 * mass G X S := by
  have hd : Disjoint X (S \ X) := disjoint_sdiff_self_right
  have he : X ∪ S \ X = S := union_sdiff_of_subset hX
  have h1 := mass_union_left G (U := S) hd
  have h2 := mass_union_right G (S := S \ X) hd
  have h3 := mass_union_right G (S := X) hd
  rw [he] at h1 h2 h3
  rw [mass_symm G (S \ X) X] at h2
  linarith [mass_nonneg G X X]

lemma mass_le_card_sq (S : Finset V) : mass G S S ≤ (S.card : ℝ) ^ 2 := by
  calc
    mass G S S ≤ ∑ _x ∈ S, ∑ _y ∈ S, (1 : ℝ) := by
      apply sum_le_sum; intro x hx
      apply sum_le_sum; intro y hy
      split_ifs <;> norm_num
    _ = _ := by simp [pow_two]

lemma degree_induce [Fintype V] (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v)).card := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext w
  simp only [mem_map, mem_neighborFinset, induce_adj, Function.Embedding.coe_subtype, mem_filter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · intro h
    exact ⟨⟨w, h.1⟩, h.2, rfl⟩

lemma mass_induce [Fintype V] (S : Finset V) :
    mass G S S = 2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
  classical
  calc
    mass G S S = ∑ v : S, ((G.induce (S : Set V)).degree v : ℝ) := by
      simp_rw [degree_induce]
      unfold mass
      simp_rw [sum_boole]
      exact sum_subtype S (by simp) (fun v => ((S.filter (G.Adj v)).card : ℝ))
    _ = _ := by exact_mod_cast (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges

lemma mass_univ [Fintype V] :
    mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  calc
    mass G univ univ = ∑ v, (G.degree v : ℝ) := by
      simp [mass, sum_boole, ← G.card_neighborFinset_eq_degree, neighborFinset_def]
    _ = _ := by exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The potential maximizer is the usual deletion/pruning core. -/
lemma exists_core (S : Finset V) (t : ℝ) (ht : 0 ≤ t) :
    ∃ T ⊆ S, mass G S S - 2 * t * S.card ≤ mass G T T ∧
      ∀ v ∈ T, t ≤ ((T.filter (G.Adj v)).card : ℝ) := by
  classical
  obtain ⟨T, hT, hmax⟩ := S.powerset.exists_max_image
    (fun T => mass G T T - 2 * t * T.card) (⟨S, mem_powerset.mpr Subset.rfl⟩)
  refine ⟨T, mem_powerset.mp hT, ?_, ?_⟩
  · have hh := hmax S (mem_powerset.mpr Subset.rfl)
    have hn : 0 ≤ 2 * t * T.card := by positivity
    linarith
  · intro v hv
    have hh := hmax (T.erase v) (mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hT)))
    have he := mass_erase G hv
    have hc : ((T.erase v).card : ℝ) = (T.card : ℝ) - 1 := by
      have h : ((T.erase v).card : ℝ) + 1 = T.card := by exact_mod_cast card_erase_add_one hv
      linarith
    rw [hc] at hh
    linarith

lemma mass_partition (S X : Finset V) (P : Finpartition S) :
    mass G X S = ∑ B ∈ P.parts, mass G X B := by
  unfold mass
  conv_lhs => rw [← P.biUnion_parts]
  simp_rw [sum_biUnion P.disjoint]
  exact sum_comm

/-- Choose the partition scale using the exponent alone. -/
lemma exists_partition_scale (β : ℝ) (hβ : 1 < β) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) * (3 / (q : ℝ)) ^ β ≤ 1 / 4 := by
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 ((4 * (3 : ℝ) ^ β) ^ (β - 1)⁻¹))
  have hq1 : (1 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hp : 4 * (3 : ℝ) ^ β ≤ (q : ℝ) ^ (β - 1) := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
      (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hq)) (by linarith : 0 ≤ β - 1)
    rwa [Real.rpow_inv_rpow (by positivity) (by linarith : β - 1 ≠ 0)] at hh
  refine ⟨q, by exact_mod_cast hq0, ?_⟩
  rw [Real.div_rpow (by norm_num) hq0.le]
  have he : (q : ℝ) ^ β = (q : ℝ) * (q : ℝ) ^ (β - 1) := by
    conv_lhs => rw [show β = 1 + (β - 1) by ring]
    rw [Real.rpow_add hq0, Real.rpow_one]
  rw [he]
  have hpow : 0 < (q : ℝ) ^ (β - 1) := Real.rpow_pos_of_pos hq0 _
  field_simp
  nlinarith

/-- In a maximum-density graph, vertices above a fixed multiple of the
average degree carry at most one quarter of the directed edge mass. -/
lemma high_degree_mass (S : Finset V) (β D : ℝ) (hβ : 1 < β)
    (hD : 0 ≤ D) (ha : 0 < mass G S S)
    (heq : mass G S S = D * (S.card : ℝ) ^ β)
    (hmax : ∀ T ⊆ S, mass G T T ≤ D * (T.card : ℝ) ^ β)
    (q : ℕ) (hq : 0 < q) (hscale : (q : ℝ) * (3 / (q : ℝ)) ^ β ≤ 1 / 4) :
    let X := S.filter (fun v => (q : ℝ) * mass G S S <
      (S.card : ℝ) * ((S.filter (G.Adj v)).card : ℝ))
    mass G X S ≤ mass G S S / 4 := by
  classical
  intro X
  have hXS : X ⊆ S := filter_subset _ _
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hSn : 0 < S.card := by
    by_contra hh
    have : S = ∅ := card_eq_zero.mp (by omega)
    simp [this] at ha
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hSn
  have hsum : (X.card : ℝ) * ((q : ℝ) * mass G S S) ≤
      (S.card : ℝ) * mass G X S := by
    calc
      (X.card : ℝ) * ((q : ℝ) * mass G S S) =
          ∑ _v ∈ X, (q : ℝ) * mass G S S := by simp
      _ ≤ ∑ v ∈ X, (S.card : ℝ) * ((S.filter (G.Adj v)).card : ℝ) := by
        apply sum_le_sum
        intro v hv
        exact (mem_filter.mp hv).2.le
      _ = (S.card : ℝ) * mass G X S := by simp [mass, sum_boole, mul_sum]
  have hcard : (X.card : ℝ) ≤ (S.card : ℝ) / q := by
    have hh := mul_le_mul_of_nonneg_left (mass_mono G hXS (Subset.rfl : S ⊆ S)) hn.le
    have hh' : (X.card : ℝ) * q ≤ S.card := by nlinarith
    exact (le_div_iff₀ hqR).mpr hh'
  by_cases hsmall : S.card < q
  · have hX : X = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hvS := hXS hv
      have hd := degree_le_mass G hvS
      have hh := (mem_filter.mp hv).2
      have hsmallR : (S.card : ℝ) < q := by exact_mod_cast hsmall
      nlinarith
    rw [hX, mass_empty_left]
    positivity
  · obtain ⟨P, hP, hPc⟩ := Finpartition.exists_equipartition_card_eq
      (s := S) hq.ne' (by omega : q ≤ S.card)
    have hnq : 1 ≤ (S.card : ℝ) / q := by
      exact (le_div_iff₀ hqR).mpr (by simpa using (show (q : ℝ) ≤ S.card by exact_mod_cast (show q ≤ S.card by omega)))
    have hB (B : Finset V) (hB : B ∈ P.parts) :
        mass G X B ≤ (3 / (q : ℝ)) ^ β * mass G S S := by
      have hBc : (B.card : ℝ) ≤ 2 * ((S.card : ℝ) / q) := by
        have hc := hP.card_part_le_average_add_one hB
        rw [hPc] at hc
        have hcR : (B.card : ℝ) ≤ (S.card / q : ℕ) + 1 := by exact_mod_cast hc
        have hdiv : ((S.card / q : ℕ) : ℝ) ≤ (S.card : ℝ) / q := Nat.cast_div_le
        linarith
      have hsize : ((X ∪ B).card : ℝ) ≤ (3 / (q : ℝ)) * S.card := by
        have hu : ((X ∪ B).card : ℝ) ≤ (X.card : ℝ) + B.card := by
          exact_mod_cast card_union_le X B
        calc
          ((X ∪ B).card : ℝ) ≤ 3 * ((S.card : ℝ) / q) := by linarith
          _ = _ := by ring
      calc
        mass G X B ≤ mass G (X ∪ B) (X ∪ B) :=
          mass_mono G subset_union_left subset_union_right
        _ ≤ D * ((X ∪ B).card : ℝ) ^ β :=
          hmax _ (union_subset hXS (P.le hB))
        _ ≤ D * ((3 / (q : ℝ)) * S.card) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize (by linarith)) hD
        _ = (3 / (q : ℝ)) ^ β * mass G S S := by
          rw [Real.mul_rpow (by positivity) (by positivity), heq]
          ring
    calc
      mass G X S = ∑ B ∈ P.parts, mass G X B := mass_partition G S X P
      _ ≤ ∑ _B ∈ P.parts, (3 / (q : ℝ)) ^ β * mass G S S := sum_le_sum hB
      _ = ((q : ℝ) * (3 / (q : ℝ)) ^ β) * mass G S S := by simp [hPc]; ring
      _ ≤ (1 / 4) * mass G S S := mul_le_mul_of_nonneg_right hscale ha.le
      _ = mass G S S / 4 := by ring

/-- The bounded-degree remainder has an almost-regular core with a constant
fraction of the original mass. -/
lemma exists_regular_core (S : Finset V) (β D : ℝ) (hβ : 1 < β)
    (hD : 0 ≤ D) (ha : 0 < mass G S S)
    (heq : mass G S S = D * (S.card : ℝ) ^ β)
    (hmax : ∀ T ⊆ S, mass G T T ≤ D * (T.card : ℝ) ^ β)
    (q : ℕ) (hq : 0 < q) (hscale : (q : ℝ) * (3 / (q : ℝ)) ^ β ≤ 1 / 4) :
    ∃ T ⊆ S, T.Nonempty ∧ D * (T.card : ℝ) ^ β ≤ 4 * mass G T T ∧
      ∀ v ∈ T, ∀ w ∈ T,
        (T.filter (G.Adj v)).card ≤ (8 * q) * (T.filter (G.Adj w)).card := by
  classical
  let X := S.filter (fun v => (q : ℝ) * mass G S S <
    (S.card : ℝ) * ((S.filter (G.Adj v)).card : ℝ))
  let L := S \ X
  have hXS : X ⊆ S := filter_subset _ _
  have hLS : L ⊆ S := sdiff_subset
  have hx := high_degree_mass G S β D hβ hD ha heq hmax q hq hscale
  change mass G X S ≤ mass G S S / 4 at hx
  have hSn : 0 < S.card := by
    by_contra hh
    have : S = ∅ := card_eq_zero.mp (by omega)
    simp [this] at ha
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hSn
  let t := mass G S S / (8 * (S.card : ℝ))
  have ht : 0 < t := div_pos ha (by positivity)
  have htn : 2 * t * (S.card : ℝ) = mass G S S / 4 := by
    dsimp [t]
    field_simp
    ring
  have hlow : mass G S S / 2 ≤ mass G L L := by
    have hh := mass_sdiff_bound G S X hXS
    change mass G S S ≤ mass G L L + 2 * mass G X S at hh
    linarith
  obtain ⟨T, hTL, hmass, hmin⟩ := exists_core G L t ht.le
  have hTS : T ⊆ S := hTL.trans hLS
  have hLc : (L.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hLS
  have hretain : mass G S S ≤ 4 * mass G T T := by
    have hmul := mul_le_mul_of_nonneg_left hLc (by positivity : 0 ≤ 2 * t)
    linarith
  have hTne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, mass_empty_left] at hretain
    linarith
  refine ⟨T, hTS, hTne, ?_, ?_⟩
  · have hc : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hTS
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hc (by linarith)) hD).trans (heq.symm ▸ hretain)
  · intro v hv w hw
    have hvS := hTS hv
    have hvX : v ∉ X := (mem_sdiff.mp (hTL hv)).2
    have hupper : (S.card : ℝ) * ((S.filter (G.Adj v)).card : ℝ) ≤
        (q : ℝ) * mass G S S := by
      simpa only [X, mem_filter, hvS, true_and, not_lt] using hvX
    have hdeg : ((T.filter (G.Adj v)).card : ℝ) ≤ (S.filter (G.Adj v)).card := by
      exact_mod_cast card_le_card (filter_subset_filter _ hTS)
    have hdeg' : ((T.filter (G.Adj v)).card : ℝ) ≤ (8 * q : ℝ) * t := by
      have hh : ((T.filter (G.Adj v)).card : ℝ) ≤
          ((q : ℝ) * mass G S S) / S.card := by
        apply (le_div_iff₀ hn).mpr
        nlinarith
      calc
        ((T.filter (G.Adj v)).card : ℝ) ≤ ((q : ℝ) * mass G S S) / S.card := hh
        _ = (8 * q : ℝ) * t := by dsimp [t]; ring
    have hh := hdeg'.trans (mul_le_mul_of_nonneg_left (hmin w hw) (by positivity))
    exact_mod_cast hh

/-- A finite maximum of normalized induced densities. -/
lemma exists_density_maximizer [Fintype V] (β : ℝ) (hβ : 0 < β)
    (hG : 0 < mass G univ univ) :
    ∃ S : Finset V, ∃ D : ℝ, 0 < D ∧ 0 < mass G S S ∧
      mass G S S = D * (S.card : ℝ) ^ β ∧
      mass G univ univ ≤ D * (Fintype.card V : ℝ) ^ β ∧
      ∀ T : Finset V, mass G T T ≤ D * (T.card : ℝ) ^ β := by
  classical
  obtain ⟨S, _, hS⟩ := (univ : Finset (Finset V)).exists_max_image
    (fun T => mass G T T / (T.card : ℝ) ^ β) (by simp)
  let D := mass G S S / (S.card : ℝ) ^ β
  have hV : 0 < Fintype.card V := by
    by_contra hh
    have hu : (univ : Finset V) = ∅ := card_eq_zero.mp (by simpa using (show Fintype.card V = 0 by omega))
    rw [hu, mass_empty_left] at hG
    linarith
  have hVpow : 0 < (Fintype.card V : ℝ) ^ β := Real.rpow_pos_of_pos (by exact_mod_cast hV) _
  have hmax (T : Finset V) : mass G T T / (T.card : ℝ) ^ β ≤ D := hS T (mem_univ _)
  have hD : 0 < D := lt_of_lt_of_le
    (div_pos hG (by simpa using hVpow)) (hmax univ)
  have ha : 0 < mass G S S := by
    have hh := (div_pos_iff.mp hD)
    rcases hh with hh | hh
    · exact hh.1
    · exact False.elim ((not_lt_of_ge (mass_nonneg G S S)) hh.1)
  have hSc : 0 < S.card := by
    by_contra hh
    have : S = ∅ := card_eq_zero.mp (by omega)
    simp [this] at ha
  have hSpow : 0 < (S.card : ℝ) ^ β := Real.rpow_pos_of_pos (by exact_mod_cast hSc) _
  refine ⟨S, D, hD, ha, (div_mul_cancel₀ _ hSpow.ne').symm, ?_, ?_⟩
  · have hh := (div_le_iff₀ hVpow).mp (by simpa using hmax univ)
    exact hh
  · intro T
    by_cases hT : T = ∅
    · simp [hT, Real.zero_rpow hβ.ne']
    · have hc : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hT)
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hc _)).mp (hmax T)

/-- Induced almost-regular estimates imply an arbitrary-host estimate, with
factor four and no dependence on the order of the host. -/
lemma edge_bound_of_induced_regular [Fintype V] (β A : ℝ) (hβ : 1 < β)
    (hA : 0 ≤ A) (q : ℕ) (hq : 0 < q)
    (hscale : (q : ℝ) * (3 / (q : ℝ)) ^ β ≤ 1 / 4)
    (hbound : ∀ T : Finset V, T.Nonempty →
      (G.induce (T : Set V)).maxDegree ≤ (8 * q) * (G.induce (T : Set V)).minDegree →
      ((G.induce (T : Set V)).edgeFinset.card : ℝ) ≤ A * (T.card : ℝ) ^ β) :
    (G.edgeFinset.card : ℝ) ≤ 4 * A * (Fintype.card V : ℝ) ^ β := by
  classical
  by_cases hG : 0 < mass G univ univ
  · obtain ⟨S, D, hD, ha, heq, horig, hmax⟩ :=
      exists_density_maximizer G β (by linarith) hG
    obtain ⟨T, _, hT, hmass, hpair⟩ := exists_regular_core G S β D hβ hD.le ha heq
      (fun U _ => hmax U) q hq hscale
    let J := G.induce (T : Set V)
    have : Nonempty T := hT.to_subtype
    have hratio : J.maxDegree ≤ (8 * q) * J.minDegree := by
      obtain ⟨w, hw⟩ := J.exists_minimal_degree_vertex
      apply J.maxDegree_le_of_forall_degree_le
      intro v
      rw [hw]
      simpa only [J, degree_induce] using hpair v v.property w w.property
    have hJ := hbound T hT hratio
    rw [mass_induce] at hmass
    have hp : 0 < (T.card : ℝ) ^ β := Real.rpow_pos_of_pos
      (by exact_mod_cast card_pos.mpr hT) _
    have hD' : D ≤ 8 * A := by nlinarith
    have hh := horig.trans (mul_le_mul_of_nonneg_right hD' (Real.rpow_nonneg (by positivity) _))
    rw [mass_univ] at hh
    linarith
  · have hh : (G.edgeFinset.card : ℝ) = 0 := by
      have := mass_nonneg G univ univ
      rw [mass_univ] at this hG
      linarith
    rw [hh]
    positivity

/-- A finite colour-averaging cut. The factor four is deliberately harmless:
only a fixed positive fraction, rather than an optimal cut, is needed here. -/
lemma exists_bipartite_subgraph [Fintype V] :
    ∃ J : SimpleGraph V, J ≤ G ∧ J.IsBipartite ∧
      G.edgeFinset.card ≤ 4 * J.edgeFinset.card := by
  classical
  let P := (univ : Finset (V × V)).filter (fun e => G.Adj e.1 e.2)
  obtain ⟨c, hc⟩ := PathCounting.exists_color_separation (C := Bool) P
    (fun e => {e.1, e.2}) (fun e v => if v = e.1 then false else true) 2
    (by intro e he; simpa using (card_insert_le e.1 {e.2}))
  simp only [Fintype.card_bool, Nat.reducePow] at hc
  let J : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ c x ≠ c y
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun x h => G.ne_of_adj h.1 rfl⟩ }
  have hJG : J ≤ G := fun _ _ h => h.1
  have hJbi : J.IsBipartite := by
    let col : J.Coloring Bool := ⟨c, fun h => h.2⟩
    simpa using col.colorable
  refine ⟨J, hJG, hJbi, ?_⟩
  have hsub : P.filter (fun p => ∀ v ∈ ({p.1, p.2} : Finset V),
        c v = if v = p.1 then false else true) ⊆
      (univ : Finset (V × V)).filter (fun e => J.Adj e.1 e.2) := by
    intro e he
    obtain ⟨heP, hec⟩ := mem_filter.mp he
    have heG := (mem_filter.mp heP).2
    have hne : e.2 ≠ e.1 := (G.ne_of_adj heG).symm
    have h₁ : c e.1 = false := by simpa using hec e.1 (by simp)
    have h₂ : c e.2 = true := by simpa [hne] using hec e.2 (by simp)
    exact mem_filter.mpr ⟨mem_univ _, heG, by simp [h₁, h₂]⟩
  have hh := hc.trans (Nat.mul_le_mul_left 4 (card_le_card hsub))
  have hP : P.card = 2 * G.edgeFinset.card := G.two_mul_card_edgeFinset.symm
  rw [hP, ← J.two_mul_card_edgeFinset] at hh
  have hh' : G.edgeFinset.card ≤ 4 * J.edgeFinset.card := by omega
  convert! hh' using 1
  congr 2
  ext e
  simp

/-- Relabelling the finite-host boundary does not change any constants. -/
lemma finite_bound_of_fin {W : Type*} (H : SimpleGraph W) (β A : ℝ) (K : ℕ)
    (hb : ∀ n : ℕ, ∀ J : SimpleGraph (Fin n), ∀ (_ : DecidableRel J.Adj),
      J.IsBipartite → H.Free J → J.maxDegree ≤ K * J.minDegree →
      (J.edgeFinset.card : ℝ) ≤ A * (n : ℝ) ^ β)
    [Fintype V] (hbi : G.IsBipartite) (hfree : H.Free G)
    (hratio : G.maxDegree ≤ K * G.minDegree) :
    (G.edgeFinset.card : ℝ) ≤ A * (Fintype.card V : ℝ) ^ β := by
  classical
  let e := Fintype.equivFin V
  let J := G.map e
  let iso : G ≃g J := SimpleGraph.Iso.map e G
  have hJbi : J.IsBipartite := Colorable.of_hom iso.symm.toHom hbi
  have hJfree : H.Free J := fun hh => hfree (hh.trans ⟨iso.symm.toCopy⟩)
  have hJratio : J.maxDegree ≤ K * J.minDegree := by
    rw [← iso.maxDegree_eq, ← iso.minDegree_eq]
    exact hratio
  have hh := hb (Fintype.card V) J inferInstance hJbi hJfree hJratio
  rwa [← iso.card_edgeFinset_eq] at hh

/-- Quantitative fixed-scale form: a bound with coefficient `A` on bipartite
`8q`-almost-regular hosts gives coefficient `16 A` on all hosts. -/
lemma extremal_bound_of_partition_scale {W : Type*} (H : SimpleGraph W)
    (β A : ℝ) (hβ : 1 < β) (hA : 0 ≤ A) (q : ℕ) (hq : 0 < q)
    (hscale : (q : ℝ) * (3 / (q : ℝ)) ^ β ≤ 1 / 4)
    (hb : ∀ n : ℕ, ∀ J : SimpleGraph (Fin n), ∀ (_ : DecidableRel J.Adj),
      J.IsBipartite → H.Free J → J.maxDegree ≤ (8 * q) * J.minDegree →
      (J.edgeFinset.card : ℝ) ≤ A * (n : ℝ) ^ β) (n : ℕ) :
    (extremalNumber n H : ℝ) ≤ 16 * A * (n : ℝ) ^ β := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro F hdec hfree
  obtain ⟨J, hJF, hJbi, hcut⟩ := exists_bipartite_subgraph F
  have hJfree : H.Free J := fun hh => hfree (hh.trans (IsContained.of_le hJF))
  have hJbound : (J.edgeFinset.card : ℝ) ≤ 4 * A * (Fintype.card (Fin n) : ℝ) ^ β := by
    apply edge_bound_of_induced_regular J β A hβ hA q hq hscale
    intro T hT hratio
    have hTbi : (J.induce (T : Set (Fin n))).IsBipartite :=
      Colorable.of_hom (Copy.induce J _).toHom hJbi
    have hTfree : H.Free (J.induce (T : Set (Fin n))) :=
      fun hh => hJfree (hh.trans ⟨Copy.induce J _⟩)
    simpa using finite_bound_of_fin (J.induce (T : Set (Fin n))) H β A (8 * q)
      hb hTbi hTfree hratio
  have hcutR : (F.edgeFinset.card : ℝ) ≤ 4 * (J.edgeFinset.card : ℝ) := by
    have hh := (Nat.cast_le (α := ℝ)).mpr hcut
    push_cast at hh
    convert! hh using 1
    congr 2
    ext e
    simp
  nlinarith

end Regularization

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

/-- There is one almost-regularity constant for each exponent. In particular,
this constant is independent of both the forbidden graph and its leading
density coefficient. -/
theorem exists_almostRegular_constant (β : ℝ) (hβ : 1 < β) :
    ∃ K : ℕ, 0 < K ∧ ∀ {W : Type*} (H : SimpleGraph W),
      (∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
        ∀ (_ : DecidableRel G.Adj), G.IsBipartite → H.Free G →
        G.maxDegree ≤ K * G.minDegree →
        (G.edgeFinset.card : ℝ) ≤ A * (n : ℝ) ^ β) → UpperBound H β := by
  obtain ⟨q, hq, hscale⟩ := Regularization.exists_partition_scale β hβ
  refine ⟨8 * q, by omega, ?_⟩
  intro W H h
  obtain ⟨A, hA, hb⟩ := h
  refine ⟨16 * A, by positivity, ?_⟩
  exact Regularization.extremal_bound_of_partition_scale H β A hβ hA.le q hq hscale hb

/-- The almost-regular-to-arbitrary extremal-number interface. It applies
in particular to the all-length apex-subdivision estimates in `UpperTransfer`.
No regularization hypothesis is assumed: the reduction is proved above. -/
theorem upperBound_of_almostRegular {W : Type*} (H : SimpleGraph W)
    (β : ℝ) (hβ₁ : 1 < β) (_hβ₂ : β < 2)
    (h : ∀ K : ℕ, 0 < K → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ (_ : DecidableRel G.Adj),
        G.IsBipartite → H.Free G → G.maxDegree ≤ K * G.minDegree →
          (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ β) :
    UpperBound H β := by
  obtain ⟨K, hK, htransfer⟩ := exists_almostRegular_constant β hβ₁
  exact htransfer H (h K hK)

/-- Minimum-degree formulation of the reduction. The integer `K ≥ 1` is chosen
from `γ` alone, before the forbidden graph or the coefficient `A` is supplied.
The conclusion is the uniform all-`n` bound, including small and empty hosts. -/
theorem exists_almostRegular_minDegree_constant (γ : ℝ) (hγ₀ : 0 < γ) (_hγ₁ : γ < 1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {W : Type*} (H : SimpleGraph W),
      (∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
        ∀ (_ : DecidableRel G.Adj), G.IsBipartite → H.Free G →
        G.maxDegree ≤ K * G.minDegree →
        (G.minDegree : ℝ) ≤ A * (n : ℝ) ^ γ) → UpperBound H (1 + γ) := by
  obtain ⟨K, hK, htransfer⟩ := exists_almostRegular_constant (1 + γ) (by linarith)
  refine ⟨K, by omega, ?_⟩
  intro W H h
  obtain ⟨A, hA, hb⟩ := h
  apply htransfer H
  refine ⟨(K : ℝ) * A, mul_pos (by exact_mod_cast hK) hA, ?_⟩
  intro n G hdec hbi hfree hratio
  let := hdec
  have hm := hb n G hdec hbi hfree hratio
  have hdeg (v : Fin n) : (G.degree v : ℝ) ≤ (K : ℝ) * (G.minDegree : ℝ) := by
    exact_mod_cast (G.degree_le_maxDegree v).trans hratio
  have hs : 2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * ((K : ℝ) * G.minDegree) := by
    calc
      2 * (G.edgeFinset.card : ℝ) = ∑ v, (G.degree v : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _v : Fin n, (K : ℝ) * (G.minDegree : ℝ) := sum_le_sum (fun v _ => hdeg v)
      _ = _ := by simp
  calc
    (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * ((K : ℝ) * G.minDegree) := by
      nlinarith [Nat.cast_nonneg G.edgeFinset.card (α := ℝ)]
    _ ≤ (n : ℝ) * ((K : ℝ) * (A * (n : ℝ) ^ γ)) := by gcongr
    _ = (K : ℝ) * A * (n : ℝ) ^ (1 + γ) := by
      rw [Real.rpow_add_of_nonneg (by positivity) (by norm_num) hγ₀.le, Real.rpow_one]
      ring

end Turan
