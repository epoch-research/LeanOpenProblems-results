import Submission.Basic
import Submission.Peeling
import Submission.ScaleSelection

/-!
# Minimal Ample Kernels, Rigidity, and Hereditary Rewiring for Erdős Problem 713

This file formalizes:
1. Non-dependent option-valued partial maps `resMap` and `projMap` on `Finset V`.
2. The Erdős–Rado-free Minimal Ample Kernel Theorem (`exists_minimal_ample_superset`) and
   its `(q * k)^d` fiber rigidity bound (`card_fiber_minimalAmpleSet_le`).
3. Common-neighbor inclusion in ample kernels (`common_neighbor_mem_ample_kernel`).
4. Single-edge bridging from 1-vertex rewiring (`exists_bridging_copy_of_not_adj`).
-/

open Filter SimpleGraph Asymptotics Topology Finset

set_option linter.unusedSectionVars false

namespace Erdos713

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Restriction of a total map `φ : V → W` to a finset `R : Finset V`, represented in the
fixed non-dependent type `V → Option W`. -/
def resMap (R : Finset V) (φ : V → W) : V → Option W :=
  fun v => if v ∈ R then some (φ v) else none

/-- Projection of a partial map `σ : V → Option W` onto a finset `R : Finset V`. -/
def projMap (R : Finset V) (σ : V → Option W) : V → Option W :=
  fun v => if v ∈ R then σ v else none

/-- Extending a partial map `τ : V → Option W` at a single vertex `w : V` with value `z : W`. -/
def extMap (τ : V → Option W) (w : V) (z : W) : V → Option W :=
  fun v => if v = w then some z else τ v

lemma resMap_eq_iff {R : Finset V} {φ₁ φ₂ : V → W} :
    resMap R φ₁ = resMap R φ₂ ↔ ∀ v ∈ R, φ₁ v = φ₂ v := by
  constructor
  · intro h v hv
    have hv' := congr_fun h v
    simp only [resMap, if_pos hv, Option.some.injEq] at hv'
    exact hv'
  · intro h
    funext v
    by_cases hv : v ∈ R
    · simp only [resMap, if_pos hv, h v hv]
    · simp only [resMap, if_neg hv]

lemma projMap_resMap {R₀ R₁ : Finset V} (hR : R₀ ⊆ R₁) (φ : V → W) :
    projMap R₀ (resMap R₁ φ) = resMap R₀ φ := by
  funext v
  by_cases hv : v ∈ R₀
  · have hv₁ : v ∈ R₁ := hR hv
    simp only [projMap, resMap, if_pos hv, if_pos hv₁]
  · simp only [projMap, resMap, if_neg hv]

lemma projMap_projMap {R₀ R₁ : Finset V} (hR : R₀ ⊆ R₁) (σ : V → Option W) :
    projMap R₀ (projMap R₁ σ) = projMap R₀ σ := by
  funext v
  by_cases hv : v ∈ R₀
  · have hv₁ : v ∈ R₁ := hR hv
    simp only [projMap, if_pos hv, if_pos hv₁]
  · simp only [projMap, if_neg hv]

lemma projMap_idem (R : Finset V) (σ : V → Option W) :
    projMap R (projMap R σ) = projMap R σ :=
  projMap_projMap Subset.rfl σ

lemma projMap_resMap_self (R : Finset V) (φ : V → W) :
    projMap R (resMap R φ) = resMap R φ :=
  projMap_resMap Subset.rfl φ

lemma projMap_insert_eq_extMap {R : Finset V} {w : V} (hw : w ∉ R)
    {σ : V → Option W} {z : W} (hσw : σ w = some z) :
    projMap (insert w R) σ = extMap (projMap R σ) w z := by
  funext v
  by_cases hvw : v = w
  · subst hvw
    simp only [projMap, mem_insert_self, if_true, extMap, hσw]
  · by_cases hvR : v ∈ R
    · have hv_ins : v ∈ insert w R := mem_insert_of_mem hvR
      simp only [projMap, if_pos hv_ins, extMap, if_neg hvw, if_pos hvR]
    · have hv_ins : v ∉ insert w R := by
        intro h_mem
        rcases mem_insert.mp h_mem with h_eq | h_in
        · exact hvw h_eq
        · exact hvR h_in
      simp only [projMap, if_neg hv_ins, extMap, if_neg hvw, if_neg hvR]

/-- A partial map `σ : V → Option W` is `k`-ample for a family `I : Finset (V → W)` on `R`
if `σ` is the restriction of some `φ₀ ∈ I` to `R`, and for every obstacle set `Z : Finset W`
of cardinality `#Z ≤ k`, there exists `φ ∈ I` agreeing with `σ` on `R` and avoiding `Z`
outside `R`. -/
def IsAmple (I : Finset (V → W)) (k : ℕ) (R : Finset V) (σ : V → Option W) : Prop :=
  σ ∈ I.image (resMap R) ∧
  ∀ Z : Finset W, #Z ≤ k → ∃ φ ∈ I, resMap R φ = σ ∧ ∀ v ∉ R, φ v ∉ Z

instance (I : Finset (V → W)) (k : ℕ) (R : Finset V) (σ : V → Option W) :
    Decidable (IsAmple I k R σ) := by
  unfold IsAmple
  infer_instance

/-- The finset of `k`-ample partial maps on `R` for `I`. -/
def ampleSet (I : Finset (V → W)) (k : ℕ) (R : Finset V) : Finset (V → Option W) :=
  (I.image (resMap R)).filter (IsAmple I k R)

lemma mem_ampleSet_iff {I : Finset (V → W)} {k : ℕ} {R : Finset V} {σ : V → Option W} :
    σ ∈ ampleSet I k R ↔ IsAmple I k R σ := by
  rw [ampleSet, mem_filter]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.1, h⟩

lemma resMap_univ_mem_ampleSet {I : Finset (V → W)} {k : ℕ} {φ : V → W} (hφ : φ ∈ I) :
    resMap univ φ ∈ ampleSet I k univ := by
  rw [mem_ampleSet_iff]
  refine ⟨mem_image_of_mem (resMap univ) hφ, ?_⟩
  intro Z _
  refine ⟨φ, hφ, rfl, ?_⟩
  intro v hv
  exact absurd (mem_univ v) hv

/-- Every `φ ∈ I` and root set `R₀ : Finset V` admits a minimal superset `R₁ ⊇ R₀` such that
`resMap R₁ φ` is `k`-ample, and for every `R'` with `R₀ ⊆ R' ⊂ R₁`, `resMap R' φ` is not `k`-ample. -/
lemma exists_minimal_ample_superset {I : Finset (V → W)} (k : ℕ) (R₀ : Finset V)
    {φ : V → W} (hφ : φ ∈ I) :
    ∃ R₁ : Finset V, R₀ ⊆ R₁ ∧ resMap R₁ φ ∈ ampleSet I k R₁ ∧
      ∀ R' : Finset V, R₀ ⊆ R' → R' ⊂ R₁ → resMap R' φ ∉ ampleSet I k R' := by
  let S := (univ : Finset (Finset V)).filter (fun R => R₀ ⊆ R ∧ resMap R φ ∈ ampleSet I k R)
  have hS_nonempty : S.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, subset_univ R₀, resMap_univ_mem_ampleSet hφ⟩⟩
  rcases S.exists_min_image card hS_nonempty with ⟨R₁, hR₁_mem, hR₁_min⟩
  rcases (mem_filter.mp hR₁_mem).2 with ⟨hR₀_R₁, hR₁_ample⟩
  refine ⟨R₁, hR₀_R₁, hR₁_ample, ?_⟩
  intro R' hR₀_R' hR'_ssub hR'_ample
  have hR'_mem : R' ∈ S := mem_filter.mpr ⟨mem_univ _, hR₀_R', hR'_ample⟩
  have h_le : #R₁ ≤ #R' := hR₁_min R' hR'_mem
  have h_lt : #R' < #R₁ := card_lt_card hR'_ssub
  omega

/-- The finset of minimal `k`-ample kernels on `R₁` over `R₀`: partial maps `σ₁ ∈ ampleSet I k R₁`
such that no proper intermediate subset `R₀ ⊆ R' ⊂ R₁` has `projMap R' σ₁ ∈ ampleSet I k R'`. -/
def minimalAmpleSet (I : Finset (V → W)) (k : ℕ) (R₀ R₁ : Finset V) : Finset (V → Option W) :=
  (ampleSet I k R₁).filter (fun σ₁ =>
    ∀ R' : Finset V, R₀ ⊆ R' → R' ⊂ R₁ → projMap R' σ₁ ∉ ampleSet I k R')

lemma resMap_mem_minimalAmpleSet_of_minimal {I : Finset (V → W)} {k : ℕ} {R₀ R₁ : Finset V}
    {φ : V → W} (h_ample : resMap R₁ φ ∈ ampleSet I k R₁)
    (h_min : ∀ R' : Finset V, R₀ ⊆ R' → R' ⊂ R₁ → resMap R' φ ∉ ampleSet I k R') :
    resMap R₁ φ ∈ minimalAmpleSet I k R₀ R₁ := by
  rw [minimalAmpleSet, mem_filter]
  refine ⟨h_ample, ?_⟩
  intro R' hR₀_R' hR'_ssub
  rw [projMap_resMap (le_of_lt hR'_ssub)]
  exact h_min R' hR₀_R' hR'_ssub

/-- Erdős–Rado-Free Minimal Ample Kernel Rigidity Theorem:
For any `R` with `R₀ ⊆ R ⊆ R₁` and any `τ : V → Option W`, the fiber of `minimalAmpleSet I k R₀ R₁`
over `τ` under `projMap R` has cardinality at most `(Fintype.card V * k) ^ #(R₁ \ R)`. -/
lemma card_fiber_minimalAmpleSet_le (I : Finset (V → W)) (k : ℕ) (R₀ R₁ : Finset V) :
    ∀ d : ℕ, ∀ R : Finset V, R₀ ⊆ R → R ⊆ R₁ → #(R₁ \ R) = d →
      ∀ τ : V → Option W,
        #{σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R σ₁ = τ} ≤
          (Fintype.card V * k) ^ d := by
  intro d
  induction d with
  | zero =>
    intro R _ hR_R₁ hd τ
    have hR_eq : R₁ = R := by
      have h_empty : R₁ \ R = ∅ := card_eq_zero.mp hd
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h_empty) hR_R₁
    subst hR_eq
    rw [pow_zero]
    have h_sub : {σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R₁ σ₁ = τ} ⊆ {τ} := by
      intro σ₁ hσ₁
      rcases mem_filter.mp hσ₁ with ⟨h_mem, h_proj⟩
      have h_ample := (mem_ampleSet_iff.mp (mem_filter.mp h_mem).1).1
      rcases mem_image.mp h_ample with ⟨φ, _, rfl⟩
      rw [projMap_resMap_self] at h_proj
      exact mem_singleton.mpr h_proj
    exact le_trans (card_le_card h_sub) (by simp)
  | succ d ih =>
    intro R hR₀_R hR_R₁ hd τ
    let F := {σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R σ₁ = τ}
    by_cases hF : F.Nonempty
    · rcases hF with ⟨σ₁_zero, hσ₁_zero⟩
      rcases mem_filter.mp hσ₁_zero with ⟨hσ₁_zero_min, hσ₁_zero_proj⟩
      rcases mem_filter.mp hσ₁_zero_min with ⟨hσ₁_zero_ample, hσ₁_zero_not_ample⟩
      have hR_ssub : R ⊂ R₁ := by
        rw [ssubset_iff_subset_ne]
        refine ⟨hR_R₁, ?_⟩
        intro h_eq
        subst h_eq
        simp at hd
      have hτ_not_ample : τ ∉ ampleSet I k R := by
        rw [← hσ₁_zero_proj]
        exact hσ₁_zero_not_ample R hR₀_R hR_ssub
      have hτ_in_image : τ ∈ I.image (resMap R) := by
        have h_in1 := (mem_ampleSet_iff.mp hσ₁_zero_ample).1
        rcases mem_image.mp h_in1 with ⟨φ₀, hφ₀, h_eq₀⟩
        rw [← hσ₁_zero_proj, ← h_eq₀, projMap_resMap hR_R₁]
        exact mem_image_of_mem (resMap R) hφ₀
      have h_not_isAmple : ¬ IsAmple I k R τ := by
        intro h_is
        exact hτ_not_ample (mem_ampleSet_iff.mpr h_is)
      unfold IsAmple at h_not_isAmple
      push Not at h_not_isAmple
      rcases h_not_isAmple hτ_in_image with ⟨Z, hZ_card, hZ_obs⟩
      have hF_sub : F ⊆ (R₁ \ R).biUnion (fun w =>
          Z.biUnion (fun z =>
            {σ₁ ∈ minimalAmpleSet I k R₀ R₁ |
              projMap (insert w R) σ₁ = extMap τ w z})) := by
        intro σ₁ hσ₁
        rcases mem_filter.mp hσ₁ with ⟨hσ₁_min, hσ₁_proj⟩
        have hσ₁_ample := mem_ampleSet_iff.mp (mem_filter.mp hσ₁_min).1
        rcases hσ₁_ample.2 Z hZ_card with ⟨φ, hφ_I, hφ_res₁, hφ_avoid⟩
        have hφ_resR : resMap R φ = τ := by
          rw [← projMap_resMap hR_R₁, hφ_res₁, hσ₁_proj]
        rcases hZ_obs φ hφ_I hφ_resR with ⟨w, hw_not_R, hw_Z⟩
        have hw_R₁ : w ∈ R₁ := by
          by_contra hw_not_R₁
          exact hφ_avoid w hw_not_R₁ hw_Z
        have hw_sdiff : w ∈ R₁ \ R := mem_sdiff.mpr ⟨hw_R₁, hw_not_R⟩
        have hσ₁_w : σ₁ w = some (φ w) := by
          rw [← hφ_res₁]
          simp only [resMap, if_pos hw_R₁]
        have h_proj_ins : projMap (insert w R) σ₁ = extMap τ w (φ w) := by
          rw [← hσ₁_proj]
          exact projMap_insert_eq_extMap hw_not_R hσ₁_w
        rw [mem_biUnion]
        refine ⟨w, hw_sdiff, ?_⟩
        rw [mem_biUnion]
        refine ⟨φ w, hw_Z, ?_⟩
        exact mem_filter.mpr ⟨hσ₁_min, h_proj_ins⟩
      have h_card_each : ∀ w ∈ R₁ \ R, ∀ z ∈ Z,
          #{σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap (insert w R) σ₁ = extMap τ w z} ≤
            (Fintype.card V * k) ^ d := by
        intro w hw z _
        rcases mem_sdiff.mp hw with ⟨hw_R₁, hw_not_R⟩
        have hR₀_ins : R₀ ⊆ insert w R := Subset.trans hR₀_R (subset_insert w R)
        have hins_R₁ : insert w R ⊆ R₁ := insert_subset_iff.mpr ⟨hw_R₁, hR_R₁⟩
        have h_sdiff_eq : R₁ \ insert w R = (R₁ \ R).erase w := by
          ext v
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff]
          tauto
        have h_card_sdiff : #(R₁ \ insert w R) = d := by
          rw [h_sdiff_eq, card_erase_of_mem hw, hd, Nat.add_sub_cancel]
        exact ih (insert w R) hR₀_ins hins_R₁ h_card_sdiff (extMap τ w z)
      have h_card_Z : ∀ w ∈ R₁ \ R,
          #(Z.biUnion (fun z =>
            {σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap (insert w R) σ₁ = extMap τ w z})) ≤
              k * (Fintype.card V * k) ^ d := by
        intro w hw
        calc #(Z.biUnion (fun z =>
              {σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap (insert w R) σ₁ = extMap τ w z}))
          _ ≤ ∑ z ∈ Z, #{σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap (insert w R) σ₁ = extMap τ w z} :=
            card_biUnion_le
          _ ≤ ∑ _ ∈ Z, (Fintype.card V * k) ^ d :=
            sum_le_sum (fun z hz => h_card_each w hw z hz)
          _ = #Z * (Fintype.card V * k) ^ d := by rw [sum_const, smul_eq_mul]
          _ ≤ k * (Fintype.card V * k) ^ d := Nat.mul_le_mul_right _ hZ_card
      have h_card_w : #(R₁ \ R) ≤ Fintype.card V := card_le_univ _
      calc #F
        _ ≤ #((R₁ \ R).biUnion (fun w =>
              Z.biUnion (fun z =>
                {σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap (insert w R) σ₁ = extMap τ w z}))) :=
          card_le_card hF_sub
        _ ≤ ∑ w ∈ R₁ \ R, #(Z.biUnion (fun z =>
              {σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap (insert w R) σ₁ = extMap τ w z})) :=
          card_biUnion_le
        _ ≤ ∑ _ ∈ R₁ \ R, k * (Fintype.card V * k) ^ d :=
          sum_le_sum h_card_Z
        _ = #(R₁ \ R) * (k * (Fintype.card V * k) ^ d) := by rw [sum_const, smul_eq_mul]
        _ ≤ Fintype.card V * (k * (Fintype.card V * k) ^ d) :=
          Nat.mul_le_mul_right _ h_card_w
        _ = (Fintype.card V * k) ^ (d + 1) := by
          rw [pow_succ]
          ring
    · change #F ≤ (Fintype.card V * k) ^ (d + 1)
      rw [not_nonempty_iff_eq_empty.mp hF, card_empty]
      exact Nat.zero_le _

/-- Specialization of `card_fiber_minimalAmpleSet_le` to `R = R₀`. -/
lemma card_fiber_minimalAmpleSet_root_le (I : Finset (V → W)) (k : ℕ)
    {R₀ R₁ : Finset V} (hR : R₀ ⊆ R₁) (τ₀ : V → Option W) :
    #{σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R₀ σ₁ = τ₀} ≤
      (Fintype.card V * k + 1) ^ Fintype.card V := by
  have h1 := card_fiber_minimalAmpleSet_le I k R₀ R₁ #(R₁ \ R₀) R₀ Subset.rfl hR rfl τ₀
  have h2 : (Fintype.card V * k) ^ #(R₁ \ R₀) ≤ (Fintype.card V * k + 1) ^ #(R₁ \ R₀) :=
    Nat.pow_le_pow_left (Nat.le_succ _) _
  have h3 : (Fintype.card V * k + 1) ^ #(R₁ \ R₀) ≤ (Fintype.card V * k + 1) ^ Fintype.card V :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (card_le_univ _)
  exact le_trans h1 (le_trans h2 h3)

/-- The finset of injective homomorphisms `φ : V → W` from `G.deleteIncidenceSet u₀` to `H`. -/
def copyFunSet (G : SimpleGraph V) [DecidableRel G.Adj] (u₀ : V)
    (H : SimpleGraph W) [DecidableRel H.Adj] : Finset (V → W) :=
  (univ : Finset (V → W)).filter (fun φ =>
    Function.Injective φ ∧
    ∀ a b : V, (G.deleteIncidenceSet u₀).Adj a b → H.Adj (φ a) (φ b))

lemma mem_copyFunSet_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ : V}
    {H : SimpleGraph W} [DecidableRel H.Adj] {φ : V → W} :
    φ ∈ copyFunSet G u₀ H ↔
      Function.Injective φ ∧
      ∀ a b : V, (G.deleteIncidenceSet u₀).Adj a b → H.Adj (φ a) (φ b) := by
  rw [copyFunSet, mem_filter]
  simp

/-- If `resMap R₁ ψ₀` is `k`-ample (`1 ≤ k`) for `copyFunSet G u₀ H` with
`G.neighborFinset u₀ ⊆ R₁ ⊆ univ.erase u₀`, and `H` is `G`-free, then any common neighbor `z`
in `H` of `(G.neighborFinset u₀).image ψ₀` must already belong to `R₁.image ψ₀`. -/
lemma common_neighbor_mem_ample_kernel {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {u₀ : V} {k : ℕ} (hk : 1 ≤ k)
    {R₁ : Finset V} (hR₀_R₁ : G.neighborFinset u₀ ⊆ R₁)
    (hH_free : G.Free H) {ψ₀ : V → W}
    (h_ample : resMap R₁ ψ₀ ∈ ampleSet (copyFunSet G u₀ H) k R₁)
    {z : W} (hz : ∀ w ∈ G.neighborFinset u₀, H.Adj z (ψ₀ w)) :
    z ∈ R₁.image ψ₀ := by
  have h_is := mem_ampleSet_iff.mp h_ample
  have hZ_card : #({z} : Finset W) ≤ k := by simp [hk]
  rcases h_is.2 {z} hZ_card with ⟨φ, hφ_mem, hφ_res, hφ_avoid⟩
  rcases mem_copyFunSet_iff.mp hφ_mem with ⟨hφ_inj, hφ_hom⟩
  let ψ_copy : (G.deleteIncidenceSet u₀).Copy H :=
    { toHom := { toFun := φ, map_rel' := fun hab => hφ_hom _ _ hab },
      injective' := hφ_inj }
  have hφ_eq_on_R₁ : ∀ v ∈ R₁, φ v = ψ₀ v := resMap_eq_iff.mp hφ_res
  have hz_φ : ∀ w ∈ G.neighborFinset u₀, H.Adj z (ψ_copy w) := by
    intro w hw
    change H.Adj z (φ w)
    rw [hφ_eq_on_R₁ w (hR₀_R₁ hw)]
    exact hz w hw
  have hz_im := common_neighbor_mem_image_of_copy_deleteIncidenceSet hH_free ψ_copy hz_φ
  rcases mem_image.mp hz_im with ⟨v, hv_er, hv_eq⟩
  have hv_R₁ : v ∈ R₁ := by
    by_contra hv_not_R₁
    have h_not_z := hφ_avoid v hv_not_R₁
    exact h_not_z (mem_singleton.mpr hv_eq)
  refine mem_image.mpr ⟨v, hv_R₁, ?_⟩
  rw [← hφ_eq_on_R₁ v hv_R₁]
  exact hv_eq

/-- Single-Edge Bridging via Rewiring: in `H = extGraph m G` (or any `G`-free graph `H` on `Fin m`
with `#H.edgeFinset = extremalNumber m G`), for every pair of distinct non-adjacent vertices
`x₀ ≠ y` (`¬ H.Adj x₀ y`), rewiring `x₀` to `insert y (H.neighborFinset x₀)` produces an
oriented edge `(u₀, w₀)` of `G` and an injective map `φ : V → Fin m` with `φ u₀ = x₀`,
`φ w₀ = y`, embedding `G - u₀` into `H.deleteIncidenceSet x₀` and mapping every other neighbor
`w ∈ (G.neighborFinset u₀).erase w₀` into `H.neighborFinset x₀`. -/
lemma exists_bridging_copy_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H) (hH_max : extremalNumber m G ≤ #H.edgeFinset)
    {x₀ y : Fin m} (hne : y ≠ x₀) (hnadj : ¬ H.Adj x₀ y) :
    ∃ u₀ w₀ : V, G.Adj u₀ w₀ ∧
      ∃ φ : V → Fin m,
        Function.Injective φ ∧
        φ u₀ = x₀ ∧
        φ w₀ = y ∧
        (∀ a b : V, a ≠ u₀ → b ≠ u₀ → G.Adj a b → (H.deleteIncidenceSet x₀).Adj (φ a) (φ b)) ∧
        (∀ w ∈ (G.neighborFinset u₀).erase w₀, φ w ∈ H.neighborFinset x₀) := by
  let S := insert y (H.neighborFinset x₀)
  have hx₀_notMem : x₀ ∉ S := by
    intro h_mem
    rcases mem_insert.mp h_mem with h_eq | h_in
    · exact hne h_eq.symm
    · exact H.loopless.irrefl x₀ ((H.mem_neighborFinset x₀ x₀).mp h_in)
  have hy_notMem : y ∉ H.neighborFinset x₀ := by
    rw [H.mem_neighborFinset]
    exact hnadj
  have hS_card : #S = H.degree x₀ + 1 := by
    dsimp [S]
    rw [card_insert_of_notMem hy_notMem, card_neighborFinset_eq_degree]
  have hS_lt : extremalNumber m G + H.degree x₀ < #H.edgeFinset + #S := by omega
  rcases exists_copy_deleteIncidenceSet_of_rewire hx₀_notMem hH_free hS_lt with
    ⟨u₀, φ, hφ_inj, hφ_u₀, hφ_adj, hφ_S⟩
  have h_not_all_in_N : ¬ (∀ w ∈ G.neighborFinset u₀, φ w ∈ H.neighborFinset x₀) := by
    intro h_all
    have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
      intro a b hab
      by_cases ha : a = u₀
      · subst ha
        rw [hφ_u₀]
        exact (H.mem_neighborFinset x₀ (φ b)).mp (h_all b ((G.mem_neighborFinset a b).mpr hab))
      · by_cases hb : b = u₀
        · subst hb
          rw [hφ_u₀]
          exact ((H.mem_neighborFinset x₀ (φ a)).mp
            (h_all a ((G.mem_neighborFinset b a).mpr hab.symm))).symm
        · exact (deleteIncidenceSet_adj.mp (hφ_adj a b ha hb hab)).1
    exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩
  push Not at h_not_all_in_N
  rcases h_not_all_in_N with ⟨w₀, hw₀_mem, hw₀_not_N⟩
  have hφ_w₀_S : φ w₀ ∈ S := hφ_S w₀ hw₀_mem
  have hφ_w₀ : φ w₀ = y := by
    rcases mem_insert.mp hφ_w₀_S with h_eq | h_in
    · exact h_eq
    · exact absurd h_in hw₀_not_N
  refine ⟨u₀, w₀, (G.mem_neighborFinset u₀ w₀).mp hw₀_mem, φ, hφ_inj, hφ_u₀, hφ_w₀, hφ_adj, ?_⟩
  intro w hw
  rcases mem_erase.mp hw with ⟨hw_ne, hw_mem⟩
  have h_in_S := hφ_S w hw_mem
  rcases mem_insert.mp h_in_S with h_eq | h_in
  · exfalso
    exact hw_ne (hφ_inj (h_eq.trans hφ_w₀.symm))
  · exact h_in

/-- Ample Cut Glueing Theorem: if `A ∪ B = univ` with no edges of `G` between `A \ B` and `B \ A`,
and `φ_A` embeds `G[A]` into `H` such that `resMap (A ∩ B) φ_A` is `#A`-ample for a family `I_B`
of embeddings of `G[B]` into `H`, then `H` contains a copy of `G` (`¬ G.Free H`). -/
lemma not_free_of_ample_cut {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset V} (hAB_union : A ∪ B = univ)
    (hAB_cut : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    {φ_A : V → W} (hφ_A_inj : Set.InjOn φ_A A)
    (hφ_A_hom : ∀ a₁ ∈ A, ∀ a₂ ∈ A, G.Adj a₁ a₂ → H.Adj (φ_A a₁) (φ_A a₂))
    {I_B : Finset (V → W)}
    (hI_B_inj : ∀ φ_B ∈ I_B, Set.InjOn φ_B B)
    (hI_B_hom : ∀ φ_B ∈ I_B, ∀ b₁ ∈ B, ∀ b₂ ∈ B, G.Adj b₁ b₂ → H.Adj (φ_B b₁) (φ_B b₂))
    (h_ample : resMap (A ∩ B) φ_A ∈ ampleSet I_B #A (A ∩ B)) :
    ¬ G.Free H := by
  have h_is := mem_ampleSet_iff.mp h_ample
  let Z := A.image φ_A
  have hZ_card : #Z ≤ #A := card_image_le
  rcases h_is.2 Z hZ_card with ⟨φ_B, hφ_B_mem, hφ_B_res, hφ_B_avoid⟩
  have h_agree : ∀ v ∈ A ∩ B, φ_B v = φ_A v := resMap_eq_iff.mp hφ_B_res
  let φ : V → W := fun v => if v ∈ A then φ_A v else φ_B v
  have hφ_on_A : ∀ v ∈ A, φ v = φ_A v := fun v hv => if_pos hv
  have hφ_on_B : ∀ v ∈ B, φ v = φ_B v := by
    intro v hvB
    by_cases hvA : v ∈ A
    · simp only [φ, if_pos hvA]
      exact (h_agree v (mem_inter.mpr ⟨hvA, hvB⟩)).symm
    · simp only [φ, if_neg hvA]
  have hv_in_B_of_not_A : ∀ v : V, v ∉ A → v ∈ B := by
    intro v hvA
    have hv_univ : v ∈ A ∪ B := hAB_union.symm ▸ mem_univ v
    rcases mem_union.mp hv_univ with h1 | h2
    · exact absurd h1 hvA
    · exact h2
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · rw [hφ_on_A u huA, hφ_on_A v hvA] at huv
      exact hφ_A_inj huA hvA huv
    · exfalso
      have hv_not_R : v ∉ A ∩ B := fun h => hvA (mem_inter.mp h).1
      have hvB : v ∈ B := hv_in_B_of_not_A v hvA
      have h_eq : φ_B v = φ_A u := by
        rw [← hφ_on_B v hvB, ← hφ_on_A u huA, huv]
      exact hφ_B_avoid v hv_not_R (mem_image.mpr ⟨u, huA, h_eq.symm⟩)
    · exfalso
      have hu_not_R : u ∉ A ∩ B := fun h => huA (mem_inter.mp h).1
      have huB : u ∈ B := hv_in_B_of_not_A u huA
      have h_eq : φ_B u = φ_A v := by
        rw [← hφ_on_B u huB, ← hφ_on_A v hvA, huv]
      exact hφ_B_avoid u hu_not_R (mem_image.mpr ⟨v, hvA, h_eq.symm⟩)
    · have huB : u ∈ B := hv_in_B_of_not_A u huA
      have hvB : v ∈ B := hv_in_B_of_not_A v hvA
      rw [hφ_on_B u huB, hφ_on_B v hvB] at huv
      exact hI_B_inj φ_B hφ_B_mem huB hvB huv
  have hφ_hom : ∀ {u v : V}, G.Adj u v → H.Adj (φ u) (φ v) := by
    intro u v huv
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · rw [hφ_on_A u huA, hφ_on_A v hvA]
      exact hφ_A_hom u huA v hvA huv
    · have hvB : v ∈ B := hv_in_B_of_not_A v hvA
      by_cases huB : u ∈ B
      · rw [hφ_on_B u huB, hφ_on_B v hvB]
        exact hI_B_hom φ_B hφ_B_mem u huB v hvB huv
      · exfalso
        exact hAB_cut u (Finset.mem_sdiff.mpr ⟨huA, huB⟩) v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩) huv
    · have huB : u ∈ B := hv_in_B_of_not_A u huA
      by_cases hvB : v ∈ B
      · rw [hφ_on_B u huB, hφ_on_B v hvB]
        exact hI_B_hom φ_B hφ_B_mem u huB v hvB huv
      · exfalso
        exact hAB_cut v (Finset.mem_sdiff.mpr ⟨hvA, hvB⟩) u (Finset.mem_sdiff.mpr ⟨huB, huA⟩) huv.symm
    · have huB : u ∈ B := hv_in_B_of_not_A u huA
      have hvB : v ∈ B := hv_in_B_of_not_A v hvA
      rw [hφ_on_B u huB, hφ_on_B v hvB]
      exact hI_B_hom φ_B hφ_B_mem u huB v hvB huv
  intro h_free
  exact h_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩

/-- Hereditary Induced Subgraph Degree-Sum Bound: for any `G`-free graph `H` on `W` and any
subset `Z : Finset W`, the sum over `z ∈ Z` of `#(H.neighborFinset z ∩ Z)` is at most
`2 * extremalNumber #Z G`. -/
lemma sum_inter_neighborFinset_le_two_mul_extremalNumber
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH_free : G.Free H) (Z : Finset W) :
    (∑ z ∈ Z, #(H.neighborFinset z ∩ Z)) ≤ 2 * extremalNumber #Z G := by
  classical
  let H_Z : SimpleGraph ↥Z := H.induce (Z : Set W)
  have hH_Z_free : G.Free H_Z := by
    intro ⟨ψ⟩
    let ι : H_Z →g H := { toFun := Subtype.val, map_rel' := fun h => h }
    exact hH_free ⟨{ toHom := ι.comp ψ.toHom, injective' := Subtype.val_injective.comp ψ.injective }⟩
  have h_edge_le : #H_Z.edgeFinset ≤ extremalNumber #Z G := by
    have h1 := card_edgeFinset_le_extremalNumber hH_Z_free
    rwa [Fintype.card_coe] at h1
  have h_hand : ∑ v : ↥Z, H_Z.degree v = 2 * #H_Z.edgeFinset :=
    sum_degrees_eq_twice_card_edges H_Z
  have h_deg_eq : ∀ z : ↥Z, H_Z.degree z = #(H.neighborFinset z.1 ∩ Z) := by
    intro ⟨z, hz⟩
    rw [← card_neighborFinset_eq_degree]
    apply card_nbij Subtype.val
    · intro ⟨w, hwZ⟩ hw_mem
      rw [mem_coe, H_Z.mem_neighborFinset] at hw_mem
      rw [mem_coe]
      exact mem_inter.mpr ⟨(H.mem_neighborFinset z w).mpr hw_mem, hwZ⟩
    · exact fun a _ b _ h => Subtype.ext h
    · intro w hw
      rw [mem_coe] at hw
      rcases mem_inter.mp hw with ⟨hw_adj, hwZ⟩
      refine ⟨⟨w, hwZ⟩, ?_, rfl⟩
      rw [mem_coe, H_Z.mem_neighborFinset]
      exact (H.mem_neighborFinset z w).mp hw_adj
  have h_sum_eq : (∑ z ∈ Z, #(H.neighborFinset z ∩ Z)) = ∑ v : ↥Z, H_Z.degree v := by
    rw [← Finset.sum_coe_sort Z]
    exact sum_congr rfl (fun v _ => (h_deg_eq v).symm)
  omega

/-- For any subset `M ⊆ minimalAmpleSet I k R₀ R₁` (`R₀ ⊆ R₁`), the cardinality of `M` is
bounded by `(Fintype.card V * k + 1) ^ Fintype.card V` times the cardinality of its projection
`M.image (projMap R₀)`. -/
lemma card_le_mul_card_image_projMap {I : Finset (V → W)} {k : ℕ}
    {R₀ R₁ : Finset V} (hR : R₀ ⊆ R₁)
    {M : Finset (V → Option W)} (hM : M ⊆ minimalAmpleSet I k R₀ R₁) :
    #M ≤ #(M.image (projMap R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V := by
  rw [card_eq_sum_card_image (projMap R₀) M]
  calc ∑ τ₀ ∈ M.image (projMap R₀), #{σ₁ ∈ M | projMap R₀ σ₁ = τ₀}
    _ ≤ ∑ _ ∈ M.image (projMap R₀), (Fintype.card V * k + 1) ^ Fintype.card V := by
      apply sum_le_sum
      intro τ₀ _
      have h_sub : {σ₁ ∈ M | projMap R₀ σ₁ = τ₀} ⊆
          {σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R₀ σ₁ = τ₀} :=
        filter_subset_filter _ hM
      exact le_trans (card_le_card h_sub) (card_fiber_minimalAmpleSet_root_le I k hR τ₀)
    _ = #(M.image (projMap R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V := by
      rw [sum_const, smul_eq_mul]

/-- Pigeonhole principle over `R₁ ⊇ R₀` for `minimalAmpleSet`: for any subset `T₀ ⊆ I.image (resMap R₀)`,
there exists `R₁ ⊇ R₀` such that at least `#T₀ / 2 ^ Fintype.card V` elements of `T₀` are
projections under `projMap R₀` of elements in `minimalAmpleSet I k R₀ R₁`. -/
lemma exists_minimalAmpleSet_stratum_of_subset {I : Finset (V → W)} (k : ℕ) (R₀ : Finset V)
    {T₀ : Finset (V → Option W)} (hT₀ : T₀ ⊆ I.image (resMap R₀)) :
    ∃ R₁ : Finset V, R₀ ⊆ R₁ ∧
      #T₀ ≤ 2 ^ Fintype.card V *
        #{σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R₀ σ₁ ∈ T₀} := by
  let S_R := (univ : Finset (Finset V)).filter (fun R₁ => R₀ ⊆ R₁)
  have hS_R_nonempty : S_R.Nonempty := ⟨R₀, mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩
  let f : Finset V → Finset (V → Option W) := fun R₁ =>
    ({σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R₀ σ₁ ∈ T₀}).image (projMap R₀)
  have hT₀_sub : T₀ ⊆ S_R.biUnion f := by
    intro τ₀ hτ₀
    rcases mem_image.mp (hT₀ hτ₀) with ⟨φ, hφ_I, rfl⟩
    rcases exists_minimal_ample_superset k R₀ hφ_I with ⟨R₁, hR₀_R₁, h_ample, h_min⟩
    have h_mem_min : resMap R₁ φ ∈ minimalAmpleSet I k R₀ R₁ :=
      resMap_mem_minimalAmpleSet_of_minimal h_ample h_min
    have h_proj : projMap R₀ (resMap R₁ φ) = resMap R₀ φ := projMap_resMap hR₀_R₁ φ
    rw [mem_biUnion]
    refine ⟨R₁, mem_filter.mpr ⟨mem_univ _, hR₀_R₁⟩, ?_⟩
    exact mem_image.mpr ⟨resMap R₁ φ, mem_filter.mpr ⟨h_mem_min, h_proj.symm ▸ hτ₀⟩, h_proj⟩
  rcases S_R.exists_max_image (fun R₁ => #{σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R₀ σ₁ ∈ T₀})
    hS_R_nonempty with ⟨R₁, hR₁_mem, hR₁_max⟩
  have hR₀_R₁ : R₀ ⊆ R₁ := (mem_filter.mp hR₁_mem).2
  have h_card_S_R : #S_R ≤ 2 ^ Fintype.card V := by
    calc #S_R ≤ #(univ : Finset (Finset V)) := card_filter_le _ _
      _ = 2 ^ Fintype.card V := by rw [card_univ, Fintype.card_finset]
  refine ⟨R₁, hR₀_R₁, ?_⟩
  calc #T₀
    _ ≤ #(S_R.biUnion f) := card_le_card hT₀_sub
    _ ≤ ∑ R' ∈ S_R, #(f R') := card_biUnion_le
    _ ≤ ∑ R' ∈ S_R, #{σ₁ ∈ minimalAmpleSet I k R₀ R' | projMap R₀ σ₁ ∈ T₀} :=
      sum_le_sum (fun R' _ => card_image_le)
    _ ≤ ∑ _ ∈ S_R, #{σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R₀ σ₁ ∈ T₀} :=
      sum_le_sum (fun R' hR' => hR₁_max R' hR')
    _ = #S_R * #{σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R₀ σ₁ ∈ T₀} := by
      rw [sum_const, smul_eq_mul]
    _ ≤ 2 ^ Fintype.card V * #{σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R₀ σ₁ ∈ T₀} :=
      Nat.mul_le_mul_right _ h_card_S_R

/-- Twin-Rewiring / 1-Clone Unfolding Lemma: for any `x₁ : Fin m` and any subset
`S₁ ⊆ H.neighborFinset x₁` satisfying `extremalNumber (m + 1) G + H.degree x₁ < #H.edgeFinset + 2 * #S₁`,
rewiring `x₁` to `S₁` and adding a clone of `x₁` on `S₁` produces two distinct non-adjacent
vertices `u₀, u₁ : V` of `G` and an injective map `ψ : V → Fin m` with `ψ u₁ = x₁` mapping
`G.neighborFinset u₀ ∪ G.neighborFinset u₁` into `S₁` and embedding `G - {u₀, u₁}` into `H - x₁`. -/
lemma exists_twin_copy_of_subset_neighborFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H)
    {x₁ : Fin m} {S₁ : Finset (Fin m)} (hS₁_sub : S₁ ⊆ H.neighborFinset x₁)
    (hS₁_lt : extremalNumber (m + 1) G + H.degree x₁ < #H.edgeFinset + 2 * #S₁) :
    ∃ u₀ u₁ : V, u₀ ≠ u₁ ∧ ¬ G.Adj u₀ u₁ ∧ G.degree u₀ ≠ 0 ∧
      ∃ ψ : V → Fin m,
        Function.Injective ψ ∧
        ψ u₁ = x₁ ∧
        (∀ w ∈ G.neighborFinset u₀ ∪ G.neighborFinset u₁, ψ w ∈ S₁) ∧
        (∀ a b : V, a ≠ u₀ → b ≠ u₀ → a ≠ u₁ → b ≠ u₁ →
          G.Adj a b → (H.deleteIncidenceSet x₁).Adj (ψ a) (ψ b)) := by
  classical
  have hx₁_notMem : x₁ ∉ S₁ := by
    intro h_in
    exact H.loopless.irrefl x₁ ((H.mem_neighborFinset x₁ x₁).mp (hS₁_sub h_in))
  let H₁ := rewireGraph H x₁ S₁
  have hH₁_le : H₁ ≤ H := by
    intro a b hab
    by_cases ha : a = x₁
    · subst ha
      have hne : b ≠ a := H₁.ne_of_adj hab.symm
      have hb : b ∈ S₁ := (rewireGraph_adj_left H a S₁ hne).mp hab
      exact (H.mem_neighborFinset a b).mp (hS₁_sub hb)
    · by_cases hb : b = x₁
      · subst hb
        have hne : a ≠ b := H₁.ne_of_adj hab
        have ha' : a ∈ S₁ := (rewireGraph_adj_left H b S₁ hne).mp hab.symm
        exact ((H.mem_neighborFinset b a).mp (hS₁_sub ha')).symm
      · exact (deleteIncidenceSet_adj.mp ((rewireGraph_adj_of_ne H x₁ S₁ ha hb).mp hab)).1
  have hH₁_free : G.Free H₁ := by
    intro ⟨φ⟩
    let ι : H₁ →g H := { toFun := id, map_rel' := fun h => hH₁_le h }
    exact hH_free ⟨{ toHom := ι.comp φ.toHom, injective' := φ.injective }⟩
  have hH₁_card : #H.edgeFinset + #S₁ ≤ #H₁.edgeFinset + H.degree x₁ :=
    card_edgeFinset_rewireGraph_ge H x₁ S₁ hx₁_notMem
  have h_ext_lt : extremalNumber (m + 1) G < #H₁.edgeFinset + #S₁ := by omega
  rcases exists_copy_deleteIncidenceSet_of_lt_add_card_of_card_le hm hH₁_free h_ext_lt with
    ⟨u₀, hu₀_deg, ψ_copy, hψ_S₁⟩
  have hx₁_adj : ∀ w ∈ G.neighborFinset u₀, H₁.Adj x₁ (ψ_copy w) := by
    intro w hw
    have hw_S₁ : ψ_copy w ∈ S₁ := hψ_S₁ w hw
    have hne : ψ_copy w ≠ x₁ := fun h => hx₁_notMem (h ▸ hw_S₁)
    exact (rewireGraph_adj_left H x₁ S₁ hne).mpr hw_S₁
  have hx₁_im := common_neighbor_mem_image_of_copy_deleteIncidenceSet hH₁_free ψ_copy hx₁_adj
  rcases mem_image.mp hx₁_im with ⟨u₁, hu₁_er, hu₁_eq⟩
  have hu₁_ne : u₁ ≠ u₀ := (mem_erase.mp hu₁_er).1
  have hu₀_u₁_nadj : ¬ G.Adj u₀ u₁ := by
    intro hadj
    have h_in : ψ_copy u₁ ∈ S₁ := hψ_S₁ u₁ ((G.mem_neighborFinset u₀ u₁).mpr hadj)
    rw [hu₁_eq] at h_in
    exact hx₁_notMem h_in
  refine ⟨u₀, u₁, hu₁_ne.symm, hu₀_u₁_nadj, hu₀_deg, ψ_copy, ψ_copy.injective, hu₁_eq, ?_, ?_⟩
  · intro w hw
    rcases mem_union.mp hw with hw₀ | hw₁
    · exact hψ_S₁ w hw₀
    · have hadj₁ : G.Adj u₁ w := (G.mem_neighborFinset u₁ w).mp hw₁
      have hw_ne_u₀ : w ≠ u₀ := by
        intro rfl
        exact hu₀_u₁_nadj hadj₁.symm
      have h_del_adj : (G.deleteIncidenceSet u₀).Adj u₁ w :=
        deleteIncidenceSet_adj.mpr ⟨hadj₁, hu₁_ne, hw_ne_u₀⟩
      have hH₁_adj : H₁.Adj (ψ_copy u₁) (ψ_copy w) := ψ_copy.toHom.map_rel' h_del_adj
      rw [hu₁_eq] at hH₁_adj
      have hne : ψ_copy w ≠ x₁ := H₁.ne_of_adj hH₁_adj.symm
      exact (rewireGraph_adj_left H x₁ S₁ hne).mp hH₁_adj
  · intro a b ha₀ hb₀ ha₁ hb₁ hab
    have h_del_adj : (G.deleteIncidenceSet u₀).Adj a b :=
      deleteIncidenceSet_adj.mpr ⟨hab, ha₀, hb₀⟩
    have hH₁_adj : H₁.Adj (ψ_copy a) (ψ_copy b) := ψ_copy.toHom.map_rel' h_del_adj
    have hψa_ne : ψ_copy a ≠ x₁ := by
      intro h_eq
      exact ha₁ (ψ_copy.injective (h_eq.trans hu₁_eq.symm))
    have hψb_ne : ψ_copy b ≠ x₁ := by
      intro h_eq
      exact hb₁ (ψ_copy.injective (h_eq.trans hu₁_eq.symm))
    exact (rewireGraph_adj_of_ne H x₁ S₁ hψa_ne hψb_ne).mp hH₁_adj

/-- Markov Low-Degree Core Lemma: in any finite simple graph `H : SimpleGraph W`, for any degree
threshold `D : ℕ`, `#({v : W | D < H.degree v}) * (D + 1) ≤ 2 * #H.edgeFinset` and
`Fintype.card W ≤ #{v : W | H.degree v ≤ D} + #{v : W | D < H.degree v}`. -/
lemma card_filter_degree_gt_mul_le (H : SimpleGraph W) [DecidableRel H.Adj] (D : ℕ) :
    #{v : W | D < H.degree v} * (D + 1) ≤ 2 * #H.edgeFinset ∧
    Fintype.card W = #{v : W | H.degree v ≤ D} + #{v : W | D < H.degree v} := by
  have h1 : #{v : W | D < H.degree v} * (D + 1) ≤ ∑ v : W, H.degree v := by
    calc #{v : W | D < H.degree v} * (D + 1)
      _ = ∑ _ ∈ ({v : W | D < H.degree v} : Finset W), (D + 1) := by
        rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ ({v : W | D < H.degree v} : Finset W), H.degree v := by
        apply sum_le_sum
        intro v hv
        have h_lt : D < H.degree v := (mem_filter.mp hv).2
        omega
      _ ≤ ∑ v : W, H.degree v :=
        sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h2 : ∑ v : W, H.degree v = 2 * #H.edgeFinset :=
    sum_degrees_eq_twice_card_edges H
  have h3 : #{v : W | H.degree v ≤ D} + #{v : W | D < H.degree v} = Fintype.card W := by
    have h_not : ({v : W | D < H.degree v} : Finset W) =
        ({v : W | ¬ H.degree v ≤ D} : Finset W) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, not_le]
    rw [h_not, card_filter_add_card_filter_not, card_univ]
  exact ⟨h2 ▸ h1, h3.symm⟩

/-- Single-vertex branching upper bound: if `v₁ ∉ R` and for every `σ ∈ M`, `σ v₁ = some z` for
some `z ∈ S (projMap R σ)` where `#(S τ) ≤ D` for all `τ`, then
`#(M.image (projMap (insert v₁ R))) ≤ #(M.image (projMap R)) * D`. -/
lemma card_image_projMap_insert_le {R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {M : Finset (V → Option W)} {S : (V → Option W) → Finset W} {D : ℕ}
    (hS_card : ∀ τ ∈ M.image (projMap R), #(S τ) ≤ D)
    (h_mem : ∀ σ ∈ M, ∃ z ∈ S (projMap R σ), σ v₁ = some z) :
    #(M.image (projMap (insert v₁ R))) ≤ #(M.image (projMap R)) * D := by
  have h_sub : M.image (projMap (insert v₁ R)) ⊆
      (M.image (projMap R)).biUnion (fun τ => (S τ).image (extMap τ v₁)) := by
    intro σ' hσ'
    rcases mem_image.mp hσ' with ⟨σ, hσ_M, rfl⟩
    rcases h_mem σ hσ_M with ⟨z, hz_S, hσ_v₁⟩
    rw [mem_biUnion]
    refine ⟨projMap R σ, mem_image_of_mem (projMap R) hσ_M, ?_⟩
    rw [mem_image]
    refine ⟨z, hz_S, ?_⟩
    exact (projMap_insert_eq_extMap hv₁ hσ_v₁).symm
  calc #(M.image (projMap (insert v₁ R)))
    _ ≤ #((M.image (projMap R)).biUnion (fun τ => (S τ).image (extMap τ v₁))) :=
      card_le_card h_sub
    _ ≤ ∑ τ ∈ M.image (projMap R), #((S τ).image (extMap τ v₁)) := card_biUnion_le
    _ ≤ ∑ τ ∈ M.image (projMap R), #(S τ) := sum_le_sum (fun _ _ => card_image_le)
    _ ≤ ∑ _ ∈ M.image (projMap R), D := sum_le_sum hS_card
    _ = #(M.image (projMap R)) * D := by rw [sum_const, smul_eq_mul]

/-- Single-vertex sprouting lower bound: if `v₁ ∉ R`, `M₀` is a finset of partial maps on `R`
(`∀ τ ∈ M₀, projMap R τ = τ`), and for each `τ ∈ M₀`, `S τ : Finset W` has `d ≤ #(S τ)`, then
`#(M₀.biUnion (fun τ => (S τ).image (extMap τ v₁))) ≥ #M₀ * d`. -/
lemma card_biUnion_extMap_ge {R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {M₀ : Finset (V → Option W)} (hM₀ : ∀ τ ∈ M₀, projMap R τ = τ)
    {S : (V → Option W) → Finset W} {d : ℕ}
    (hS_card : ∀ τ ∈ M₀, d ≤ #(S τ)) :
    #M₀ * d ≤ #(M₀.biUnion (fun τ => (S τ).image (extMap τ v₁))) := by
  have h_proj_ext : ∀ τ : V → Option W, ∀ z : W,
      projMap R (extMap τ v₁ z) = projMap R τ := by
    intro τ z
    funext v
    by_cases hv : v ∈ R
    · have hne : v ≠ v₁ := fun h => hv₁ (h ▸ hv)
      simp only [projMap, if_pos hv, extMap, if_neg hne]
    · simp only [projMap, if_neg hv]
  have h_disj : Set.PairwiseDisjoint (M₀ : Set (V → Option W))
      (fun τ => (S τ).image (extMap τ v₁)) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ hσ₁ hσ₂
    rcases mem_image.mp hσ₁ with ⟨z₁, _, rfl⟩
    rcases mem_image.mp hσ₂ with ⟨z₂, _, h_eq⟩
    have h_p := congrArg (projMap R) h_eq
    rw [h_proj_ext, h_proj_ext, hM₀ τ₁ hτ₁, hM₀ τ₂ hτ₂] at h_p
    exact hne h_p.symm
  rw [card_biUnion h_disj]
  calc #M₀ * d
    _ = ∑ _ ∈ M₀, d := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ τ ∈ M₀, #(S τ) := sum_le_sum hS_card
    _ = ∑ τ ∈ M₀, #((S τ).image (extMap τ v₁)) := by
      apply sum_congr rfl
      intro τ _
      symm
      apply card_image_of_injective
      intro z₁ z₂ h_eq
      have h_v₁ := congr_fun h_eq v₁
      simp only [extMap, if_true, Option.some.injEq] at h_v₁
      exact h_v₁

/-- Hereditary Degree-into-`U` Tail Bound: for any `G`-free graph `H` on `W`, any subset
`U : Finset W`, and any threshold `D : ℕ`, the set `B := {z ∈ W | D < #(H.neighborFinset z ∩ U)}`
satisfies `#B * (D + 1) ≤ 2 * extremalNumber #(U ∪ B) G`. -/
lemma card_filter_inter_neighborFinset_gt_mul_le
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH_free : G.Free H) (U : Finset W) (D : ℕ) :
    #{z : W | D < #(H.neighborFinset z ∩ U)} * (D + 1) ≤
      2 * extremalNumber (#(U ∪ ({z : W | D < #(H.neighborFinset z ∩ U)} : Finset W))) G := by
  let B : Finset W := {z : W | D < #(H.neighborFinset z ∩ U)}
  let Z : Finset W := U ∪ B
  have hB_Z : B ⊆ Z := subset_union_right
  have hU_Z : U ⊆ Z := subset_union_left
  calc #B * (D + 1)
    _ = ∑ _ ∈ B, (D + 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ B, #(H.neighborFinset z ∩ U) := by
      apply sum_le_sum
      intro z hz
      have h_lt : D < #(H.neighborFinset z ∩ U) := (mem_filter.mp hz).2
      omega
    _ ≤ ∑ z ∈ B, #(H.neighborFinset z ∩ Z) := by
      apply sum_le_sum
      intro z _
      exact card_le_card (inter_subset_inter_left hU_Z)
    _ ≤ ∑ z ∈ Z, #(H.neighborFinset z ∩ Z) :=
      sum_le_sum_of_subset_of_nonneg hB_Z (fun _ _ _ => Nat.zero_le _)
    _ ≤ 2 * extremalNumber #Z G :=
      sum_inter_neighborFinset_le_two_mul_extremalNumber hH_free Z

/-- Symmetric Kernel-Kernel Collision Theorem: if `A ∪ B = univ` with no edges of `G` between
`A \ B` and `B \ A`, `H` is `G`-free, and `φ_A, φ_B : V → W` agree on `A ∩ B` with
`resMap R_A φ_A ∈ ampleSet I_A #R_B R_A` (`A ∩ B ⊆ R_A`) and
`resMap R_B φ_B ∈ ampleSet I_B #A R_B` (`A ∩ B ⊆ R_B`), then `φ_A` on `R_A \ (A ∩ B)` and
`φ_B` on `R_B \ (A ∩ B)` must collide (`∃ a ∈ R_A \ (A ∩ B), ∃ b ∈ R_B \ (A ∩ B), φ_A a = φ_B b`). -/
lemma exists_inter_of_ample_cut {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {A B R_A R_B : Finset V} (hAB_union : A ∪ B = univ)
    (hAB_cut : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (hR_A : A ∩ B ⊆ R_A) (hR_B : A ∩ B ⊆ R_B)
    {I_A I_B : Finset (V → W)}
    (hI_A_inj : ∀ φ ∈ I_A, Set.InjOn φ A)
    (hI_A_hom : ∀ φ ∈ I_A, ∀ a₁ ∈ A, ∀ a₂ ∈ A, G.Adj a₁ a₂ → H.Adj (φ a₁) (φ a₂))
    (hI_B_inj : ∀ φ ∈ I_B, Set.InjOn φ B)
    (hI_B_hom : ∀ φ ∈ I_B, ∀ b₁ ∈ B, ∀ b₂ ∈ B, G.Adj b₁ b₂ → H.Adj (φ b₁) (φ b₂))
    {φ_A φ_B : V → W} (h_agree : resMap (A ∩ B) φ_A = resMap (A ∩ B) φ_B)
    (h_ample_A : resMap R_A φ_A ∈ ampleSet I_A #R_B R_A)
    (h_ample_B : resMap R_B φ_B ∈ ampleSet I_B #A R_B) :
    ∃ a ∈ R_A \ (A ∩ B), ∃ b ∈ R_B \ (A ∩ B), φ_A a = φ_B b := by
  by_contra h_no_coll
  push Not at h_no_coll
  have h_is_A := (mem_ampleSet_iff.mp h_ample_A).2
  rcases h_is_A (R_B.image φ_B) card_image_le with ⟨φ'_A, hφ'_A_mem, hφ'_A_res, hφ'_A_avoid⟩
  have h_is_B := (mem_ampleSet_iff.mp h_ample_B).2
  rcases h_is_B (A.image φ'_A) card_image_le with ⟨φ'_B, hφ'_B_mem, hφ'_B_res, hφ'_B_avoid⟩
  have h_eq_R_A : ∀ v ∈ R_A, φ'_A v = φ_A v := resMap_eq_iff.mp hφ'_A_res
  have h_eq_R_B : ∀ v ∈ R_B, φ'_B v = φ_B v := resMap_eq_iff.mp hφ'_B_res
  have h_eq_AB : ∀ v ∈ A ∩ B, φ'_A v = φ'_B v := by
    intro v hv
    rw [h_eq_R_A v (hR_A hv), h_eq_R_B v (hR_B hv)]
    exact resMap_eq_iff.mp h_agree v hv
  let ψ : V → W := fun v => if v ∈ A then φ'_A v else φ'_B v
  have hψ_A : ∀ a ∈ A, ψ a = φ'_A a := fun a ha => if_pos ha
  have hψ_B : ∀ b ∈ B, ψ b = φ'_B b := by
    intro b hb
    dsimp [ψ]
    by_cases ha : b ∈ A
    · rw [if_pos ha]
      exact h_eq_AB b (mem_inter.mpr ⟨ha, hb⟩)
    · exact if_neg ha
  have h_disj : ∀ a ∈ A \ B, ∀ b ∈ B \ A, φ'_A a ≠ φ'_B b := by
    intro a ha b hb h_eq
    by_cases hb_RB : b ∈ R_B
    · have h_b_eq : φ'_B b = φ_B b := h_eq_R_B b hb_RB
      by_cases ha_RA : a ∈ R_A
      · have h_a_eq : φ'_A a = φ_A a := h_eq_R_A a ha_RA
        have ha_sdiff : a ∈ R_A \ (A ∩ B) := by
          rw [Finset.mem_sdiff, mem_inter]
          exact ⟨ha_RA, fun h => (Finset.mem_sdiff.mp ha).2 h.2⟩
        have hb_sdiff : b ∈ R_B \ (A ∩ B) := by
          rw [Finset.mem_sdiff, mem_inter]
          exact ⟨hb_RB, fun h => (Finset.mem_sdiff.mp hb).2 h.1⟩
        exact h_no_coll a ha_sdiff b hb_sdiff (h_a_eq.symm.trans (h_eq.trans h_b_eq))
      · apply hφ'_A_avoid a ha_RA
        rw [h_eq, h_b_eq]
        exact mem_image_of_mem φ_B hb_RB
    · apply hφ'_B_avoid b hb_RB
      rw [← h_eq]
      exact mem_image_of_mem φ'_A (Finset.mem_sdiff.mp ha).1
  have hψ_inj : Function.Injective ψ := by
    intro u v huv
    have hu_union : u ∈ A ∪ B := hAB_union.symm ▸ mem_univ u
    have hv_union : v ∈ A ∪ B := hAB_union.symm ▸ mem_univ v
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · rw [hψ_A u huA, hψ_A v hvA] at huv
      exact hI_A_inj φ'_A hφ'_A_mem huA hvA huv
    · have hvB : v ∈ B := by
        rcases mem_union.mp hv_union with h | h
        · exact absurd h hvA
        · exact h
      by_cases huB : u ∈ B
      · rw [hψ_B u huB, hψ_B v hvB] at huv
        exact hI_B_inj φ'_B hφ'_B_mem huB hvB huv
      · exfalso
        rw [hψ_A u huA, hψ_B v hvB] at huv
        exact h_disj u (Finset.mem_sdiff.mpr ⟨huA, huB⟩) v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩) huv
    · have huB : u ∈ B := by
        rcases mem_union.mp hu_union with h | h
        · exact absurd h huA
        · exact h
      by_cases hvB : v ∈ B
      · rw [hψ_B u huB, hψ_B v hvB] at huv
        exact hI_B_inj φ'_B hφ'_B_mem huB hvB huv
      · exfalso
        rw [hψ_B u huB, hψ_A v hvA] at huv
        exact h_disj v (Finset.mem_sdiff.mpr ⟨hvA, hvB⟩) u (Finset.mem_sdiff.mpr ⟨huB, huA⟩) huv.symm
    · have huB : u ∈ B := by
        rcases mem_union.mp hu_union with h | h
        · exact absurd h huA
        · exact h
      have hvB : v ∈ B := by
        rcases mem_union.mp hv_union with h | h
        · exact absurd h hvA
        · exact h
      rw [hψ_B u huB, hψ_B v hvB] at huv
      exact hI_B_inj φ'_B hφ'_B_mem huB hvB huv
  have hψ_hom : ∀ {u v : V}, G.Adj u v → H.Adj (ψ u) (ψ v) := by
    intro u v huv
    have hu_union : u ∈ A ∪ B := hAB_union.symm ▸ mem_univ u
    have hv_union : v ∈ A ∪ B := hAB_union.symm ▸ mem_univ v
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · rw [hψ_A u huA, hψ_A v hvA]
      exact hI_A_hom φ'_A hφ'_A_mem u huA v hvA huv
    · have hvB : v ∈ B := by
        rcases mem_union.mp hv_union with h | h
        · exact absurd h hvA
        · exact h
      by_cases huB : u ∈ B
      · rw [hψ_B u huB, hψ_B v hvB]
        exact hI_B_hom φ'_B hφ'_B_mem u huB v hvB huv
      · exfalso
        exact hAB_cut u (Finset.mem_sdiff.mpr ⟨huA, huB⟩) v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩) huv
    · have huB : u ∈ B := by
        rcases mem_union.mp hu_union with h | h
        · exact absurd h huA
        · exact h
      by_cases hvB : v ∈ B
      · rw [hψ_B u huB, hψ_B v hvB]
        exact hI_B_hom φ'_B hφ'_B_mem u huB v hvB huv
      · exfalso
        exact hAB_cut v (Finset.mem_sdiff.mpr ⟨hvA, hvB⟩) u (Finset.mem_sdiff.mpr ⟨huB, huA⟩) huv.symm
    · have huB : u ∈ B := by
        rcases mem_union.mp hu_union with h | h
        · exact absurd h huA
        · exact h
      have hvB : v ∈ B := by
        rcases mem_union.mp hv_union with h | h
        · exact absurd h hvA
        · exact h
      rw [hψ_B u huB, hψ_B v hvB]
      exact hI_B_hom φ'_B hφ'_B_mem u huB v hvB huv
  exact hH_free ⟨{ toHom := { toFun := ψ, map_rel' := hψ_hom }, injective' := hψ_inj }⟩

/-- Specialization of `exists_inter_of_ample_cut` to the vertex-deletion families
`I_A = copyFunSet G u₂ H` (`A = univ.erase u₂`) and `I_B = copyFunSet G u₁ H` (`B = univ.erase u₁`)
for any two distinct non-adjacent vertices `u₁ ≠ u₂` of `G`. -/
lemma exists_inter_of_copyFunSet_cut {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) (hnadj : ¬ G.Adj u₁ u₂)
    {R_A R_B : Finset V}
    (hR_A : univ.erase u₂ ∩ univ.erase u₁ ⊆ R_A)
    (hR_B : univ.erase u₂ ∩ univ.erase u₁ ⊆ R_B)
    {φ_A φ_B : V → W}
    (h_agree : resMap (univ.erase u₂ ∩ univ.erase u₁) φ_A =
      resMap (univ.erase u₂ ∩ univ.erase u₁) φ_B)
    (h_ample_A : resMap R_A φ_A ∈ ampleSet (copyFunSet G u₂ H) #R_B R_A)
    (h_ample_B : resMap R_B φ_B ∈ ampleSet (copyFunSet G u₁ H) #(univ.erase u₂) R_B) :
    ∃ a ∈ R_A \ (univ.erase u₂ ∩ univ.erase u₁),
      ∃ b ∈ R_B \ (univ.erase u₂ ∩ univ.erase u₁), φ_A a = φ_B b := by
  have hAB_union : univ.erase u₂ ∪ univ.erase u₁ = (univ : Finset V) := by
    ext v
    simp only [mem_union, mem_erase, mem_univ, and_true]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_cases h : v = u₂
    · exact Or.inr (h ▸ hne.symm)
    · exact Or.inl h
  have hAB_cut : ∀ a ∈ univ.erase u₂ \ univ.erase u₁,
      ∀ b ∈ univ.erase u₁ \ univ.erase u₂, ¬ G.Adj a b := by
    intro a ha b hb
    rw [Finset.mem_sdiff, mem_erase, mem_erase] at ha hb
    have ha_eq : a = u₁ := by
      by_contra h
      exact ha.2 ⟨h, mem_univ a⟩
    have hb_eq : b = u₂ := by
      by_contra h
      exact hb.2 ⟨h, mem_univ b⟩
    subst ha_eq hb_eq
    exact hnadj
  have hI_A_inj : ∀ φ ∈ copyFunSet G u₂ H, Set.InjOn φ (univ.erase u₂) :=
    fun _ hφ => (mem_copyFunSet_iff.mp hφ).1.injOn
  have hI_A_hom : ∀ φ ∈ copyFunSet G u₂ H,
      ∀ a₁ ∈ univ.erase u₂, ∀ a₂ ∈ univ.erase u₂, G.Adj a₁ a₂ → H.Adj (φ a₁) (φ a₂) := by
    intro φ hφ a₁ ha₁ a₂ ha₂ hadj
    exact (mem_copyFunSet_iff.mp hφ).2 a₁ a₂
      (deleteIncidenceSet_adj.mpr ⟨hadj, (mem_erase.mp ha₁).1, (mem_erase.mp ha₂).1⟩)
  have hI_B_inj : ∀ φ ∈ copyFunSet G u₁ H, Set.InjOn φ (univ.erase u₁) :=
    fun _ hφ => (mem_copyFunSet_iff.mp hφ).1.injOn
  have hI_B_hom : ∀ φ ∈ copyFunSet G u₁ H,
      ∀ b₁ ∈ univ.erase u₁, ∀ b₂ ∈ univ.erase u₁, G.Adj b₁ b₂ → H.Adj (φ b₁) (φ b₂) := by
    intro φ hφ b₁ hb₁ b₂ hb₂ hadj
    exact (mem_copyFunSet_iff.mp hφ).2 b₁ b₂
      (deleteIncidenceSet_adj.mpr ⟨hadj, (mem_erase.mp hb₁).1, (mem_erase.mp hb₂).1⟩)
  exact exists_inter_of_ample_cut hH_free hAB_union hAB_cut hR_A hR_B
    hI_A_inj hI_A_hom hI_B_inj hI_B_hom h_agree h_ample_A h_ample_B

/-- For any vertex `v ≠ u₀` not adjacent to `u₀` in `G`, deleting the incidence set of `u₀`
leaves the neighborhood of `v` unchanged. -/
lemma neighborFinset_deleteIncidenceSet_eq_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u₀ v : V} (hne : v ≠ u₀) (hnadj : ¬ G.Adj u₀ v) :
    (G.deleteIncidenceSet u₀).neighborFinset v = G.neighborFinset v := by
  ext w
  simp only [mem_neighborFinset, deleteIncidenceSet_adj]
  refine ⟨fun h => h.1, fun hadj => ⟨hadj, hne, ?_⟩⟩
  intro rfl
  exact hnadj hadj.symm

/-- For any vertex `v ≠ u₀` not adjacent to `u₀` in `G`, deleting the incidence set of `u₀`
preserves the degree of `v`. -/
lemma degree_deleteIncidenceSet_eq_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u₀ v : V} (hne : v ≠ u₀) (hnadj : ¬ G.Adj u₀ v) :
    (G.deleteIncidenceSet u₀).degree v = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_deleteIncidenceSet_eq_of_not_adj G hne hnadj]

/-- For any neighbor `w` of `u₀` in `G`, the neighborhood of `w` in `G.deleteIncidenceSet u₀`
is `(G.neighborFinset w).erase u₀`. -/
lemma neighborFinset_deleteIncidenceSet_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u₀ w : V} (hadj : G.Adj u₀ w) :
    (G.deleteIncidenceSet u₀).neighborFinset w = (G.neighborFinset w).erase u₀ := by
  have hne : w ≠ u₀ := (G.ne_of_adj hadj).symm
  ext z
  simp only [mem_neighborFinset, deleteIncidenceSet_adj, mem_erase]
  exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hne, h.1⟩⟩

/-- For any neighbor `w` of `u₀` in `G`, `(G.deleteIncidenceSet u₀).degree w = G.degree w - 1`. -/
lemma degree_deleteIncidenceSet_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u₀ w : V} (hadj : G.Adj u₀ w) :
    (G.deleteIncidenceSet u₀).degree w = G.degree w - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_deleteIncidenceSet_of_adj G hadj,
    card_erase_of_mem ((G.mem_neighborFinset w u₀).mpr hadj.symm)]

/-- Exact Bridging Characterization of Non-Adjacency: in any extremal `G`-free graph `H` on `Fin m`
(`G.Free H` and `extremalNumber m G ≤ #H.edgeFinset`), for any two distinct vertices `x₀ ≠ y`,
`¬ H.Adj x₀ y` holds if and only if there exist an oriented edge `G.Adj u₀ w₀` and an injective map
`φ : V → Fin m` with `φ u₀ = x₀`, `φ w₀ = y`, embedding `G - u₀` into `H.deleteIncidenceSet x₀` and
mapping `(G.neighborFinset u₀).erase w₀` into `H.neighborFinset x₀`. -/
lemma not_adj_iff_exists_bridging_copy {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H) (hH_max : extremalNumber m G ≤ #H.edgeFinset)
    {x₀ y : Fin m} (hne : y ≠ x₀) :
    ¬ H.Adj x₀ y ↔
      ∃ u₀ w₀ : V, G.Adj u₀ w₀ ∧
        ∃ φ : V → Fin m,
          Function.Injective φ ∧
          φ u₀ = x₀ ∧
          φ w₀ = y ∧
          (∀ a b : V, a ≠ u₀ → b ≠ u₀ → G.Adj a b → (H.deleteIncidenceSet x₀).Adj (φ a) (φ b)) ∧
          (∀ w ∈ (G.neighborFinset u₀).erase w₀, φ w ∈ H.neighborFinset x₀) := by
  refine ⟨exists_bridging_copy_of_not_adj hH_free hH_max hne, ?_⟩
  rintro ⟨u₀, w₀, _, φ, hφ_inj, hφ_u₀, hφ_w₀, hφ_adj, hφ_N⟩ hadj_xy
  have h_all : ∀ w ∈ G.neighborFinset u₀, H.Adj x₀ (φ w) := by
    intro w hw
    by_cases hw₀ : w = w₀
    · subst hw₀
      rwa [hφ_w₀]
    · exact (H.mem_neighborFinset x₀ (φ w)).mp (hφ_N w (mem_erase.mpr ⟨hw₀, hw⟩))
  have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab
    by_cases ha : a = u₀
    · subst ha
      rw [hφ_u₀]
      exact h_all b ((G.mem_neighborFinset a b).mpr hab)
    · by_cases hb : b = u₀
      · subst hb
        rw [hφ_u₀]
        exact (h_all a ((G.mem_neighborFinset b a).mpr hab.symm)).symm
      · exact (deleteIncidenceSet_adj.mp (hφ_adj a b ha hb hab)).1
  exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩

/-- Partial-Neighborhood Rewiring Bridging Lemma: for any `G`-free graph `H` on `Fin m`, any vertex
`x₀ : Fin m`, any subset `A₀ ⊆ H.neighborFinset x₀`, and any subset `Y ⊆ Fin m` with `x₀ ∉ Y`
satisfying `extremalNumber m G + H.degree x₀ < #H.edgeFinset + #(A₀ ∪ Y)`, there exist `u₀ w₀ : V`
with `G.Adj u₀ w₀` and an injective map `φ : V → Fin m` with `φ u₀ = x₀`, `φ w₀ ∈ Y`, embedding
`G - u₀` into `H.deleteIncidenceSet x₀` and mapping `G.neighborFinset u₀` into `A₀ ∪ Y`. -/
lemma exists_copy_of_subset_neighborFinset_union {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    {x₀ : Fin m} {A₀ Y : Finset (Fin m)}
    (hA₀ : A₀ ⊆ H.neighborFinset x₀) (hx₀_Y : x₀ ∉ Y)
    (h_lt : extremalNumber m G + H.degree x₀ < #H.edgeFinset + #(A₀ ∪ Y)) :
    ∃ u₀ w₀ : V, G.Adj u₀ w₀ ∧
      ∃ φ : V → Fin m,
        Function.Injective φ ∧
        φ u₀ = x₀ ∧
        φ w₀ ∈ Y ∧
        (∀ a b : V, a ≠ u₀ → b ≠ u₀ → G.Adj a b → (H.deleteIncidenceSet x₀).Adj (φ a) (φ b)) ∧
        (∀ w ∈ G.neighborFinset u₀, φ w ∈ A₀ ∪ Y) := by
  have hx₀_A₀ : x₀ ∉ A₀ := by
    intro h_in
    exact H.loopless.irrefl x₀ ((H.mem_neighborFinset x₀ x₀).mp (hA₀ h_in))
  have hx₀_notMem : x₀ ∉ A₀ ∪ Y := by
    intro h_in
    rcases mem_union.mp h_in with h | h
    · exact hx₀_A₀ h
    · exact hx₀_Y h
  rcases exists_copy_deleteIncidenceSet_of_rewire hx₀_notMem hH_free h_lt with
    ⟨u₀, φ, hφ_inj, hφ_u₀, hφ_adj, hφ_S⟩
  have h_hits_Y : ∃ w₀ ∈ G.neighborFinset u₀, φ w₀ ∈ Y := by
    by_contra h_none
    push Not at h_none
    have h_all_N : ∀ w ∈ G.neighborFinset u₀, φ w ∈ H.neighborFinset x₀ := by
      intro w hw
      rcases mem_union.mp (hφ_S w hw) with h_in_A₀ | h_in_Y
      · exact hA₀ h_in_A₀
      · exact absurd h_in_Y (h_none w hw)
    have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
      intro a b hab
      by_cases ha : a = u₀
      · subst ha
        rw [hφ_u₀]
        exact (H.mem_neighborFinset x₀ (φ b)).mp (h_all_N b ((G.mem_neighborFinset a b).mpr hab))
      · by_cases hb : b = u₀
        · subst hb
          rw [hφ_u₀]
          exact ((H.mem_neighborFinset x₀ (φ a)).mp
            (h_all_N a ((G.mem_neighborFinset b a).mpr hab.symm))).symm
        · exact (deleteIncidenceSet_adj.mp (hφ_adj a b ha hb hab)).1
    exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩
  rcases h_hits_Y with ⟨w₀, hw₀_mem, hφ_w₀_Y⟩
  exact ⟨u₀, w₀, (G.mem_neighborFinset u₀ w₀).mp hw₀_mem, φ, hφ_inj, hφ_u₀, hφ_w₀_Y, hφ_adj, hφ_S⟩

/-- Split-Neighborhood Rewiring Lemma: if both `H` and `rewireGraph H x₀ Y` are `G`-free,
`A₀ ⊆ H.neighborFinset x₀`, `x₀ ∉ Y`, and `extremalNumber m G + H.degree x₀ < #H.edgeFinset + #(A₀ ∪ Y)`,
then rewiring `x₀` to `A₀ ∪ Y` produces a vertex `u₀ : V`, two distinct neighbors `w₀ ≠ w₁` of `u₀`
in `G`, and an injective map `φ : V → Fin m` with `φ u₀ = x₀`, `φ w₀ ∈ Y \ A₀`, `φ w₁ ∈ A₀ \ Y`,
embedding `G - u₀` into `H.deleteIncidenceSet x₀` and mapping `G.neighborFinset u₀` into `A₀ ∪ Y`. -/
lemma exists_split_copy_of_subset_neighborFinset_union {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H) {x₀ : Fin m} {A₀ Y : Finset (Fin m)}
    (hY_free : G.Free (rewireGraph H x₀ Y))
    (hA₀ : A₀ ⊆ H.neighborFinset x₀) (hx₀_Y : x₀ ∉ Y)
    (h_lt : extremalNumber m G + H.degree x₀ < #H.edgeFinset + #(A₀ ∪ Y)) :
    ∃ u₀ w₀ w₁ : V, G.Adj u₀ w₀ ∧ G.Adj u₀ w₁ ∧ w₀ ≠ w₁ ∧
      ∃ φ : V → Fin m,
        Function.Injective φ ∧
        φ u₀ = x₀ ∧
        φ w₀ ∈ Y \ A₀ ∧
        φ w₁ ∈ A₀ \ Y ∧
        (∀ a b : V, a ≠ u₀ → b ≠ u₀ → G.Adj a b → (H.deleteIncidenceSet x₀).Adj (φ a) (φ b)) ∧
        (∀ w ∈ G.neighborFinset u₀, φ w ∈ A₀ ∪ Y) := by
  have hx₀_A₀ : x₀ ∉ A₀ := by
    intro h_in
    exact H.loopless.irrefl x₀ ((H.mem_neighborFinset x₀ x₀).mp (hA₀ h_in))
  have hx₀_notMem : x₀ ∉ A₀ ∪ Y := by
    intro h_in
    rcases mem_union.mp h_in with h | h
    · exact hx₀_A₀ h
    · exact hx₀_Y h
  rcases exists_copy_deleteIncidenceSet_of_rewire hx₀_notMem hH_free h_lt with
    ⟨u₀, φ, hφ_inj, hφ_u₀, hφ_adj, hφ_S⟩
  have h_hits_Y : ∃ w₀ ∈ G.neighborFinset u₀, φ w₀ ∈ Y \ A₀ := by
    by_contra h_none
    push Not at h_none
    have h_all_N : ∀ w ∈ G.neighborFinset u₀, φ w ∈ H.neighborFinset x₀ := by
      intro w hw
      by_cases hw_A₀ : φ w ∈ A₀
      · exact hA₀ hw_A₀
      · rcases mem_union.mp (hφ_S w hw) with h_in_A₀ | h_in_Y
        · exact absurd h_in_A₀ hw_A₀
        · exfalso
          exact h_none w hw (Finset.mem_sdiff.mpr ⟨h_in_Y, hw_A₀⟩)
    have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
      intro a b hab
      by_cases ha : a = u₀
      · subst ha
        rw [hφ_u₀]
        exact (H.mem_neighborFinset x₀ (φ b)).mp (h_all_N b ((G.mem_neighborFinset a b).mpr hab))
      · by_cases hb : b = u₀
        · subst hb
          rw [hφ_u₀]
          exact ((H.mem_neighborFinset x₀ (φ a)).mp
            (h_all_N a ((G.mem_neighborFinset b a).mpr hab.symm))).symm
        · exact (deleteIncidenceSet_adj.mp (hφ_adj a b ha hb hab)).1
    exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩
  have h_hits_A₀ : ∃ w₁ ∈ G.neighborFinset u₀, φ w₁ ∈ A₀ \ Y := by
    by_contra h_none
    push Not at h_none
    have h_all_Y : ∀ w ∈ G.neighborFinset u₀, φ w ∈ Y := by
      intro w hw
      by_cases hw_Y : φ w ∈ Y
      · exact hw_Y
      · rcases mem_union.mp (hφ_S w hw) with h_in_A₀ | h_in_Y
        · exfalso
          exact h_none w hw (Finset.mem_sdiff.mpr ⟨h_in_A₀, hw_Y⟩)
        · exact absurd h_in_Y hw_Y
    have h_ne_x₀ : ∀ v : V, v ≠ u₀ → φ v ≠ x₀ := by
      intro v hv h_eq
      exact hv (hφ_inj (h_eq.trans hφ_u₀.symm))
    have hφ_hom : ∀ {a b : V}, G.Adj a b → (rewireGraph H x₀ Y).Adj (φ a) (φ b) := by
      intro a b hab
      by_cases ha : a = u₀
      · subst ha
        have hb_ne : b ≠ a := (G.ne_of_adj hab).symm
        rw [hφ_u₀, rewireGraph_adj_left H x₀ Y (h_ne_x₀ b hb_ne)]
        exact h_all_Y b ((G.mem_neighborFinset a b).mpr hab)
      · by_cases hb : b = u₀
        · subst hb
          have ha_ne : a ≠ b := G.ne_of_adj hab
          rw [hφ_u₀]
          exact ((rewireGraph_adj_left H x₀ Y (h_ne_x₀ a ha_ne)).mpr
            (h_all_Y a ((G.mem_neighborFinset b a).mpr hab.symm))).symm
        · exact (rewireGraph_adj_of_ne H x₀ Y (h_ne_x₀ a ha) (h_ne_x₀ b hb)).mpr
            (hφ_adj a b ha hb hab)
    exact hY_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩
  rcases h_hits_Y with ⟨w₀, hw₀_mem, hφ_w₀⟩
  rcases h_hits_A₀ with ⟨w₁, hw₁_mem, hφ_w₁⟩
  have hw₀_ne_w₁ : w₀ ≠ w₁ := by
    intro rfl
    exact (Finset.mem_sdiff.mp hφ_w₀).2 (Finset.mem_sdiff.mp hφ_w₁).1
  exact ⟨u₀, w₀, w₁, (G.mem_neighborFinset u₀ w₀).mp hw₀_mem,
    (G.mem_neighborFinset u₀ w₁).mp hw₁_mem, hw₀_ne_w₁,
    φ, hφ_inj, hφ_u₀, hφ_w₀, hφ_w₁, hφ_adj, hφ_S⟩

/-- If every non-isolated vertex of `G` has degree at least `r_min` and `#Y < r_min` with `x₀ ∉ Y`,
then rewiring `x₀` to `Y` in any `G`-free graph `H` preserves `G`-freeness. -/
lemma free_rewireGraph_of_card_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {m r_min : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hG_deg : ∀ v : V, G.degree v = 0 ∨ r_min ≤ G.degree v)
    (hH_free : G.Free H) {x₀ : Fin m} {Y : Finset (Fin m)}
    (hY_card : #Y < r_min) :
    G.Free (rewireGraph H x₀ Y) := by
  intro ⟨φ⟩
  have h_not_x₀ : ∀ u : V, G.degree u ≠ 0 → φ u ≠ x₀ := by
    intro u hu_deg h_eq
    rcases hG_deg u with h_zero | h_ge
    · exact hu_deg h_zero
    · have h_sub : (G.neighborFinset u).image φ ⊆ Y := by
        intro z hz
        rcases mem_image.mp hz with ⟨w, hw, rfl⟩
        have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        have hw_ne : w ≠ u := (G.ne_of_adj hadj).symm
        have hφw_ne : φ w ≠ x₀ := fun h => hw_ne (φ.injective (h.trans h_eq.symm))
        have h_rew_adj : (rewireGraph H x₀ Y).Adj x₀ (φ w) := by
          have h1 : (rewireGraph H x₀ Y).Adj (φ u) (φ w) := φ.toHom.map_rel' hadj
          rwa [h_eq] at h1
        exact (rewireGraph_adj_left H x₀ Y hφw_ne).mp h_rew_adj
      have hφ_inj : Function.Injective φ := φ.injective
      have h_card_im : #((G.neighborFinset u).image φ) = G.degree u := by
        rw [card_image_of_injective _ hφ_inj, card_neighborFinset_eq_degree]
      have h_le : G.degree u ≤ #Y := h_card_im ▸ card_le_card h_sub
      omega
  have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab
    have ha_deg : G.degree a ≠ 0 := by
      rw [← card_neighborFinset_eq_degree]
      exact ne_of_gt (card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩)
    have hb_deg : G.degree b ≠ 0 := by
      rw [← card_neighborFinset_eq_degree]
      exact ne_of_gt (card_pos.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm⟩)
    have h_del := (rewireGraph_adj_of_ne H x₀ Y (h_not_x₀ a ha_deg) (h_not_x₀ b hb_deg)).mp
      (φ.toHom.map_rel' hab)
    exact (deleteIncidenceSet_adj.mp h_del).1
  exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := φ.injective }⟩

/-- If `ψ ∈ copyFunSet G u₀ H` has `resMap R₁ ψ ∈ ampleSet (copyFunSet G u₀ H) k R₁` (`1 ≤ k`,
`G.neighborFinset u₀ ⊆ R₁`), and `u₁ : V` is non-adjacent to `u₀` in `G` such that `ψ u₁` is a
common neighbor in `H` of `(G.neighborFinset u₀).image ψ`, then `u₁ ∈ R₁ \ G.neighborFinset u₀`. -/
lemma mem_sdiff_ample_kernel_of_common_neighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {u₀ u₁ : V} {k : ℕ} (hk : 1 ≤ k)
    {R₁ : Finset V} (hR₀_R₁ : G.neighborFinset u₀ ⊆ R₁)
    (hH_free : G.Free H) {ψ : V → W} (hψ_mem : ψ ∈ copyFunSet G u₀ H)
    (h_ample : resMap R₁ ψ ∈ ampleSet (copyFunSet G u₀ H) k R₁)
    (hnadj : ¬ G.Adj u₀ u₁)
    (hz : ∀ w ∈ G.neighborFinset u₀, H.Adj (ψ u₁) (ψ w)) :
    u₁ ∈ R₁ \ G.neighborFinset u₀ := by
  have h_im := common_neighbor_mem_ample_kernel hk hR₀_R₁ hH_free h_ample hz
  rcases mem_image.mp h_im with ⟨v, hv_R₁, hv_eq⟩
  have hψ_inj : Function.Injective ψ := (mem_copyFunSet_iff.mp hψ_mem).1
  have hv_u₁ : v = u₁ := hψ_inj hv_eq
  subst hv_u₁
  rw [Finset.mem_sdiff, G.mem_neighborFinset]
  exact ⟨hv_R₁, hnadj⟩

/-- Intact Twin Copy Lemma: in any `G`-free graph `H` on `Fin m` (`Fintype.card V ≤ m`), for any
vertex `x₁ : Fin m` and any subset `S₁ ⊆ H.neighborFinset x₁` satisfying
`extremalNumber (m + 1) G < #H.edgeFinset + #S₁`, there exist two distinct non-adjacent vertices
`u₀, u₁ : V` of `G` with `G.degree u₀ ≠ 0` and an embedding `ψ ∈ copyFunSet G u₀ H` such that
`ψ u₁ = x₁`, `ψ` maps `G.neighborFinset u₀` into `S₁`, and `ψ` maps `G.neighborFinset u₁` into
`H.neighborFinset x₁`. -/
lemma exists_twin_copy_of_lt_add_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H)
    {x₁ : Fin m} {S₁ : Finset (Fin m)} (hS₁_sub : S₁ ⊆ H.neighborFinset x₁)
    (hS₁_lt : extremalNumber (m + 1) G < #H.edgeFinset + #S₁) :
    ∃ u₀ u₁ : V, u₀ ≠ u₁ ∧ ¬ G.Adj u₀ u₁ ∧ G.degree u₀ ≠ 0 ∧
      ∃ ψ ∈ copyFunSet G u₀ H,
        ψ u₁ = x₁ ∧
        (∀ w ∈ G.neighborFinset u₀, ψ w ∈ S₁) ∧
        (∀ w ∈ G.neighborFinset u₁, ψ w ∈ H.neighborFinset x₁) := by
  have hx₁_notMem : x₁ ∉ S₁ := by
    intro h_in
    exact H.loopless.irrefl x₁ ((H.mem_neighborFinset x₁ x₁).mp (hS₁_sub h_in))
  rcases exists_copy_deleteIncidenceSet_of_lt_add_card_of_card_le hm hH_free hS₁_lt with
    ⟨u₀, hu₀_deg, ψ_copy, hψ_S₁⟩
  have hx₁_adj : ∀ w ∈ G.neighborFinset u₀, H.Adj x₁ (ψ_copy w) := by
    intro w hw
    exact (H.mem_neighborFinset x₁ (ψ_copy w)).mp (hS₁_sub (hψ_S₁ w hw))
  have hx₁_im := common_neighbor_mem_image_of_copy_deleteIncidenceSet hH_free ψ_copy hx₁_adj
  rcases mem_image.mp hx₁_im with ⟨u₁, hu₁_er, hu₁_eq⟩
  have hu₁_ne : u₁ ≠ u₀ := (mem_erase.mp hu₁_er).1
  have hu₀_u₁_nadj : ¬ G.Adj u₀ u₁ := by
    intro hadj
    have h_in : ψ_copy u₁ ∈ S₁ := hψ_S₁ u₁ ((G.mem_neighborFinset u₀ u₁).mpr hadj)
    rw [hu₁_eq] at h_in
    exact hx₁_notMem h_in
  have hψ_mem : (ψ_copy : V → Fin m) ∈ copyFunSet G u₀ H := by
    rw [mem_copyFunSet_iff]
    exact ⟨ψ_copy.injective, fun a b hab => ψ_copy.toHom.map_rel' hab⟩
  refine ⟨u₀, u₁, hu₁_ne.symm, hu₀_u₁_nadj, hu₀_deg, ψ_copy, hψ_mem, hu₁_eq, hψ_S₁, ?_⟩
  intro w hw
  have hadj₁ : G.Adj u₁ w := (G.mem_neighborFinset u₁ w).mp hw
  have hw_ne_u₀ : w ≠ u₀ := by
    intro rfl
    exact hu₀_u₁_nadj hadj₁.symm
  have h_del_adj : (G.deleteIncidenceSet u₀).Adj u₁ w :=
    deleteIncidenceSet_adj.mpr ⟨hadj₁, hu₁_ne, hw_ne_u₀⟩
  have hH_adj : H.Adj (ψ_copy u₁) (ψ_copy w) := ψ_copy.toHom.map_rel' h_del_adj
  rw [hu₁_eq] at hH_adj
  exact (H.mem_neighborFinset x₁ (ψ_copy w)).mpr hH_adj

/-- Universal Hereditary Bipartite Locus Bound: for any `G`-free graph `H` on `W` and any subsets
`X, Y : Finset W`, if every `y ∈ Y` has `q_deg ≤ #(H.neighborFinset y ∩ X)` and
`#(H.neighborFinset y ∩ X) ≤ D_max`, then `#Y * q_deg ≤ ∑ y ∈ Y, #(H.neighborFinset y ∩ X)`,
`∑ y ∈ Y, #(H.neighborFinset y ∩ X) ≤ #Y * D_max`, and
`#Y * q_deg ≤ 2 * extremalNumber (#(X ∪ Y)) G`. -/
lemma bipartite_locus_hereditary_bounds {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel H.Adj] (hH_free : G.Free H) (X Y : Finset W) {q_deg D_max : ℕ}
    (hq : ∀ y ∈ Y, q_deg ≤ #(H.neighborFinset y ∩ X))
    (hD : ∀ y ∈ Y, #(H.neighborFinset y ∩ X) ≤ D_max) :
    #Y * q_deg ≤ ∑ y ∈ Y, #(H.neighborFinset y ∩ X) ∧
    (∑ y ∈ Y, #(H.neighborFinset y ∩ X)) ≤ #Y * D_max ∧
    #Y * q_deg ≤ 2 * extremalNumber (#(X ∪ Y)) G := by
  have h1 : #Y * q_deg ≤ ∑ y ∈ Y, #(H.neighborFinset y ∩ X) := by
    calc #Y * q_deg
      _ = ∑ _ ∈ Y, q_deg := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ Y, #(H.neighborFinset y ∩ X) := sum_le_sum hq
  have h2 : (∑ y ∈ Y, #(H.neighborFinset y ∩ X)) ≤ #Y * D_max := by
    calc (∑ y ∈ Y, #(H.neighborFinset y ∩ X))
      _ ≤ ∑ _ ∈ Y, D_max := sum_le_sum hD
      _ = #Y * D_max := by rw [sum_const, smul_eq_mul]
  let Z := X ∪ Y
  have h3 : (∑ y ∈ Y, #(H.neighborFinset y ∩ X)) ≤ 2 * extremalNumber (#Z) G := by
    calc (∑ y ∈ Y, #(H.neighborFinset y ∩ X))
      _ ≤ ∑ y ∈ Y, #(H.neighborFinset y ∩ Z) := by
        apply sum_le_sum
        intro y _
        exact card_le_card (inter_subset_inter_left subset_union_left)
      _ ≤ ∑ z ∈ Z, #(H.neighborFinset z ∩ Z) :=
        sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2 * extremalNumber (#Z) G :=
        sum_inter_neighborFinset_le_two_mul_extremalNumber hH_free Z
  exact ⟨h1, h2, le_trans h1 h3⟩

/-- Double-counting edges between two vertex subsets `X, Y : Finset W` in a simple graph `H`:
`∑ y ∈ Y, #(H.neighborFinset y ∩ X) = ∑ x ∈ X, #(H.neighborFinset x ∩ Y)`. -/
lemma sum_inter_neighborFinset_comm (H : SimpleGraph W) [DecidableRel H.Adj]
    (X Y : Finset W) :
    (∑ y ∈ Y, #(H.neighborFinset y ∩ X)) = ∑ x ∈ X, #(H.neighborFinset x ∩ Y) := by
  have hL : ∀ y ∈ Y, #(H.neighborFinset y ∩ X) = ∑ x ∈ X, if H.Adj y x then 1 else 0 := by
    intro y _
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext x
    rw [mem_inter, mem_filter, H.mem_neighborFinset, and_comm]
  have hR : ∀ x ∈ X, #(H.neighborFinset x ∩ Y) = ∑ y ∈ Y, if H.Adj y x then 1 else 0 := by
    intro x _
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext y
    rw [mem_inter, mem_filter, H.mem_neighborFinset, adj_comm, and_comm]
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_comm]

/-- Single-vertex step bound for `B_D(U) = {w : W | D < #(H.neighborFinset w ∩ U)}`: inserting one
vertex `u` into `U` increases `#B_D(U)` by at most `H.degree u`. -/
lemma card_filter_inter_neighborFinset_insert_le (H : SimpleGraph W) [DecidableRel H.Adj]
    (U : Finset W) (u : W) (D : ℕ) :
    #{w : W | D < #(H.neighborFinset w ∩ insert u U)} ≤
      #{w : W | D < #(H.neighborFinset w ∩ U)} + H.degree u := by
  have h_sub : ({w : W | D < #(H.neighborFinset w ∩ insert u U)} : Finset W) ⊆
      ({w : W | D < #(H.neighborFinset w ∩ U)} : Finset W) ∪ H.neighborFinset u := by
    intro w hw
    rw [mem_union, mem_filter, H.mem_neighborFinset]
    rw [mem_filter] at hw
    by_cases hadj : H.Adj u w
    · exact Or.inr hadj
    · left
      refine ⟨mem_univ w, ?_⟩
      have h_eq : H.neighborFinset w ∩ insert u U = H.neighborFinset w ∩ U := by
        ext z
        simp only [mem_inter, mem_insert, H.mem_neighborFinset]
        refine ⟨fun ⟨hwz, hzu⟩ => ⟨hwz, ?_⟩, fun ⟨hwz, hzU⟩ => ⟨hwz, Or.inr hzU⟩⟩
        rcases hzu with rfl | hzU
        · exact absurd hwz.symm hadj
        · exact hzU
      exact h_eq ▸ hw.2
  calc #{w : W | D < #(H.neighborFinset w ∩ insert u U)}
    _ ≤ #(({w : W | D < #(H.neighborFinset w ∩ U)} : Finset W) ∪ H.neighborFinset u) :=
      card_le_card h_sub
    _ ≤ #{w : W | D < #(H.neighborFinset w ∩ U)} + #(H.neighborFinset u) := card_union_le _ _
    _ = #{w : W | D < #(H.neighborFinset w ∩ U)} + H.degree u := by
      rw [card_neighborFinset_eq_degree]

/-- Discrete-Continuity Forbidden-Gap Trapping Lemma: if every `u ∈ U` has `H.degree u ≤ D_max` and
no subset `U' ⊆ U` has `#B_D(U') ∈ (M_low, M_low + D_max]`, then `#B_D(U) ≤ M_low`. -/
lemma card_filter_inter_neighborFinset_gt_le_of_gap
    (H : SimpleGraph W) [DecidableRel H.Adj] (U : Finset W) (D M_low D_max : ℕ)
    (hU_deg : ∀ u ∈ U, H.degree u ≤ D_max)
    (h_gap : ∀ U' ⊆ U, #{w : W | D < #(H.neighborFinset w ∩ U')} ≤ M_low + D_max →
      #{w : W | D < #(H.neighborFinset w ∩ U')} ≤ M_low) :
    #{w : W | D < #(H.neighborFinset w ∩ U)} ≤ M_low := by
  induction U using Finset.induction_on with
  | empty =>
    have h_empty : ({w : W | D < #(H.neighborFinset w ∩ ∅)} : Finset W) = ∅ := by
      ext w
      simp
    rw [h_empty, card_empty]
    exact Nat.zero_le _
  | @insert u U' hu_notMem ih =>
    have hU'_sub : U' ⊆ insert u U' := subset_insert u U'
    have h_ih : #{w : W | D < #(H.neighborFinset w ∩ U')} ≤ M_low :=
      ih (fun x hx => hU_deg x (hU'_sub hx))
        (fun U'' hU'' => h_gap U'' (Subset.trans hU'' hU'_sub))
    have h_step := card_filter_inter_neighborFinset_insert_le H U' u D
    have hu_le : H.degree u ≤ D_max := hU_deg u (mem_insert_self u U')
    exact h_gap (insert u U') Subset.rfl (by omega)

/-- Generalization of `card_le_mul_card_image_projMap` to any intermediate subset `R`
(`R₀ ⊆ R ⊆ R₁`). -/
lemma card_le_mul_card_image_projMap_of_subset {I : Finset (V → W)} {k : ℕ}
    {R₀ R R₁ : Finset V} (hR₀_R : R₀ ⊆ R) (hR_R₁ : R ⊆ R₁)
    {M : Finset (V → Option W)} (hM : M ⊆ minimalAmpleSet I k R₀ R₁) :
    #M ≤ #(M.image (projMap R)) * (Fintype.card V * k + 1) ^ Fintype.card V := by
  rw [card_eq_sum_card_image (projMap R) M]
  calc ∑ τ ∈ M.image (projMap R), #{σ₁ ∈ M | projMap R σ₁ = τ}
    _ ≤ ∑ _ ∈ M.image (projMap R), (Fintype.card V * k + 1) ^ Fintype.card V := by
      apply sum_le_sum
      intro τ _
      have h_sub : {σ₁ ∈ M | projMap R σ₁ = τ} ⊆
          {σ₁ ∈ minimalAmpleSet I k R₀ R₁ | projMap R σ₁ = τ} :=
        filter_subset_filter _ hM
      have h1 := card_fiber_minimalAmpleSet_le I k R₀ R₁ #(R₁ \ R) R hR₀_R hR_R₁ rfl τ
      have h2 : (Fintype.card V * k) ^ #(R₁ \ R) ≤ (Fintype.card V * k + 1) ^ #(R₁ \ R) :=
        Nat.pow_le_pow_left (Nat.le_succ _) _
      have h3 : (Fintype.card V * k + 1) ^ #(R₁ \ R) ≤ (Fintype.card V * k + 1) ^ Fintype.card V :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (card_le_univ _)
      exact le_trans (card_le_card h_sub) (le_trans h1 (le_trans h2 h3))
    _ = #(M.image (projMap R)) * (Fintype.card V * k + 1) ^ Fintype.card V := by
      rw [sum_const, smul_eq_mul]

/-- Unconstrained single-vertex branching upper bound: if `v₁ ∉ R` and every `σ ∈ M` has
`σ v₁ = some z` for some `z : W`, then
`#(M.image (projMap (insert v₁ R))) ≤ #(M.image (projMap R)) * Fintype.card W`. -/
lemma card_image_projMap_insert_univ_le {R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {M : Finset (V → Option W)} (h_some : ∀ σ ∈ M, ∃ z : W, σ v₁ = some z) :
    #(M.image (projMap (insert v₁ R))) ≤ #(M.image (projMap R)) * Fintype.card W := by
  apply card_image_projMap_insert_le hv₁ (S := fun _ => (univ : Finset W))
  · intro _ _
    rw [card_univ]
  · intro σ hσ
    rcases h_some σ hσ with ⟨z, hz⟩
    exact ⟨z, mem_univ z, hz⟩

/-- For any finset `M : Finset (V → Option W)` and any `R₀ : Finset V` such that every `σ ∈ M` is
`some` on `R₀`, `#(M.image (projMap R₀)) ≤ (Fintype.card W) ^ #R₀`. -/
lemma card_image_projMap_le_pow_card (R₀ : Finset V) {M : Finset (V → Option W)}
    (h_some : ∀ v ∈ R₀, ∀ σ ∈ M, ∃ z : W, σ v = some z) :
    #(M.image (projMap R₀)) ≤ (Fintype.card W) ^ #R₀ := by
  induction R₀ using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero]
    have h_sub : M.image (projMap ∅) ⊆ {fun _ : V => (none : Option W)} := by
      intro τ hτ
      rcases mem_image.mp hτ with ⟨σ, _, rfl⟩
      rw [mem_singleton]
      funext v
      simp [projMap]
    exact le_trans (card_le_card h_sub) (by simp)
  | @insert v₁ R' hv₁_notMem ih =>
    have hR'_sub : R' ⊆ insert v₁ R' := subset_insert v₁ R'
    have h_ih := ih (fun v hv => h_some v (hR'_sub hv))
    have h_step := card_image_projMap_insert_univ_le hv₁_notMem
      (h_some v₁ (mem_insert_self v₁ R'))
    rw [card_insert_of_notMem hv₁_notMem, pow_succ]
    exact le_trans h_step (Nat.mul_le_mul_right (Fintype.card W) h_ih)

/-- Universal upper bound on `#(minimalAmpleSet I k R₀ R₁)` in terms of `#R₀`:
`#(minimalAmpleSet I k R₀ R₁) ≤ (Fintype.card W) ^ #R₀ * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_minimalAmpleSet_le_pow_card (I : Finset (V → W)) (k : ℕ)
    {R₀ R₁ : Finset V} (hR : R₀ ⊆ R₁) :
    #(minimalAmpleSet I k R₀ R₁) ≤
      (Fintype.card W) ^ #R₀ * (Fintype.card V * k + 1) ^ Fintype.card V := by
  have h_some : ∀ v ∈ R₀, ∀ σ ∈ minimalAmpleSet I k R₀ R₁, ∃ z : W, σ v = some z := by
    intro v hv σ hσ
    have h_in_im := (mem_ampleSet_iff.mp (mem_filter.mp hσ).1).1
    rcases mem_image.mp h_in_im with ⟨φ, _, rfl⟩
    refine ⟨φ v, ?_⟩
    simp only [resMap, if_pos (hR hv)]
  exact le_trans (card_le_mul_card_image_projMap hR Subset.rfl)
    (Nat.mul_le_mul_right _ (card_image_projMap_le_pow_card R₀ h_some))

/-- If `G.Free H` and `B, U' ⊆ Z`, then the number of edges between `B` and `U'` is at most
`2 * extremalNumber #Z G`. -/
lemma sum_inter_neighborFinset_le_of_subset {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel H.Adj] (hH_free : G.Free H) {B U' Z : Finset W}
    (hB : B ⊆ Z) (hU' : U' ⊆ Z) :
    (∑ v ∈ B, #(H.neighborFinset v ∩ U')) ≤ 2 * extremalNumber #Z G := by
  calc ∑ v ∈ B, #(H.neighborFinset v ∩ U')
    _ ≤ ∑ v ∈ B, #(H.neighborFinset v ∩ Z) :=
      sum_le_sum (fun _ _ => card_le_card (inter_subset_inter_left hU'))
    _ ≤ ∑ z ∈ Z, #(H.neighborFinset z ∩ Z) :=
      sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => Nat.zero_le _)
    _ ≤ 2 * extremalNumber #Z G :=
      sum_inter_neighborFinset_le_two_mul_extremalNumber hH_free Z

/-- Padding lemma for hereditary edge counts: if `G.Free H`, `#B + #U' ≤ k`, and
`k ≤ Fintype.card W`, then `∑ v ∈ B, #(H.neighborFinset v ∩ U') ≤ 2 * extremalNumber k G`. -/
lemma sum_inter_neighborFinset_le_of_card_le {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel H.Adj] (hH_free : G.Free H) {B U' : Finset W} {k : ℕ}
    (hk_sum : #B + #U' ≤ k) (hk_univ : k ≤ Fintype.card W) :
    (∑ v ∈ B, #(H.neighborFinset v ∩ U')) ≤ 2 * extremalNumber k G := by
  have h_union_le : #(B ∪ U') ≤ k := le_trans (card_union_le B U') hk_sum
  rcases exists_superset_card_eq h_union_le hk_univ with ⟨Z, hBU_Z, hZ_card⟩
  rw [← hZ_card]
  exact sum_inter_neighborFinset_le_of_subset hH_free
    (Subset.trans subset_union_left hBU_Z)
    (Subset.trans subset_union_right hBU_Z)

/-- Abstract hereditary slicing lemma: if every slice `U' ⊆ U` of size `#U' ≤ s` (`0 < s`) has
`∑ v ∈ B, #(H.neighborFinset v ∩ U') ≤ M`, then
`∑ v ∈ B, #(H.neighborFinset v ∩ U) ≤ (#U / s + 1) * M`. -/
lemma sum_inter_neighborFinset_le_div_add_one_mul (H : SimpleGraph W) [DecidableRel H.Adj]
    (B U : Finset W) {s M : ℕ} (hs : 0 < s)
    (h_slice : ∀ U' ⊆ U, #U' ≤ s → (∑ v ∈ B, #(H.neighborFinset v ∩ U')) ≤ M) :
    (∑ v ∈ B, #(H.neighborFinset v ∩ U)) ≤ (#U / s + 1) * M := by
  suffices h_ind : ∀ n : ℕ, ∀ U₀ : Finset W, #U₀ = n →
      (∀ U' ⊆ U₀, #U' ≤ s → (∑ v ∈ B, #(H.neighborFinset v ∩ U')) ≤ M) →
      (∑ v ∈ B, #(H.neighborFinset v ∩ U₀)) ≤ (n / s + 1) * M by
    exact h_ind #U U rfl h_slice
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U₀ hU₀_card h_slice₀
    by_cases h_le : n ≤ s
    · have h1 : (∑ v ∈ B, #(H.neighborFinset v ∩ U₀)) ≤ M :=
        h_slice₀ U₀ Subset.rfl (hU₀_card ▸ h_le)
      calc (∑ v ∈ B, #(H.neighborFinset v ∩ U₀))
        _ ≤ 1 * M := by simpa using h1
        _ ≤ (n / s + 1) * M := Nat.mul_le_mul_right M (Nat.le_add_left 1 (n / s))
    · have h_lt : s < n := Nat.lt_of_not_ge h_le
      have hs_le : s ≤ #U₀ := by omega
      rcases exists_subset_card_eq hs_le with ⟨U₁, hU₁_sub, hU₁_card⟩
      let U₂ := U₀ \ U₁
      have hU₂_sub : U₂ ⊆ U₀ := sdiff_subset
      have hU₂_card : #U₂ = n - s := by
        rw [card_sdiff_of_subset hU₁_sub, hU₁_card, hU₀_card]
      have hU₂_lt : n - s < n := Nat.sub_lt (by omega) hs
      have h_ih := ih (n - s) hU₂_lt U₂ hU₂_card
        (fun U' hU' => h_slice₀ U' (Subset.trans hU' hU₂_sub))
      have h_u1 := h_slice₀ U₁ hU₁_sub (by omega)
      have h_split : ∀ v ∈ B, #(H.neighborFinset v ∩ U₀) =
          #(H.neighborFinset v ∩ U₁) + #(H.neighborFinset v ∩ U₂) := by
        intro v _
        have h_union : H.neighborFinset v ∩ U₀ =
            (H.neighborFinset v ∩ U₁) ∪ (H.neighborFinset v ∩ U₂) := by
          rw [← inter_union_distrib_left, union_sdiff_of_subset hU₁_sub]
        have h_disj : Disjoint (H.neighborFinset v ∩ U₁) (H.neighborFinset v ∩ U₂) :=
          (disjoint_sdiff_self_right.mono_left inter_subset_right).mono_right inter_subset_right
        rw [h_union, card_union_of_disjoint h_disj]
      rw [sum_congr rfl h_split, sum_add_distrib]
      have h_div : n / s = (n - s) / s + 1 := by
        have h_eq : n = (n - s) + s := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs => rw [h_eq]
        exact Nat.add_div_right (n - s) hs
      rw [h_div]
      calc (∑ x ∈ B, #(H.neighborFinset x ∩ U₁)) + (∑ x ∈ B, #(H.neighborFinset x ∩ U₂))
        _ ≤ M + ((n - s) / s + 1) * M := Nat.add_le_add h_u1 h_ih
        _ = ((n - s) / s + 1 + 1) * M := by ring

/-- Uniform degree-integrability via hereditary slicing: for any subset `B : Finset W` with
`0 < #B` and `2 * #B ≤ Fintype.card W` in a `G`-free graph `H`,
`∑ v ∈ B, H.degree v ≤ (Fintype.card W / #B + 1) * (2 * extremalNumber (2 * #B) G)`. -/
lemma sum_degree_le_of_hereditary_slices {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel H.Adj] (hH_free : G.Free H) {B : Finset W}
    (hB_pos : 0 < #B) (hB_le : 2 * #B ≤ Fintype.card W) :
    (∑ v ∈ B, H.degree v) ≤
      (Fintype.card W / #B + 1) * (2 * extremalNumber (2 * #B) G) := by
  have h_deg : (∑ v ∈ B, H.degree v) = ∑ v ∈ B, #(H.neighborFinset v ∩ univ) := by
    refine sum_congr rfl (fun v _ => ?_)
    rw [inter_univ, card_neighborFinset_eq_degree]
  rw [h_deg, ← card_univ]
  apply sum_inter_neighborFinset_le_div_add_one_mul H B univ hB_pos
  intro U' _ hU'_le
  exact sum_inter_neighborFinset_le_of_card_le hH_free (by omega) hB_le

/-- Combined lower and hereditary-slicing upper bounds for the degree sum over the high-degree
vertex set `B = {v : W | D < H.degree v}` when `0 < #B` and `2 * #B ≤ Fintype.card W`. -/
lemma sum_degree_filter_gt_bounds {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel H.Adj] (hH_free : G.Free H) (D : ℕ)
    (hB_pos : 0 < #{v : W | D < H.degree v})
    (hB_le : 2 * #{v : W | D < H.degree v} ≤ Fintype.card W) :
    #{v : W | D < H.degree v} * (D + 1) ≤ ∑ v ∈ ({v : W | D < H.degree v} : Finset W), H.degree v ∧
    (∑ v ∈ ({v : W | D < H.degree v} : Finset W), H.degree v) ≤
      (Fintype.card W / #{v : W | D < H.degree v} + 1) *
        (2 * extremalNumber (2 * #{v : W | D < H.degree v}) G) := by
  refine ⟨?_, sum_degree_le_of_hereditary_slices hH_free hB_pos hB_le⟩
  calc #{v : W | D < H.degree v} * (D + 1)
    _ = ∑ _ ∈ ({v : W | D < H.degree v} : Finset W), (D + 1) := by
      rw [sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ ({v : W | D < H.degree v} : Finset W), H.degree v := by
      apply sum_le_sum
      intro v hv
      have h_gt : D < H.degree v := (mem_filter.mp hv).2
      omega

/-- In a family of pairwise disjoint blocks `K i` (`i ∈ S₀`), if `f : ↥S₀ → W` selects one element
`f i ∈ K i.1` from each block, then for any `i : ↥S₀` and `a ∈ K i.1`, `a` belongs to the transversal
`univ.image f` if and only if `f i = a`. -/
lemma mem_image_univ_iff_of_pairwiseDisjoint {ι : Type*} [DecidableEq ι]
    {S₀ : Finset ι} {K : ι → Finset W}
    (h_disj : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Disjoint (K i) (K j))
    {f : ↥S₀ → W} (hf : ∀ i : ↥S₀, f i ∈ K i.1)
    (i : ↥S₀) {a : W} (ha : a ∈ K i.1) :
    a ∈ (univ : Finset ↥S₀).image f ↔ f i = a := by
  constructor
  · intro h_in
    rcases mem_image.mp h_in with ⟨j, _, rfl⟩
    by_cases hij : i = j
    · subst hij
      rfl
    · exfalso
      have h_ne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      exact disjoint_left.mp (h_disj i.1 i.2 j.1 j.2 h_ne) ha (hf j)
  · intro h_eq
    subst h_eq
    exact mem_image_of_mem f (mem_univ i)

/-- Every transversal `f : ↥S₀ → W` of a pairwise disjoint block family `K` on `S₀` has image
cardinality `#((univ : Finset ↥S₀).image f) = #S₀`. -/
lemma card_image_univ_eq_of_pairwiseDisjoint {ι : Type*} [DecidableEq ι]
    {S₀ : Finset ι} {K : ι → Finset W}
    (h_disj : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Disjoint (K i) (K j))
    {f : ↥S₀ → W} (hf : ∀ i : ↥S₀, f i ∈ K i.1) :
    #((univ : Finset ↥S₀).image f) = #S₀ := by
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra h_ne
    have h_ne_val : i.1 ≠ j.1 := fun h => h_ne (Subtype.ext h)
    have h_in_i : f j ∈ K i.1 := hij ▸ hf i
    exact disjoint_left.mp (h_disj i.1 i.2 j.1 j.2 h_ne_val) h_in_i (hf j)
  rw [card_image_of_injective univ hf_inj, card_univ, Fintype.card_coe]

/-- Any subset `A ⊆ (univ : Finset ↥S₀).image f` of a transversal `f` meets each block `K i`
(`i ∈ S₀`) in at most one element (`#(A ∩ K i) ≤ 1`) and satisfies `A ⊆ S₀.biUnion K`. -/
lemma subset_biUnion_and_card_inter_le_one_of_subset_transversal {ι : Type*} [DecidableEq ι]
    {S₀ : Finset ι} {K : ι → Finset W}
    (h_disj : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Disjoint (K i) (K j))
    {f : ↥S₀ → W} (hf : ∀ i : ↥S₀, f i ∈ K i.1)
    {A : Finset W} (hA : A ⊆ (univ : Finset ↥S₀).image f) :
    A ⊆ S₀.biUnion K ∧ ∀ i ∈ S₀, #(A ∩ K i) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases mem_image.mp (hA ha) with ⟨i, _, rfl⟩
    exact mem_biUnion.mpr ⟨i.1, i.2, hf i⟩
  · intro i hi
    rw [card_le_one_iff]
    intro a b ha hb
    rcases mem_inter.mp ha with ⟨ha_A, ha_K⟩
    rcases mem_inter.mp hb with ⟨hb_A, hb_K⟩
    have ha_eq := (mem_image_univ_iff_of_pairwiseDisjoint h_disj hf ⟨i, hi⟩ ha_K).mp (hA ha_A)
    have hb_eq := (mem_image_univ_iff_of_pairwiseDisjoint h_disj hf ⟨i, hi⟩ hb_K).mp (hA hb_A)
    exact ha_eq.symm.trans hb_eq

/-- For a cross-block subset `A ⊆ S₀.biUnion K` with `∀ i ∈ S₀, #(A ∩ K i) ≤ 1`, the number of
transversals `f ∈ Fintype.piFinset (fun i : ↥S₀ => K i.1)` containing `A` is at most
`b ^ (#S₀ - #A)` whenever `∀ i ∈ S₀, #(K i) ≤ b`. -/
lemma card_filter_piFinset_subset_image_le {ι : Type*} [DecidableEq ι]
    {S₀ : Finset ι} {K : ι → Finset W}
    (h_disj : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Disjoint (K i) (K j))
    {b : ℕ} (hK_le : ∀ i ∈ S₀, #(K i) ≤ b)
    {A : Finset W} (hA_sub : A ⊆ S₀.biUnion K)
    (hA_cross : ∀ i ∈ S₀, #(A ∩ K i) ≤ 1) :
    #{f ∈ Fintype.piFinset (fun i : ↥S₀ => K i.1) | A ⊆ (univ : Finset ↥S₀).image f} ≤
      b ^ (#S₀ - #A) := by
  let K' : ↥S₀ → Finset W := fun i => if (A ∩ K i.1).Nonempty then A ∩ K i.1 else K i.1
  have h_sub : {f ∈ Fintype.piFinset (fun i : ↥S₀ => K i.1) | A ⊆ (univ : Finset ↥S₀).image f} ⊆
      Fintype.piFinset K' := by
    intro f hf
    rcases mem_filter.mp hf with ⟨hf_pi, hA_f⟩
    have hf_K : ∀ i : ↥S₀, f i ∈ K i.1 := Fintype.mem_piFinset.mp hf_pi
    rw [Fintype.mem_piFinset]
    intro i
    dsimp [K']
    split_ifs with h_nonempty
    · rcases h_nonempty with ⟨a, ha⟩
      rcases mem_inter.mp ha with ⟨ha_A, ha_K⟩
      have h_eq := (mem_image_univ_iff_of_pairwiseDisjoint h_disj hf_K i ha_K).mp (hA_f ha_A)
      rwa [h_eq]
    · exact hf_K i
  have h_part : A = (univ : Finset ↥S₀).biUnion (fun i => A ∩ K i.1) := by
    ext a
    rw [mem_biUnion]
    constructor
    · intro ha
      rcases mem_biUnion.mp (hA_sub ha) with ⟨i, hi, ha_Ki⟩
      exact ⟨⟨i, hi⟩, mem_univ _, mem_inter.mpr ⟨ha, ha_Ki⟩⟩
    · rintro ⟨i, _, ha_inter⟩
      exact (mem_inter.mp ha_inter).1
  have h_disj_A : Set.PairwiseDisjoint (↑(univ : Finset ↥S₀)) (fun i : ↥S₀ => A ∩ K i.1) := by
    intro i _ j _ hij
    have h_ne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    exact (h_disj i.1 i.2 j.1 j.2 h_ne).mono inter_subset_right inter_subset_right
  let I_A : Finset ↥S₀ := {i : ↥S₀ | (A ∩ K i.1).Nonempty}
  have h_card_A : #A = #I_A := by
    rw [h_part, card_biUnion h_disj_A]
    have h_sum_one : ∑ i : ↥S₀, #(A ∩ K i.1) = ∑ i ∈ I_A, 1 := by
      rw [← sum_subset (subset_univ I_A)]
      · refine sum_congr rfl (fun i hi => ?_)
        have h_pos : 0 < #(A ∩ K i.1) := card_pos.mpr (mem_filter.mp hi).2
        have h_le1 : #(A ∩ K i.1) ≤ 1 := hA_cross i.1 i.2
        omega
      · intro i _ hi_not
        rw [mem_filter, not_and, not_nonempty_iff_eq_empty] at hi_not
        rw [hi_not (mem_univ i), card_empty]
    rw [h_sum_one, sum_const, smul_eq_mul, mul_one]
  calc #{f ∈ Fintype.piFinset (fun i : ↥S₀ => K i.1) | A ⊆ (univ : Finset ↥S₀).image f}
    _ ≤ #(Fintype.piFinset K') := card_le_card h_sub
    _ = ∏ i : ↥S₀, #(K' i) := Fintype.card_piFinset K'
    _ ≤ ∏ i : ↥S₀, (if i ∈ I_A then 1 else b) := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i _
      by_cases hi : i ∈ I_A
      · have h_ne : (A ∩ K i.1).Nonempty := (mem_filter.mp hi).2
        simp only [K', if_pos h_ne, if_pos hi]
        exact hA_cross i.1 i.2
      · have h_ne : ¬ (A ∩ K i.1).Nonempty := fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩)
        simp only [K', if_neg h_ne, if_neg hi]
        exact hK_le i.1 i.2
    _ = b ^ (#S₀ - #A) := by
      rw [prod_ite, prod_const_one, one_mul, prod_const]
      have h_compl : #({x : ↥S₀ | x ∉ I_A}) = #S₀ - #I_A := by
        have h_eq : ({x : ↥S₀ | x ∉ I_A} : Finset ↥S₀) = univ \ I_A := by
          ext x; simp
        rw [h_eq, card_sdiff_of_subset (subset_univ I_A), card_univ, Fintype.card_coe]
      rw [h_compl, h_card_A]

/-- Transversal Cross-Block Hitting Lower Bound: if `K : ι → Finset W` is a family of pairwise
disjoint blocks on `S₀` with `#(K i) = b` (`1 ≤ b`) for all `i ∈ S₀`, and every transversal
`univ.image f` (`f ∈ Fintype.piFinset (fun i : ↥S₀ => K i.1)`) contains some `A ∈ F` where every
`A ∈ F` has `#A ≥ r` (`r ≤ #S₀`), then `F` contains at least `b ^ r` cross-block sets
(`A ⊆ S₀.biUnion K` with `∀ i ∈ S₀, #(A ∩ K i) ≤ 1`). -/
lemma pow_le_card_filter_cross_of_transversal_hitting {ι : Type*} [DecidableEq ι]
    {S₀ : Finset ι} {K : ι → Finset W}
    (h_disj : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Disjoint (K i) (K j))
    {b r : ℕ} (hb : 1 ≤ b) (hr : r ≤ #S₀) (hK_eq : ∀ i ∈ S₀, #(K i) = b)
    {F : Finset (Finset W)} (hF_card : ∀ A ∈ F, r ≤ #A)
    (h_hit : ∀ f ∈ Fintype.piFinset (fun i : ↥S₀ => K i.1),
      ∃ A ∈ F, A ⊆ (univ : Finset ↥S₀).image f) :
    b ^ r ≤ #{A ∈ F | A ⊆ S₀.biUnion K ∧ ∀ i ∈ S₀, #(A ∩ K i) ≤ 1} := by
  let F_cross := {A ∈ F | A ⊆ S₀.biUnion K ∧ ∀ i ∈ S₀, #(A ∩ K i) ≤ 1}
  let P₀ := Fintype.piFinset (fun i : ↥S₀ => K i.1)
  have hP₀_sub : P₀ ⊆ F_cross.biUnion (fun A => {f ∈ P₀ | A ⊆ (univ : Finset ↥S₀).image f}) := by
    intro f hf
    rcases h_hit f hf with ⟨A, hA_F, hA_sub⟩
    have hf_K : ∀ i : ↥S₀, f i ∈ K i.1 := Fintype.mem_piFinset.mp hf
    have h_cross := subset_biUnion_and_card_inter_le_one_of_subset_transversal h_disj hf_K hA_sub
    rw [mem_biUnion]
    exact ⟨A, mem_filter.mpr ⟨hA_F, h_cross⟩, mem_filter.mpr ⟨hf, hA_sub⟩⟩
  have hP₀_card : #P₀ = b ^ #S₀ := by
    rw [Fintype.card_piFinset]
    calc ∏ i : ↥S₀, #(K i.1)
      _ = ∏ _ : ↥S₀, b := prod_congr rfl (fun i _ => hK_eq i.1 i.2)
      _ = b ^ #S₀ := by rw [prod_const, card_univ, Fintype.card_coe]
  have h_ineq : b ^ #S₀ ≤ #F_cross * b ^ (#S₀ - r) := by
    rw [← hP₀_card]
    calc #P₀
      _ ≤ #(F_cross.biUnion (fun A => {f ∈ P₀ | A ⊆ (univ : Finset ↥S₀).image f})) :=
        card_le_card hP₀_sub
      _ ≤ ∑ A ∈ F_cross, #{f ∈ P₀ | A ⊆ (univ : Finset ↥S₀).image f} := card_biUnion_le
      _ ≤ ∑ _ ∈ F_cross, b ^ (#S₀ - r) := by
        apply sum_le_sum
        intro A hA
        rcases mem_filter.mp hA with ⟨hA_F, hA_bi, hA_cr⟩
        have h1 := card_filter_piFinset_subset_image_le h_disj
          (fun i hi => le_of_eq (hK_eq i hi)) hA_bi hA_cr
        have h2 : b ^ (#S₀ - #A) ≤ b ^ (#S₀ - r) :=
          Nat.pow_le_pow_right hb (Nat.sub_le_sub_left (hF_card A hA_F) #S₀)
        exact le_trans h1 h2
      _ = #F_cross * b ^ (#S₀ - r) := by rw [sum_const, smul_eq_mul]
  have h_pow_split : b ^ #S₀ = b ^ r * b ^ (#S₀ - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  rw [h_pow_split] at h_ineq
  exact Nat.le_of_mul_le_mul_right h_ineq (Nat.pow_pos (by omega))

/-- Indexed pigeonhole version of `pow_le_card_filter_cross_of_transversal_hitting`: if `F : α → Finset (Finset W)`
is an indexed family of hypergraphs on `U_idx`, and every transversal of `(S₀, K)` contains some
`A ∈ F u` (`u ∈ U_idx`), where every `A ∈ F u` has `#A ≥ r u` (`r u ≤ #S₀`), then there exists
`u ∈ U_idx` such that
`b ^ (r u) ≤ #U_idx * #{A ∈ F u | A ⊆ S₀.biUnion K ∧ ∀ i ∈ S₀, #(A ∩ K i) ≤ 1}`. -/
lemma exists_index_pow_le_card_filter_cross_of_transversal_hitting
    {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {U_idx : Finset α} {S₀ : Finset ι} {K : ι → Finset W}
    (h_disj : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Disjoint (K i) (K j))
    {b : ℕ} (hb : 1 ≤ b) (hK_eq : ∀ i ∈ S₀, #(K i) = b)
    {r : α → ℕ} (hr : ∀ u ∈ U_idx, r u ≤ #S₀)
    {F : α → Finset (Finset W)} (hF_card : ∀ u ∈ U_idx, ∀ A ∈ F u, r u ≤ #A)
    (h_hit : ∀ f ∈ Fintype.piFinset (fun i : ↥S₀ => K i.1),
      ∃ u ∈ U_idx, ∃ A ∈ F u, A ⊆ (univ : Finset ↥S₀).image f) :
    ∃ u ∈ U_idx,
      b ^ (r u) ≤ #U_idx * #{A ∈ F u | A ⊆ S₀.biUnion K ∧ ∀ i ∈ S₀, #(A ∩ K i) ≤ 1} := by
  let F_cross : α → Finset (Finset W) := fun u =>
    {A ∈ F u | A ⊆ S₀.biUnion K ∧ ∀ i ∈ S₀, #(A ∩ K i) ≤ 1}
  let P₀ := Fintype.piFinset (fun i : ↥S₀ => K i.1)
  have hP₀_card : #P₀ = b ^ #S₀ := by
    rw [Fintype.card_piFinset]
    calc ∏ i : ↥S₀, #(K i.1)
      _ = ∏ _ : ↥S₀, b := prod_congr rfl (fun i _ => hK_eq i.1 i.2)
      _ = b ^ #S₀ := by rw [prod_const, card_univ, Fintype.card_coe]
  have hU_nonempty : U_idx.Nonempty := by
    have hP₀_pos : 0 < #P₀ := by
      rw [hP₀_card]
      exact Nat.pow_pos (by omega)
    rcases card_pos.mp hP₀_pos with ⟨f₀, hf₀⟩
    rcases h_hit f₀ hf₀ with ⟨u, hu, _⟩
    exact ⟨u, hu⟩
  have hP₀_sub : P₀ ⊆ U_idx.biUnion (fun u =>
      (F_cross u).biUnion (fun A => {f ∈ P₀ | A ⊆ (univ : Finset ↥S₀).image f})) := by
    intro f hf
    rcases h_hit f hf with ⟨u, hu, A, hA_F, hA_sub⟩
    have hf_K : ∀ i : ↥S₀, f i ∈ K i.1 := Fintype.mem_piFinset.mp hf
    have h_cross := subset_biUnion_and_card_inter_le_one_of_subset_transversal h_disj hf_K hA_sub
    rw [mem_biUnion]
    refine ⟨u, hu, ?_⟩
    rw [mem_biUnion]
    exact ⟨A, mem_filter.mpr ⟨hA_F, h_cross⟩, mem_filter.mpr ⟨hf, hA_sub⟩⟩
  have h_sum : b ^ #S₀ ≤ ∑ u ∈ U_idx, #(F_cross u) * b ^ (#S₀ - r u) := by
    rw [← hP₀_card]
    calc #P₀
      _ ≤ #(U_idx.biUnion (fun u =>
            (F_cross u).biUnion (fun A => {f ∈ P₀ | A ⊆ (univ : Finset ↥S₀).image f}))) :=
        card_le_card hP₀_sub
      _ ≤ ∑ u ∈ U_idx, #((F_cross u).biUnion (fun A => {f ∈ P₀ | A ⊆ (univ : Finset ↥S₀).image f})) :=
        card_biUnion_le
      _ ≤ ∑ u ∈ U_idx, #(F_cross u) * b ^ (#S₀ - r u) := by
        apply sum_le_sum
        intro u hu
        calc #((F_cross u).biUnion (fun A => {f ∈ P₀ | A ⊆ (univ : Finset ↥S₀).image f}))
          _ ≤ ∑ A ∈ F_cross u, #{f ∈ P₀ | A ⊆ (univ : Finset ↥S₀).image f} := card_biUnion_le
          _ ≤ ∑ _ ∈ F_cross u, b ^ (#S₀ - r u) := by
            apply sum_le_sum
            intro A hA
            rcases mem_filter.mp hA with ⟨hA_F, hA_bi, hA_cr⟩
            have h1 := card_filter_piFinset_subset_image_le h_disj
              (fun i hi => le_of_eq (hK_eq i hi)) hA_bi hA_cr
            have h2 : b ^ (#S₀ - #A) ≤ b ^ (#S₀ - r u) :=
              Nat.pow_le_pow_right hb (Nat.sub_le_sub_left (hF_card u hu A hA_F) #S₀)
            exact le_trans h1 h2
          _ = #(F_cross u) * b ^ (#S₀ - r u) := by rw [sum_const, smul_eq_mul]
  by_contra h_contra
  push Not at h_contra
  have h_lt_sum : (∑ u ∈ U_idx, #U_idx * #(F_cross u) * b ^ (#S₀ - r u)) <
      ∑ _ ∈ U_idx, b ^ #S₀ := by
    apply sum_lt_sum_of_nonempty hU_nonempty
    intro u hu
    have h_lt_u := h_contra u hu
    have h_pow_split : b ^ #S₀ = b ^ (r u) * b ^ (#S₀ - r u) := by
      rw [← pow_add, Nat.add_sub_of_le (hr u hu)]
    rw [h_pow_split]
    exact Nat.mul_lt_mul_of_pos_right h_lt_u (Nat.pow_pos (by omega))
  have h_lhs : (∑ u ∈ U_idx, #U_idx * #(F_cross u) * b ^ (#S₀ - r u)) =
      #U_idx * ∑ u ∈ U_idx, #(F_cross u) * b ^ (#S₀ - r u) := by
    rw [mul_sum]
    refine sum_congr rfl (fun u _ => by ring)
  have h_rhs : (∑ _ ∈ U_idx, b ^ #S₀) = #U_idx * b ^ #S₀ := by
    rw [sum_const, smul_eq_mul]
  rw [h_lhs, h_rhs] at h_lt_sum
  have h_le_mul := Nat.mul_le_mul_left #U_idx h_sum
  omega

/-- Graph-level Cross-Block Transversal Hitting Lemma: if `G.Free H` on `Fin m`
(`Fintype.card V ≤ m`), `K : ι → Finset (Fin m)` is a pairwise disjoint block family on `S₀`
with `#(K i) = b` (`1 ≤ b`), `Fintype.card V ≤ #S₀`, and
`extremalNumber (m + 1) G < #H.edgeFinset + #S₀`, then there exists `u₀ : V` with `G.degree u₀ ≠ 0`
such that at least `b ^ (G.degree u₀) / Fintype.card V` cross-block subsets `A ⊆ S₀.biUnion K`
(`∀ i ∈ S₀, #(A ∩ K i) ≤ 1`) are of the form `(G.neighborFinset u₀).image ψ` for `ψ ∈ copyFunSet G u₀ H`. -/
lemma exists_cross_block_copyFunSet_of_lt_add_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    {ι : Type*} [DecidableEq ι] {S₀ : Finset ι} {K : ι → Finset (Fin m)}
    (h_disj : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Disjoint (K i) (K j))
    {b : ℕ} (hb : 1 ≤ b) (hK_eq : ∀ i ∈ S₀, #(K i) = b)
    (hS₀_card : Fintype.card V ≤ #S₀)
    (hS₀_lt : extremalNumber (m + 1) G < #H.edgeFinset + #S₀) :
    ∃ u₀ : V, G.degree u₀ ≠ 0 ∧
      b ^ (G.degree u₀) ≤ Fintype.card V *
        #{A ∈ (copyFunSet G u₀ H).image (fun ψ => (G.neighborFinset u₀).image ψ) |
          A ⊆ S₀.biUnion K ∧ ∀ i ∈ S₀, #(A ∩ K i) ≤ 1} := by
  let U_idx : Finset V := {u₀ : V | G.degree u₀ ≠ 0}
  let F : V → Finset (Finset (Fin m)) := fun u₀ =>
    (copyFunSet G u₀ H).image (fun ψ => (G.neighborFinset u₀).image ψ)
  have hr : ∀ u₀ ∈ U_idx, G.degree u₀ ≤ #S₀ := by
    intro u₀ _
    exact le_trans (G.degree_lt_card_verts u₀).le hS₀_card
  have hF_card : ∀ u₀ ∈ U_idx, ∀ A ∈ F u₀, G.degree u₀ ≤ #A := by
    intro u₀ _ A hA
    rcases mem_image.mp hA with ⟨ψ, hψ, rfl⟩
    have hψ_inj : Function.Injective ψ := (mem_copyFunSet_iff.mp hψ).1
    rw [card_image_of_injective _ hψ_inj, card_neighborFinset_eq_degree]
  have h_hit : ∀ f ∈ Fintype.piFinset (fun i : ↥S₀ => K i.1),
      ∃ u₀ ∈ U_idx, ∃ A ∈ F u₀, A ⊆ (univ : Finset ↥S₀).image f := by
    intro f hf
    have hf_K : ∀ i : ↥S₀, f i ∈ K i.1 := Fintype.mem_piFinset.mp hf
    let S := (univ : Finset ↥S₀).image f
    have hS_card : #S = #S₀ := card_image_univ_eq_of_pairwiseDisjoint h_disj hf_K
    have hS_lt : extremalNumber (m + 1) G < #H.edgeFinset + #S := hS_card ▸ hS₀_lt
    rcases exists_copy_deleteIncidenceSet_of_lt_add_card_of_card_le hm hH_free hS_lt with
      ⟨u₀, hu₀_deg, ψ_copy, hψ_S⟩
    have hψ_mem : (ψ_copy : V → Fin m) ∈ copyFunSet G u₀ H := by
      rw [mem_copyFunSet_iff]
      exact ⟨ψ_copy.injective, fun a b hab => ψ_copy.toHom.map_rel' hab⟩
    refine ⟨u₀, mem_filter.mpr ⟨mem_univ u₀, hu₀_deg⟩,
      (G.neighborFinset u₀).image ψ_copy, mem_image_of_mem _ hψ_mem, ?_⟩
    intro z hz
    rcases mem_image.mp hz with ⟨w, hw, rfl⟩
    exact hψ_S w hw
  rcases exists_index_pow_le_card_filter_cross_of_transversal_hitting
    h_disj hb hK_eq hr hF_card h_hit with ⟨u₀, hu₀, h_ineq⟩
  have hU_le : #U_idx ≤ Fintype.card V := card_filter_le univ _
  exact ⟨u₀, (mem_filter.mp hu₀).2, le_trans h_ineq (Nat.mul_le_mul_right _ hU_le)⟩

/-- For a subset `S₀ : Finset W` and `w : W`, `uniqueNeighborBlock H S₀ w` is the set of neighbors
`y ∈ H.neighborFinset w` whose only neighbor in `S₀` is `w` (`H.neighborFinset y ∩ S₀ = {w}`). -/
def uniqueNeighborBlock (H : SimpleGraph W) [DecidableRel H.Adj]
    (S₀ : Finset W) (w : W) : Finset W :=
  {y ∈ H.neighborFinset w | H.neighborFinset y ∩ S₀ = {w}}

/-- The blocks `uniqueNeighborBlock H S₀ w` (`w : W`) are pairwise disjoint. -/
lemma disjoint_uniqueNeighborBlock (H : SimpleGraph W) [DecidableRel H.Adj]
    (S₀ : Finset W) {w₁ w₂ : W} (hne : w₁ ≠ w₂) :
    Disjoint (uniqueNeighborBlock H S₀ w₁) (uniqueNeighborBlock H S₀ w₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have h1 : H.neighborFinset y ∩ S₀ = {w₁} := (mem_filter.mp hy₁).2
  have h2 : H.neighborFinset y ∩ S₀ = {w₂} := (mem_filter.mp hy₂).2
  exact hne (singleton_injective (h1.symm.trans h2))

/-- Any neighbor `y ∈ H.neighborFinset w` (`w ∈ S₀`) not in `uniqueNeighborBlock H S₀ w` has at
least two neighbors in `S₀` (`2 ≤ #(H.neighborFinset y ∩ S₀)`). -/
lemma two_le_card_inter_of_notMem_uniqueNeighborBlock (H : SimpleGraph W) [DecidableRel H.Adj]
    {S₀ : Finset W} {w y : W} (hw : w ∈ S₀)
    (hy_adj : y ∈ H.neighborFinset w) (hy_not : y ∉ uniqueNeighborBlock H S₀ w) :
    2 ≤ #(H.neighborFinset y ∩ S₀) := by
  have hw_in : w ∈ H.neighborFinset y ∩ S₀ :=
    mem_inter.mpr ⟨(H.mem_neighborFinset y w).mpr ((H.mem_neighborFinset w y).mp hy_adj).symm, hw⟩
  have h_ne_sing : H.neighborFinset y ∩ S₀ ≠ {w} := by
    intro h_eq
    exact hy_not (mem_filter.mpr ⟨hy_adj, h_eq⟩)
  have h_exists_other : ∃ w' ∈ H.neighborFinset y ∩ S₀, w' ≠ w := by
    by_contra h_all
    push Not at h_all
    apply h_ne_sing
    ext z
    rw [mem_singleton]
    exact ⟨fun hz => h_all z hz, fun h_eq => h_eq ▸ hw_in⟩
  rcases h_exists_other with ⟨w', hw'_in, hw'_ne⟩
  exact one_lt_card_iff.mpr ⟨w', w, hw'_in, hw_in, hw'_ne⟩

/-- If `K w ⊆ uniqueNeighborBlock H S₀ w` for all `w ∈ S₀`, and `A ⊆ S₀.biUnion K` is a cross-block
set (`∀ w ∈ S₀, #(A ∩ K w) ≤ 1`) of size `2 ≤ #A`, then no vertex `z ∈ S₀` can be adjacent in `H`
to every vertex of `A`. -/
lemma not_all_adj_of_cross_block_uniqueNeighborBlock (H : SimpleGraph W) [DecidableRel H.Adj]
    {S₀ : Finset W} {K : W → Finset W}
    (hK_sub : ∀ w ∈ S₀, K w ⊆ uniqueNeighborBlock H S₀ w)
    {A : Finset W} (hA_sub : A ⊆ S₀.biUnion K)
    (hA_cross : ∀ w ∈ S₀, #(A ∩ K w) ≤ 1)
    (hA_card : 2 ≤ #A) {z : W} (hz : z ∈ S₀) :
    ¬ (∀ y ∈ A, H.Adj z y) := by
  intro h_all_adj
  rcases one_lt_card_iff.mp hA_card with ⟨y₁, y₂, hy₁, hy₂, hy_ne⟩
  rcases mem_biUnion.mp (hA_sub hy₁) with ⟨w₁, hw₁_S₀, hy₁_K⟩
  rcases mem_biUnion.mp (hA_sub hy₂) with ⟨w₂, hw₂_S₀, hy₂_K⟩
  have hy₁_uniq : H.neighborFinset y₁ ∩ S₀ = {w₁} := (mem_filter.mp (hK_sub w₁ hw₁_S₀ hy₁_K)).2
  have hy₂_uniq : H.neighborFinset y₂ ∩ S₀ = {w₂} := (mem_filter.mp (hK_sub w₂ hw₂_S₀ hy₂_K)).2
  have hz_y₁ : z ∈ H.neighborFinset y₁ ∩ S₀ :=
    mem_inter.mpr ⟨(H.mem_neighborFinset y₁ z).mpr (h_all_adj y₁ hy₁).symm, hz⟩
  have hz_y₂ : z ∈ H.neighborFinset y₂ ∩ S₀ :=
    mem_inter.mpr ⟨(H.mem_neighborFinset y₂ z).mpr (h_all_adj y₂ hy₂).symm, hz⟩
  have hz_w₁ : z = w₁ := mem_singleton.mp (hy₁_uniq ▸ hz_y₁)
  have hz_w₂ : z = w₂ := mem_singleton.mp (hy₂_uniq ▸ hz_y₂)
  have hw_eq : w₁ = w₂ := hz_w₁.symm.trans hz_w₂
  subst hw_eq
  have h_le1 : #(A ∩ K w₁) ≤ 1 := hA_cross w₁ hw₁_S₀
  have h_eq : y₁ = y₂ := card_le_one_iff.mp h_le1
    (mem_inter.mpr ⟨hy₁, hy₁_K⟩) (mem_inter.mpr ⟨hy₂, hy₂_K⟩)
  exact hy_ne h_eq

/-- Precomposing an embedding `ψ : V → W` with `Equiv.swap u₀ u₁`, exchanging the roles of `u₀`
and `u₁`. -/
def swapCopyMap (u₀ u₁ : V) (ψ : V → W) : V → W :=
  ψ ∘ Equiv.swap u₀ u₁

@[simp]
lemma swapCopyMap_apply_left (u₀ u₁ : V) (ψ : V → W) :
    swapCopyMap u₀ u₁ ψ u₀ = ψ u₁ := by
  simp [swapCopyMap]

@[simp]
lemma swapCopyMap_apply_right (u₀ u₁ : V) (ψ : V → W) :
    swapCopyMap u₀ u₁ ψ u₁ = ψ u₀ := by
  simp [swapCopyMap]

lemma swapCopyMap_apply_of_ne {u₀ u₁ v : V} (ψ : V → W) (hv₀ : v ≠ u₀) (hv₁ : v ≠ u₁) :
    swapCopyMap u₀ u₁ ψ v = ψ v := by
  simp [swapCopyMap, Equiv.swap_apply_of_ne_of_ne hv₀ hv₁]

@[simp]
lemma swapCopyMap_swapCopyMap (u₀ u₁ : V) (ψ : V → W) :
    swapCopyMap u₀ u₁ (swapCopyMap u₀ u₁ ψ) = ψ := by
  ext v
  simp [swapCopyMap]

lemma swapCopyMap_injective (u₀ u₁ : V) :
    Function.Injective (swapCopyMap u₀ u₁ : (V → W) → (V → W)) :=
  Function.LeftInverse.injective (swapCopyMap_swapCopyMap u₀ u₁)

/-- Twin-Swap Reciprocity Theorem: if `¬ G.Adj u₀ u₁`, `ψ ∈ copyFunSet G u₀ H`, and `ψ u₁` is a
common neighbor in `H` of `(G.neighborFinset u₀).image ψ`, then `swapCopyMap u₀ u₁ ψ` belongs to
`copyFunSet G u₁ H` and `swapCopyMap u₀ u₁ ψ u₀ = ψ u₁` is a common neighbor in `H` of
`(G.neighborFinset u₁).image (swapCopyMap u₀ u₁ ψ)`. -/
lemma swapCopyMap_mem_copyFunSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {u₀ u₁ : V}
    (hnadj : ¬ G.Adj u₀ u₁) {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (h_adj₀ : ∀ w ∈ G.neighborFinset u₀, H.Adj (ψ u₁) (ψ w)) :
    swapCopyMap u₀ u₁ ψ ∈ copyFunSet G u₁ H ∧
      ∀ w ∈ G.neighborFinset u₁, H.Adj (swapCopyMap u₀ u₁ ψ u₀) (swapCopyMap u₀ u₁ ψ w) := by
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  by_cases h_eq : u₀ = u₁
  · subst h_eq
    refine ⟨?_, ?_⟩
    · rw [mem_copyFunSet_iff]
      refine ⟨hψ_inj.comp (Equiv.swap u₀ u₀).injective, ?_⟩
      intro a b hab
      simp only [swapCopyMap, Equiv.swap_self]
      exact hψ_hom a b hab
    · intro w hw
      simp only [swapCopyMap, Equiv.swap_self]
      exact h_adj₀ w hw
  · refine ⟨?_, ?_⟩
    · rw [mem_copyFunSet_iff]
      refine ⟨hψ_inj.comp (Equiv.swap u₀ u₁).injective, ?_⟩
      intro a b hab
      rcases deleteIncidenceSet_adj.mp hab with ⟨hab_G, ha_ne₁, hb_ne₁⟩
      by_cases ha₀ : a = u₀
      · subst ha₀
        have hb_ne₀ : b ≠ a := (G.ne_of_adj hab_G).symm
        rw [swapCopyMap_apply_left, swapCopyMap_apply_of_ne ψ hb_ne₀ hb_ne₁]
        exact h_adj₀ b ((G.mem_neighborFinset a b).mpr hab_G)
      · by_cases hb₀ : b = u₀
        · subst hb₀
          have ha_ne₀ : a ≠ b := G.ne_of_adj hab_G
          rw [swapCopyMap_apply_of_ne ψ ha_ne₀ ha_ne₁, swapCopyMap_apply_left]
          exact (h_adj₀ a ((G.mem_neighborFinset b a).mpr hab_G.symm)).symm
        · rw [swapCopyMap_apply_of_ne ψ ha₀ ha_ne₁, swapCopyMap_apply_of_ne ψ hb₀ hb_ne₁]
          exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hab_G, ha₀, hb₀⟩)
    · intro w hw
      have hadj₁ : G.Adj u₁ w := (G.mem_neighborFinset u₁ w).mp hw
      have hw_ne₁ : w ≠ u₁ := (G.ne_of_adj hadj₁).symm
      have hw_ne₀ : w ≠ u₀ := fun h => hnadj (h ▸ hadj₁.symm)
      rw [swapCopyMap_apply_left, swapCopyMap_apply_of_ne ψ hw_ne₀ hw_ne₁]
      exact hψ_hom u₁ w (deleteIncidenceSet_adj.mpr ⟨hadj₁, Ne.symm h_eq, hw_ne₀⟩)

/-- 2-Core Twin-Leaf Dichotomy Lemma: in any 2-core graph `G` (where every vertex has degree `0` or
`≥ 2`), for any two distinct vertices `u₀ ≠ u₁` and any neighbor `w ∈ G.neighborFinset u₀`, either
`G.neighborFinset w = {u₀, u₁}` (so `w` is a degree-2 common neighbor of `u₀` and `u₁`), or `w`
has a neighbor `z ∈ G.neighborFinset w` distinct from both `u₀` and `u₁`. -/
lemma exists_ne_neighbor_of_two_core_or_neighborFinset_eq_pair
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG_core : ∀ v : V, G.degree v = 0 ∨ 2 ≤ G.degree v)
    {u₀ u₁ w : V} (hne : u₀ ≠ u₁) (hw : w ∈ G.neighborFinset u₀) :
    G.neighborFinset w = {u₀, u₁} ∨ ∃ z ∈ G.neighborFinset w, z ≠ u₀ ∧ z ≠ u₁ := by
  have hadj₀ : G.Adj w u₀ := ((G.mem_neighborFinset u₀ w).mp hw).symm
  have hu₀_mem : u₀ ∈ G.neighborFinset w := (G.mem_neighborFinset w u₀).mpr hadj₀
  have hw_deg_ge : 2 ≤ #(G.neighborFinset w) := by
    rw [card_neighborFinset_eq_degree]
    rcases hG_core w with h0 | h2
    · exfalso
      rw [← card_neighborFinset_eq_degree] at h0
      exact (card_pos.mpr ⟨u₀, hu₀_mem⟩).ne' h0
    · exact h2
  by_cases h_sub : G.neighborFinset w ⊆ {u₀, u₁}
  · left
    apply eq_of_subset_of_card_le h_sub
    have h_pair : #({u₀, u₁} : Finset V) = 2 := card_pair hne
    omega
  · right
    rcases not_subset.mp h_sub with ⟨z, hz_mem, hz_notMem⟩
    rw [mem_insert, mem_singleton, not_or] at hz_notMem
    exact ⟨z, hz_mem, hz_notMem.1, hz_notMem.2⟩

/-- Combined Cross-Block Unique-Neighbor Hitting and Common-Neighbor Exclusion Theorem:
Given `S₀ : Finset (Fin m)` and subsets `K w ⊆ uniqueNeighborBlock H S₀ w` of size `b ≥ 1` for
each `w ∈ S₀` in a `G`-free graph `H` on `Fin m` (`Fintype.card V ≤ m`, `Fintype.card V ≤ #S₀`,
`extremalNumber (m + 1) G < #H.edgeFinset + #S₀`) where `G` is a 2-core, there exists a vertex
`u₀ : V` with `2 ≤ G.degree u₀` such that the set of cross-block projections
`A ∈ (copyFunSet G u₀ H).image (fun ψ => (G.neighborFinset u₀).image ψ)` inside `S₀.biUnion K` has
cardinality at least `b ^ (G.degree u₀) / Fintype.card V`, and no such `A` has any common neighbor
in `S₀`. -/
lemma exists_cross_block_uniqueNeighborBlock_copyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG_core : ∀ v : V, G.degree v = 0 ∨ 2 ≤ G.degree v)
    {m : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    {S₀ : Finset (Fin m)} {K : Fin m → Finset (Fin m)}
    (hK_sub : ∀ w ∈ S₀, K w ⊆ uniqueNeighborBlock H S₀ w)
    {b : ℕ} (hb : 1 ≤ b) (hK_eq : ∀ w ∈ S₀, #(K w) = b)
    (hS₀_card : Fintype.card V ≤ #S₀)
    (hS₀_lt : extremalNumber (m + 1) G < #H.edgeFinset + #S₀) :
    ∃ u₀ : V, 2 ≤ G.degree u₀ ∧
      b ^ (G.degree u₀) ≤ Fintype.card V *
        #{A ∈ (copyFunSet G u₀ H).image (fun ψ => (G.neighborFinset u₀).image ψ) |
          A ⊆ S₀.biUnion K ∧ ∀ w ∈ S₀, #(A ∩ K w) ≤ 1} ∧
      ∀ A ∈ (copyFunSet G u₀ H).image (fun ψ => (G.neighborFinset u₀).image ψ),
        A ⊆ S₀.biUnion K → (∀ w ∈ S₀, #(A ∩ K w) ≤ 1) →
        ∀ z ∈ S₀, ¬ (∀ y ∈ A, H.Adj z y) := by
  have h_disj : ∀ w₁ ∈ S₀, ∀ w₂ ∈ S₀, w₁ ≠ w₂ → Disjoint (K w₁) (K w₂) := by
    intro w₁ hw₁ w₂ hw₂ hne
    exact Disjoint.mono (hK_sub w₁ hw₁) (hK_sub w₂ hw₂) (disjoint_uniqueNeighborBlock H S₀ hne)
  rcases exists_cross_block_copyFunSet_of_lt_add_card hm hH_free h_disj hb hK_eq hS₀_card hS₀_lt with
    ⟨u₀, hu₀_ne, h_count⟩
  have hu₀_ge : 2 ≤ G.degree u₀ := by
    rcases hG_core u₀ with h0 | h2
    · exact absurd h0 hu₀_ne
    · exact h2
  refine ⟨u₀, hu₀_ge, by convert h_count, ?_⟩
  intro A hA_im hA_sub hA_cross z hz
  rcases mem_image.mp hA_im with ⟨ψ, hψ_mem, rfl⟩
  have hψ_inj : Function.Injective ψ := (mem_copyFunSet_iff.mp hψ_mem).1
  have hA_card : 2 ≤ #((G.neighborFinset u₀).image ψ) := by
    rw [card_image_of_injective _ hψ_inj, card_neighborFinset_eq_degree]
    exact hu₀_ge
  exact not_all_adj_of_cross_block_uniqueNeighborBlock H hK_sub hA_sub hA_cross hA_card hz

/-- Triangle-freeness of bipartite graphs: if `G.IsBipartite`, `G.Adj u₀ w₀`, and `G.Adj w₀ z`,
then `¬ G.Adj u₀ z`. -/
lemma not_adj_of_isBipartite_of_adj_of_adj {G : SimpleGraph V} (h_bip : G.IsBipartite)
    {u₀ w₀ z : V} (h1 : G.Adj u₀ w₀) (h2 : G.Adj w₀ z) : ¬ G.Adj u₀ z := by
  rcases h_bip with ⟨c⟩
  intro h3
  have hc1 : c u₀ ≠ c w₀ := c.map_rel' h1
  have hc2 : c w₀ ≠ c z := c.map_rel' h2
  have hc3 : c u₀ ≠ c z := c.map_rel' h3
  omega

/-- Bipartite 2-Core Second-Step Sprouting Lemma: in any bipartite 2-core graph `G`, if
`G.Adj u₀ w₀` and `G.Adj w₀ z` with `z ≠ u₀`, then `¬ G.Adj u₀ z`, `(G.deleteIncidenceSet u₀).degree z = G.degree z ≥ 2`,
and there exists a second neighbor `w' ∈ G.neighborFinset z` with `w' ≠ w₀` and `w' ≠ u₀` such
that `(G.deleteIncidenceSet u₀).Adj z w'`. -/
lemma exists_second_neighbor_of_bipartite_two_core {G : SimpleGraph V} [DecidableRel G.Adj]
    (h_bip : G.IsBipartite)
    (hG_core : ∀ v : V, G.degree v = 0 ∨ 2 ≤ G.degree v)
    {u₀ w₀ z : V} (h1 : G.Adj u₀ w₀) (h2 : G.Adj w₀ z) (hz_ne : z ≠ u₀) :
    ¬ G.Adj u₀ z ∧
    (G.deleteIncidenceSet u₀).degree z = G.degree z ∧
    2 ≤ (G.deleteIncidenceSet u₀).degree z ∧
    ∃ w' ∈ G.neighborFinset z, w' ≠ w₀ ∧ w' ≠ u₀ ∧
      (G.deleteIncidenceSet u₀).Adj z w' := by
  have hnadj : ¬ G.Adj u₀ z := not_adj_of_isBipartite_of_adj_of_adj h_bip h1 h2
  have hdeg_eq : (G.deleteIncidenceSet u₀).degree z = G.degree z :=
    degree_deleteIncidenceSet_eq_of_not_adj G hz_ne hnadj
  have hz_deg : 2 ≤ G.degree z := by
    rcases hG_core z with h0 | hge
    · exfalso
      rw [← card_neighborFinset_eq_degree] at h0
      exact (card_pos.mpr ⟨w₀, (G.mem_neighborFinset z w₀).mpr h2.symm⟩).ne' h0
    · exact hge
  have h_del_ge : 2 ≤ (G.deleteIncidenceSet u₀).degree z := hdeg_eq.symm ▸ hz_deg
  have h_lt : #({w₀} : Finset V) < #((G.deleteIncidenceSet u₀).neighborFinset z) := by
    rw [card_singleton, card_neighborFinset_eq_degree]
    omega
  rcases exists_mem_notMem_of_card_lt h_lt with ⟨w', hw'_mem, hw'_notMem⟩
  have hw'_ne_w₀ : w' ≠ w₀ := mem_singleton.not.mp hw'_notMem
  have h_del_adj : (G.deleteIncidenceSet u₀).Adj z w' :=
    ((G.deleteIncidenceSet u₀).mem_neighborFinset z w').mp hw'_mem
  rcases deleteIncidenceSet_adj.mp h_del_adj with ⟨hadj_zw', _, hw'_ne_u₀⟩
  exact ⟨hnadj, hdeg_eq, h_del_ge, w', (G.mem_neighborFinset z w').mpr hadj_zw',
    hw'_ne_w₀, hw'_ne_u₀, h_del_adj⟩

/-- Bipartite 2-Core Twin-Copy Dichotomy Theorem: for any bipartite 2-core `G`, any `G`-free graph
`H` on `Fin m` (`Fintype.card V ≤ m`), any `x₁ : Fin m`, and any `S₁ ⊆ H.neighborFinset x₁` with
`extremalNumber (m + 1) G < #H.edgeFinset + #S₁`, there exist `u₀ ≠ u₁` (`¬ G.Adj u₀ u₁`,
`2 ≤ G.degree u₀`) and `ψ ∈ copyFunSet G u₀ H` (`ψ u₁ = x₁`, `ψ(G.neighborFinset u₀) ⊆ S₁`) such
that either:
1. `G.neighborFinset u₀ ⊆ G.neighborFinset u₁` and every `w ∈ G.neighborFinset u₀` has
   `G.neighborFinset w = {u₀, u₁}`, or
2. there exist `w₀ ∈ G.neighborFinset u₀`, `z ∈ G.neighborFinset w₀` (`z ≠ u₀`, `z ≠ u₁`), and
   `w' ∈ G.neighborFinset z` (`w' ≠ w₀`, `w' ≠ u₀`) with `ψ w₀ ∈ S₁`, `ψ z ≠ x₁`,
   `H.Adj (ψ w₀) (ψ z)`, and `H.Adj (ψ z) (ψ w')`. -/
lemma exists_twin_copy_four_cycle_or_second_step {G : SimpleGraph V} [DecidableRel G.Adj]
    (h_bip : G.IsBipartite)
    (hG_core : ∀ v : V, G.degree v = 0 ∨ 2 ≤ G.degree v)
    {m : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    {x₁ : Fin m} {S₁ : Finset (Fin m)} (hS₁_sub : S₁ ⊆ H.neighborFinset x₁)
    (hS₁_lt : extremalNumber (m + 1) G < #H.edgeFinset + #S₁) :
    ∃ u₀ u₁ : V, u₀ ≠ u₁ ∧ ¬ G.Adj u₀ u₁ ∧ 2 ≤ G.degree u₀ ∧
      ∃ ψ ∈ copyFunSet G u₀ H,
        ψ u₁ = x₁ ∧
        (∀ w ∈ G.neighborFinset u₀, ψ w ∈ S₁) ∧
        (∀ w ∈ G.neighborFinset u₁, ψ w ∈ H.neighborFinset x₁) ∧
        ((∀ w ∈ G.neighborFinset u₀, G.neighborFinset w = {u₀, u₁}) ∨
          ∃ w₀ ∈ G.neighborFinset u₀, ∃ z ∈ G.neighborFinset w₀,
            z ≠ u₀ ∧ z ≠ u₁ ∧
            ∃ w' ∈ G.neighborFinset z, w' ≠ w₀ ∧ w' ≠ u₀ ∧
              ψ z ≠ x₁ ∧ H.Adj (ψ w₀) (ψ z) ∧ H.Adj (ψ z) (ψ w')) := by
  rcases exists_twin_copy_of_lt_add_card hm hH_free hS₁_sub hS₁_lt with
    ⟨u₀, u₁, hne, hnadj, hu₀_deg_ne, ψ, hψ_mem, hψ_u₁, hψ_S₁, hψ_N₁⟩
  have hu₀_ge : 2 ≤ G.degree u₀ := by
    rcases hG_core u₀ with h0 | h2
    · exact absurd h0 hu₀_deg_ne
    · exact h2
  rcases mem_copyFunSet_iff.mp hψ_mem with ⟨hψ_inj, hψ_hom⟩
  refine ⟨u₀, u₁, hne, hnadj, hu₀_ge, ψ, hψ_mem, hψ_u₁, hψ_S₁, hψ_N₁, ?_⟩
  by_cases h_all : ∀ w ∈ G.neighborFinset u₀, G.neighborFinset w = {u₀, u₁}
  · exact Or.inl h_all
  · right
    push Not at h_all
    rcases h_all with ⟨w₀, hw₀_mem, hw₀_ne_pair⟩
    rcases exists_ne_neighbor_of_two_core_or_neighborFinset_eq_pair hG_core hne hw₀_mem with
      h_eq | ⟨z, hz_mem, hz_ne_u₀, hz_ne_u₁⟩
    · exact absurd h_eq hw₀_ne_pair
    · have hadj_u₀_w₀ : G.Adj u₀ w₀ := (G.mem_neighborFinset u₀ w₀).mp hw₀_mem
      have hadj_w₀_z : G.Adj w₀ z := (G.mem_neighborFinset w₀ z).mp hz_mem
      rcases exists_second_neighbor_of_bipartite_two_core h_bip hG_core
        hadj_u₀_w₀ hadj_w₀_z hz_ne_u₀ with
        ⟨_, _, _, w', hw'_mem, hw'_ne_w₀, hw'_ne_u₀, h_del_zw'⟩
      have hw₀_ne_u₀ : w₀ ≠ u₀ := (G.ne_of_adj hadj_u₀_w₀).symm
      have h_del_w₀z : (G.deleteIncidenceSet u₀).Adj w₀ z :=
        deleteIncidenceSet_adj.mpr ⟨hadj_w₀_z, hw₀_ne_u₀, hz_ne_u₀⟩
      have hψ_z_ne : ψ z ≠ x₁ := by
        intro h_eq
        exact hz_ne_u₁ (hψ_inj (h_eq.trans hψ_u₁.symm))
      exact ⟨w₀, hw₀_mem, z, hz_mem, hz_ne_u₀, hz_ne_u₁, w', hw'_mem, hw'_ne_w₀, hw'_ne_u₀,
        hψ_z_ne, hψ_hom w₀ z h_del_w₀z, hψ_hom z w' h_del_zw'⟩

/-- Bipartite 2-Core Non-Edge Bridging Expansion Theorem: in any extremal `G`-free graph `H` on
`Fin m` (`extremalNumber m G ≤ #H.edgeFinset`) for a bipartite 2-core `G`, every non-edge
`¬ H.Adj x₀ y` (`y ≠ x₀`) is bridged by an embedding `φ ∈ copyFunSet G u₀ H` with `φ u₀ = x₀`,
`φ w₀ = y`, a second neighbor `w₁ ∈ G.neighborFinset u₀ \ {w₀}` with `φ w₁ ∈ H.neighborFinset x₀`,
and a neighbor `z₀ ∈ G.neighborFinset w₀ \ {u₀}` with `¬ G.Adj u₀ z₀`, `2 ≤ (G.deleteIncidenceSet u₀).degree z₀`,
and `(H.deleteIncidenceSet x₀).Adj y (φ z₀)`. -/
lemma exists_bridging_expansion_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (h_bip : G.IsBipartite)
    (hG_core : ∀ v : V, G.degree v = 0 ∨ 2 ≤ G.degree v)
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H) (hH_max : extremalNumber m G ≤ #H.edgeFinset)
    {x₀ y : Fin m} (hne : y ≠ x₀) (hnadj : ¬ H.Adj x₀ y) :
    ∃ u₀ w₀ w₁ z₀ : V,
      G.Adj u₀ w₀ ∧ G.Adj u₀ w₁ ∧ w₁ ≠ w₀ ∧
      G.Adj w₀ z₀ ∧ z₀ ≠ u₀ ∧ ¬ G.Adj u₀ z₀ ∧
      2 ≤ (G.deleteIncidenceSet u₀).degree z₀ ∧
      ∃ φ ∈ copyFunSet G u₀ H,
        φ u₀ = x₀ ∧
        φ w₀ = y ∧
        φ w₁ ∈ H.neighborFinset x₀ ∧
        (H.deleteIncidenceSet x₀).Adj y (φ z₀) ∧
        (∀ w ∈ (G.neighborFinset u₀).erase w₀, φ w ∈ H.neighborFinset x₀) := by
  rcases exists_bridging_copy_of_not_adj hH_free hH_max hne hnadj with
    ⟨u₀, w₀, hadj_u₀_w₀, φ, hφ_inj, hφ_u₀, hφ_w₀, hφ_adj, hφ_N⟩
  have hφ_mem : φ ∈ copyFunSet G u₀ H := by
    rw [mem_copyFunSet_iff]
    refine ⟨hφ_inj, fun a b hab => ?_⟩
    rcases deleteIncidenceSet_adj.mp hab with ⟨hab_G, ha, hb⟩
    exact (deleteIncidenceSet_adj.mp (hφ_adj a b ha hb hab_G)).1
  have hu₀_deg : 2 ≤ #(G.neighborFinset u₀) := by
    rw [card_neighborFinset_eq_degree]
    rcases hG_core u₀ with h0 | h2
    · exfalso
      rw [← card_neighborFinset_eq_degree] at h0
      exact (card_pos.mpr ⟨w₀, (G.mem_neighborFinset u₀ w₀).mpr hadj_u₀_w₀⟩).ne' h0
    · exact h2
  have h_lt₁ : #({w₀} : Finset V) < #(G.neighborFinset u₀) := by
    rw [card_singleton]
    omega
  rcases exists_mem_notMem_of_card_lt h_lt₁ with ⟨w₁, hw₁_mem, hw₁_notMem⟩
  have hw₁_ne_w₀ : w₁ ≠ w₀ := mem_singleton.not.mp hw₁_notMem
  have hw₀_deg : 2 ≤ #(G.neighborFinset w₀) := by
    rw [card_neighborFinset_eq_degree]
    rcases hG_core w₀ with h0 | h2
    · exfalso
      rw [← card_neighborFinset_eq_degree] at h0
      exact (card_pos.mpr ⟨u₀, (G.mem_neighborFinset w₀ u₀).mpr hadj_u₀_w₀.symm⟩).ne' h0
    · exact h2
  have h_lt₀ : #({u₀} : Finset V) < #(G.neighborFinset w₀) := by
    rw [card_singleton]
    omega
  rcases exists_mem_notMem_of_card_lt h_lt₀ with ⟨z₀, hz₀_mem, hz₀_notMem⟩
  have hz₀_ne_u₀ : z₀ ≠ u₀ := mem_singleton.not.mp hz₀_notMem
  have hadj_w₀_z₀ : G.Adj w₀ z₀ := (G.mem_neighborFinset w₀ z₀).mp hz₀_mem
  rcases exists_second_neighbor_of_bipartite_two_core h_bip hG_core
    hadj_u₀_w₀ hadj_w₀_z₀ hz₀_ne_u₀ with ⟨hnadj_u₀_z₀, _, hz₀_del_deg, _⟩
  have hw₀_ne_u₀ : w₀ ≠ u₀ := (G.ne_of_adj hadj_u₀_w₀).symm
  have h_del_y_z₀ : (H.deleteIncidenceSet x₀).Adj y (φ z₀) := by
    rw [← hφ_w₀]
    exact hφ_adj w₀ z₀ hw₀_ne_u₀ hz₀_ne_u₀ hadj_w₀_z₀
  exact ⟨u₀, w₀, w₁, z₀, hadj_u₀_w₀, (G.mem_neighborFinset u₀ w₁).mp hw₁_mem, hw₁_ne_w₀,
    hadj_w₀_z₀, hz₀_ne_u₀, hnadj_u₀_z₀, hz₀_del_deg,
    φ, hφ_mem, hφ_u₀, hφ_w₀, hφ_N w₁ (mem_erase.mpr ⟨hw₁_ne_w₀, hw₁_mem⟩), h_del_y_z₀, hφ_N⟩

/-- Partial-Neighborhood Deletion Obstruction Theorem: in any extremal `G`-free graph `H` on
`Fin m` (`extremalNumber m G ≤ #H.edgeFinset`), if `x₀ ∉ Y`, `Disjoint Y (H.neighborFinset x₀)`,
`G.Free (rewireGraph H x₀ Y)`, and `F ⊆ H.neighborFinset x₀` has `#F < #Y`, then rewiring `x₀` to
`(H.neighborFinset x₀ \ F) ∪ Y` produces a split copy `φ` of `G - u₀` in `H.deleteIncidenceSet x₀`
(`φ u₀ = x₀`) with one neighbor `φ w₀ ∈ Y` and another neighbor `φ w₁ ∈ H.neighborFinset x₀ \ F`
avoiding the deleted set `F`. -/
lemma exists_split_copy_of_sdiff_subset_neighborFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H) (hH_max : extremalNumber m G ≤ #H.edgeFinset)
    {x₀ : Fin m} {F Y : Finset (Fin m)}
    (hY_free : G.Free (rewireGraph H x₀ Y))
    (hF_sub : F ⊆ H.neighborFinset x₀)
    (hY_disj : Disjoint Y (H.neighborFinset x₀))
    (hx₀_Y : x₀ ∉ Y) (hF_lt : #F < #Y) :
    ∃ u₀ w₀ w₁ : V, G.Adj u₀ w₀ ∧ G.Adj u₀ w₁ ∧ w₀ ≠ w₁ ∧
      ∃ φ : V → Fin m,
        Function.Injective φ ∧
        φ u₀ = x₀ ∧
        φ w₀ ∈ Y ∧
        φ w₁ ∈ H.neighborFinset x₀ \ F ∧
        (∀ a b : V, a ≠ u₀ → b ≠ u₀ → G.Adj a b → (H.deleteIncidenceSet x₀).Adj (φ a) (φ b)) ∧
        (∀ w ∈ G.neighborFinset u₀, φ w ∈ (H.neighborFinset x₀ \ F) ∪ Y) := by
  let A₀ := H.neighborFinset x₀ \ F
  have hA₀_sub : A₀ ⊆ H.neighborFinset x₀ := sdiff_subset
  have hA₀_card : #A₀ + #F = H.degree x₀ := by
    rw [card_sdiff_add_card_eq_card hF_sub, card_neighborFinset_eq_degree]
  have h_disj_A₀_Y : Disjoint A₀ Y :=
    Disjoint.mono_left hA₀_sub hY_disj.symm
  have h_union_card : #(A₀ ∪ Y) = #A₀ + #Y := card_union_of_disjoint h_disj_A₀_Y
  have h_lt : extremalNumber m G + H.degree x₀ < #H.edgeFinset + #(A₀ ∪ Y) := by omega
  rcases exists_split_copy_of_subset_neighborFinset_union hH_free hY_free hA₀_sub hx₀_Y h_lt with
    ⟨u₀, w₀, w₁, hadj₀, hadj₁, hne, φ, hφ_inj, hφ_u₀, hφ_w₀, hφ_w₁, hφ_adj, hφ_S⟩
  exact ⟨u₀, w₀, w₁, hadj₀, hadj₁, hne, φ, hφ_inj, hφ_u₀,
    (Finset.mem_sdiff.mp hφ_w₀).1, (Finset.mem_sdiff.mp hφ_w₁).1, hφ_adj, hφ_S⟩

/-- Rewiring Dichotomy for Deleted Neighborhood Subsets: in any extremal `G`-free graph `H` on
`Fin m` (`extremalNumber m G ≤ #H.edgeFinset`), if `F ⊆ H.neighborFinset x₀`, `x₀ ∉ Y`,
`Disjoint Y (H.neighborFinset x₀)`, and `#F < #Y`, then either:
1. some `y ∈ Y` has a single-edge bridging copy `φ ∈ copyFunSet G u₀ H` (`φ u₀ = x₀`, `φ w₀ = y`)
   whose other neighbors `(G.neighborFinset u₀).erase w₀` all land in `H.neighborFinset x₀ \ F`
   (completely avoiding `F`), or
2. there exist `u₀ w₀ w₁ : V` (`G.Adj u₀ w₀`, `G.Adj u₀ w₁`, `w₁ ≠ w₀`) and `φ ∈ copyFunSet G u₀ H`
   (`φ u₀ = x₀`) mapping both `φ w₀ ∈ Y` and `φ w₁ ∈ Y` (`φ w₁ ≠ φ w₀`) while mapping all of
   `G.neighborFinset u₀` into `(H.neighborFinset x₀ \ F) ∪ Y`. -/
lemma exists_bridging_copy_avoiding_or_pair_in_link_of_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H) (hH_max : extremalNumber m G ≤ #H.edgeFinset)
    {x₀ : Fin m} {F Y : Finset (Fin m)}
    (hF_sub : F ⊆ H.neighborFinset x₀)
    (hY_disj : Disjoint Y (H.neighborFinset x₀))
    (hx₀_Y : x₀ ∉ Y) (hF_lt : #F < #Y) :
    (∃ u₀ w₀ : V, G.Adj u₀ w₀ ∧
      ∃ φ ∈ copyFunSet G u₀ H,
        φ u₀ = x₀ ∧
        φ w₀ ∈ Y ∧
        ∀ w ∈ (G.neighborFinset u₀).erase w₀, φ w ∈ H.neighborFinset x₀ \ F) ∨
    (∃ u₀ w₀ w₁ : V, G.Adj u₀ w₀ ∧ G.Adj u₀ w₁ ∧ w₁ ≠ w₀ ∧
      ∃ φ ∈ copyFunSet G u₀ H,
        φ u₀ = x₀ ∧
        φ w₀ ∈ Y ∧
        φ w₁ ∈ Y ∧
        φ w₁ ≠ φ w₀ ∧
        ∀ w ∈ G.neighborFinset u₀, φ w ∈ (H.neighborFinset x₀ \ F) ∪ Y) := by
  let A₀ := H.neighborFinset x₀ \ F
  have hA₀_sub : A₀ ⊆ H.neighborFinset x₀ := sdiff_subset
  have hA₀_card : #A₀ + #F = H.degree x₀ := by
    rw [card_sdiff_add_card_eq_card hF_sub, card_neighborFinset_eq_degree]
  have h_disj_A₀_Y : Disjoint A₀ Y :=
    Disjoint.mono_left hA₀_sub hY_disj.symm
  have h_union_card : #(A₀ ∪ Y) = #A₀ + #Y := card_union_of_disjoint h_disj_A₀_Y
  have h_lt : extremalNumber m G + H.degree x₀ < #H.edgeFinset + #(A₀ ∪ Y) := by omega
  rcases exists_copy_of_subset_neighborFinset_union hH_free hA₀_sub hx₀_Y h_lt with
    ⟨u₀, w₀, hadj₀, φ, hφ_inj, hφ_u₀, hφ_w₀, hφ_adj, hφ_S⟩
  have hφ_mem : φ ∈ copyFunSet G u₀ H := by
    rw [mem_copyFunSet_iff]
    refine ⟨hφ_inj, fun a b hab => ?_⟩
    rcases deleteIncidenceSet_adj.mp hab with ⟨hab_G, ha, hb⟩
    exact (deleteIncidenceSet_adj.mp (hφ_adj a b ha hb hab_G)).1
  by_cases h_all : ∀ w ∈ (G.neighborFinset u₀).erase w₀, φ w ∈ A₀
  · left
    exact ⟨u₀, w₀, hadj₀, φ, hφ_mem, hφ_u₀, hφ_w₀, h_all⟩
  · right
    push Not at h_all
    rcases h_all with ⟨w₁, hw₁_erase, hφ_w₁_not_A₀⟩
    rcases mem_erase.mp hw₁_erase with ⟨hw₁_ne_w₀, hw₁_mem⟩
    have hφ_w₁_Y : φ w₁ ∈ Y := by
      rcases mem_union.mp (hφ_S w₁ hw₁_mem) with h_in_A₀ | h_in_Y
      · exact absurd h_in_A₀ hφ_w₁_not_A₀
      · exact h_in_Y
    exact ⟨u₀, w₀, w₁, hadj₀, (G.mem_neighborFinset u₀ w₁).mp hw₁_mem, hw₁_ne_w₀,
      φ, hφ_mem, hφ_u₀, hφ_w₀, hφ_w₁_Y, hφ_inj.ne hw₁_ne_w₀, hφ_S⟩

/-- Single-Edge Deletion / Two-Edge Addition Rewiring Dichotomy (`k = 1`): in any extremal `G`-free
graph `H` on `Fin m` (`extremalNumber m G ≤ #H.edgeFinset`), for any neighbor `z₁ ∈ H.neighborFinset x₀`
and any two distinct non-neighbors `y₁ ≠ y₂` of `x₀` (`y₁ ≠ x₀`, `y₂ ≠ x₀`, `¬ H.Adj x₀ y₁`,
`¬ H.Adj x₀ y₂`), either:
1. `(x₀, y₁)` or `(x₀, y₂)` has a bridging copy `φ ∈ copyFunSet G u₀ H` completely avoiding `z₁`, or
2. both `y₁` and `y₂` appear together as `φ w₀ = y₁` and `φ w₁ = y₂` in a single copy
   `φ ∈ copyFunSet G u₀ H` (`φ u₀ = x₀`) with `φ(G.neighborFinset u₀) ⊆ (H.neighborFinset x₀ \ {z₁}) ∪ {y₁, y₂}`. -/
lemma exists_bridging_copy_avoiding_singleton_or_pair_in_link
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H) (hH_max : extremalNumber m G ≤ #H.edgeFinset)
    {x₀ z₁ y₁ y₂ : Fin m}
    (hz₁ : z₁ ∈ H.neighborFinset x₀)
    (hy₁_ne : y₁ ≠ x₀) (hy₂_ne : y₂ ≠ x₀) (hy₁₂ : y₁ ≠ y₂)
    (hnadj₁ : ¬ H.Adj x₀ y₁) (hnadj₂ : ¬ H.Adj x₀ y₂) :
    (∃ u₀ w₀ : V, G.Adj u₀ w₀ ∧
      ∃ φ ∈ copyFunSet G u₀ H,
        φ u₀ = x₀ ∧
        (φ w₀ = y₁ ∨ φ w₀ = y₂) ∧
        ∀ w ∈ (G.neighborFinset u₀).erase w₀, φ w ∈ (H.neighborFinset x₀).erase z₁) ∨
    (∃ u₀ w₀ w₁ : V, G.Adj u₀ w₀ ∧ G.Adj u₀ w₁ ∧ w₁ ≠ w₀ ∧
      ∃ φ ∈ copyFunSet G u₀ H,
        φ u₀ = x₀ ∧
        φ w₀ = y₁ ∧
        φ w₁ = y₂ ∧
        ∀ w ∈ G.neighborFinset u₀, φ w ∈ (H.neighborFinset x₀).erase z₁ ∪ {y₁, y₂}) := by
  have hF_sub : ({z₁} : Finset (Fin m)) ⊆ H.neighborFinset x₀ := singleton_subset_iff.mpr hz₁
  have hY_disj : Disjoint ({y₁, y₂} : Finset (Fin m)) (H.neighborFinset x₀) := by
    rw [disjoint_insert_left, disjoint_singleton_left, H.mem_neighborFinset, H.mem_neighborFinset]
    exact ⟨hnadj₁, hnadj₂⟩
  have hx₀_Y : x₀ ∉ ({y₁, y₂} : Finset (Fin m)) := by
    rw [mem_insert, mem_singleton, not_or]
    exact ⟨hy₁_ne.symm, hy₂_ne.symm⟩
  have hF_lt : #({z₁} : Finset (Fin m)) < #({y₁, y₂} : Finset (Fin m)) := by
    rw [card_singleton, card_pair hy₁₂]
    omega
  have h_sdiff_eq : H.neighborFinset x₀ \ {z₁} = (H.neighborFinset x₀).erase z₁ :=
    sdiff_singleton_eq_erase z₁ (H.neighborFinset x₀)
  rcases exists_bridging_copy_avoiding_or_pair_in_link_of_sdiff hH_free hH_max
    hF_sub hY_disj hx₀_Y hF_lt with
    ⟨u₀, w₀, hadj₀, φ, hφ_mem, hφ_u₀, hφ_w₀, h_all⟩ |
    ⟨u₀, w₀, w₁, hadj₀, hadj₁, hw₁_ne_w₀, φ, hφ_mem, hφ_u₀, hφ_w₀, hφ_w₁, hφ_ne, hφ_S⟩
  · left
    rw [mem_insert, mem_singleton] at hφ_w₀
    refine ⟨u₀, w₀, hadj₀, φ, hφ_mem, hφ_u₀, hφ_w₀, fun w hw => ?_⟩
    rw [← h_sdiff_eq]
    exact h_all w hw
  · right
    rw [mem_insert, mem_singleton] at hφ_w₀ hφ_w₁
    have hφ_S' : ∀ w ∈ G.neighborFinset u₀, φ w ∈ (H.neighborFinset x₀).erase z₁ ∪ {y₁, y₂} := by
      intro w hw
      rw [← h_sdiff_eq]
      exact hφ_S w hw
    rcases hφ_w₀ with h₀_y₁ | h₀_y₂
    · rcases hφ_w₁ with h₁_y₁ | h₁_y₂
      · exact absurd (h₁_y₁.trans h₀_y₁.symm) hφ_ne
      · exact ⟨u₀, w₀, w₁, hadj₀, hadj₁, hw₁_ne_w₀, φ, hφ_mem, hφ_u₀, h₀_y₁, h₁_y₂, hφ_S'⟩
    · rcases hφ_w₁ with h₁_y₁ | h₁_y₂
      · exact ⟨u₀, w₁, w₀, hadj₁, hadj₀, hw₁_ne_w₀.symm, φ, hφ_mem, hφ_u₀, h₁_y₁, h₀_y₂, hφ_S'⟩
      · exact absurd (h₁_y₂.trans h₀_y₂.symm) hφ_ne

/-- Neighborhood Footprint Lower Bound: in any extremal `G`-free graph `H` on `Fin m`
(`extremalNumber m G ≤ #H.edgeFinset`), if `x₀ ∉ Y`, `Disjoint Y (H.neighborFinset x₀)`,
`G.Free (rewireGraph H x₀ Y)`, and `F ⊆ H.neighborFinset x₀` contains `φ w₁` for every split copy
`φ ∈ copyFunSet G u₀ H` (`φ u₀ = x₀`, `φ w₀ ∈ Y`, `φ w₁ ∈ H.neighborFinset x₀`,
`φ(G.neighborFinset u₀) ⊆ H.neighborFinset x₀ ∪ Y`), then `#Y ≤ #F`. -/
lemma card_le_of_split_copy_footprint_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H) (hH_max : extremalNumber m G ≤ #H.edgeFinset)
    {x₀ : Fin m} {F Y : Finset (Fin m)}
    (hY_free : G.Free (rewireGraph H x₀ Y))
    (hF_sub : F ⊆ H.neighborFinset x₀)
    (hY_disj : Disjoint Y (H.neighborFinset x₀))
    (hx₀_Y : x₀ ∉ Y)
    (h_cover : ∀ u₀ w₀ w₁ : V, G.Adj u₀ w₀ → G.Adj u₀ w₁ → w₀ ≠ w₁ →
      ∀ φ ∈ copyFunSet G u₀ H, φ u₀ = x₀ → φ w₀ ∈ Y → φ w₁ ∈ H.neighborFinset x₀ →
        (∀ w ∈ G.neighborFinset u₀, φ w ∈ H.neighborFinset x₀ ∪ Y) → φ w₁ ∈ F) :
    #Y ≤ #F := by
  by_contra! hF_lt
  rcases exists_split_copy_of_sdiff_subset_neighborFinset hH_free hH_max hY_free
    hF_sub hY_disj hx₀_Y hF_lt with
    ⟨u₀, w₀, w₁, hadj₀, hadj₁, hne, φ, hφ_inj, hφ_u₀, hφ_w₀, hφ_w₁, hφ_adj, hφ_S⟩
  have hφ_mem : φ ∈ copyFunSet G u₀ H := by
    rw [mem_copyFunSet_iff]
    refine ⟨hφ_inj, fun a b hab => ?_⟩
    rcases deleteIncidenceSet_adj.mp hab with ⟨hab_G, ha, hb⟩
    exact (deleteIncidenceSet_adj.mp (hφ_adj a b ha hb hab_G)).1
  have hφ_S_union : ∀ w ∈ G.neighborFinset u₀, φ w ∈ H.neighborFinset x₀ ∪ Y := by
    intro w hw
    exact union_subset_union_left sdiff_subset (hφ_S w hw)
  rcases Finset.mem_sdiff.mp hφ_w₁ with ⟨hφ_w₁_N, hφ_w₁_not_F⟩
  exact hφ_w₁_not_F (h_cover u₀ w₀ w₁ hadj₀ hadj₁ hne φ hφ_mem hφ_u₀ hφ_w₀ hφ_w₁_N hφ_S_union)

/-- Hitting-Set Lower Bound for Pair-Free Non-Neighbor Sets: in any extremal `G`-free graph `H` on
`Fin m` (`extremalNumber m G ≤ #H.edgeFinset`), if `x₀ ∉ Y`, `Disjoint Y (H.neighborFinset x₀)`,
no two distinct vertices of `Y` appear together in `φ(G.neighborFinset u₀)` for any `φ ∈ copyFunSet G u₀ H`
with `φ u₀ = x₀` and `φ(G.neighborFinset u₀) ⊆ H.neighborFinset x₀ ∪ Y`, and `F ⊆ H.neighborFinset x₀`
hits every single-edge bridging copy of every `y ∈ Y`, then `#Y ≤ #F`. -/
lemma card_le_of_bridging_hitting_set_of_no_pair_in_link
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (hH_free : G.Free H) (hH_max : extremalNumber m G ≤ #H.edgeFinset)
    {x₀ : Fin m} {F Y : Finset (Fin m)}
    (hF_sub : F ⊆ H.neighborFinset x₀)
    (hY_disj : Disjoint Y (H.neighborFinset x₀))
    (hx₀_Y : x₀ ∉ Y)
    (h_no_pair : ∀ u₀ w₀ w₁ : V, G.Adj u₀ w₀ → G.Adj u₀ w₁ → w₁ ≠ w₀ →
      ∀ φ ∈ copyFunSet G u₀ H, φ u₀ = x₀ → φ w₀ ∈ Y → φ w₁ ∈ Y →
        ¬ (∀ w ∈ G.neighborFinset u₀, φ w ∈ H.neighborFinset x₀ ∪ Y))
    (h_hit : ∀ u₀ w₀ : V, G.Adj u₀ w₀ →
      ∀ φ ∈ copyFunSet G u₀ H, φ u₀ = x₀ → φ w₀ ∈ Y →
        (∀ w ∈ (G.neighborFinset u₀).erase w₀, φ w ∈ H.neighborFinset x₀) →
        ∃ w ∈ (G.neighborFinset u₀).erase w₀, φ w ∈ F) :
    #Y ≤ #F := by
  by_contra! hF_lt
  rcases exists_bridging_copy_avoiding_or_pair_in_link_of_sdiff hH_free hH_max
    hF_sub hY_disj hx₀_Y hF_lt with
    ⟨u₀, w₀, hadj₀, φ, hφ_mem, hφ_u₀, hφ_w₀, h_all⟩ |
    ⟨u₀, w₀, w₁, hadj₀, hadj₁, hw₁_ne_w₀, φ, hφ_mem, hφ_u₀, hφ_w₀, hφ_w₁, _, hφ_S⟩
  · have h_all_N : ∀ w ∈ (G.neighborFinset u₀).erase w₀, φ w ∈ H.neighborFinset x₀ :=
      fun w hw => (Finset.mem_sdiff.mp (h_all w hw)).1
    rcases h_hit u₀ w₀ hadj₀ φ hφ_mem hφ_u₀ hφ_w₀ h_all_N with ⟨w, hw_erase, hφ_w_F⟩
    exact (Finset.mem_sdiff.mp (h_all w hw_erase)).2 hφ_w_F
  · apply h_no_pair u₀ w₀ w₁ hadj₀ hadj₁ hw₁_ne_w₀ φ hφ_mem hφ_u₀ hφ_w₀ hφ_w₁
    intro w hw
    exact union_subset_union_left sdiff_subset (hφ_S w hw)

/-- Degree-2 Twin-Ear Codegree Bound: if `H` is `G`-free, `u₀ ≠ u₁`, `¬ G.Adj u₀ u₁`,
`ψ ∈ copyFunSet G u₀ H` with `ψ u₁ = x₁`, and every `w ∈ G.neighborFinset u₀` has
`G.neighborFinset w = {u₀, u₁}`, then for every `y ∉ ((univ.erase u₀ \ G.neighborFinset u₀).image ψ)`,
`#((H.neighborFinset x₁ ∩ H.neighborFinset y) \ ((univ.erase u₀ \ G.neighborFinset u₀).image ψ)) < G.degree u₀`
and `#(H.neighborFinset x₁ ∩ H.neighborFinset y) < Fintype.card V`. -/
lemma card_inter_neighborFinset_lt_of_neighborFinset_eq_pair
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH_free : G.Free H)
    {u₀ u₁ : V} (hne : u₀ ≠ u₁) (hnadj : ¬ G.Adj u₀ u₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {x₁ : W} (hx₁ : ψ u₁ = x₁)
    (h_pair : ∀ w ∈ G.neighborFinset u₀, G.neighborFinset w = {u₀, u₁})
    {y : W} (hy : y ∉ ((univ.erase u₀ \ G.neighborFinset u₀).image ψ)) :
    #((H.neighborFinset x₁ ∩ H.neighborFinset y) \
      ((univ.erase u₀ \ G.neighborFinset u₀).image ψ)) < G.degree u₀ ∧
    #(H.neighborFinset x₁ ∩ H.neighborFinset y) < Fintype.card V := by
  classical
  let R' : Finset V := univ.erase u₀ \ G.neighborFinset u₀
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  have h_lt_deg : #((H.neighborFinset x₁ ∩ H.neighborFinset y) \ R'.image ψ) < G.degree u₀ := by
    by_contra! h_ge
    rw [← card_neighborFinset_eq_degree] at h_ge
    rcases exists_subset_card_eq h_ge with ⟨A, hA_sub, hA_card⟩
    have h_equiv : Nonempty (↥(G.neighborFinset u₀) ≃ ↥A) := by
      apply Fintype.card_eq.mp
      rw [Fintype.card_coe, Fintype.card_coe, hA_card]
    rcases h_equiv with ⟨e⟩
    let φ : V → W := fun v =>
      if v = u₀ then y
      else if hv : v ∈ G.neighborFinset u₀ then (e ⟨v, hv⟩).1
      else ψ v
    have hφ_u₀_eq : φ u₀ = y := by simp [φ]
    have hφ_mem_N : ∀ v (hv : v ∈ G.neighborFinset u₀), φ v = (e ⟨v, hv⟩).1 := by
      intro v hv
      have hv_ne : v ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ v).mp hv)).symm
      dsimp [φ]
      rw [if_neg hv_ne, dif_pos hv]
    have hφ_other : ∀ v, v ≠ u₀ → v ∉ G.neighborFinset u₀ → φ v = ψ v := by
      intro v hv₀ hvN
      dsimp [φ]
      rw [if_neg hv₀, dif_neg hvN]
    have h_mem_R' : ∀ v : V, v ≠ u₀ → v ∉ G.neighborFinset u₀ → v ∈ R' := by
      intro v hv₀ hvN
      exact Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv₀, mem_univ v⟩, hvN⟩
    have hy_not_A : y ∉ A := by
      intro hyA
      have hy_N : y ∈ H.neighborFinset y := (mem_inter.mp (Finset.mem_sdiff.mp (hA_sub hyA)).1).2
      exact H.loopless.irrefl y ((H.mem_neighborFinset y y).mp hy_N)
    have hA_not_R' : ∀ z ∈ A, z ∉ R'.image ψ :=
      fun z hz => (Finset.mem_sdiff.mp (hA_sub hz)).2
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      by_cases ha₀ : a = u₀
      · subst ha₀
        rw [hφ_u₀_eq] at hab
        by_cases hb₀ : b = a
        · exact hb₀.symm
        · by_cases hbN : b ∈ G.neighborFinset a
          · rw [hφ_mem_N b hbN] at hab
            exact absurd (hab ▸ (e ⟨b, hbN⟩).2) hy_not_A
          · rw [hφ_other b hb₀ hbN] at hab
            exact absurd (hab ▸ mem_image_of_mem ψ (h_mem_R' b hb₀ hbN)) hy
      · by_cases hb₀ : b = u₀
        · subst hb₀
          rw [hφ_u₀_eq] at hab
          by_cases haN : a ∈ G.neighborFinset b
          · rw [hφ_mem_N a haN] at hab
            exact absurd (hab.symm ▸ (e ⟨a, haN⟩).2) hy_not_A
          · rw [hφ_other a ha₀ haN] at hab
            exact absurd (hab.symm ▸ mem_image_of_mem ψ (h_mem_R' a ha₀ haN)) hy
        · by_cases haN : a ∈ G.neighborFinset u₀
          · rw [hφ_mem_N a haN] at hab
            by_cases hbN : b ∈ G.neighborFinset u₀
            · rw [hφ_mem_N b hbN] at hab
              have h_eq : e ⟨a, haN⟩ = e ⟨b, hbN⟩ := Subtype.ext hab
              exact congrArg Subtype.val (e.injective h_eq)
            · rw [hφ_other b hb₀ hbN] at hab
              exact absurd (hab ▸ mem_image_of_mem ψ (h_mem_R' b hb₀ hbN))
                (hA_not_R' (e ⟨a, haN⟩).1 (e ⟨a, haN⟩).2)
          · rw [hφ_other a ha₀ haN] at hab
            by_cases hbN : b ∈ G.neighborFinset u₀
            · rw [hφ_mem_N b hbN] at hab
              exact absurd (hab.symm ▸ mem_image_of_mem ψ (h_mem_R' a ha₀ haN))
                (hA_not_R' (e ⟨b, hbN⟩).1 (e ⟨b, hbN⟩).2)
            · rw [hφ_other b hb₀ hbN] at hab
              exact hψ_inj hab
    have hu₁_not_N : u₁ ∉ G.neighborFinset u₀ := by
      rw [G.mem_neighborFinset]
      exact hnadj
    have hφ_u₁ : φ u₁ = x₁ := by
      rw [hφ_other u₁ hne.symm hu₁_not_N, hx₁]
    have hφ_adj_u₀ : ∀ w ∈ G.neighborFinset u₀, H.Adj (φ u₀) (φ w) := by
      intro w hw
      rw [hφ_u₀_eq, hφ_mem_N w hw]
      have h_in := (Finset.mem_sdiff.mp (hA_sub (e ⟨w, hw⟩).2)).1
      exact (H.mem_neighborFinset y (e ⟨w, hw⟩).1).mp (mem_inter.mp h_in).2
    have hφ_adj_u₁ : ∀ w ∈ G.neighborFinset u₀, H.Adj (φ u₁) (φ w) := by
      intro w hw
      rw [hφ_u₁, hφ_mem_N w hw]
      have h_in := (Finset.mem_sdiff.mp (hA_sub (e ⟨w, hw⟩).2)).1
      exact (H.mem_neighborFinset x₁ (e ⟨w, hw⟩).1).mp (mem_inter.mp h_in).1
    have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
      intro a b hab
      by_cases ha₀ : a = u₀
      · subst ha₀
        exact hφ_adj_u₀ b ((G.mem_neighborFinset a b).mpr hab)
      · by_cases hb₀ : b = u₀
        · subst hb₀
          exact (hφ_adj_u₀ a ((G.mem_neighborFinset b a).mpr hab.symm)).symm
        · by_cases haN : a ∈ G.neighborFinset u₀
          · have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
            rw [h_pair a haN, mem_insert, mem_singleton] at hb_mem
            rcases hb_mem with rfl | rfl
            · exact absurd rfl hb₀
            · exact (hφ_adj_u₁ a haN).symm
          · by_cases hbN : b ∈ G.neighborFinset u₀
            · have ha_mem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
              rw [h_pair b hbN, mem_insert, mem_singleton] at ha_mem
              rcases ha_mem with rfl | rfl
              · exact absurd rfl ha₀
              · exact hφ_adj_u₁ b hbN
            · rw [hφ_other a ha₀ haN, hφ_other b hb₀ hbN]
              exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hab, ha₀, hb₀⟩)
    exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩
  refine ⟨h_lt_deg, ?_⟩
  have h_sub_N : G.neighborFinset u₀ ⊆ univ.erase u₀ := by
    intro w hw
    exact mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u₀ w).mp hw)).symm, mem_univ w⟩
  have hR'_card : #R' + G.degree u₀ + 1 = Fintype.card V := by
    have h1 : #R' + #(G.neighborFinset u₀) = #(univ.erase u₀) :=
      card_sdiff_add_card_eq_card h_sub_N
    rw [card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ u₀), card_univ] at h1
    have h_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u₀⟩
    omega
  have h_im_card : #(R'.image ψ) = #R' := card_image_of_injective _ hψ_inj
  have h_sub_union : H.neighborFinset x₁ ∩ H.neighborFinset y ⊆
      ((H.neighborFinset x₁ ∩ H.neighborFinset y) \ R'.image ψ) ∪ R'.image ψ := by
    intro z hz
    by_cases hzR : z ∈ R'.image ψ
    · exact mem_union_right _ hzR
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzR⟩)
  have h_le : #(H.neighborFinset x₁ ∩ H.neighborFinset y) ≤
      #((H.neighborFinset x₁ ∩ H.neighborFinset y) \ R'.image ψ) + #(R'.image ψ) :=
    le_trans (card_le_card h_sub_union) (card_union_le _ _)
  omega

/-- Degree-2 Twin-Ear Quadratic Degree Bound: under the hypotheses of
`card_inter_neighborFinset_lt_of_neighborFinset_eq_pair`, if every neighbor `w ∈ H.neighborFinset x₁`
has `d_min ≤ H.degree w`, then
`(H.degree x₁ - Fintype.card V) * (d_min - Fintype.card V) ≤ Fintype.card W * G.degree u₀`. -/
lemma mul_sub_card_le_mul_of_neighborFinset_eq_pair
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH_free : G.Free H)
    {u₀ u₁ : V} (hne : u₀ ≠ u₁) (hnadj : ¬ G.Adj u₀ u₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {x₁ : W} (hx₁ : ψ u₁ = x₁)
    (h_pair : ∀ w ∈ G.neighborFinset u₀, G.neighborFinset w = {u₀, u₁})
    {d_min : ℕ} (hd_min : ∀ w ∈ H.neighborFinset x₁, d_min ≤ H.degree w) :
    (H.degree x₁ - Fintype.card V) * (d_min - Fintype.card V) ≤
      Fintype.card W * G.degree u₀ := by
  classical
  let E : Finset W := (univ.erase u₀ \ G.neighborFinset u₀).image ψ
  let X : Finset W := H.neighborFinset x₁ \ E
  let Y : Finset W := univ \ E
  have hE_card : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ.erase u₀ \ G.neighborFinset u₀) := card_image_le
      _ ≤ #(univ : Finset V) := card_le_univ _
      _ = Fintype.card V := card_univ
  have hX_card : H.degree x₁ - Fintype.card V ≤ #X := by
    have h1 : #(H.neighborFinset x₁) ≤ #X + #E := by
      have h_sub : H.neighborFinset x₁ ⊆ X ∪ E := by
        intro z hz
        by_cases hzE : z ∈ E
        · exact mem_union_right _ hzE
        · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzE⟩)
      exact le_trans (card_le_card h_sub) (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at h1
    omega
  have h_lower : #X * (d_min - Fintype.card V) ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ Y) := by
    calc #X * (d_min - Fintype.card V)
      _ = ∑ _ ∈ X, (d_min - Fintype.card V) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ Y) := by
        apply sum_le_sum
        intro x hx
        have hx_N : x ∈ H.neighborFinset x₁ := (Finset.mem_sdiff.mp hx).1
        have hx_deg : d_min ≤ H.degree x := hd_min x hx_N
        have h_eq : H.neighborFinset x ∩ Y = H.neighborFinset x \ E := by
          ext z
          simp [Y, mem_inter, Finset.mem_sdiff]
        rw [h_eq]
        have h2 : #(H.neighborFinset x) ≤ #(H.neighborFinset x \ E) + #E := by
          have h_sub : H.neighborFinset x ⊆ (H.neighborFinset x \ E) ∪ E := by
            intro z hz
            by_cases hzE : z ∈ E
            · exact mem_union_right _ hzE
            · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzE⟩)
          exact le_trans (card_le_card h_sub) (card_union_le _ _)
        rw [card_neighborFinset_eq_degree] at h2
        omega
  have h_upper : (∑ y ∈ Y, #(H.neighborFinset y ∩ X)) ≤ Fintype.card W * G.degree u₀ := by
    calc (∑ y ∈ Y, #(H.neighborFinset y ∩ X))
      _ ≤ ∑ _ ∈ Y, G.degree u₀ := by
        apply sum_le_sum
        intro y hy
        have hy_not_E : y ∉ E := (Finset.mem_sdiff.mp hy).2
        have h_eq : H.neighborFinset y ∩ X = (H.neighborFinset x₁ ∩ H.neighborFinset y) \ E := by
          ext z
          simp only [X, mem_inter, Finset.mem_sdiff]
          tauto
        rw [h_eq]
        exact le_of_lt (card_inter_neighborFinset_lt_of_neighborFinset_eq_pair
          hH_free hne hnadj hψ hx₁ h_pair hy_not_E).1
      _ = #Y * G.degree u₀ := by rw [sum_const, smul_eq_mul]
      _ ≤ Fintype.card W * G.degree u₀ := Nat.mul_le_mul_right _ (card_le_univ _)
  rw [← sum_inter_neighborFinset_comm] at h_lower
  exact le_trans (Nat.mul_le_mul_right _ hX_card) (le_trans h_lower h_upper)

/-- Candidate connector fiber `candSet G H u₀ w₀ ψ`: the set of vertices `x : W` outside the trunk
image `(univ.erase u₀ \ G.neighborFinset u₀).image ψ` that are adjacent in `H` to `ψ z` for every
`z ∈ (G.neighborFinset w₀).erase u₀`. -/
def candSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (u₀ w₀ : V) (ψ : V → W) : Finset W :=
  {x : W | x ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ ∧
    ∀ z ∈ (G.neighborFinset w₀).erase u₀, H.Adj x (ψ z)}

/-- For any `ψ ∈ copyFunSet G u₀ H` and `w₀ ∈ G.neighborFinset u₀`, `ψ w₀ ∈ candSet G H u₀ w₀ ψ`. -/
lemma mem_candSet_self {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H) :
    ψ w₀ ∈ candSet G H u₀ w₀ ψ := by
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  rw [candSet, mem_filter]
  refine ⟨mem_univ _, ?_, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
    have hv_eq_w₀ : v = w₀ := hψ_inj hv_eq
    subst hv_eq_w₀
    exact (Finset.mem_sdiff.mp hv_sdiff).2 hw₀
  · intro z hz
    rcases mem_erase.mp hz with ⟨hz_ne_u₀, hz_mem⟩
    have hw₀_ne_u₀ : w₀ ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w₀).mp hw₀)).symm
    have hadj : G.Adj w₀ z := (G.mem_neighborFinset w₀ z).mp hz_mem
    exact hψ_hom w₀ z (deleteIncidenceSet_adj.mpr ⟨hadj, hw₀_ne_u₀, hz_ne_u₀⟩)

/-- Universal Connector Obstruction Theorem: if `H` is `G`-free, `ψ ∈ copyFunSet G u₀ H`,
`w₀ ∈ G.neighborFinset u₀`, and `y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ` is adjacent in
`H` to `ψ w` for all `w ∈ (G.neighborFinset u₀).erase w₀`, then
`H.neighborFinset y ∩ candSet G H u₀ w₀ ψ ⊆ ((G.neighborFinset u₀).erase w₀).image ψ` and
`#(H.neighborFinset y ∩ candSet G H u₀ w₀ ψ) < G.degree u₀`. -/
lemma inter_candSet_subset_image_erase
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH_free : G.Free H)
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {y : W} (hy : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ)
    (hy_adj : ∀ w ∈ (G.neighborFinset u₀).erase w₀, H.Adj y (ψ w)) :
    H.neighborFinset y ∩ candSet G H u₀ w₀ ψ ⊆
      ((G.neighborFinset u₀).erase w₀).image ψ ∧
    #(H.neighborFinset y ∩ candSet G H u₀ w₀ ψ) < G.degree u₀ := by
  classical
  let R' : Finset V := univ.erase u₀ \ G.neighborFinset u₀
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  have h_sub : H.neighborFinset y ∩ candSet G H u₀ w₀ ψ ⊆
      ((G.neighborFinset u₀).erase w₀).image ψ := by
    intro x hx
    by_contra hx_not_im
    rcases mem_inter.mp hx with ⟨hx_Ny, hx_cand⟩
    rw [candSet, mem_filter] at hx_cand
    rcases hx_cand with ⟨_, hx_not_R', hx_adj_z⟩
    have hyx_adj : H.Adj y x := (H.mem_neighborFinset y x).mp hx_Ny
    have hy_ne_x : y ≠ x := H.ne_of_adj hyx_adj
    let φ : V → W := fun v =>
      if v = u₀ then y
      else if v = w₀ then x
      else ψ v
    have hw₀_ne_u₀ : w₀ ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w₀).mp hw₀)).symm
    have hφ_u₀ : φ u₀ = y := by simp [φ]
    have hφ_w₀ : φ w₀ = x := by simp [φ, hw₀_ne_u₀]
    have hφ_other : ∀ v : V, v ≠ u₀ → v ≠ w₀ → φ v = ψ v := by
      intro v hv₀ hvw₀
      simp [φ, hv₀, hvw₀]
    have hψ_ne_y : ∀ v : V, v ≠ u₀ → v ≠ w₀ → ψ v ≠ y := by
      intro v hv₀ hvw₀ h_eq
      by_cases hvN : v ∈ G.neighborFinset u₀
      · have hv_er : v ∈ (G.neighborFinset u₀).erase w₀ := mem_erase.mpr ⟨hvw₀, hvN⟩
        have hadj_yv : H.Adj y (ψ v) := hy_adj v hv_er
        rw [h_eq] at hadj_yv
        exact H.loopless.irrefl y hadj_yv
      · have hv_R' : v ∈ R' := Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv₀, mem_univ v⟩, hvN⟩
        exact hy (h_eq ▸ mem_image_of_mem ψ hv_R')
    have hψ_ne_x : ∀ v : V, v ≠ u₀ → v ≠ w₀ → ψ v ≠ x := by
      intro v hv₀ hvw₀ h_eq
      by_cases hvN : v ∈ G.neighborFinset u₀
      · have hv_er : v ∈ (G.neighborFinset u₀).erase w₀ := mem_erase.mpr ⟨hvw₀, hvN⟩
        exact hx_not_im (h_eq ▸ mem_image_of_mem ψ hv_er)
      · have hv_R' : v ∈ R' := Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv₀, mem_univ v⟩, hvN⟩
        exact hx_not_R' (h_eq ▸ mem_image_of_mem ψ hv_R')
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      by_cases ha₀ : a = u₀
      · subst ha₀
        rw [hφ_u₀] at hab
        by_cases hb₀ : b = a
        · exact hb₀.symm
        · by_cases hbw₀ : b = w₀
          · subst hbw₀
            rw [hφ_w₀] at hab
            exact absurd hab hy_ne_x
          · rw [hφ_other b hb₀ hbw₀] at hab
            exact absurd hab.symm (hψ_ne_y b hb₀ hbw₀)
      · by_cases hb₀ : b = u₀
        · subst hb₀
          rw [hφ_u₀] at hab
          by_cases haw₀ : a = w₀
          · subst haw₀
            rw [hφ_w₀] at hab
            exact absurd hab.symm hy_ne_x
          · rw [hφ_other a ha₀ haw₀] at hab
            exact absurd hab (hψ_ne_y a ha₀ haw₀)
        · by_cases haw₀ : a = w₀
          · subst haw₀
            rw [hφ_w₀] at hab
            by_cases hbw₀ : b = a
            · exact hbw₀.symm
            · rw [hφ_other b hb₀ hbw₀] at hab
              exact absurd hab.symm (hψ_ne_x b hb₀ hbw₀)
          · by_cases hbw₀ : b = w₀
            · subst hbw₀
              rw [hφ_w₀, hφ_other a ha₀ haw₀] at hab
              exact absurd hab (hψ_ne_x a ha₀ haw₀)
            · rw [hφ_other a ha₀ haw₀, hφ_other b hb₀ hbw₀] at hab
              exact hψ_inj hab
    have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
      intro a b hab
      have hab_ne : a ≠ b := G.ne_of_adj hab
      by_cases ha₀ : a = u₀
      · subst ha₀
        rw [hφ_u₀]
        by_cases hbw₀ : b = w₀
        · subst hbw₀
          rw [hφ_w₀]
          exact hyx_adj
        · rw [hφ_other b hab_ne.symm hbw₀]
          exact hy_adj b (mem_erase.mpr ⟨hbw₀, (G.mem_neighborFinset a b).mpr hab⟩)
      · by_cases hb₀ : b = u₀
        · subst hb₀
          rw [hφ_u₀]
          by_cases haw₀ : a = w₀
          · subst haw₀
            rw [hφ_w₀]
            exact hyx_adj.symm
          · rw [hφ_other a ha₀ haw₀]
            exact (hy_adj a (mem_erase.mpr ⟨haw₀, (G.mem_neighborFinset b a).mpr hab.symm⟩)).symm
        · by_cases haw₀ : a = w₀
          · subst haw₀
            rw [hφ_w₀, hφ_other b hb₀ hab_ne.symm]
            exact hx_adj_z b (mem_erase.mpr ⟨hb₀, (G.mem_neighborFinset a b).mpr hab⟩)
          · by_cases hbw₀ : b = w₀
            · subst hbw₀
              rw [hφ_w₀, hφ_other a ha₀ hab_ne]
              exact (hx_adj_z a (mem_erase.mpr ⟨ha₀, (G.mem_neighborFinset b a).mpr hab.symm⟩)).symm
            · rw [hφ_other a ha₀ haw₀, hφ_other b hb₀ hbw₀]
              exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hab, ha₀, hb₀⟩)
    exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩
  refine ⟨h_sub, ?_⟩
  have h1 : #(H.neighborFinset y ∩ candSet G H u₀ w₀ ψ) ≤
      #(((G.neighborFinset u₀).erase w₀).image ψ) := card_le_card h_sub
  rw [card_image_of_injective _ hψ_inj, card_erase_of_mem hw₀, card_neighborFinset_eq_degree] at h1
  have h_pos : 1 ≤ G.degree u₀ := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨w₀, hw₀⟩
  omega

/-- In any bipartite graph `G`, for any `u₀ : V` and `w₀ ∈ G.neighborFinset u₀`, all neighbors of
`w₀` other than `u₀` lie in the trunk `univ.erase u₀ \ G.neighborFinset u₀`. -/
lemma erase_neighborFinset_subset_sdiff_of_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀) :
    (G.neighborFinset w₀).erase u₀ ⊆ univ.erase u₀ \ G.neighborFinset u₀ := by
  intro z hz
  rcases mem_erase.mp hz with ⟨hz_ne_u₀, hz_mem⟩
  rw [Finset.mem_sdiff, mem_erase, G.mem_neighborFinset]
  refine ⟨⟨hz_ne_u₀, mem_univ z⟩, ?_⟩
  exact not_adj_of_isBipartite_of_adj_of_adj h_bip
    ((G.mem_neighborFinset u₀ w₀).mp hw₀) ((G.mem_neighborFinset w₀ z).mp hz_mem)

/-- Greedy System of Distinct Representatives (SDR) Lemma: if `S : Finset V` and `F : V → Finset W`
(`Nonempty W`) satisfy `#S ≤ #(F w)` for all `w ∈ S`, then there exists a map `g : V → W` that is
injective on `S` and satisfies `g w ∈ F w` for all `w ∈ S`. -/
lemma exists_injOn_of_card_le [Nonempty W] (S : Finset V) (F : V → Finset W)
    (hF : ∀ w ∈ S, #S ≤ #(F w)) :
    ∃ g : V → W, (∀ w₁ ∈ S, ∀ w₂ ∈ S, g w₁ = g w₂ → w₁ = w₂) ∧ ∀ w ∈ S, g w ∈ F w := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Classical.arbitrary W, ?_, ?_⟩
    · intro w₁ hw₁
      exact absurd hw₁ (notMem_empty w₁)
    · intro w hw
      exact absurd hw (notMem_empty w)
  | @insert w₀ S' hw₀_notMem ih =>
    have hS'_card : #(insert w₀ S') = #S' + 1 := card_insert_of_notMem hw₀_notMem
    have hF' : ∀ w ∈ S', #S' ≤ #(F w) := by
      intro w hw
      have h1 := hF w (mem_insert_of_mem hw)
      omega
    rcases ih hF' with ⟨g', hg'_inj, hg'_mem⟩
    have h_im_lt : #(S'.image g') < #(F w₀) := by
      have h1 : #(S'.image g') ≤ #S' := card_image_le
      have h2 := hF w₀ (mem_insert_self w₀ S')
      omega
    rcases exists_mem_notMem_of_card_lt h_im_lt with ⟨x₀, hx₀_F, hx₀_not_im⟩
    let g : V → W := fun w => if w = w₀ then x₀ else g' w
    refine ⟨g, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ h_eq
      dsimp [g] at h_eq
      rcases mem_insert.mp hw₁ with rfl | hw₁_S'
      · rcases mem_insert.mp hw₂ with rfl | hw₂_S'
        · rfl
        · have hw₂_ne : w₂ ≠ w₁ := fun h => hw₀_notMem (h ▸ hw₂_S')
          rw [if_pos rfl, if_neg hw₂_ne] at h_eq
          exact absurd (h_eq ▸ mem_image_of_mem g' hw₂_S') hx₀_not_im
      · have hw₁_ne : w₁ ≠ w₀ := fun h => hw₀_notMem (h ▸ hw₁_S')
        rcases mem_insert.mp hw₂ with rfl | hw₂_S'
        · rw [if_neg hw₁_ne, if_pos rfl] at h_eq
          exact absurd (h_eq.symm ▸ mem_image_of_mem g' hw₁_S') hx₀_not_im
        · have hw₂_ne : w₂ ≠ w₀ := fun h => hw₀_notMem (h ▸ hw₂_S')
          rw [if_neg hw₁_ne, if_neg hw₂_ne] at h_eq
          exact hg'_inj w₁ hw₁_S' w₂ hw₂_S' h_eq
    · intro w hw
      dsimp [g]
      rcases mem_insert.mp hw with rfl | hw_S'
      · rw [if_pos rfl]
        exact hx₀_F
      · have hw_ne : w ≠ w₀ := fun h => hw₀_notMem (h ▸ hw_S')
        rw [if_neg hw_ne]
        exact hg'_mem w hw_S'

/-- Universal Bipartite Greedy-SDR Connector Theorem: in any bipartite graph `G` and `G`-free graph
`H`, for any `u₀ : V` with `0 < G.degree u₀`, any `ψ ∈ copyFunSet G u₀ H`, and any vertex
`y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ`, there exists a neighbor
`w ∈ G.neighborFinset u₀` such that `#(H.neighborFinset y ∩ candSet G H u₀ w ψ) < G.degree u₀`. -/
lemma exists_mem_neighborFinset_card_inter_candSet_lt
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} (hu₀ : 0 < G.degree u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {y : W} (hy : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ) :
    ∃ w ∈ G.neighborFinset u₀, #(H.neighborFinset y ∩ candSet G H u₀ w ψ) < G.degree u₀ := by
  classical
  have : Nonempty W := ⟨y⟩
  let R' : Finset V := univ.erase u₀ \ G.neighborFinset u₀
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  by_contra! h_all
  have hF : ∀ w ∈ G.neighborFinset u₀,
      #(G.neighborFinset u₀) ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ) := by
    intro w hw
    rw [card_neighborFinset_eq_degree]
    exact h_all w hw
  rcases exists_injOn_of_card_le (G.neighborFinset u₀)
    (fun w => H.neighborFinset y ∩ candSet G H u₀ w ψ) hF with ⟨g, hg_inj, hg_mem⟩
  let φ : V → W := fun v =>
    if v = u₀ then y
    else if v ∈ G.neighborFinset u₀ then g v
    else ψ v
  have hφ_u₀ : φ u₀ = y := by simp [φ]
  have hφ_N : ∀ w ∈ G.neighborFinset u₀, φ w = g w := by
    intro w hw
    have hw_ne : w ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w).mp hw)).symm
    dsimp [φ]
    rw [if_neg hw_ne, if_pos hw]
  have hφ_other : ∀ v : V, v ≠ u₀ → v ∉ G.neighborFinset u₀ → φ v = ψ v := by
    intro v hv₀ hvN
    dsimp [φ]
    rw [if_neg hv₀, if_neg hvN]
  have h_mem_R' : ∀ v : V, v ≠ u₀ → v ∉ G.neighborFinset u₀ → v ∈ R' := by
    intro v hv₀ hvN
    exact Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv₀, mem_univ v⟩, hvN⟩
  have hg_ne_y : ∀ w ∈ G.neighborFinset u₀, g w ≠ y := by
    intro w hw h_eq
    have h_Ny : g w ∈ H.neighborFinset y := (mem_inter.mp (hg_mem w hw)).1
    rw [h_eq] at h_Ny
    exact H.loopless.irrefl y ((H.mem_neighborFinset y y).mp h_Ny)
  have hg_not_R' : ∀ w ∈ G.neighborFinset u₀, g w ∉ R'.image ψ := by
    intro w hw
    have h_cand : g w ∈ candSet G H u₀ w ψ := (mem_inter.mp (hg_mem w hw)).2
    rw [candSet, mem_filter] at h_cand
    exact h_cand.2.1
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_cases ha₀ : a = u₀
    · subst ha₀
      rw [hφ_u₀] at hab
      by_cases hb₀ : b = a
      · exact hb₀.symm
      · by_cases hbN : b ∈ G.neighborFinset a
        · rw [hφ_N b hbN] at hab
          exact absurd hab.symm (hg_ne_y b hbN)
        · rw [hφ_other b hb₀ hbN] at hab
          exact absurd (hab ▸ mem_image_of_mem ψ (h_mem_R' b hb₀ hbN)) hy
    · by_cases hb₀ : b = u₀
      · subst hb₀
        rw [hφ_u₀] at hab
        by_cases haN : a ∈ G.neighborFinset b
        · rw [hφ_N a haN] at hab
          exact absurd hab (hg_ne_y a haN)
        · rw [hφ_other a ha₀ haN] at hab
          exact absurd (hab.symm ▸ mem_image_of_mem ψ (h_mem_R' a ha₀ haN)) hy
      · by_cases haN : a ∈ G.neighborFinset u₀
        · rw [hφ_N a haN] at hab
          by_cases hbN : b ∈ G.neighborFinset u₀
          · rw [hφ_N b hbN] at hab
            exact hg_inj a haN b hbN hab
          · rw [hφ_other b hb₀ hbN] at hab
            exact absurd (hab ▸ mem_image_of_mem ψ (h_mem_R' b hb₀ hbN)) (hg_not_R' a haN)
        · rw [hφ_other a ha₀ haN] at hab
          by_cases hbN : b ∈ G.neighborFinset u₀
          · rw [hφ_N b hbN] at hab
            exact absurd (hab.symm ▸ mem_image_of_mem ψ (h_mem_R' a ha₀ haN)) (hg_not_R' b hbN)
          · rw [hφ_other b hb₀ hbN] at hab
            exact hψ_inj hab
  have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab
    by_cases ha₀ : a = u₀
    · subst ha₀
      have hbN : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
      rw [hφ_u₀, hφ_N b hbN]
      exact (H.mem_neighborFinset y (g b)).mp (mem_inter.mp (hg_mem b hbN)).1
    · by_cases hb₀ : b = u₀
      · subst hb₀
        have haN : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
        rw [hφ_N a haN, hφ_u₀]
        exact ((H.mem_neighborFinset y (g a)).mp (mem_inter.mp (hg_mem a haN)).1).symm
      · by_cases haN : a ∈ G.neighborFinset u₀
        · have hb_er : b ∈ (G.neighborFinset a).erase u₀ :=
            mem_erase.mpr ⟨hb₀, (G.mem_neighborFinset a b).mpr hab⟩
          have hb_R' : b ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip haN hb_er
          have hb_not_N : b ∉ G.neighborFinset u₀ := (Finset.mem_sdiff.mp hb_R').2
          rw [hφ_N a haN, hφ_other b hb₀ hb_not_N]
          have h_cand := (mem_inter.mp (hg_mem a haN)).2
          rw [candSet, mem_filter] at h_cand
          exact h_cand.2.2 b hb_er
        · by_cases hbN : b ∈ G.neighborFinset u₀
          · have ha_er : a ∈ (G.neighborFinset b).erase u₀ :=
              mem_erase.mpr ⟨ha₀, (G.mem_neighborFinset b a).mpr hab.symm⟩
            have ha_R' : a ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip hbN ha_er
            rw [hφ_other a ha₀ haN, hφ_N b hbN]
            have h_cand := (mem_inter.mp (hg_mem b hbN)).2
            rw [candSet, mem_filter] at h_cand
            exact (h_cand.2.2 a ha_er).symm
          · rw [hφ_other a ha₀ haN, hφ_other b hb₀ hbN]
            exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hab, ha₀, hb₀⟩)
  exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩

/-- Universal Bipartite 2-Sphere Common-Neighborhood Bound: in any bipartite graph `G` and `G`-free
graph `H`, if `0 < G.degree u₀`, `ψ ∈ copyFunSet G u₀ H`, `X ⊆ candSet G H u₀ w ψ` for all
`w ∈ G.neighborFinset u₀`, and every `x ∈ X` has `d_min ≤ H.degree x`, then
`#X * (d_min - Fintype.card V) ≤ Fintype.card W * G.degree u₀`. -/
lemma mul_sub_card_le_mul_of_subset_candSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} (hu₀ : 0 < G.degree u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {X : Finset W} (hX_sub : ∀ w ∈ G.neighborFinset u₀, X ⊆ candSet G H u₀ w ψ)
    {d_min : ℕ} (hd_min : ∀ x ∈ X, d_min ≤ H.degree x) :
    #X * (d_min - Fintype.card V) ≤ Fintype.card W * G.degree u₀ := by
  classical
  let E : Finset W := (univ.erase u₀ \ G.neighborFinset u₀).image ψ
  let Y : Finset W := univ \ E
  have hE_card : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ.erase u₀ \ G.neighborFinset u₀) := card_image_le
      _ ≤ #(univ : Finset V) := card_le_univ _
      _ = Fintype.card V := card_univ
  have h_lower : #X * (d_min - Fintype.card V) ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ Y) := by
    calc #X * (d_min - Fintype.card V)
      _ = ∑ _ ∈ X, (d_min - Fintype.card V) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ Y) := by
        apply sum_le_sum
        intro x hx
        have hx_deg : d_min ≤ H.degree x := hd_min x hx
        have h_eq : H.neighborFinset x ∩ Y = H.neighborFinset x \ E := by
          ext z
          simp [Y, mem_inter, Finset.mem_sdiff]
        rw [h_eq]
        have h2 : #(H.neighborFinset x) ≤ #(H.neighborFinset x \ E) + #E := by
          have h_sub : H.neighborFinset x ⊆ (H.neighborFinset x \ E) ∪ E := by
            intro z hz
            by_cases hzE : z ∈ E
            · exact mem_union_right _ hzE
            · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzE⟩)
          exact le_trans (card_le_card h_sub) (card_union_le _ _)
        rw [card_neighborFinset_eq_degree] at h2
        omega
  have h_upper : (∑ y ∈ Y, #(H.neighborFinset y ∩ X)) ≤ Fintype.card W * G.degree u₀ := by
    calc (∑ y ∈ Y, #(H.neighborFinset y ∩ X))
      _ ≤ ∑ _ ∈ Y, G.degree u₀ := by
        apply sum_le_sum
        intro y hy
        have hy_not_E : y ∉ E := (Finset.mem_sdiff.mp hy).2
        rcases exists_mem_neighborFinset_card_inter_candSet_lt h_bip hH_free hu₀ hψ hy_not_E with
          ⟨w, hw, hw_lt⟩
        have h_sub_inter : H.neighborFinset y ∩ X ⊆ H.neighborFinset y ∩ candSet G H u₀ w ψ :=
          inter_subset_inter_left (hX_sub w hw)
        exact le_of_lt (lt_of_le_of_lt (card_le_card h_sub_inter) hw_lt)
      _ = #Y * G.degree u₀ := by rw [sum_const, smul_eq_mul]
      _ ≤ Fintype.card W * G.degree u₀ := Nat.mul_le_mul_right _ (card_le_univ _)
  rw [← sum_inter_neighborFinset_comm] at h_lower
  exact le_trans h_lower h_upper

/-- For any `ψ ∈ copyFunSet G u₀ H` and `w₀ ∈ G.neighborFinset u₀`,
`ψ w₀ ∈ candSet G H u₀ w₀ ψ \ ((G.neighborFinset u₀).erase w₀).image ψ`. -/
lemma mem_candSet_sdiff_self {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H) :
    ψ w₀ ∈ candSet G H u₀ w₀ ψ \ ((G.neighborFinset u₀).erase w₀).image ψ := by
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, _⟩
  rw [Finset.mem_sdiff]
  refine ⟨mem_candSet_self hw₀ hψ, ?_⟩
  intro h_im
  rcases mem_image.mp h_im with ⟨w, hw_er, hw_eq⟩
  exact (mem_erase.mp hw_er).1 (hψ_inj hw_eq)

/-- Non-Edge Rectangle Theorem: under the hypotheses of `inter_candSet_subset_image_erase`, every
`x ∈ candSet G H u₀ w₀ ψ \ ((G.neighborFinset u₀).erase w₀).image ψ` is non-adjacent to `y` in `H`. -/
lemma not_adj_of_mem_candSet_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH_free : G.Free H)
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {y : W} (hy : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ)
    (hy_adj : ∀ w ∈ (G.neighborFinset u₀).erase w₀, H.Adj y (ψ w))
    {x : W} (hx : x ∈ candSet G H u₀ w₀ ψ \ ((G.neighborFinset u₀).erase w₀).image ψ) :
    ¬ H.Adj y x := by
  intro hadj
  rcases Finset.mem_sdiff.mp hx with ⟨hx_cand, hx_not_im⟩
  have h_sub := (inter_candSet_subset_image_erase hH_free hw₀ hψ hy hy_adj).1
  exact hx_not_im (h_sub (mem_inter.mpr ⟨(H.mem_neighborFinset y x).mpr hadj, hx_cand⟩))

/-- Deformation of a map `ψ : V → W` at `(u₀, w₀)` by sending `u₀ ↦ y` and `w₀ ↦ x`. -/
def deformCopyMap (u₀ w₀ : V) (y x : W) (ψ : V → W) (v : V) : W :=
  if v = u₀ then y else if v = w₀ then x else ψ v

/-- Bridging Deformation Theorem: under the hypotheses of `not_adj_of_mem_candSet_sdiff`, for any
`x ∈ candSet G H u₀ w₀ ψ \ ((G.neighborFinset u₀).erase w₀).image ψ` with `x ≠ y`, the deformed map
`deformCopyMap u₀ w₀ y x ψ` belongs to `copyFunSet G u₀ H`, sends `u₀ ↦ y` and `w₀ ↦ x`, and bridges
the non-edge `(y, x)` through the exact same neighborhood tuple `ψ((G.neighborFinset u₀).erase w₀)`. -/
lemma deformCopyMap_mem_copyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {y : W} (hy : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ)
    (hy_adj : ∀ w ∈ (G.neighborFinset u₀).erase w₀, H.Adj y (ψ w))
    {x : W} (hx : x ∈ candSet G H u₀ w₀ ψ \ ((G.neighborFinset u₀).erase w₀).image ψ)
    (hxy : x ≠ y) :
    deformCopyMap u₀ w₀ y x ψ ∈ copyFunSet G u₀ H ∧
    deformCopyMap u₀ w₀ y x ψ u₀ = y ∧
    deformCopyMap u₀ w₀ y x ψ w₀ = x ∧
    ∀ w ∈ (G.neighborFinset u₀).erase w₀,
      deformCopyMap u₀ w₀ y x ψ w = ψ w ∧ H.Adj y (deformCopyMap u₀ w₀ y x ψ w) := by
  classical
  let R' : Finset V := univ.erase u₀ \ G.neighborFinset u₀
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  rcases Finset.mem_sdiff.mp hx with ⟨hx_cand, hx_not_im⟩
  rw [candSet, mem_filter] at hx_cand
  rcases hx_cand with ⟨_, hx_not_R', hx_adj_z⟩
  have hw₀_ne_u₀ : w₀ ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w₀).mp hw₀)).symm
  have hφ_u₀ : deformCopyMap u₀ w₀ y x ψ u₀ = y := by simp [deformCopyMap]
  have hφ_w₀ : deformCopyMap u₀ w₀ y x ψ w₀ = x := by simp [deformCopyMap, hw₀_ne_u₀]
  have hφ_other : ∀ v : V, v ≠ u₀ → v ≠ w₀ → deformCopyMap u₀ w₀ y x ψ v = ψ v := by
    intro v hv₀ hvw₀
    simp [deformCopyMap, hv₀, hvw₀]
  have hψ_ne_y : ∀ v : V, v ≠ u₀ → v ≠ w₀ → ψ v ≠ y := by
    intro v hv₀ hvw₀ h_eq
    by_cases hvN : v ∈ G.neighborFinset u₀
    · have hv_er : v ∈ (G.neighborFinset u₀).erase w₀ := mem_erase.mpr ⟨hvw₀, hvN⟩
      have hadj_yv : H.Adj y (ψ v) := hy_adj v hv_er
      rw [h_eq] at hadj_yv
      exact H.loopless.irrefl y hadj_yv
    · have hv_R' : v ∈ R' := Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv₀, mem_univ v⟩, hvN⟩
      exact hy (h_eq ▸ mem_image_of_mem ψ hv_R')
  have hψ_ne_x : ∀ v : V, v ≠ u₀ → v ≠ w₀ → ψ v ≠ x := by
    intro v hv₀ hvw₀ h_eq
    by_cases hvN : v ∈ G.neighborFinset u₀
    · have hv_er : v ∈ (G.neighborFinset u₀).erase w₀ := mem_erase.mpr ⟨hvw₀, hvN⟩
      exact hx_not_im (h_eq ▸ mem_image_of_mem ψ hv_er)
    · have hv_R' : v ∈ R' := Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv₀, mem_univ v⟩, hvN⟩
      exact hx_not_R' (h_eq ▸ mem_image_of_mem ψ hv_R')
  have hφ_inj : Function.Injective (deformCopyMap u₀ w₀ y x ψ) := by
    intro a b hab
    by_cases ha₀ : a = u₀
    · subst ha₀
      rw [hφ_u₀] at hab
      by_cases hb₀ : b = a
      · exact hb₀.symm
      · by_cases hbw₀ : b = w₀
        · subst hbw₀
          rw [hφ_w₀] at hab
          exact absurd hab.symm hxy
        · rw [hφ_other b hb₀ hbw₀] at hab
          exact absurd hab.symm (hψ_ne_y b hb₀ hbw₀)
    · by_cases hb₀ : b = u₀
      · subst hb₀
        rw [hφ_u₀] at hab
        by_cases haw₀ : a = w₀
        · subst haw₀
          rw [hφ_w₀] at hab
          exact absurd hab hxy
        · rw [hφ_other a ha₀ haw₀] at hab
          exact absurd hab (hψ_ne_y a ha₀ haw₀)
      · by_cases haw₀ : a = w₀
        · subst haw₀
          rw [hφ_w₀] at hab
          by_cases hbw₀ : b = a
          · exact hbw₀.symm
          · rw [hφ_other b hb₀ hbw₀] at hab
            exact absurd hab.symm (hψ_ne_x b hb₀ hbw₀)
        · by_cases hbw₀ : b = w₀
          · subst hbw₀
            rw [hφ_w₀, hφ_other a ha₀ haw₀] at hab
            exact absurd hab (hψ_ne_x a ha₀ haw₀)
          · rw [hφ_other a ha₀ haw₀, hφ_other b hb₀ hbw₀] at hab
            exact hψ_inj hab
  have hφ_mem : deformCopyMap u₀ w₀ y x ψ ∈ copyFunSet G u₀ H := by
    rw [mem_copyFunSet_iff]
    refine ⟨hφ_inj, fun a b hab => ?_⟩
    rcases deleteIncidenceSet_adj.mp hab with ⟨hab_G, ha₀, hb₀⟩
    have hab_ne : a ≠ b := G.ne_of_adj hab_G
    by_cases haw₀ : a = w₀
    · subst haw₀
      rw [hφ_w₀, hφ_other b hb₀ hab_ne.symm]
      exact hx_adj_z b (mem_erase.mpr ⟨hb₀, (G.mem_neighborFinset a b).mpr hab_G⟩)
    · by_cases hbw₀ : b = w₀
      · subst hbw₀
        rw [hφ_w₀, hφ_other a ha₀ hab_ne]
        exact (hx_adj_z a (mem_erase.mpr ⟨ha₀, (G.mem_neighborFinset b a).mpr hab_G.symm⟩)).symm
      · rw [hφ_other a ha₀ haw₀, hφ_other b hb₀ hbw₀]
        exact hψ_hom a b hab
  refine ⟨hφ_mem, hφ_u₀, hφ_w₀, fun w hw => ?_⟩
  rcases mem_erase.mp hw with ⟨hw_ne_w₀, hw_mem⟩
  have hw_ne_u₀ : w ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w).mp hw_mem)).symm
  have h_eq := hφ_other w hw_ne_u₀ hw_ne_w₀
  exact ⟨h_eq, h_eq ▸ hy_adj w hw⟩

/-- 1-Step Neighborhood Expansion under Bounded Codegree: in any simple graph `H` on `W`, for any
subsets `X, E : Finset W` and any `d_min, q_max : ℕ`, if every `x ∈ X` has `d_min ≤ H.degree x`
and every `y ∈ X.biUnion (fun x => H.neighborFinset x \ E)` has `#(H.neighborFinset y ∩ X) ≤ q_max`,
then `#X * (d_min - #E) ≤ #(X.biUnion (fun x => H.neighborFinset x \ E)) * q_max`. -/
lemma mul_sub_le_mul_card_biUnion_of_inter_le
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (X E : Finset W) {d_min q_max : ℕ}
    (hd_min : ∀ x ∈ X, d_min ≤ H.degree x)
    (hq_max : ∀ y ∈ X.biUnion (fun x => H.neighborFinset x \ E),
      #(H.neighborFinset y ∩ X) ≤ q_max) :
    #X * (d_min - #E) ≤ #(X.biUnion (fun x => H.neighborFinset x \ E)) * q_max := by
  classical
  let N_star := X.biUnion (fun x => H.neighborFinset x \ E)
  have h_lower : #X * (d_min - #E) ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ N_star) := by
    calc #X * (d_min - #E)
      _ = ∑ _ ∈ X, (d_min - #E) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ N_star) := by
        apply sum_le_sum
        intro x hx
        have hx_deg : d_min ≤ H.degree x := hd_min x hx
        have h_sub_N : H.neighborFinset x \ E ⊆ H.neighborFinset x ∩ N_star := by
          intro y hy
          exact mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1, mem_biUnion.mpr ⟨x, hx, hy⟩⟩
        have h1 : #(H.neighborFinset x \ E) ≤ #(H.neighborFinset x ∩ N_star) :=
          card_le_card h_sub_N
        have h2 : #(H.neighborFinset x) ≤ #(H.neighborFinset x \ E) + #E := by
          have h_sub : H.neighborFinset x ⊆ (H.neighborFinset x \ E) ∪ E := by
            intro z hz
            by_cases hzE : z ∈ E
            · exact mem_union_right _ hzE
            · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzE⟩)
          exact le_trans (card_le_card h_sub) (card_union_le _ _)
        rw [card_neighborFinset_eq_degree] at h2
        omega
  have h_upper : (∑ y ∈ N_star, #(H.neighborFinset y ∩ X)) ≤ #N_star * q_max := by
    calc (∑ y ∈ N_star, #(H.neighborFinset y ∩ X))
      _ ≤ ∑ _ ∈ N_star, q_max := sum_le_sum hq_max
      _ = #N_star * q_max := by rw [sum_const, smul_eq_mul]
  rw [← sum_inter_neighborFinset_comm] at h_lower
  exact le_trans h_lower h_upper

/-- Unconditional 1-Step Hereditary Neighborhood Expansion Bound: in any `G`-free graph `H` on `W`,
for any subsets `X, E : Finset W`, if every `x ∈ X` has `d_min ≤ H.degree x`, then
`#X * (d_min - #E) ≤ 2 * extremalNumber #(X ∪ X.biUnion (fun x => H.neighborFinset x \ E)) G`. -/
lemma mul_sub_le_two_mul_extremalNumber_biUnion
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH_free : G.Free H) (X E : Finset W) {d_min : ℕ}
    (hd_min : ∀ x ∈ X, d_min ≤ H.degree x) :
    #X * (d_min - #E) ≤
      2 * extremalNumber #(X ∪ X.biUnion (fun x => H.neighborFinset x \ E)) G := by
  classical
  let Z := X ∪ X.biUnion (fun x => H.neighborFinset x \ E)
  have h_lower : #X * (d_min - #E) ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ Z) := by
    calc #X * (d_min - #E)
      _ = ∑ _ ∈ X, (d_min - #E) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ Z) := by
        apply sum_le_sum
        intro x hx
        have hx_deg : d_min ≤ H.degree x := hd_min x hx
        have h_sub_Z : H.neighborFinset x \ E ⊆ H.neighborFinset x ∩ Z := by
          intro y hy
          exact mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1,
            mem_union_right _ (mem_biUnion.mpr ⟨x, hx, hy⟩)⟩
        have h1 : #(H.neighborFinset x \ E) ≤ #(H.neighborFinset x ∩ Z) :=
          card_le_card h_sub_Z
        have h2 : #(H.neighborFinset x) ≤ #(H.neighborFinset x \ E) + #E := by
          have h_sub : H.neighborFinset x ⊆ (H.neighborFinset x \ E) ∪ E := by
            intro z hz
            by_cases hzE : z ∈ E
            · exact mem_union_right _ hzE
            · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzE⟩)
          exact le_trans (card_le_card h_sub) (card_union_le _ _)
        rw [card_neighborFinset_eq_degree] at h2
        omega
  have h_upper : (∑ x ∈ X, #(H.neighborFinset x ∩ Z)) ≤ 2 * extremalNumber #Z G := by
    calc (∑ x ∈ X, #(H.neighborFinset x ∩ Z))
      _ ≤ ∑ z ∈ Z, #(H.neighborFinset z ∩ Z) :=
        sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2 * extremalNumber #Z G := sum_inter_neighborFinset_le_two_mul_extremalNumber hH_free Z
  exact le_trans h_lower h_upper

/-- `q`-Thickened Neighborhood Expansion/Contraction Dichotomy: in any `G`-free graph `H` on `W`,
for any subsets `X, E : Finset W` and any `d_min, q_max : ℕ`, let
`N_star := X.biUnion (fun x => H.neighborFinset x \ E)` and
`Y_q := {y ∈ N_star | q_max < #(H.neighborFinset y ∩ X)}`. If every `x ∈ X` has `d_min ≤ H.degree x`,
then `#X * (d_min - #E) ≤ #(N_star \ Y_q) * q_max + 2 * extremalNumber #(X ∪ Y_q) G`. -/
lemma mul_sub_le_mul_card_sdiff_add_two_mul_extremalNumber
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH_free : G.Free H) (X E : Finset W) {d_min : ℕ} (q_max : ℕ)
    (hd_min : ∀ x ∈ X, d_min ≤ H.degree x) :
    #X * (d_min - #E) ≤
      #((X.biUnion (fun x => H.neighborFinset x \ E)) \
        {y ∈ X.biUnion (fun x => H.neighborFinset x \ E) | q_max < #(H.neighborFinset y ∩ X)}) * q_max +
      2 * extremalNumber #(X ∪
        {y ∈ X.biUnion (fun x => H.neighborFinset x \ E) | q_max < #(H.neighborFinset y ∩ X)}) G := by
  let N_star := X.biUnion (fun x => H.neighborFinset x \ E)
  let Y_q := {y ∈ N_star | q_max < #(H.neighborFinset y ∩ X)}
  have hY_q_sub : Y_q ⊆ N_star := filter_subset _ _
  have h_lower : #X * (d_min - #E) ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ N_star) := by
    calc #X * (d_min - #E)
      _ = ∑ _ ∈ X, (d_min - #E) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ N_star) := by
        apply sum_le_sum
        intro x hx
        have hx_deg : d_min ≤ H.degree x := hd_min x hx
        have h_sub_N : H.neighborFinset x \ E ⊆ H.neighborFinset x ∩ N_star := by
          intro y hy
          exact mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1, mem_biUnion.mpr ⟨x, hx, hy⟩⟩
        have h1 : #(H.neighborFinset x \ E) ≤ #(H.neighborFinset x ∩ N_star) :=
          card_le_card h_sub_N
        have h2 : #(H.neighborFinset x) ≤ #(H.neighborFinset x \ E) + #E := by
          have h_sub : H.neighborFinset x ⊆ (H.neighborFinset x \ E) ∪ E := by
            intro z hz
            by_cases hzE : z ∈ E
            · exact mem_union_right _ hzE
            · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzE⟩)
          exact le_trans (card_le_card h_sub) (card_union_le _ _)
        rw [card_neighborFinset_eq_degree] at h2
        omega
  rw [← sum_inter_neighborFinset_comm, ← sum_sdiff hY_q_sub] at h_lower
  have h_sdiff_le : (∑ y ∈ N_star \ Y_q, #(H.neighborFinset y ∩ X)) ≤ #(N_star \ Y_q) * q_max := by
    calc (∑ y ∈ N_star \ Y_q, #(H.neighborFinset y ∩ X))
      _ ≤ ∑ _ ∈ N_star \ Y_q, q_max := by
        apply sum_le_sum
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy_N, hy_not_Yq⟩
        have h_not : ¬ q_max < #(H.neighborFinset y ∩ X) :=
          fun h => hy_not_Yq (mem_filter.mpr ⟨hy_N, h⟩)
        omega
      _ = #(N_star \ Y_q) * q_max := by rw [sum_const, smul_eq_mul]
  let Z := X ∪ Y_q
  have h_Yq_le : (∑ y ∈ Y_q, #(H.neighborFinset y ∩ X)) ≤ 2 * extremalNumber #Z G := by
    calc (∑ y ∈ Y_q, #(H.neighborFinset y ∩ X))
      _ ≤ ∑ y ∈ Y_q, #(H.neighborFinset y ∩ Z) := by
        apply sum_le_sum
        intro y _
        exact card_le_card (inter_subset_inter_left subset_union_left)
      _ ≤ ∑ z ∈ Z, #(H.neighborFinset z ∩ Z) :=
        sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2 * extremalNumber #Z G := sum_inter_neighborFinset_le_two_mul_extremalNumber hH_free Z
  exact le_trans h_lower (Nat.add_le_add h_sdiff_le h_Yq_le)

/-- Subset-constrained single-vertex branching upper bound: if `v₁ ∉ R` and every `σ ∈ M` maps
`v₁` to `some z` for some `z ∈ U`, then
`#(M.image (projMap (insert v₁ R))) ≤ #(M.image (projMap R)) * #U`. -/
lemma card_image_projMap_insert_of_mem_le {R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {M : Finset (V → Option W)} {U : Finset W}
    (h_mem : ∀ σ ∈ M, ∃ z ∈ U, σ v₁ = some z) :
    #(M.image (projMap (insert v₁ R))) ≤ #(M.image (projMap R)) * #U := by
  apply card_image_projMap_insert_le hv₁ (S := fun _ => U)
  · intro _ _
    exact le_rfl
  · exact h_mem

/-- Degree-constrained single-vertex branching upper bound along an edge `(u₁, v₁)` from `u₁ ∈ R`
to `v₁ ∉ R`: if every `σ ∈ M` maps `u₁` to `some x` with `H.degree x ≤ D_max` and `v₁` to
`some z` with `H.Adj x z`, then
`#(M.image (projMap (insert v₁ R))) ≤ #(M.image (projMap R)) * D_max`. -/
lemma card_image_projMap_insert_of_adj_le {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : Finset V} {u₁ v₁ : V} (hu₁ : u₁ ∈ R) (hv₁ : v₁ ∉ R)
    {M : Finset (V → Option W)} {D_max : ℕ}
    (h_adj : ∀ σ ∈ M, ∃ x z : W,
      σ u₁ = some x ∧ σ v₁ = some z ∧ H.Adj x z ∧ H.degree x ≤ D_max) :
    #(M.image (projMap (insert v₁ R))) ≤ #(M.image (projMap R)) * D_max := by
  let S : (V → Option W) → Finset W := fun τ =>
    match τ u₁ with
    | some x => if H.degree x ≤ D_max then H.neighborFinset x else ∅
    | none => ∅
  apply card_image_projMap_insert_le hv₁ (S := S)
  · intro τ _
    dsimp only [S]
    rcases hτ : τ u₁ with _ | x
    · simp
    · dsimp only
      split_ifs with hx
      · rw [card_neighborFinset_eq_degree]
        exact hx
      · simp
  · intro σ hσ
    rcases h_adj σ hσ with ⟨x, z, hσ_u₁, hσ_v₁, hxz, hx_deg⟩
    refine ⟨z, ?_, hσ_v₁⟩
    have h_proj_u₁ : projMap R σ u₁ = some x := by
      simp only [projMap, if_pos hu₁, hσ_u₁]
    dsimp only [S]
    rw [h_proj_u₁]
    dsimp only
    rw [if_pos hx_deg, mem_neighborFinset]
    exact hxz

/-- Codegree-constrained single-vertex branching upper bound along a pair of edges `(u₁, v₁)` and
`(u₂, v₁)` from `u₁, u₂ ∈ R` to `v₁ ∉ R`: if every `σ ∈ M` maps `u₁` to `some x₁`, `u₂` to
`some x₂`, and `v₁` to `some z` with `H.Adj x₁ z`, `H.Adj x₂ z`, and
`#(H.neighborFinset x₁ ∩ H.neighborFinset x₂) ≤ c_max`, then
`#(M.image (projMap (insert v₁ R))) ≤ #(M.image (projMap R)) * c_max`. -/
lemma card_image_projMap_insert_of_adj_pair_le {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : Finset V} {u₁ u₂ v₁ : V} (hu₁ : u₁ ∈ R) (hu₂ : u₂ ∈ R) (hv₁ : v₁ ∉ R)
    {M : Finset (V → Option W)} {c_max : ℕ}
    (h_adj : ∀ σ ∈ M, ∃ x₁ x₂ z : W,
      σ u₁ = some x₁ ∧ σ u₂ = some x₂ ∧ σ v₁ = some z ∧
        H.Adj x₁ z ∧ H.Adj x₂ z ∧ #(H.neighborFinset x₁ ∩ H.neighborFinset x₂) ≤ c_max) :
    #(M.image (projMap (insert v₁ R))) ≤ #(M.image (projMap R)) * c_max := by
  let S : (V → Option W) → Finset W := fun τ =>
    match τ u₁, τ u₂ with
    | some x₁, some x₂ =>
      if #(H.neighborFinset x₁ ∩ H.neighborFinset x₂) ≤ c_max then
        H.neighborFinset x₁ ∩ H.neighborFinset x₂
      else ∅
    | _, _ => ∅
  apply card_image_projMap_insert_le hv₁ (S := S)
  · intro τ _
    dsimp only [S]
    rcases hτ₁ : τ u₁ with _ | x₁ <;> rcases hτ₂ : τ u₂ with _ | x₂ <;> try simp
    split_ifs with hc
    · exact hc
    · simp
  · intro σ hσ
    rcases h_adj σ hσ with ⟨x₁, x₂, z, hσ_u₁, hσ_u₂, hσ_v₁, hx₁z, hx₂z, hc⟩
    refine ⟨z, ?_, hσ_v₁⟩
    have h_proj_u₁ : projMap R σ u₁ = some x₁ := by
      simp only [projMap, if_pos hu₁, hσ_u₁]
    have h_proj_u₂ : projMap R σ u₂ = some x₂ := by
      simp only [projMap, if_pos hu₂, hσ_u₂]
    dsimp only [S]
    rw [h_proj_u₁, h_proj_u₂]
    dsimp only
    rw [if_pos hc, mem_inter, mem_neighborFinset, mem_neighborFinset]
    exact ⟨hx₁z, hx₂z⟩

/-- Multi-step degree-constrained projection upper bound: if `R_roots ⊆ R₀`, every proper cut
`(R', R₀ \ R')` with `R_roots ⊆ R' ⊂ R₀` has an edge `(u₁, v₁)` of `G` with `u₁ ∈ R'` and
`v₁ ∈ R₀ \ R'`, and every `σ ∈ M` is a degree-bounded homomorphism on `R₀` (mapping vertices in `R₀`
to vertices of `H` with degree `≤ D_max` and preserving adjacency on `R₀`), then
`#(M.image (projMap R₀)) ≤ #(M.image (projMap R_roots)) * D_max ^ #(R₀ \ R_roots)`. -/
lemma card_image_projMap_le_of_cut_adj {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    {R_roots R₀ : Finset V} (h_sub : R_roots ⊆ R₀)
    (h_cut : ∀ R' : Finset V, R_roots ⊆ R' → R' ⊂ R₀ → ∃ u₁ ∈ R', ∃ v₁ ∈ R₀ \ R', G.Adj u₁ v₁)
    {M : Finset (V → Option W)} {D_max : ℕ}
    (h_hom : ∀ σ ∈ M, ∀ u₁ ∈ R₀, ∀ v₁ ∈ R₀, G.Adj u₁ v₁ →
      ∃ x z : W, σ u₁ = some x ∧ σ v₁ = some z ∧ H.Adj x z ∧ H.degree x ≤ D_max) :
    #(M.image (projMap R₀)) ≤ #(M.image (projMap R_roots)) * D_max ^ #(R₀ \ R_roots) := by
  suffices h_ind : ∀ k : ℕ, ∀ R' : Finset V, R_roots ⊆ R' → R' ⊆ R₀ → #(R₀ \ R') = k →
      #(M.image (projMap R₀)) ≤ #(M.image (projMap R')) * D_max ^ k by
    exact h_ind #(R₀ \ R_roots) R_roots Subset.rfl h_sub rfl
  intro k
  induction k with
  | zero =>
    intro R' _ hR'_sub hk
    have hR'_eq : R' = R₀ := Subset.antisymm hR'_sub (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk))
    rw [hR'_eq, pow_zero, mul_one]
  | succ n ih =>
    intro R' hR_roots_R' hR'_sub hk
    have hR'_ssub : R' ⊂ R₀ := Finset.ssubset_iff_subset_ne.mpr ⟨hR'_sub, fun h_eq => by
      simp [h_eq] at hk⟩
    rcases h_cut R' hR_roots_R' hR'_ssub with ⟨u₁, hu₁_R', v₁, hv₁_sdiff, hadj⟩
    rcases Finset.mem_sdiff.mp hv₁_sdiff with ⟨hv₁_R₀, hv₁_notMem⟩
    have hu₁_R₀ : u₁ ∈ R₀ := hR'_sub hu₁_R'
    have h_step : #(M.image (projMap (insert v₁ R'))) ≤ #(M.image (projMap R')) * D_max := by
      apply card_image_projMap_insert_of_adj_le (H := H) hu₁_R' hv₁_notMem
      intro σ hσ
      exact h_hom σ hσ u₁ hu₁_R₀ v₁ hv₁_R₀ hadj
    have h_ins_sub : insert v₁ R' ⊆ R₀ := insert_subset hv₁_R₀ hR'_sub
    have h_sdiff_eq : R₀ \ R' = insert v₁ (R₀ \ insert v₁ R') := by
      ext v
      simp only [Finset.mem_sdiff, mem_insert]
      by_cases hv : v = v₁
      · subst hv
        exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hv₁_R₀, hv₁_notMem⟩⟩
      · simp [hv]
    have hv₁_not_sdiff : v₁ ∉ R₀ \ insert v₁ R' := by simp
    have h_card_sdiff : #(R₀ \ insert v₁ R') = n := by
      have h_c := congrArg card h_sdiff_eq
      rw [card_insert_of_notMem hv₁_not_sdiff] at h_c
      omega
    have h_ih := ih (insert v₁ R') (Subset.trans hR_roots_R' (subset_insert v₁ R')) h_ins_sub h_card_sdiff
    calc #(M.image (projMap R₀))
      _ ≤ #(M.image (projMap (insert v₁ R'))) * D_max ^ n := h_ih
      _ ≤ (#(M.image (projMap R')) * D_max) * D_max ^ n := Nat.mul_le_mul_right _ h_step
      _ = #(M.image (projMap R')) * D_max ^ (n + 1) := by rw [mul_assoc, ← pow_succ']

/-- Degree-constrained upper bound on `#(minimalAmpleSet I k R₀ R₁)`: if `R_roots ⊆ R₀ ⊆ R₁`,
every proper cut `(R', R₀ \ R')` with `R_roots ⊆ R' ⊂ R₀` has an edge of `G`, and every `φ ∈ I`
is a degree-bounded homomorphism on `R₀` (`H.degree (φ u) ≤ D_max` for `u ∈ R₀`), then
`#(minimalAmpleSet I k R₀ R₁) ≤ (Fintype.card W) ^ #R_roots * D_max ^ #(R₀ \ R_roots) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_minimalAmpleSet_le_of_cut_adj {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (I : Finset (V → W)) (k : ℕ) {R_roots R₀ R₁ : Finset V}
    (h_roots : R_roots ⊆ R₀) (hR : R₀ ⊆ R₁)
    (h_cut : ∀ R' : Finset V, R_roots ⊆ R' → R' ⊂ R₀ → ∃ u₁ ∈ R', ∃ v₁ ∈ R₀ \ R', G.Adj u₁ v₁)
    {D_max : ℕ}
    (hI_hom : ∀ φ ∈ I, ∀ u₁ ∈ R₀, ∀ v₁ ∈ R₀, G.Adj u₁ v₁ → H.Adj (φ u₁) (φ v₁))
    (hI_deg : ∀ φ ∈ I, ∀ u ∈ R₀, H.degree (φ u) ≤ D_max) :
    #(minimalAmpleSet I k R₀ R₁) ≤
      (Fintype.card W) ^ #R_roots * D_max ^ #(R₀ \ R_roots) *
        (Fintype.card V * k + 1) ^ Fintype.card V := by
  let M := minimalAmpleSet I k R₀ R₁
  have h_some : ∀ v ∈ R_roots, ∀ σ ∈ M, ∃ z : W, σ v = some z := by
    intro v hv σ hσ
    have h_in_im := (mem_ampleSet_iff.mp (mem_filter.mp hσ).1).1
    rcases mem_image.mp h_in_im with ⟨φ, _, rfl⟩
    refine ⟨φ v, ?_⟩
    simp only [resMap, if_pos (hR (h_roots hv))]
  have h_hom_M : ∀ σ ∈ M, ∀ u₁ ∈ R₀, ∀ v₁ ∈ R₀, G.Adj u₁ v₁ →
      ∃ x z : W, σ u₁ = some x ∧ σ v₁ = some z ∧ H.Adj x z ∧ H.degree x ≤ D_max := by
    intro σ hσ u₁ hu₁ v₁ hv₁ hadj
    have h_in_im := (mem_ampleSet_iff.mp (mem_filter.mp hσ).1).1
    rcases mem_image.mp h_in_im with ⟨φ, hφ_I, rfl⟩
    refine ⟨φ u₁, φ v₁, ?_, ?_, hI_hom φ hφ_I u₁ hu₁ v₁ hv₁ hadj, hI_deg φ hφ_I u₁ hu₁⟩
    · simp only [resMap, if_pos (hR hu₁)]
    · simp only [resMap, if_pos (hR hv₁)]
  have h1 := card_le_mul_card_image_projMap hR Subset.rfl (I := I) (k := k)
  have h2 := card_image_projMap_le_of_cut_adj h_roots h_cut h_hom_M
  have h3 := card_image_projMap_le_pow_card R_roots h_some
  calc #M
    _ ≤ #(M.image (projMap R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V := h1
    _ ≤ (#(M.image (projMap R_roots)) * D_max ^ #(R₀ \ R_roots)) *
          (Fintype.card V * k + 1) ^ Fintype.card V := Nat.mul_le_mul_right _ h2
    _ ≤ ((Fintype.card W) ^ #R_roots * D_max ^ #(R₀ \ R_roots)) *
          (Fintype.card V * k + 1) ^ Fintype.card V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)

/-- Pinned-root degree-constrained upper bound on `#(minimalAmpleSet I k R₀ R₁)`: if `r₀ ∈ R₀ ⊆ R₁`,
every proper cut `(R', R₀ \ R')` with `r₀ ∈ R' ⊂ R₀` has an edge of `G`, every `φ ∈ I` maps `r₀`
into `U : Finset W`, and every `φ ∈ I` is a degree-bounded homomorphism on `R₀`, then
`#(minimalAmpleSet I k R₀ R₁) ≤ #U * D_max ^ #(R₀.erase r₀) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_minimalAmpleSet_le_of_root_mem_cut_adj {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel H.Adj] (I : Finset (V → W)) (k : ℕ) {r₀ : V} {R₀ R₁ : Finset V}
    (hr₀ : r₀ ∈ R₀) (hR : R₀ ⊆ R₁)
    (h_cut : ∀ R' : Finset V, {r₀} ⊆ R' → R' ⊂ R₀ → ∃ u₁ ∈ R', ∃ v₁ ∈ R₀ \ R', G.Adj u₁ v₁)
    {U : Finset W} {D_max : ℕ}
    (hI_root : ∀ φ ∈ I, φ r₀ ∈ U)
    (hI_hom : ∀ φ ∈ I, ∀ u₁ ∈ R₀, ∀ v₁ ∈ R₀, G.Adj u₁ v₁ → H.Adj (φ u₁) (φ v₁))
    (hI_deg : ∀ φ ∈ I, ∀ u ∈ R₀, H.degree (φ u) ≤ D_max) :
    #(minimalAmpleSet I k R₀ R₁) ≤
      #U * D_max ^ #(R₀.erase r₀) * (Fintype.card V * k + 1) ^ Fintype.card V := by
  let M := minimalAmpleSet I k R₀ R₁
  have h_roots : ({r₀} : Finset V) ⊆ R₀ := singleton_subset_iff.mpr hr₀
  have h_hom_M : ∀ σ ∈ M, ∀ u₁ ∈ R₀, ∀ v₁ ∈ R₀, G.Adj u₁ v₁ →
      ∃ x z : W, σ u₁ = some x ∧ σ v₁ = some z ∧ H.Adj x z ∧ H.degree x ≤ D_max := by
    intro σ hσ u₁ hu₁ v₁ hv₁ hadj
    have h_in_im := (mem_ampleSet_iff.mp (mem_filter.mp hσ).1).1
    rcases mem_image.mp h_in_im with ⟨φ, hφ_I, rfl⟩
    refine ⟨φ u₁, φ v₁, ?_, ?_, hI_hom φ hφ_I u₁ hu₁ v₁ hv₁ hadj, hI_deg φ hφ_I u₁ hu₁⟩
    · simp only [resMap, if_pos (hR hu₁)]
    · simp only [resMap, if_pos (hR hv₁)]
  have h_root_M : #(M.image (projMap {r₀})) ≤ #U := by
    have h_empty : #(M.image (projMap ∅)) ≤ 1 := by
      simpa using card_image_projMap_le_pow_card (∅ : Finset V) (M := M) (by simp)
    have h_ins := card_image_projMap_insert_of_mem_le (R := ∅) (v₁ := r₀) (notMem_empty r₀)
      (M := M) (U := U) (by
        intro σ hσ
        have h_in_im := (mem_ampleSet_iff.mp (mem_filter.mp hσ).1).1
        rcases mem_image.mp h_in_im with ⟨φ, hφ_I, rfl⟩
        refine ⟨φ r₀, hI_root φ hφ_I, ?_⟩
        simp only [resMap, if_pos (hR hr₀)])
    simpa using le_trans h_ins (Nat.mul_le_mul_right (#U) h_empty)
  have h1 := card_le_mul_card_image_projMap hR Subset.rfl (I := I) (k := k)
  have h2 := card_image_projMap_le_of_cut_adj h_roots h_cut h_hom_M
  have h_sdiff_eq : R₀ \ {r₀} = R₀.erase r₀ := sdiff_singleton_eq_erase r₀ R₀
  rw [h_sdiff_eq] at h2
  calc #M
    _ ≤ #(M.image (projMap R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V := h1
    _ ≤ (#(M.image (projMap {r₀})) * D_max ^ #(R₀.erase r₀)) *
          (Fintype.card V * k + 1) ^ Fintype.card V := Nat.mul_le_mul_right _ h2
    _ ≤ (#U * D_max ^ #(R₀.erase r₀)) * (Fintype.card V * k + 1) ^ Fintype.card V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_root_M)

/-- Every element `σ ∈ minimalAmpleSet I k R₀ R₁` is invariant under `projMap R₁`, so any subset
`M ⊆ minimalAmpleSet I k R₀ R₁` satisfies `M.image (projMap R₁) = M`. -/
lemma image_projMap_self_of_subset_minimalAmpleSet {I : Finset (V → W)} {k : ℕ}
    {R₀ R₁ : Finset V} {M : Finset (V → Option W)} (hM : M ⊆ minimalAmpleSet I k R₀ R₁) :
    M.image (projMap R₁) = M := by
  ext σ
  simp only [mem_image]
  constructor
  · rintro ⟨σ', hσ', rfl⟩
    have h_in_im := (mem_ampleSet_iff.mp (mem_filter.mp (hM hσ')).1).1
    rcases mem_image.mp h_in_im with ⟨φ, _, hφ_eq⟩
    rw [← hφ_eq, projMap_resMap Subset.rfl φ]
    exact hφ_eq ▸ hσ'
  · intro hσ
    refine ⟨σ, hσ, ?_⟩
    have h_in_im := (mem_ampleSet_iff.mp (mem_filter.mp (hM hσ)).1).1
    rcases mem_image.mp h_in_im with ⟨φ, _, hφ_eq⟩
    rw [← hφ_eq, projMap_resMap Subset.rfl φ]

/-- Direct upper bound on `#M` for any `M ⊆ minimalAmpleSet I k R₀ R₁` via spanning cuts of `R₁`:
if `R_roots ⊆ R₁`, every proper cut `(R', R₁ \ R')` with `R_roots ⊆ R' ⊂ R₁` has an edge of `G`,
and every `φ ∈ I` is a degree-bounded homomorphism on `R₁`, then
`#M ≤ #(M.image (projMap R_roots)) * D_max ^ #(R₁ \ R_roots)`. -/
lemma card_subset_minimalAmpleSet_le_of_cut_adj_right {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel H.Adj] {I : Finset (V → W)} {k : ℕ} {R_roots R₀ R₁ : Finset V}
    (h_roots : R_roots ⊆ R₁)
    (h_cut : ∀ R' : Finset V, R_roots ⊆ R' → R' ⊂ R₁ → ∃ u₁ ∈ R', ∃ v₁ ∈ R₁ \ R', G.Adj u₁ v₁)
    {M : Finset (V → Option W)} (hM : M ⊆ minimalAmpleSet I k R₀ R₁)
    {D_max : ℕ}
    (hI_hom : ∀ φ ∈ I, ∀ u₁ ∈ R₁, ∀ v₁ ∈ R₁, G.Adj u₁ v₁ → H.Adj (φ u₁) (φ v₁))
    (hI_deg : ∀ φ ∈ I, ∀ u ∈ R₁, H.degree (φ u) ≤ D_max) :
    #M ≤ #(M.image (projMap R_roots)) * D_max ^ #(R₁ \ R_roots) := by
  have h_hom_M : ∀ σ ∈ M, ∀ u₁ ∈ R₁, ∀ v₁ ∈ R₁, G.Adj u₁ v₁ →
      ∃ x z : W, σ u₁ = some x ∧ σ v₁ = some z ∧ H.Adj x z ∧ H.degree x ≤ D_max := by
    intro σ hσ u₁ hu₁ v₁ hv₁ hadj
    have h_in_im := (mem_ampleSet_iff.mp (mem_filter.mp (hM hσ)).1).1
    rcases mem_image.mp h_in_im with ⟨φ, hφ_I, rfl⟩
    refine ⟨φ u₁, φ v₁, ?_, ?_, hI_hom φ hφ_I u₁ hu₁ v₁ hv₁ hadj, hI_deg φ hφ_I u₁ hu₁⟩
    · simp only [resMap, if_pos hu₁]
    · simp only [resMap, if_pos hv₁]
  have h_step := card_image_projMap_le_of_cut_adj h_roots h_cut h_hom_M
  rwa [image_projMap_self_of_subset_minimalAmpleSet hM] at h_step

/-- Candidate connector set for a separator vertex `s` toward a side `A : Finset V` under a map
`φ : V → W` avoiding an obstacle set `E : Finset W`: vertices `x ∈ W \ E` adjacent in `H` to `φ a`
for all neighbors `a ∈ G.neighborFinset s ∩ A`. -/
def sepCandSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (A : Finset V) (E : Finset W) (s : V) (φ : V → W) : Finset W :=
  {x : W | x ∉ E ∧ ∀ a ∈ G.neighborFinset s ∩ A, H.Adj x (φ a)}

/-- Universal Independent-Separator SDR Theorem: if `V = A ∪ S ∪ B` is a partition of `V` into
pairwise disjoint sets such that `S` is a nonempty independent set in `G` separating `A` from `B`
(`∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b`), `H` is `G`-free, `φ_A` is an injective homomorphism of `G[A]`
into `H`, `φ_B` is an injective homomorphism of `G[B]` into `H`, and `A.image φ_A` is disjoint
from `B.image φ_B`, then there exists `s ∈ S` such that
`#(sepCandSet G H A (A.image φ_A) s φ_A ∩ sepCandSet G H B (B.image φ_B) s φ_B) < #S`. -/
lemma exists_mem_separator_card_inter_sepCandSet_lt
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {A S B : Finset V} (hS_nonempty : S.Nonempty)
    (h_union : A ∪ S ∪ B = univ)
    (hAS : Disjoint A S) (hAB : Disjoint A B) (hSB : Disjoint S B)
    (hS_indep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ¬ G.Adj s₁ s₂)
    (hAB_cut : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {φ_A φ_B : V → W}
    (hA_inj : Set.InjOn φ_A A)
    (hA_hom : ∀ a₁ ∈ A, ∀ a₂ ∈ A, G.Adj a₁ a₂ → H.Adj (φ_A a₁) (φ_A a₂))
    (hB_inj : Set.InjOn φ_B B)
    (hB_hom : ∀ b₁ ∈ B, ∀ b₂ ∈ B, G.Adj b₁ b₂ → H.Adj (φ_B b₁) (φ_B b₂))
    (h_disj_im : Disjoint (A.image φ_A) (B.image φ_B)) :
    ∃ s ∈ S,
      #(sepCandSet G H A (A.image φ_A) s φ_A ∩ sepCandSet G H B (B.image φ_B) s φ_B) < #S := by
  have : Nonempty W := ⟨φ_A hS_nonempty.choose⟩
  by_contra! h_all
  rcases exists_injOn_of_card_le S
    (fun s => sepCandSet G H A (A.image φ_A) s φ_A ∩ sepCandSet G H B (B.image φ_B) s φ_B)
    h_all with ⟨g, hg_inj, hg_mem⟩
  let φ : V → W := fun v => if v ∈ A then φ_A v else if v ∈ S then g v else φ_B v
  have h_part : ∀ v : V, v ∈ A ∨ v ∈ S ∨ v ∈ B := by
    intro v
    have hv : v ∈ A ∪ S ∪ B := h_union.symm ▸ mem_univ v
    rcases mem_union.mp hv with hvAS | hvB
    · rcases mem_union.mp hvAS with hvA | hvS
      · exact Or.inl hvA
      · exact Or.inr (Or.inl hvS)
    · exact Or.inr (Or.inr hvB)
  have hφ_A : ∀ v ∈ A, φ v = φ_A v := fun v hv => by simp [φ, if_pos hv]
  have hφ_S : ∀ v ∈ S, φ v = g v := fun v hv => by
    have hvA : v ∉ A := Finset.disjoint_right.mp hAS hv
    simp [φ, if_neg hvA, if_pos hv]
  have hφ_B : ∀ v ∈ B, φ v = φ_B v := fun v hv => by
    have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
    have hvS : v ∉ S := Finset.disjoint_right.mp hSB hv
    simp [φ, if_neg hvA, if_neg hvS]
  have hg_not_A : ∀ s ∈ S, g s ∉ A.image φ_A := by
    intro s hs
    have h_in := (mem_inter.mp (hg_mem s hs)).1
    rw [sepCandSet, mem_filter] at h_in
    exact h_in.2.1
  have hg_not_B : ∀ s ∈ S, g s ∉ B.image φ_B := by
    intro s hs
    have h_in := (mem_inter.mp (hg_mem s hs)).2
    rw [sepCandSet, mem_filter] at h_in
    exact h_in.2.1
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    rcases h_part u with huA | huS | huB <;> rcases h_part v with hvA | hvS | hvB
    · rw [hφ_A u huA, hφ_A v hvA] at huv
      exact hA_inj huA hvA huv
    · rw [hφ_A u huA, hφ_S v hvS] at huv
      exact absurd (huv ▸ mem_image_of_mem φ_A huA) (hg_not_A v hvS)
    · rw [hφ_A u huA, hφ_B v hvB] at huv
      exact absurd (huv ▸ mem_image_of_mem φ_A huA)
        (Finset.disjoint_right.mp h_disj_im (mem_image_of_mem φ_B hvB))
    · rw [hφ_S u huS, hφ_A v hvA] at huv
      exact absurd (huv.symm ▸ mem_image_of_mem φ_A hvA) (hg_not_A u huS)
    · rw [hφ_S u huS, hφ_S v hvS] at huv
      exact hg_inj u huS v hvS huv
    · rw [hφ_S u huS, hφ_B v hvB] at huv
      exact absurd (huv ▸ mem_image_of_mem φ_B hvB) (hg_not_B u huS)
    · rw [hφ_B u huB, hφ_A v hvA] at huv
      exact absurd (huv.symm ▸ mem_image_of_mem φ_A hvA)
        (Finset.disjoint_right.mp h_disj_im (mem_image_of_mem φ_B huB))
    · rw [hφ_B u huB, hφ_S v hvS] at huv
      exact absurd (huv.symm ▸ mem_image_of_mem φ_B huB) (hg_not_B v hvS)
    · rw [hφ_B u huB, hφ_B v hvB] at huv
      exact hB_inj huB hvB huv
  have hφ_hom : ∀ {u v : V}, G.Adj u v → H.Adj (φ u) (φ v) := by
    intro u v huv
    rcases h_part u with huA | huS | huB <;> rcases h_part v with hvA | hvS | hvB
    · rw [hφ_A u huA, hφ_A v hvA]
      exact hA_hom u huA v hvA huv
    · rw [hφ_A u huA, hφ_S v hvS]
      have h_in := (mem_inter.mp (hg_mem v hvS)).1
      rw [sepCandSet, mem_filter] at h_in
      exact (h_in.2.2 u (mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huA⟩)).symm
    · exact absurd huv (hAB_cut u huA v hvB)
    · rw [hφ_S u huS, hφ_A v hvA]
      have h_in := (mem_inter.mp (hg_mem u huS)).1
      rw [sepCandSet, mem_filter] at h_in
      exact h_in.2.2 v (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvA⟩)
    · exact absurd huv (hS_indep u huS v hvS)
    · rw [hφ_S u huS, hφ_B v hvB]
      have h_in := (mem_inter.mp (hg_mem u huS)).2
      rw [sepCandSet, mem_filter] at h_in
      exact h_in.2.2 v (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvB⟩)
    · exact absurd huv.symm (hAB_cut v hvA u huB)
    · rw [hφ_B u huB, hφ_S v hvS]
      have h_in := (mem_inter.mp (hg_mem v hvS)).2
      rw [sepCandSet, mem_filter] at h_in
      exact (h_in.2.2 u (mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huB⟩)).symm
    · rw [hφ_B u huB, hφ_B v hvB]
      exact hB_hom u huB v hvB huv
  exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩

/-- Missing-Vertex Shift Theorem: under the hypotheses of `deformCopyMap_mem_copyFunSet`, the deformed
map `deformCopyMap u₀ w₀ y x ψ` also belongs to `copyFunSet G w₀ H` (shifting the missing vertex of `G`
along the edge `(u₀, w₀)` from `u₀` to `w₀`). -/
lemma deformCopyMap_mem_copyFunSet_right
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {y : W} (hy : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ)
    (hy_adj : ∀ w ∈ (G.neighborFinset u₀).erase w₀, H.Adj y (ψ w))
    {x : W} (hx : x ∈ candSet G H u₀ w₀ ψ \ ((G.neighborFinset u₀).erase w₀).image ψ)
    (hxy : x ≠ y) :
    deformCopyMap u₀ w₀ y x ψ ∈ copyFunSet G w₀ H := by
  rcases deformCopyMap_mem_copyFunSet hw₀ hψ hy hy_adj hx hxy with
    ⟨hφ_mem₀, hφ_u₀, _, hφ_N⟩
  rcases mem_copyFunSet_iff.mp hφ_mem₀ with ⟨hφ_inj, hφ_hom₀⟩
  rw [mem_copyFunSet_iff]
  refine ⟨hφ_inj, fun a b hab => ?_⟩
  rcases deleteIncidenceSet_adj.mp hab with ⟨hab_G, ha_w₀, hb_w₀⟩
  by_cases ha_u₀ : a = u₀
  · subst ha_u₀
    have hb_er : b ∈ (G.neighborFinset a).erase w₀ :=
      mem_erase.mpr ⟨hb_w₀, (G.mem_neighborFinset a b).mpr hab_G⟩
    rw [hφ_u₀]
    exact (hφ_N b hb_er).2
  · by_cases hb_u₀ : b = u₀
    · subst hb_u₀
      have ha_er : a ∈ (G.neighborFinset b).erase w₀ :=
        mem_erase.mpr ⟨ha_w₀, (G.mem_neighborFinset b a).mpr hab_G.symm⟩
      rw [hφ_u₀]
      exact (hφ_N a ha_er).2.symm
    · exact hφ_hom₀ a b (deleteIncidenceSet_adj.mpr ⟨hab_G, ha_u₀, hb_u₀⟩)

/-- Greedy SDR Hole-Shifting Theorem: in any bipartite graph `G` and simple graph `H`, if
`w₀ ∈ G.neighborFinset u₀`, `ψ ∈ copyFunSet G u₀ H`, and `y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ`
(`y ≠ ψ w₀`) has at least `G.degree u₀` neighbors in `candSet G H u₀ w ψ` for every
`w ∈ (G.neighborFinset u₀).erase w₀`, then there exists `φ ∈ copyFunSet G w₀ H` (shifting the
missing vertex of `G` from `u₀` to `w₀`) such that `φ u₀ = y` and `φ` agrees with `ψ` on
`insert w₀ (univ.erase u₀ \ G.neighborFinset u₀)`. -/
lemma exists_copyFunSet_neighbor_of_forall_erase_le
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {y : W} (hy : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ)
    (hy_ne : y ≠ ψ w₀)
    (h_ample : ∀ w ∈ (G.neighborFinset u₀).erase w₀,
      G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ)) :
    ∃ φ ∈ copyFunSet G w₀ H,
      φ u₀ = y ∧
      ∀ v ∈ insert w₀ (univ.erase u₀ \ G.neighborFinset u₀), φ v = ψ v := by
  have : Nonempty W := ⟨y⟩
  let S' : Finset V := (G.neighborFinset u₀).erase w₀
  let R' : Finset V := univ.erase u₀ \ G.neighborFinset u₀
  let F : V → Finset W := fun w => (H.neighborFinset y ∩ candSet G H u₀ w ψ).erase (ψ w₀)
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  have hS'_card : #S' = G.degree u₀ - 1 := by
    rw [card_erase_of_mem hw₀, card_neighborFinset_eq_degree]
  have hF_card : ∀ w ∈ S', #S' ≤ #(F w) := by
    intro w hw
    have h1 := h_ample w hw
    have h2 : #(H.neighborFinset y ∩ candSet G H u₀ w ψ) - 1 ≤ #(F w) := by
      dsimp only [F]
      by_cases h_mem : ψ w₀ ∈ H.neighborFinset y ∩ candSet G H u₀ w ψ
      · rw [card_erase_of_mem h_mem]
      · rw [erase_eq_of_notMem h_mem]
        omega
    omega
  rcases exists_injOn_of_card_le S' F hF_card with ⟨g, hg_inj, hg_mem⟩
  let φ : V → W := fun v =>
    if v = u₀ then y
    else if v ∈ S' then g v
    else ψ v
  have hφ_u₀ : φ u₀ = y := by simp [φ]
  have hφ_S' : ∀ w ∈ S', φ w = g w := by
    intro w hw
    have hw_u₀ : w ∈ G.neighborFinset u₀ := mem_of_mem_erase hw
    have hw_ne : w ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w).mp hw_u₀)).symm
    dsimp [φ]
    rw [if_neg hw_ne, if_pos hw]
  have hφ_other : ∀ v : V, v ≠ u₀ → v ∉ S' → φ v = ψ v := by
    intro v hv₀ hvS'
    dsimp [φ]
    rw [if_neg hv₀, if_neg hvS']
  have hw₀_ne_u₀ : w₀ ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w₀).mp hw₀)).symm
  have hw₀_not_S' : w₀ ∉ S' := notMem_erase w₀ _
  have hφ_w₀ : φ w₀ = ψ w₀ := hφ_other w₀ hw₀_ne_u₀ hw₀_not_S'
  have h_mem_R' : ∀ v : V, v ≠ u₀ → v ≠ w₀ → v ∉ S' → v ∈ R' := by
    intro v hv₀ hvw₀ hvS'
    have hv_not_N : v ∉ G.neighborFinset u₀ := by
      intro hvN
      exact hvS' (mem_erase.mpr ⟨hvw₀, hvN⟩)
    exact Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv₀, mem_univ v⟩, hv_not_N⟩
  have hg_ne_w₀ : ∀ w ∈ S', g w ≠ ψ w₀ := fun w hw => (mem_erase.mp (hg_mem w hw)).1
  have hg_Ny : ∀ w ∈ S', H.Adj y (g w) := by
    intro w hw
    exact (H.mem_neighborFinset y (g w)).mp (mem_inter.mp (mem_erase.mp (hg_mem w hw)).2).1
  have hg_ne_y : ∀ w ∈ S', g w ≠ y := fun w hw h_eq =>
    H.loopless.irrefl y (h_eq ▸ hg_Ny w hw)
  have hg_not_R' : ∀ w ∈ S', g w ∉ R'.image ψ := by
    intro w hw
    have h_cand := (mem_inter.mp (mem_erase.mp (hg_mem w hw)).2).2
    rw [candSet, mem_filter] at h_cand
    exact h_cand.2.1
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_cases ha₀ : a = u₀
    · subst ha₀
      rw [hφ_u₀] at hab
      by_cases hb₀ : b = a
      · exact hb₀.symm
      · by_cases hbS' : b ∈ S'
        · rw [hφ_S' b hbS'] at hab
          exact absurd hab.symm (hg_ne_y b hbS')
        · rw [hφ_other b hb₀ hbS'] at hab
          by_cases hbw₀ : b = w₀
          · subst hbw₀
            exact absurd hab hy_ne
          · exact absurd (hab ▸ mem_image_of_mem ψ (h_mem_R' b hb₀ hbw₀ hbS')) hy
    · by_cases hb₀ : b = u₀
      · subst hb₀
        rw [hφ_u₀] at hab
        by_cases haS' : a ∈ S'
        · rw [hφ_S' a haS'] at hab
          exact absurd hab (hg_ne_y a haS')
        · rw [hφ_other a ha₀ haS'] at hab
          by_cases haw₀ : a = w₀
          · subst haw₀
            exact absurd hab.symm hy_ne
          · exact absurd (hab.symm ▸ mem_image_of_mem ψ (h_mem_R' a ha₀ haw₀ haS')) hy
      · by_cases haS' : a ∈ S'
        · rw [hφ_S' a haS'] at hab
          by_cases hbS' : b ∈ S'
          · rw [hφ_S' b hbS'] at hab
            exact hg_inj a haS' b hbS' hab
          · rw [hφ_other b hb₀ hbS'] at hab
            by_cases hbw₀ : b = w₀
            · subst hbw₀
              exact absurd hab (hg_ne_w₀ a haS')
            · exact absurd (hab ▸ mem_image_of_mem ψ (h_mem_R' b hb₀ hbw₀ hbS')) (hg_not_R' a haS')
        · rw [hφ_other a ha₀ haS'] at hab
          by_cases hbS' : b ∈ S'
          · rw [hφ_S' b hbS'] at hab
            by_cases haw₀ : a = w₀
            · subst haw₀
              exact absurd hab.symm (hg_ne_w₀ b hbS')
            · exact absurd (hab.symm ▸ mem_image_of_mem ψ (h_mem_R' a ha₀ haw₀ haS')) (hg_not_R' b hbS')
          · rw [hφ_other b hb₀ hbS'] at hab
            exact hψ_inj hab
  have hφ_hom : ∀ a b : V, (G.deleteIncidenceSet w₀).Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab
    rcases deleteIncidenceSet_adj.mp hab with ⟨hab_G, haw₀, hbw₀⟩
    by_cases ha₀ : a = u₀
    · subst ha₀
      have hbS' : b ∈ S' := mem_erase.mpr ⟨hbw₀, (G.mem_neighborFinset a b).mpr hab_G⟩
      rw [hφ_u₀, hφ_S' b hbS']
      exact hg_Ny b hbS'
    · by_cases hb₀ : b = u₀
      · subst hb₀
        have haS' : a ∈ S' := mem_erase.mpr ⟨haw₀, (G.mem_neighborFinset b a).mpr hab_G.symm⟩
        rw [hφ_S' a haS', hφ_u₀]
        exact (hg_Ny a haS').symm
      · by_cases haS' : a ∈ S'
        · have haN : a ∈ G.neighborFinset u₀ := mem_of_mem_erase haS'
          have hb_er : b ∈ (G.neighborFinset a).erase u₀ :=
            mem_erase.mpr ⟨hb₀, (G.mem_neighborFinset a b).mpr hab_G⟩
          have hb_R' : b ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip haN hb_er
          have hb_not_S' : b ∉ S' := by
            intro hb_in
            exact (Finset.mem_sdiff.mp hb_R').2 (mem_of_mem_erase hb_in)
          rw [hφ_S' a haS', hφ_other b hb₀ hb_not_S']
          have h_cand := (mem_inter.mp (mem_erase.mp (hg_mem a haS')).2).2
          rw [candSet, mem_filter] at h_cand
          exact h_cand.2.2 b hb_er
        · by_cases hbS' : b ∈ S'
          · have hbN : b ∈ G.neighborFinset u₀ := mem_of_mem_erase hbS'
            have ha_er : a ∈ (G.neighborFinset b).erase u₀ :=
              mem_erase.mpr ⟨ha₀, (G.mem_neighborFinset b a).mpr hab_G.symm⟩
            have ha_R' : a ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip hbN ha_er
            rw [hφ_other a ha₀ haS', hφ_S' b hbS']
            have h_cand := (mem_inter.mp (mem_erase.mp (hg_mem b hbS')).2).2
            rw [candSet, mem_filter] at h_cand
            exact (h_cand.2.2 a ha_er).symm
          · rw [hφ_other a ha₀ haS', hφ_other b hb₀ hbS']
            exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hab_G, ha₀, hb₀⟩)
  refine ⟨φ, mem_copyFunSet_iff.mpr ⟨hφ_inj, hφ_hom⟩, hφ_u₀, ?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl | hvR'
  · exact hφ_w₀
  · rcases Finset.mem_sdiff.mp hvR' with ⟨hv_er, hv_not_N⟩
    have hv₀ : v ≠ u₀ := (mem_erase.mp hv_er).1
    have hv_not_S' : v ∉ S' := fun h => hv_not_N (mem_of_mem_erase h)
    exact hφ_other v hv₀ hv_not_S'

/-- Direct (Non-Rewired) Twin-Copy Lemma inside `H.neighborFinset x₁`: for any `x₁ : Fin m` and any
subset `S ⊆ H.neighborFinset x₁` satisfying `extremalNumber (m + 1) G < #H.edgeFinset + #S`, there
exist two distinct non-adjacent vertices `u₀, u₁ : V` of `G` with `G.degree u₀ ≠ 0` and an embedding
`ψ ∈ copyFunSet G u₀ H` such that `ψ u₁ = x₁`, `ψ` maps `G.neighborFinset u₀` into `S`, and `ψ` maps
`G.neighborFinset u₁` into `H.neighborFinset x₁`. -/
lemma exists_twin_copy_of_lt_add_card_subset_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    {x₁ : Fin m} {S : Finset (Fin m)} (hS_sub : S ⊆ H.neighborFinset x₁)
    (hS_lt : extremalNumber (m + 1) G < #H.edgeFinset + #S) :
    ∃ u₀ u₁ : V, u₀ ≠ u₁ ∧ ¬ G.Adj u₀ u₁ ∧ G.degree u₀ ≠ 0 ∧
      ∃ ψ ∈ copyFunSet G u₀ H,
        ψ u₁ = x₁ ∧
        (∀ w ∈ G.neighborFinset u₀, ψ w ∈ S) ∧
        (∀ w ∈ G.neighborFinset u₁, ψ w ∈ H.neighborFinset x₁) := by
  have hx₁_notMem : x₁ ∉ S := by
    intro h_in
    exact H.loopless.irrefl x₁ ((H.mem_neighborFinset x₁ x₁).mp (hS_sub h_in))
  rcases exists_copy_deleteIncidenceSet_of_lt_add_card_of_card_le hm hH_free hS_lt with
    ⟨u₀, hu₀_deg, ψ_copy, hψ_S⟩
  have hx₁_adj : ∀ w ∈ G.neighborFinset u₀, H.Adj x₁ (ψ_copy w) := by
    intro w hw
    exact (H.mem_neighborFinset x₁ (ψ_copy w)).mp (hS_sub (hψ_S w hw))
  have hx₁_im := common_neighbor_mem_image_of_copy_deleteIncidenceSet hH_free ψ_copy hx₁_adj
  rcases mem_image.mp hx₁_im with ⟨u₁, hu₁_er, hu₁_eq⟩
  have hu₁_ne : u₁ ≠ u₀ := (mem_erase.mp hu₁_er).1
  have hu₀_u₁_nadj : ¬ G.Adj u₀ u₁ := by
    intro hadj
    have h_in : ψ_copy u₁ ∈ S := hψ_S u₁ ((G.mem_neighborFinset u₀ u₁).mpr hadj)
    rw [hu₁_eq] at h_in
    exact hx₁_notMem h_in
  have hψ_mem : (ψ_copy : V → Fin m) ∈ copyFunSet G u₀ H :=
    mem_copyFunSet_iff.mpr ⟨ψ_copy.injective, fun a b hab => ψ_copy.toHom.map_rel' hab⟩
  refine ⟨u₀, u₁, hu₁_ne.symm, hu₀_u₁_nadj, hu₀_deg, ψ_copy, hψ_mem, hu₁_eq, hψ_S, ?_⟩
  intro w hw
  have hadj₁ : G.Adj u₁ w := (G.mem_neighborFinset u₁ w).mp hw
  have hw_ne_u₀ : w ≠ u₀ := fun h => hu₀_u₁_nadj (h ▸ hadj₁.symm)
  have h_del_adj : (G.deleteIncidenceSet u₀).Adj u₁ w :=
    deleteIncidenceSet_adj.mpr ⟨hadj₁, hu₁_ne, hw_ne_u₀⟩
  have hH_adj : H.Adj (ψ_copy u₁) (ψ_copy w) := ψ_copy.toHom.map_rel' h_del_adj
  rw [hu₁_eq] at hH_adj
  exact (H.mem_neighborFinset x₁ (ψ_copy w)).mpr hH_adj

/-- If `(G.neighborFinset w).erase u₀ ⊆ {u₁}`, then every vertex in
`H.neighborFinset (ψ u₁) \ (univ.erase u₀ \ G.neighborFinset u₀).image ψ` belongs to
`candSet G H u₀ w ψ`. -/
lemma subset_candSet_of_erase_subset_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ u₁ w : V} (ψ : V → W)
    (hw_sub : (G.neighborFinset w).erase u₀ ⊆ {u₁}) :
    H.neighborFinset (ψ u₁) \ (univ.erase u₀ \ G.neighborFinset u₀).image ψ ⊆
      candSet G H u₀ w ψ := by
  intro x hx
  rcases Finset.mem_sdiff.mp hx with ⟨hx_adj, hx_not_im⟩
  rw [candSet, mem_filter]
  refine ⟨mem_univ x, hx_not_im, fun z hz => ?_⟩
  have hz_eq : z = u₁ := mem_singleton.mp (hw_sub hz)
  subst hz_eq
  exact ((H.mem_neighborFinset (ψ z) x).mp hx_adj).symm

/-- Mixed Greedy SDR Obstruction Theorem: in any bipartite graph `G` and `G`-free graph `H`, let
`ψ ∈ copyFunSet G u₀ H` and `W_ample ⊆ G.neighborFinset u₀`. If a vertex
`y ∉ (univ.erase u₀ \ W_ample).image ψ` satisfies
`G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ)` for all `w ∈ W_ample`, then `y` cannot
be adjacent in `H` to `ψ w` for all remaining neighbors `w ∈ G.neighborFinset u₀ \ W_ample`. -/
lemma not_all_adj_sdiff_of_le_card_inter_candSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ G.neighborFinset u₀)
    {y : W} (hy : y ∉ (univ.erase u₀ \ W_ample).image ψ)
    (hy_ample : ∀ w ∈ W_ample, G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ)) :
    ¬ (∀ w ∈ G.neighborFinset u₀ \ W_ample, H.Adj y (ψ w)) := by
  intro hy_adj_rem
  have : Nonempty W := ⟨y⟩
  let W_rem : Finset V := G.neighborFinset u₀ \ W_ample
  let R' : Finset V := univ.erase u₀ \ G.neighborFinset u₀
  let F : V → Finset W := fun w => (H.neighborFinset y ∩ candSet G H u₀ w ψ) \ W_rem.image ψ
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  have h_card_split : #W_ample + #W_rem = G.degree u₀ := by
    rw [← card_neighborFinset_eq_degree, add_comm]
    exact card_sdiff_add_card_eq_card hW_sub
  have hF_card : ∀ w ∈ W_ample, #W_ample ≤ #(F w) := by
    intro w hw
    have h1 := hy_ample w hw
    have h2 : #(W_rem.image ψ) ≤ #W_rem := card_image_le
    have h3 : #(H.neighborFinset y ∩ candSet G H u₀ w ψ) ≤
        #(F w) + #(W_rem.image ψ) := by
      have h_sub : H.neighborFinset y ∩ candSet G H u₀ w ψ ⊆ F w ∪ W_rem.image ψ := by
        intro z hz
        by_cases hz_in : z ∈ W_rem.image ψ
        · exact mem_union_right _ hz_in
        · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hz_in⟩)
      exact le_trans (card_le_card h_sub) (card_union_le _ _)
    omega
  rcases exists_injOn_of_card_le W_ample F hF_card with ⟨g, hg_inj, hg_mem⟩
  let φ : V → W := fun v =>
    if v = u₀ then y
    else if v ∈ W_ample then g v
    else ψ v
  have hφ_u₀ : φ u₀ = y := by simp [φ]
  have hφ_ample : ∀ w ∈ W_ample, φ w = g w := by
    intro w hw
    have hw_ne : w ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w).mp (hW_sub hw))).symm
    dsimp [φ]
    rw [if_neg hw_ne, if_pos hw]
  have hφ_other : ∀ v : V, v ≠ u₀ → v ∉ W_ample → φ v = ψ v := by
    intro v hv₀ hvW
    dsimp [φ]
    rw [if_neg hv₀, if_neg hvW]
  have hg_Ny : ∀ w ∈ W_ample, H.Adj y (g w) := by
    intro w hw
    exact (H.mem_neighborFinset y (g w)).mp (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem w hw)).1).1
  have hg_ne_y : ∀ w ∈ W_ample, g w ≠ y := fun w hw h_eq =>
    H.loopless.irrefl y (h_eq ▸ hg_Ny w hw)
  have hg_not_rem : ∀ w ∈ W_ample, g w ∉ W_rem.image ψ :=
    fun w hw => (Finset.mem_sdiff.mp (hg_mem w hw)).2
  have hg_not_R' : ∀ w ∈ W_ample, g w ∉ R'.image ψ := by
    intro w hw
    have h_cand := (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem w hw)).1).2
    rw [candSet, mem_filter] at h_cand
    exact h_cand.2.1
  have hg_not_other : ∀ w ∈ W_ample, g w ∉ (univ.erase u₀ \ W_ample).image ψ := by
    intro w hw h_im
    rcases mem_image.mp h_im with ⟨v, hv_mem, hv_eq⟩
    rcases Finset.mem_sdiff.mp hv_mem with ⟨hv_er, hv_not_W⟩
    by_cases hv_N : v ∈ G.neighborFinset u₀
    · exact hg_not_rem w hw (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv_N, hv_not_W⟩, hv_eq⟩)
    · exact hg_not_R' w hw (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv_er, hv_N⟩, hv_eq⟩)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_cases ha₀ : a = u₀
    · subst ha₀
      rw [hφ_u₀] at hab
      by_cases hb₀ : b = a
      · exact hb₀.symm
      · by_cases hbW : b ∈ W_ample
        · rw [hφ_ample b hbW] at hab
          exact absurd hab.symm (hg_ne_y b hbW)
        · rw [hφ_other b hb₀ hbW] at hab
          exact absurd (hab ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb₀, mem_univ b⟩, hbW⟩)) hy
    · by_cases hb₀ : b = u₀
      · subst hb₀
        rw [hφ_u₀] at hab
        by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW] at hab
          exact absurd hab (hg_ne_y a haW)
        · rw [hφ_other a ha₀ haW] at hab
          exact absurd (hab.symm ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha₀, mem_univ a⟩, haW⟩)) hy
      · by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW] at hab
          by_cases hbW : b ∈ W_ample
          · rw [hφ_ample b hbW] at hab
            exact hg_inj a haW b hbW hab
          · rw [hφ_other b hb₀ hbW] at hab
            exact absurd (hab ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb₀, mem_univ b⟩, hbW⟩))
              (hg_not_other a haW)
        · rw [hφ_other a ha₀ haW] at hab
          by_cases hbW : b ∈ W_ample
          · rw [hφ_ample b hbW] at hab
            exact absurd (hab.symm ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha₀, mem_univ a⟩, haW⟩))
              (hg_not_other b hbW)
          · rw [hφ_other b hb₀ hbW] at hab
            exact hψ_inj hab
  have hφ_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab
    by_cases ha₀ : a = u₀
    · subst ha₀
      have hbN : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
      by_cases hbW : b ∈ W_ample
      · rw [hφ_u₀, hφ_ample b hbW]
        exact hg_Ny b hbW
      · have hb₀ : b ≠ a := (G.ne_of_adj hab).symm
        rw [hφ_u₀, hφ_other b hb₀ hbW]
        exact hy_adj_rem b (Finset.mem_sdiff.mpr ⟨hbN, hbW⟩)
    · by_cases hb₀ : b = u₀
      · subst hb₀
        have haN : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
        by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW, hφ_u₀]
          exact (hg_Ny a haW).symm
        · rw [hφ_other a ha₀ haW, hφ_u₀]
          exact (hy_adj_rem a (Finset.mem_sdiff.mpr ⟨haN, haW⟩)).symm
      · by_cases haW : a ∈ W_ample
        · have haN : a ∈ G.neighborFinset u₀ := hW_sub haW
          have hb_er : b ∈ (G.neighborFinset a).erase u₀ :=
            mem_erase.mpr ⟨hb₀, (G.mem_neighborFinset a b).mpr hab⟩
          have hb_R' : b ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip haN hb_er
          have hb_not_W : b ∉ W_ample := fun h => (Finset.mem_sdiff.mp hb_R').2 (hW_sub h)
          rw [hφ_ample a haW, hφ_other b hb₀ hb_not_W]
          have h_cand := (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem a haW)).1).2
          rw [candSet, mem_filter] at h_cand
          exact h_cand.2.2 b hb_er
        · by_cases hbW : b ∈ W_ample
          · have hbN : b ∈ G.neighborFinset u₀ := hW_sub hbW
            have ha_er : a ∈ (G.neighborFinset b).erase u₀ :=
              mem_erase.mpr ⟨ha₀, (G.mem_neighborFinset b a).mpr hab.symm⟩
            have ha_R' : a ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip hbN ha_er
            rw [hφ_other a ha₀ haW, hφ_ample b hbW]
            have h_cand := (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem b hbW)).1).2
            rw [candSet, mem_filter] at h_cand
            exact (h_cand.2.2 a ha_er).symm
          · rw [hφ_other a ha₀ haW, hφ_other b hb₀ hbW]
            exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hab, ha₀, hb₀⟩)
  exact hH_free ⟨{ toHom := { toFun := φ, map_rel' := hφ_hom }, injective' := hφ_inj }⟩

/-- Twin-Ear Absorption Theorem: in any bipartite graph `G` and `G`-free graph `H`, let
`ψ ∈ copyFunSet G u₀ H` and let `W_pair ⊆ G.neighborFinset u₀` be any subset of neighbors of `u₀`
whose only other neighbor in `G` is `u₁` (`∀ w ∈ W_pair, (G.neighborFinset w).erase u₀ ⊆ {u₁}`).
Then no vertex `y ∉ (univ.erase u₀ \ W_pair).image ψ` with
`G.degree u₀ ≤ #(H.neighborFinset y ∩ (H.neighborFinset (ψ u₁) \ (univ.erase u₀ \ G.neighborFinset u₀).image ψ))`
can be adjacent in `H` to `ψ w` for all `w ∈ G.neighborFinset u₀ \ W_pair`. -/
lemma not_all_adj_sdiff_of_le_card_inter_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ u₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {W_pair : Finset V} (hW_sub : W_pair ⊆ G.neighborFinset u₀)
    (hW_u₁ : ∀ w ∈ W_pair, (G.neighborFinset w).erase u₀ ⊆ {u₁})
    {y : W} (hy : y ∉ (univ.erase u₀ \ W_pair).image ψ)
    (hy_heavy : G.degree u₀ ≤
      #(H.neighborFinset y ∩
        (H.neighborFinset (ψ u₁) \ (univ.erase u₀ \ G.neighborFinset u₀).image ψ))) :
    ¬ (∀ w ∈ G.neighborFinset u₀ \ W_pair, H.Adj y (ψ w)) := by
  apply not_all_adj_sdiff_of_le_card_inter_candSet h_bip hH_free hψ hW_sub hy
  intro w hw
  have h_sub : H.neighborFinset y ∩
      (H.neighborFinset (ψ u₁) \ (univ.erase u₀ \ G.neighborFinset u₀).image ψ) ⊆
      H.neighborFinset y ∩ candSet G H u₀ w ψ :=
    inter_subset_inter_left (subset_candSet_of_erase_subset_singleton ψ (hW_u₁ w hw))
  exact le_trans hy_heavy (card_le_card h_sub)

/-- Exact characterization of `candSet` for a degree-2 neighbor `w`: if
`(G.neighborFinset w).erase u₀ = {z₀}`, then `candSet G H u₀ w ψ` is equal to the punctured
1-neighborhood `H.neighborFinset (ψ z₀) \ (univ.erase u₀ \ G.neighborFinset u₀).image ψ`. -/
lemma candSet_eq_sdiff_of_erase_eq_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ z₀ w : V} (ψ : V → W)
    (hw_eq : (G.neighborFinset w).erase u₀ = {z₀}) :
    candSet G H u₀ w ψ =
      H.neighborFinset (ψ z₀) \ (univ.erase u₀ \ G.neighborFinset u₀).image ψ := by
  apply Subset.antisymm
  · intro x hx
    rw [candSet, mem_filter] at hx
    rw [Finset.mem_sdiff, H.mem_neighborFinset]
    refine ⟨(hx.2.2 z₀ (hw_eq.symm ▸ mem_singleton_self z₀)).symm, hx.2.1⟩
  · exact subset_candSet_of_erase_subset_singleton ψ (hw_eq.le)

/-- Lower bound on `#(candSet G H u₀ w ψ)` for a degree-2 neighbor `w`: if
`(G.neighborFinset w).erase u₀ = {z₀}`, then
`H.degree (ψ z₀) - Fintype.card V ≤ #(candSet G H u₀ w ψ)`. -/
lemma sub_card_le_card_candSet_of_erase_eq_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ z₀ w : V} (ψ : V → W)
    (hw_eq : (G.neighborFinset w).erase u₀ = {z₀}) :
    H.degree (ψ z₀) - Fintype.card V ≤ #(candSet G H u₀ w ψ) := by
  rw [candSet_eq_sdiff_of_erase_eq_singleton ψ hw_eq]
  let E := (univ.erase u₀ \ G.neighborFinset u₀).image ψ
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ.erase u₀ \ G.neighborFinset u₀) := card_image_le
      _ ≤ #(univ : Finset V) := card_le_univ _
      _ = Fintype.card V := card_univ
  have h_sub : H.neighborFinset (ψ z₀) ⊆ (H.neighborFinset (ψ z₀) \ E) ∪ E := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact mem_union_right _ hxE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxE⟩)
  have h_card := le_trans (card_le_card h_sub) (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h_card
  dsimp only [E] at h_card hE
  omega

/-- Upper inclusion of `candSet` for a neighbor `w` with two outer neighbors `z₁, z₂ ∈ (G.neighborFinset w).erase u₀`:
`candSet G H u₀ w ψ ⊆ H.neighborFinset (ψ z₁) ∩ H.neighborFinset (ψ z₂)`. -/
lemma candSet_subset_inter_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ z₁ z₂ w : V} (ψ : V → W)
    (hz₁ : z₁ ∈ (G.neighborFinset w).erase u₀)
    (hz₂ : z₂ ∈ (G.neighborFinset w).erase u₀) :
    candSet G H u₀ w ψ ⊆ H.neighborFinset (ψ z₁) ∩ H.neighborFinset (ψ z₂) := by
  intro x hx
  rw [candSet, mem_filter] at hx
  rw [mem_inter, H.mem_neighborFinset, H.mem_neighborFinset]
  exact ⟨(hx.2.2 z₁ hz₁).symm, (hx.2.2 z₂ hz₂).symm⟩

/-- Trunk-Invariance of `candSet`: in any bipartite graph `G`, if `ψ₁` and `ψ₂` agree on the trunk
`univ.erase u₀ \ G.neighborFinset u₀`, then `candSet G H u₀ w ψ₁ = candSet G H u₀ w ψ₂` for every
`w ∈ G.neighborFinset u₀`. -/
lemma candSet_eq_of_eqOn
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w : V} (hw : w ∈ G.neighborFinset u₀)
    {ψ₁ ψ₂ : V → W}
    (h_eq : ∀ v ∈ univ.erase u₀ \ G.neighborFinset u₀, ψ₁ v = ψ₂ v) :
    candSet G H u₀ w ψ₁ = candSet G H u₀ w ψ₂ := by
  let R' := univ.erase u₀ \ G.neighborFinset u₀
  have h_im : R'.image ψ₁ = R'.image ψ₂ := image_congr h_eq
  ext x
  simp only [candSet, mem_filter, mem_univ, true_and]
  rw [h_im]
  refine and_congr_right' (forall₂_congr (fun z hz => ?_))
  have hz_R' : z ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip hw hz
  rw [h_eq z hz_R']

/-- Replacing the neighborhood `G.neighborFinset u₀` of `ψ : V → W` with `g : V → W`. -/
def replaceNeighborsMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (u₀ : V) (g ψ : V → W) (v : V) : W :=
  if v ∈ G.neighborFinset u₀ then g v else ψ v

/-- Free Neighborhood Replacement Theorem: in any bipartite graph `G`, if `ψ ∈ copyFunSet G u₀ H` and
`g : V → W` is injective on `G.neighborFinset u₀` with
`g w ∈ candSet G H u₀ w ψ \ {ψ u₀}` for all `w ∈ G.neighborFinset u₀`, then
`replaceNeighborsMap G u₀ g ψ ∈ copyFunSet G u₀ H`, agrees with `g` on `G.neighborFinset u₀`, and
agrees with `ψ` outside `G.neighborFinset u₀`. -/
lemma replaceNeighborsMap_mem_copyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ : V} {g ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hg_inj : ∀ w₁ ∈ G.neighborFinset u₀, ∀ w₂ ∈ G.neighborFinset u₀, g w₁ = g w₂ → w₁ = w₂)
    (hg_mem : ∀ w ∈ G.neighborFinset u₀, g w ∈ candSet G H u₀ w ψ ∧ g w ≠ ψ u₀) :
    replaceNeighborsMap G u₀ g ψ ∈ copyFunSet G u₀ H ∧
    (∀ w ∈ G.neighborFinset u₀, replaceNeighborsMap G u₀ g ψ w = g w) ∧
    (∀ v ∉ G.neighborFinset u₀, replaceNeighborsMap G u₀ g ψ v = ψ v) := by
  let φ := replaceNeighborsMap G u₀ g ψ
  let R' := univ.erase u₀ \ G.neighborFinset u₀
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  have hφ_N : ∀ w ∈ G.neighborFinset u₀, φ w = g w := fun w hw => by
    dsimp [φ, replaceNeighborsMap]
    rw [if_pos hw]
  have hφ_not_N : ∀ v ∉ G.neighborFinset u₀, φ v = ψ v := fun v hv => by
    dsimp [φ, replaceNeighborsMap]
    rw [if_neg hv]
  have hg_not_outside : ∀ w ∈ G.neighborFinset u₀, ∀ v ∉ G.neighborFinset u₀, g w ≠ ψ v := by
    intro w hw v hv h_eq
    by_cases hv₀ : v = u₀
    · subst hv₀
      exact (hg_mem w hw).2 h_eq
    · have hv_R' : v ∈ R' := Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv₀, mem_univ v⟩, hv⟩
      have h_cand := (hg_mem w hw).1
      rw [candSet, mem_filter] at h_cand
      exact h_cand.2.1 (h_eq ▸ mem_image_of_mem ψ hv_R')
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_cases haN : a ∈ G.neighborFinset u₀ <;> by_cases hbN : b ∈ G.neighborFinset u₀
    · rw [hφ_N a haN, hφ_N b hbN] at hab
      exact hg_inj a haN b hbN hab
    · rw [hφ_N a haN, hφ_not_N b hbN] at hab
      exact absurd hab (hg_not_outside a haN b hbN)
    · rw [hφ_not_N a haN, hφ_N b hbN] at hab
      exact absurd hab.symm (hg_not_outside b hbN a haN)
    · rw [hφ_not_N a haN, hφ_not_N b hbN] at hab
      exact hψ_inj hab
  have hφ_hom : ∀ a b : V, (G.deleteIncidenceSet u₀).Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab
    rcases deleteIncidenceSet_adj.mp hab with ⟨hab_G, ha₀, hb₀⟩
    by_cases haN : a ∈ G.neighborFinset u₀
    · have hb_er : b ∈ (G.neighborFinset a).erase u₀ :=
        mem_erase.mpr ⟨hb₀, (G.mem_neighborFinset a b).mpr hab_G⟩
      have hb_R' : b ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip haN hb_er
      have hb_not_N : b ∉ G.neighborFinset u₀ := (Finset.mem_sdiff.mp hb_R').2
      rw [hφ_N a haN, hφ_not_N b hb_not_N]
      have h_cand := (hg_mem a haN).1
      rw [candSet, mem_filter] at h_cand
      exact h_cand.2.2 b hb_er
    · by_cases hbN : b ∈ G.neighborFinset u₀
      · have ha_er : a ∈ (G.neighborFinset b).erase u₀ :=
          mem_erase.mpr ⟨ha₀, (G.mem_neighborFinset b a).mpr hab_G.symm⟩
        rw [hφ_not_N a haN, hφ_N b hbN]
        have h_cand := (hg_mem b hbN).1
        rw [candSet, mem_filter] at h_cand
        exact (h_cand.2.2 a ha_er).symm
      · rw [hφ_not_N a haN, hφ_not_N b hbN]
        exact hψ_hom a b hab
  exact ⟨mem_copyFunSet_iff.mpr ⟨hφ_inj, hφ_hom⟩, hφ_N, hφ_not_N⟩

/-- Universal single-vertex candidate set for `v₁ : V` in `G.deleteIncidenceSet u₀` under `ψ : V → W`:
the set of vertices `x ∈ W \ (univ.erase v₁).image ψ` that are adjacent in `H` to `ψ z` for all
neighbors `z ∈ (G.deleteIncidenceSet u₀).neighborFinset v₁`. -/
def vertexCandSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (u₀ v₁ : V) (ψ : V → W) : Finset W :=
  {x : W | x ∉ (univ.erase v₁).image ψ ∧
    ∀ z ∈ (G.deleteIncidenceSet u₀).neighborFinset v₁, H.Adj x (ψ z)}

/-- Exact Single-Vertex Fiber Theorem: for any `ψ ∈ copyFunSet G u₀ H`, any vertex `v₁ : V`, and
any `x : W`, updating `ψ` at `v₁` with `x` (`Function.update ψ v₁ x`) belongs to `copyFunSet G u₀ H`
if and only if `x ∈ vertexCandSet G H u₀ v₁ ψ`. -/
lemma update_mem_copyFunSet_iff_mem_vertexCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ v₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H) (x : W) :
    Function.update ψ v₁ x ∈ copyFunSet G u₀ H ↔ x ∈ vertexCandSet G H u₀ v₁ ψ := by
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  let φ := Function.update ψ v₁ x
  rw [mem_copyFunSet_iff, vertexCandSet, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨hφ_inj, hφ_hom⟩
    refine ⟨?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_er, hv_eq⟩
      rcases mem_erase.mp hv_er with ⟨hv_ne, _⟩
      have h_eq : φ v = φ v₁ := by
        simp only [φ, Function.update_of_ne hv_ne, Function.update_self, hv_eq]
      exact hv_ne (hφ_inj h_eq)
    · intro z hz
      have hadj : (G.deleteIncidenceSet u₀).Adj v₁ z :=
        ((G.deleteIncidenceSet u₀).mem_neighborFinset v₁ z).mp hz
      have hz_ne : z ≠ v₁ := ((G.deleteIncidenceSet u₀).ne_of_adj hadj).symm
      have hH_adj := hφ_hom v₁ z hadj
      simpa only [φ, Function.update_self, Function.update_of_ne hz_ne] using hH_adj
  · rintro ⟨hx_not_im, hx_adj⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      by_cases ha : a = v₁ <;> by_cases hb : b = v₁
      · rw [ha, hb]
      · subst ha
        simp only [Function.update_self, Function.update_of_ne hb] at hab
        exact absurd (hab ▸ mem_image_of_mem ψ (mem_erase.mpr ⟨hb, mem_univ b⟩)) hx_not_im
      · subst hb
        simp only [Function.update_of_ne ha, Function.update_self] at hab
        exact absurd (hab.symm ▸ mem_image_of_mem ψ (mem_erase.mpr ⟨ha, mem_univ a⟩)) hx_not_im
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hψ_inj hab
    · intro a b hab
      by_cases ha : a = v₁
      · subst ha
        have hb_ne : b ≠ a := ((G.deleteIncidenceSet u₀).ne_of_adj hab).symm
        simp only [Function.update_self, Function.update_of_ne hb_ne]
        exact hx_adj b (((G.deleteIncidenceSet u₀).mem_neighborFinset a b).mpr hab)
      · by_cases hb : b = v₁
        · subst hb
          simp only [Function.update_of_ne ha, Function.update_self]
          exact (hx_adj a (((G.deleteIncidenceSet u₀).mem_neighborFinset b a).mpr hab.symm)).symm
        · simp only [Function.update_of_ne ha, Function.update_of_ne hb]
          exact hψ_hom a b hab

/-- For any `ψ ∈ copyFunSet G u₀ H` and any `v₁ : V`, `ψ v₁ ∈ vertexCandSet G H u₀ v₁ ψ`. -/
lemma mem_vertexCandSet_self
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ v₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H) :
    ψ v₁ ∈ vertexCandSet G H u₀ v₁ ψ := by
  rw [← update_mem_copyFunSet_iff_mem_vertexCandSet hψ (ψ v₁), Function.update_eq_self]
  exact hψ

/-- Single-Vertex Ample Criterion: if `ψ ∈ copyFunSet G u₀ H` and
`k < #(vertexCandSet G H u₀ v₁ ψ)`, then `resMap (univ.erase v₁) ψ` belongs to
`ampleSet (copyFunSet G u₀ H) k (univ.erase v₁)`. -/
lemma resMap_erase_mem_ampleSet_of_lt_card_vertexCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ v₁ : V} {k : ℕ} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hk : k < #(vertexCandSet G H u₀ v₁ ψ)) :
    resMap (univ.erase v₁) ψ ∈ ampleSet (copyFunSet G u₀ H) k (univ.erase v₁) := by
  rw [mem_ampleSet_iff]
  refine ⟨mem_image_of_mem _ hψ, fun Z hZ => ?_⟩
  have hZ_lt : #Z < #(vertexCandSet G H u₀ v₁ ψ) := lt_of_le_of_lt hZ hk
  rcases exists_mem_notMem_of_card_lt hZ_lt with ⟨x, hx_cand, hx_not_Z⟩
  refine ⟨Function.update ψ v₁ x, (update_mem_copyFunSet_iff_mem_vertexCandSet hψ x).mpr hx_cand, ?_, ?_⟩
  · rw [resMap_eq_iff]
    intro v hv
    exact Function.update_of_ne (mem_erase.mp hv).1 x ψ
  · intro v hv
    have hv_eq : v = v₁ := by
      by_contra hne
      exact hv (mem_erase.mpr ⟨hne, mem_univ v⟩)
    subst hv_eq
    simpa only [Function.update_self] using hx_not_Z

/-- The finset of injective homomorphisms of the induced subgraph `G[R]` into `H`, padded with a
fixed base vertex `w_base : W` outside `R`. -/
def indCopyFunSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (H : SimpleGraph W) [DecidableRel H.Adj] (w_base : W) : Finset (V → W) :=
  univ.filter (fun φ =>
    (∀ u ∈ R, ∀ v ∈ R, φ u = φ v → u = v) ∧
    (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → H.Adj (φ u) (φ v)) ∧
    (∀ v ∉ R, φ v = w_base))

/-- Candidate extension set for adding a vertex `v₁ ∉ R` to an induced embedding `φ` on `R`:
vertices `x ∈ W \ R.image φ` adjacent in `H` to `φ z` for all `z ∈ G.neighborFinset v₁ ∩ R`. -/
def indCandSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (v₁ : V) (φ : V → W) : Finset W :=
  {x : W | x ∉ R.image φ ∧ ∀ z ∈ G.neighborFinset v₁ ∩ R, H.Adj x (φ z)}

lemma mem_indCopyFunSet_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : Finset V} {H : SimpleGraph W} [DecidableRel H.Adj] {w_base : W} {φ : V → W} :
    φ ∈ indCopyFunSet G R H w_base ↔
      (∀ u ∈ R, ∀ v ∈ R, φ u = φ v → u = v) ∧
      (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → H.Adj (φ u) (φ v)) ∧
      (∀ v ∉ R, φ v = w_base) := by
  simp [indCopyFunSet]

/-- At `R = ∅`, `indCopyFunSet G ∅ H w_base` is the singleton `{fun _ => w_base}` of cardinality `1`. -/
lemma card_indCopyFunSet_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (w_base : W) :
    #(indCopyFunSet G ∅ H w_base) = 1 := by
  have h_eq : indCopyFunSet G ∅ H w_base = {fun _ => w_base} := by
    ext φ
    rw [mem_indCopyFunSet_iff, mem_singleton]
    simp [funext_iff]
  rw [h_eq, card_singleton]

/-- Characterization of single-vertex extensions of `φ ∈ indCopyFunSet G R H w_base` to `insert v₁ R`
(`v₁ ∉ R`): `Function.update φ v₁ x ∈ indCopyFunSet G (insert v₁ R) H w_base ↔ x ∈ indCandSet G R H v₁ φ`. -/
lemma update_mem_indCopyFunSet_insert_iff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {H : SimpleGraph W} [DecidableRel H.Adj] {w_base : W}
    {φ : V → W} (hφ : φ ∈ indCopyFunSet G R H w_base) (x : W) :
    Function.update φ v₁ x ∈ indCopyFunSet G (insert v₁ R) H w_base ↔
      x ∈ indCandSet G R H v₁ φ := by
  rcases mem_indCopyFunSet_iff.mp hφ with ⟨hφ_inj, hφ_hom, hφ_base⟩
  rw [mem_indCopyFunSet_iff, indCandSet, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨h_inj, h_hom, _⟩
    refine ⟨?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨u, huR, hu_eq⟩
      have hu_ne : u ≠ v₁ := fun h => hv₁ (h ▸ huR)
      have h_eq : Function.update φ v₁ x u = Function.update φ v₁ x v₁ := by
        simp only [Function.update_of_ne hu_ne, Function.update_self, hu_eq]
      exact hu_ne (h_inj u (mem_insert_of_mem huR) v₁ (mem_insert_self v₁ R) h_eq)
    · intro z hz
      rcases mem_inter.mp hz with ⟨hz_adj, hzR⟩
      have hz_ne : z ≠ v₁ := fun h => hv₁ (h ▸ hzR)
      have hH_adj := h_hom v₁ (mem_insert_self v₁ R) z (mem_insert_of_mem hzR)
        ((G.mem_neighborFinset v₁ z).mp hz_adj)
      simpa only [Function.update_self, Function.update_of_ne hz_ne] using hH_adj
  · rintro ⟨hx_not_im, hx_adj⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haR <;> rcases mem_insert.mp hb with rfl | hbR
      · rfl
      · have hb_ne : b ≠ a := fun h => hv₁ (h ▸ hbR)
        simp only [Function.update_self, Function.update_of_ne hb_ne] at hab
        exact absurd (hab ▸ mem_image_of_mem φ hbR) hx_not_im
      · have ha_ne : a ≠ b := fun h => hv₁ (h ▸ haR)
        simp only [Function.update_of_ne ha_ne, Function.update_self] at hab
        exact absurd (hab.symm ▸ mem_image_of_mem φ haR) hx_not_im
      · have ha_ne : a ≠ v₁ := fun h => hv₁ (h ▸ haR)
        have hb_ne : b ≠ v₁ := fun h => hv₁ (h ▸ hbR)
        simp only [Function.update_of_ne ha_ne, Function.update_of_ne hb_ne] at hab
        exact hφ_inj a haR b hbR hab
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haR <;> rcases mem_insert.mp hb with rfl | hbR
      · exact absurd hab (G.loopless.irrefl _)
      · have hb_ne : b ≠ a := fun h => hv₁ (h ▸ hbR)
        simp only [Function.update_self, Function.update_of_ne hb_ne]
        exact hx_adj b (mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hbR⟩)
      · have ha_ne : a ≠ b := fun h => hv₁ (h ▸ haR)
        simp only [Function.update_of_ne ha_ne, Function.update_self]
        exact (hx_adj a (mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haR⟩)).symm
      · have ha_ne : a ≠ v₁ := fun h => hv₁ (h ▸ haR)
        have hb_ne : b ≠ v₁ := fun h => hv₁ (h ▸ hbR)
        simp only [Function.update_of_ne ha_ne, Function.update_of_ne hb_ne]
        exact hφ_hom a haR b hbR hab
    · intro v hv
      have hv_ne : v ≠ v₁ := fun h => hv (h ▸ mem_insert_self v₁ R)
      have hv_not_R : v ∉ R := fun h => hv (mem_insert_of_mem h)
      simp only [Function.update_of_ne hv_ne, hφ_base v hv_not_R]

/-- Exact Fiber Sum Identity for `indCopyFunSet`: for any `R : Finset V` and `v₁ ∉ R`,
`#(indCopyFunSet G (insert v₁ R) H w_base) = ∑ φ ∈ indCopyFunSet G R H w_base, #(indCandSet G R H v₁ φ)`. -/
lemma card_indCopyFunSet_insert_eq_sum
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    (H : SimpleGraph W) [DecidableRel H.Adj] (w_base : W) :
    #(indCopyFunSet G (insert v₁ R) H w_base) =
      ∑ φ ∈ indCopyFunSet G R H w_base, #(indCandSet G R H v₁ φ) := by
  let M₀ := indCopyFunSet G R H w_base
  let F : (V → W) → Finset (V → W) := fun φ =>
    (indCandSet G R H v₁ φ).image (fun x => Function.update φ v₁ x)
  have h_eq_biUnion : indCopyFunSet G (insert v₁ R) H w_base = M₀.biUnion F := by
    ext ψ
    rw [mem_biUnion]
    constructor
    · intro hψ
      rcases mem_indCopyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom, hψ_base⟩
      let φ := Function.update ψ v₁ w_base
      have hφ_eq_on : ∀ u ∈ R, φ u = ψ u := by
        intro u hu
        have hu_ne : u ≠ v₁ := fun h => hv₁ (h ▸ hu)
        exact Function.update_of_ne hu_ne w_base ψ
      have hφ_mem : φ ∈ M₀ := by
        rw [mem_indCopyFunSet_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro a ha b hb hab
          rw [hφ_eq_on a ha, hφ_eq_on b hb] at hab
          exact hψ_inj a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
        · intro a ha b hb hab
          rw [hφ_eq_on a ha, hφ_eq_on b hb]
          exact hψ_hom a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
        · intro v hv
          by_cases hv_eq : v = v₁
          · subst hv_eq
            exact Function.update_self v w_base ψ
          · dsimp only [φ]
            rw [Function.update_of_ne hv_eq]
            exact hψ_base v (fun h_in => by
              rcases mem_insert.mp h_in with rfl | hR
              · exact hv_eq rfl
              · exact hv hR)
      have hψ_upd : Function.update φ v₁ (ψ v₁) = ψ := by
        ext v
        by_cases hv_eq : v = v₁
        · subst hv_eq
          exact Function.update_self v (ψ v) φ
        · simp only [φ, Function.update_of_ne hv_eq]
      have hx_cand : ψ v₁ ∈ indCandSet G R H v₁ φ := by
        rw [← update_mem_indCopyFunSet_insert_iff hv₁ hφ_mem (ψ v₁), hψ_upd]
        exact hψ
      exact ⟨φ, hφ_mem, mem_image.mpr ⟨ψ v₁, hx_cand, hψ_upd⟩⟩
    · rintro ⟨φ, hφ_mem, hψ_F⟩
      rcases mem_image.mp hψ_F with ⟨x, hx_cand, rfl⟩
      exact (update_mem_indCopyFunSet_insert_iff hv₁ hφ_mem x).mpr hx_cand
  have h_disj : Set.PairwiseDisjoint (M₀ : Set (V → W)) F := by
    intro φ₁ hφ₁ φ₂ hφ₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ψ hψ₁ hψ₂
    rcases mem_image.mp hψ₁ with ⟨x₁, _, rfl⟩
    rcases mem_image.mp hψ₂ with ⟨x₂, _, h_eq⟩
    have h₁_base := (mem_indCopyFunSet_iff.mp hφ₁).2.2 v₁ hv₁
    have h₂_base := (mem_indCopyFunSet_iff.mp hφ₂).2.2 v₁ hv₁
    have h_eq_φ : φ₁ = φ₂ := by
      ext v
      by_cases hv_eq : v = v₁
      · subst hv_eq
        exact h₁_base.trans h₂_base.symm
      · have h_v := congr_fun h_eq v
        simpa only [Function.update_of_ne hv_eq] using h_v.symm
    exact hne h_eq_φ
  rw [h_eq_biUnion, card_biUnion h_disj]
  refine sum_congr rfl (fun φ _ => ?_)
  apply card_image_of_injective
  intro x₁ x₂ h_eq
  have h_v₁ := congr_fun h_eq v₁
  simpa only [Function.update_self] using h_v₁

/-- If `G.Free H`, then `indCopyFunSet G univ H w_base` is empty (`# = 0`). -/
lemma card_indCopyFunSet_univ_eq_zero
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH_free : G.Free H) (w_base : W) :
    #(indCopyFunSet G univ H w_base) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro φ hφ
  rcases mem_indCopyFunSet_iff.mp hφ with ⟨h_inj, h_hom, _⟩
  exact hH_free ⟨{
    toHom := { toFun := φ, map_rel' := fun {a b} hab => h_hom a (mem_univ a) b (mem_univ b) hab }
    injective' := fun a b hab => h_inj a (mem_univ a) b (mem_univ b) hab
  }⟩

/-- Upper bound for `indCopyFunSet` when adding `v₁ ∉ R`: if `#(indCandSet G R H v₁ φ) ≤ D` for all
`φ ∈ indCopyFunSet G R H w_base`, then
`#(indCopyFunSet G (insert v₁ R) H w_base) ≤ #(indCopyFunSet G R H w_base) * D`. -/
lemma card_indCopyFunSet_insert_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {H : SimpleGraph W} [DecidableRel H.Adj] {w_base : W} {D : ℕ}
    (hD : ∀ φ ∈ indCopyFunSet G R H w_base, #(indCandSet G R H v₁ φ) ≤ D) :
    #(indCopyFunSet G (insert v₁ R) H w_base) ≤ #(indCopyFunSet G R H w_base) * D := by
  rw [card_indCopyFunSet_insert_eq_sum G hv₁ H w_base]
  calc ∑ φ ∈ indCopyFunSet G R H w_base, #(indCandSet G R H v₁ φ)
    _ ≤ ∑ _ ∈ indCopyFunSet G R H w_base, D := sum_le_sum hD
    _ = #(indCopyFunSet G R H w_base) * D := by rw [sum_const, smul_eq_mul]

/-- Lower bound for `indCopyFunSet` when adding `v₁ ∉ R`: if `d ≤ #(indCandSet G R H v₁ φ)` for all
`φ ∈ indCopyFunSet G R H w_base`, then
`#(indCopyFunSet G R H w_base) * d ≤ #(indCopyFunSet G (insert v₁ R) H w_base)`. -/
lemma card_indCopyFunSet_insert_ge
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {H : SimpleGraph W} [DecidableRel H.Adj] {w_base : W} {d : ℕ}
    (hd : ∀ φ ∈ indCopyFunSet G R H w_base, d ≤ #(indCandSet G R H v₁ φ)) :
    #(indCopyFunSet G R H w_base) * d ≤ #(indCopyFunSet G (insert v₁ R) H w_base) := by
  rw [card_indCopyFunSet_insert_eq_sum G hv₁ H w_base]
  calc #(indCopyFunSet G R H w_base) * d
    _ = ∑ _ ∈ indCopyFunSet G R H w_base, d := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ φ ∈ indCopyFunSet G R H w_base, #(indCandSet G R H v₁ φ) := sum_le_sum hd

/-- Exact root-extension identity for `indCopyFunSet`: if `v₁ ∉ R` has no neighbors in `R`
(`G.neighborFinset v₁ ∩ R = ∅`), then
`#(indCopyFunSet G (insert v₁ R) H w_base) = #(indCopyFunSet G R H w_base) * (Fintype.card W - #R)`. -/
lemma card_indCopyFunSet_insert_isolated
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    (h_iso : G.neighborFinset v₁ ∩ R = ∅)
    (H : SimpleGraph W) [DecidableRel H.Adj] (w_base : W) :
    #(indCopyFunSet G (insert v₁ R) H w_base) =
      #(indCopyFunSet G R H w_base) * (Fintype.card W - #R) := by
  rw [card_indCopyFunSet_insert_eq_sum G hv₁ H w_base]
  have h_each : ∀ φ ∈ indCopyFunSet G R H w_base,
      #(indCandSet G R H v₁ φ) = Fintype.card W - #R := by
    intro φ hφ
    rcases mem_indCopyFunSet_iff.mp hφ with ⟨h_inj, _, _⟩
    have h_eq : indCandSet G R H v₁ φ = univ \ R.image φ := by
      ext x
      simp [indCandSet, h_iso, Finset.mem_sdiff]
    rw [h_eq, card_sdiff_of_subset (subset_univ _), card_univ, card_image_of_injOn h_inj]
  rw [sum_congr rfl h_each, sum_const, smul_eq_mul]

/-- Pendant-leaf extension lower bound for `indCopyFunSet`: if `v₁ ∉ R` has a unique neighbor `z₀`
in `R` (`G.neighborFinset v₁ ∩ R = {z₀}`) and every vertex of `H` has degree `≥ d_min`, then
`#(indCopyFunSet G R H w_base) * (d_min - #R) ≤ #(indCopyFunSet G (insert v₁ R) H w_base)`. -/
lemma card_indCopyFunSet_insert_leaf_ge
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Finset V} {v₁ z₀ : V} (hv₁ : v₁ ∉ R)
    (h_leaf : G.neighborFinset v₁ ∩ R = {z₀})
    {H : SimpleGraph W} [DecidableRel H.Adj] (w_base : W)
    {d_min : ℕ} (hd_min : ∀ x : W, d_min ≤ H.degree x) :
    #(indCopyFunSet G R H w_base) * (d_min - #R) ≤
      #(indCopyFunSet G (insert v₁ R) H w_base) := by
  apply card_indCopyFunSet_insert_ge hv₁
  intro φ _
  have h_eq : indCandSet G R H v₁ φ = H.neighborFinset (φ z₀) \ R.image φ := by
    ext x
    simp only [indCandSet, h_leaf, mem_filter, mem_univ, true_and, mem_singleton,
      forall_eq, Finset.mem_sdiff, H.mem_neighborFinset]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
  rw [h_eq]
  have h_im_le : #(R.image φ) ≤ #R := card_image_le
  have h_sub : H.neighborFinset (φ z₀) ⊆ (H.neighborFinset (φ z₀) \ R.image φ) ∪ R.image φ := by
    intro x hx
    by_cases hx_im : x ∈ R.image φ
    · exact mem_union_right _ hx_im
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx_im⟩)
  have h_card := le_trans (card_le_card h_sub) (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h_card
  have h_deg := hd_min (φ z₀)
  omega

/-- Hole-Shifting Non-Adjacency Theorem: in any bipartite graph `G` and `G`-free graph `H`, if
`w₀ ∈ G.neighborFinset u₀`, `ψ ∈ copyFunSet G u₀ H`, and `y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ`
satisfies `G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ)` for all
`w ∈ (G.neighborFinset u₀).erase w₀`, then `¬ H.Adj y (ψ w₀)`. -/
lemma not_adj_apply_of_forall_erase_le_card_inter_candSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {y : W} (hy : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ)
    (h_ample : ∀ w ∈ (G.neighborFinset u₀).erase w₀,
      G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ)) :
    ¬ H.Adj y (ψ w₀) := by
  intro hadj_yw₀
  have hy_ne : y ≠ ψ w₀ := H.ne_of_adj hadj_yw₀
  rcases exists_copyFunSet_neighbor_of_forall_erase_le h_bip hw₀ hψ hy hy_ne h_ample with
    ⟨φ, hφ_mem, hφ_u₀, hφ_eq⟩
  rcases mem_copyFunSet_iff.mp hφ_mem with ⟨hφ_inj, hφ_hom⟩
  rcases mem_copyFunSet_iff.mp hψ with ⟨_, hψ_hom⟩
  let φ_copy : (G.deleteIncidenceSet w₀).Copy H :=
    { toHom := { toFun := φ, map_rel' := fun hab => hφ_hom _ _ hab }
      injective' := hφ_inj }
  have hz_adj : ∀ z ∈ G.neighborFinset w₀, H.Adj (ψ w₀) (φ_copy z) := by
    intro z hz
    change H.Adj (ψ w₀) (φ z)
    by_cases hzu₀ : z = u₀
    · subst hzu₀
      rw [hφ_u₀]
      exact hadj_yw₀.symm
    · have hz_er : z ∈ (G.neighborFinset w₀).erase u₀ := mem_erase.mpr ⟨hzu₀, hz⟩
      have hz_R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip hw₀ hz_er
      rw [hφ_eq z (mem_insert_of_mem hz_R')]
      have hw₀_ne : w₀ ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w₀).mp hw₀)).symm
      exact hψ_hom w₀ z (deleteIncidenceSet_adj.mpr
        ⟨(G.mem_neighborFinset w₀ z).mp hz, hw₀_ne, hzu₀⟩)
  have h_im := common_neighbor_mem_image_of_copy_deleteIncidenceSet hH_free φ_copy hz_adj
  rcases mem_image.mp h_im with ⟨v, hv_er, hv_eq⟩
  have hφ_w₀ : φ w₀ = ψ w₀ := hφ_eq w₀ (mem_insert_self w₀ _)
  exact (mem_erase.mp hv_er).1 (hφ_inj (hv_eq.trans hφ_w₀.symm))

/-- Punctured Neighborhood Connector Obstruction Theorem: in any bipartite graph `G` and `G`-free
graph `H`, if `w₀ ∈ G.neighborFinset u₀`, `ψ ∈ copyFunSet G u₀ H`, and
`y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ` is adjacent in `H` to `ψ w₀`, then there exists
`w ∈ (G.neighborFinset u₀).erase w₀` (distinct from `w₀`) such that
`#(H.neighborFinset y ∩ candSet G H u₀ w ψ) < G.degree u₀`. -/
lemma exists_mem_erase_neighborFinset_card_inter_candSet_lt_of_adj
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {y : W} (hy : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ)
    (hadj : H.Adj y (ψ w₀)) :
    ∃ w ∈ (G.neighborFinset u₀).erase w₀,
      #(H.neighborFinset y ∩ candSet G H u₀ w ψ) < G.degree u₀ := by
  by_contra! h_all
  exact not_adj_apply_of_forall_erase_le_card_inter_candSet h_bip hH_free hw₀ hψ hy h_all hadj

/-- Updating `ψ ∈ copyFunSet G u₀ H` at a neighbor `w₀ ∈ G.neighborFinset u₀` with any
`x ∈ candSet G H u₀ w₀ ψ \ (univ.erase w₀).image ψ` stays in `copyFunSet G u₀ H` and leaves
`candSet G H u₀ w` invariant for all `w ∈ G.neighborFinset u₀`. -/
lemma update_neighbor_mem_copyFunSet_of_mem_candSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {x : W} (hx_cand : x ∈ candSet G H u₀ w₀ ψ)
    (hx_not_im : x ∉ (univ.erase w₀).image ψ) :
    Function.update ψ w₀ x ∈ copyFunSet G u₀ H ∧
    ∀ w ∈ G.neighborFinset u₀,
      candSet G H u₀ w (Function.update ψ w₀ x) = candSet G H u₀ w ψ := by
  have hx_vcand : x ∈ vertexCandSet G H u₀ w₀ ψ := by
    rw [candSet, mem_filter] at hx_cand
    rw [vertexCandSet, mem_filter]
    refine ⟨mem_univ x, hx_not_im, fun z hz => ?_⟩
    have hadj_del := ((G.deleteIncidenceSet u₀).mem_neighborFinset w₀ z).mp hz
    rcases deleteIncidenceSet_adj.mp hadj_del with ⟨hadj_G, _, hz_ne_u₀⟩
    exact hx_cand.2.2 z (mem_erase.mpr ⟨hz_ne_u₀, (G.mem_neighborFinset w₀ z).mpr hadj_G⟩)
  have h_upd_mem := (update_mem_copyFunSet_iff_mem_vertexCandSet hψ x).mpr hx_vcand
  refine ⟨h_upd_mem, fun w hw => ?_⟩
  apply candSet_eq_of_eqOn h_bip hw
  intro v hv
  have hv_ne_w₀ : v ≠ w₀ := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hw₀)
  exact Function.update_of_ne hv_ne_w₀ x ψ

/-- Universal Empty-Fiber Theorem via Trunk-Invariant Hole-Shifting: in any bipartite graph `G` and
`G`-free graph `H`, if `w₀ ∈ G.neighborFinset u₀`, `ψ ∈ copyFunSet G u₀ H`, and
`y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ` satisfies
`G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ)` for all `w ∈ (G.neighborFinset u₀).erase w₀`,
then `y` is non-adjacent in `H` to every `x ∈ candSet G H u₀ w₀ ψ \ (univ.erase w₀).image ψ`
(so `H.neighborFinset y ∩ (candSet G H u₀ w₀ ψ \ (univ.erase w₀).image ψ) = ∅`). -/
lemma not_adj_candSet_of_forall_erase_le_card_inter_candSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {y : W} (hy : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ)
    (h_ample : ∀ w ∈ (G.neighborFinset u₀).erase w₀,
      G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ))
    {x : W} (hx_cand : x ∈ candSet G H u₀ w₀ ψ)
    (hx_not_im : x ∉ (univ.erase w₀).image ψ) :
    ¬ H.Adj y x := by
  rcases update_neighbor_mem_copyFunSet_of_mem_candSet h_bip hw₀ hψ hx_cand hx_not_im with
    ⟨hψ_x_mem, h_cand_eq⟩
  let ψ_x := Function.update ψ w₀ x
  have h_eq_on : ∀ v ∈ univ.erase u₀ \ G.neighborFinset u₀, ψ_x v = ψ v := by
    intro v hv
    have hv_ne : v ≠ w₀ := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hw₀)
    exact Function.update_of_ne hv_ne x ψ
  have hy_x : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ_x := by
    rwa [image_congr h_eq_on]
  have h_ample_x : ∀ w ∈ (G.neighborFinset u₀).erase w₀,
      G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ_x) := by
    intro w hw
    rw [h_cand_eq w (mem_of_mem_erase hw)]
    exact h_ample w hw
  have h_nadj := not_adj_apply_of_forall_erase_le_card_inter_candSet
    h_bip hH_free hw₀ hψ_x_mem hy_x h_ample_x
  simpa only [ψ_x, Function.update_self] using h_nadj

/-- For any `x ∈ candSet G H u₀ w₀ ψ \ (univ.erase w₀).image ψ` and any neighbor `y` of `x` in `H`
outside the trunk `(univ.erase u₀ \ G.neighborFinset u₀).image ψ`, there exists a neighbor
`w ∈ (G.neighborFinset u₀).erase w₀` (distinct from `w₀`) such that
`#(H.neighborFinset y ∩ candSet G H u₀ w ψ) < G.degree u₀`. -/
lemma exists_mem_erase_neighborFinset_card_inter_candSet_lt_of_mem_candSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {x y : W} (hx_cand : x ∈ candSet G H u₀ w₀ ψ)
    (hx_not_im : x ∉ (univ.erase w₀).image ψ)
    (hy : y ∉ (univ.erase u₀ \ G.neighborFinset u₀).image ψ)
    (hadj : H.Adj y x) :
    ∃ w ∈ (G.neighborFinset u₀).erase w₀,
      #(H.neighborFinset y ∩ candSet G H u₀ w ψ) < G.degree u₀ := by
  by_contra! h_all
  exact not_adj_candSet_of_forall_erase_le_card_inter_candSet
    h_bip hH_free hw₀ hψ hy h_all hx_cand hx_not_im hadj

/-- Exact 1-Step Hole-Shift via `Function.update`: if `v₂ ∈ G.neighborFinset v₁`,
`ψ ∈ copyFunSet G v₁ H`, and `y₂ ∉ (univ.erase v₁).image ψ` is adjacent in `H` to `ψ w` for all
`w ∈ (G.neighborFinset v₁).erase v₂`, then `Function.update ψ v₁ y₂ ∈ copyFunSet G v₂ H` and
`candSet G H v₂ u' (Function.update ψ v₁ y₂) = candSet G H v₂ u' ψ` for all
`u' ∈ G.neighborFinset v₂`. -/
lemma update_hole_mem_copyFunSet_neighbor
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {v₁ v₂ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ : W} (hy₂ : y₂ ∉ (univ.erase v₁).image ψ)
    (hy₂_adj : ∀ w ∈ (G.neighborFinset v₁).erase v₂, H.Adj y₂ (ψ w)) :
    Function.update ψ v₁ y₂ ∈ copyFunSet G v₂ H ∧
    ∀ u' ∈ G.neighborFinset v₂,
      candSet G H v₂ u' (Function.update ψ v₁ y₂) = candSet G H v₂ u' ψ := by
  have hy₂_trunk : y₂ ∉ (univ.erase v₁ \ G.neighborFinset v₁).image ψ := by
    intro h_in
    exact hy₂ (image_subset_image sdiff_subset h_in)
  have hx_self : ψ v₂ ∈ candSet G H v₁ v₂ ψ \ ((G.neighborFinset v₁).erase v₂).image ψ :=
    mem_candSet_sdiff_self hv₂ hψ
  have hv₂_ne_v₁ : v₂ ≠ v₁ := (G.ne_of_adj ((G.mem_neighborFinset v₁ v₂).mp hv₂)).symm
  have hx_ne_y₂ : ψ v₂ ≠ y₂ := by
    intro h_eq
    exact hy₂ (h_eq ▸ mem_image_of_mem ψ (mem_erase.mpr ⟨hv₂_ne_v₁, mem_univ v₂⟩))
  have h_def_mem := deformCopyMap_mem_copyFunSet_right hv₂ hψ hy₂_trunk hy₂_adj hx_self hx_ne_y₂
  have h_def_eq : deformCopyMap v₁ v₂ y₂ (ψ v₂) ψ = Function.update ψ v₁ y₂ := by
    ext v
    dsimp [deformCopyMap]
    by_cases hv₁ : v = v₁
    · subst hv₁
      simp
    · rw [ if_neg hv₁, Function.update_of_ne hv₁]
      by_cases hv₂' : v = v₂
      · subst hv₂'
        rw [if_pos rfl]
      · rw [if_neg hv₂']
  rw [h_def_eq] at h_def_mem
  have hv₁_mem_v₂ : v₁ ∈ G.neighborFinset v₂ :=
    (G.mem_neighborFinset v₂ v₁).mpr ((G.mem_neighborFinset v₁ v₂).mp hv₂).symm
  refine ⟨h_def_mem, fun u' hu' => ?_⟩
  apply candSet_eq_of_eqOn h_bip hu'
  intro v hv
  have hv_ne_v₁ : v ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hv₁_mem_v₂)
  exact Function.update_of_ne hv_ne_v₁ y₂ ψ

/-- Two-Step Hole-Shifting Connector Obstruction Theorem: under the hypotheses of
`update_hole_mem_copyFunSet_neighbor`, for every neighbor `y₃` of `y₂` in `H` outside the trunk
`(univ.erase v₂ \ G.neighborFinset v₂).image ψ`, there exists a neighbor
`u' ∈ (G.neighborFinset v₂).erase v₁` (distinct from `v₁`) such that
`#(H.neighborFinset y₃ ∩ candSet G H v₂ u' ψ) < G.degree v₂`. -/
lemma exists_mem_erase_neighborFinset_card_inter_candSet_lt_of_two_step
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ y₃ : W} (hy₂ : y₂ ∉ (univ.erase v₁).image ψ)
    (hy₂_adj : ∀ w ∈ (G.neighborFinset v₁).erase v₂, H.Adj y₂ (ψ w))
    (hy₃ : y₃ ∉ (univ.erase v₂ \ G.neighborFinset v₂).image ψ)
    (hadj₂₃ : H.Adj y₃ y₂) :
    ∃ u' ∈ (G.neighborFinset v₂).erase v₁,
      #(H.neighborFinset y₃ ∩ candSet G H v₂ u' ψ) < G.degree v₂ := by
  rcases update_hole_mem_copyFunSet_neighbor h_bip hv₂ hψ hy₂ hy₂_adj with ⟨hψ₂_mem, h_cand_eq⟩
  let ψ₂ := Function.update ψ v₁ y₂
  have hv₁_mem_v₂ : v₁ ∈ G.neighborFinset v₂ :=
    (G.mem_neighborFinset v₂ v₁).mpr ((G.mem_neighborFinset v₁ v₂).mp hv₂).symm
  have h_eq_on : ∀ v ∈ univ.erase v₂ \ G.neighborFinset v₂, ψ₂ v = ψ v := by
    intro v hv
    have hv_ne : v ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hv₁_mem_v₂)
    exact Function.update_of_ne hv_ne y₂ ψ
  have hy₃_ψ₂ : y₃ ∉ (univ.erase v₂ \ G.neighborFinset v₂).image ψ₂ := by
    rwa [image_congr h_eq_on]
  have hadj_ψ₂ : H.Adj y₃ (ψ₂ v₁) := by
    simpa only [ψ₂, Function.update_self] using hadj₂₃
  rcases exists_mem_erase_neighborFinset_card_inter_candSet_lt_of_adj
    h_bip hH_free hv₁_mem_v₂ hψ₂_mem hy₃_ψ₂ hadj_ψ₂ with ⟨u', hu'_er, hu'_lt⟩
  rw [h_cand_eq u' (mem_of_mem_erase hu'_er)] at hu'_lt
  exact ⟨u', hu'_er, hu'_lt⟩

/-- `candSet` specialization of `update_hole_mem_copyFunSet_neighbor`: for any `v₂ ∈ G.neighborFinset v₁`,
`ψ ∈ copyFunSet G v₁ H`, and `y₂ ∈ candSet G H v₂ v₁ ψ \ (univ.erase v₁).image ψ`,
`Function.update ψ v₁ y₂ ∈ copyFunSet G v₂ H` and `candSet G H v₂ u'` is invariant for all
`u' ∈ G.neighborFinset v₂`. -/
lemma update_hole_mem_copyFunSet_of_mem_candSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {v₁ v₂ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁).image ψ) :
    Function.update ψ v₁ y₂ ∈ copyFunSet G v₂ H ∧
    ∀ u' ∈ G.neighborFinset v₂,
      candSet G H v₂ u' (Function.update ψ v₁ y₂) = candSet G H v₂ u' ψ := by
  rw [candSet, mem_filter] at hy₂_cand
  exact update_hole_mem_copyFunSet_neighbor h_bip hv₂ hψ hy₂_not_im hy₂_cand.2.2

/-- `candSet` specialization of `exists_mem_erase_neighborFinset_card_inter_candSet_lt_of_two_step`:
if `v₂ ∈ G.neighborFinset v₁`, `ψ ∈ copyFunSet G v₁ H`,
`y₂ ∈ candSet G H v₂ v₁ ψ \ (univ.erase v₁).image ψ`, and `y₃` is a neighbor of `y₂` in `H`
outside `(univ.erase v₂ \ G.neighborFinset v₂).image ψ`, then there exists
`u' ∈ (G.neighborFinset v₂).erase v₁` such that
`#(H.neighborFinset y₃ ∩ candSet G H v₂ u' ψ) < G.degree v₂`. -/
lemma exists_mem_erase_neighborFinset_card_inter_candSet_lt_of_mem_candSet_two_step
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ y₃ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁).image ψ)
    (hy₃ : y₃ ∉ (univ.erase v₂ \ G.neighborFinset v₂).image ψ)
    (hadj₂₃ : H.Adj y₃ y₂) :
    ∃ u' ∈ (G.neighborFinset v₂).erase v₁,
      #(H.neighborFinset y₃ ∩ candSet G H v₂ u' ψ) < G.degree v₂ := by
  rw [candSet, mem_filter] at hy₂_cand
  exact exists_mem_erase_neighborFinset_card_inter_candSet_lt_of_two_step
    h_bip hH_free hv₂ hψ hy₂_not_im hy₂_cand.2.2 hy₃ hadj₂₃

/-- Mixed Greedy SDR Hole-Shifting Theorem: in any bipartite graph `G` and simple graph `H`, let
`w₀ ∈ G.neighborFinset u₀`, `ψ ∈ copyFunSet G u₀ H`, and `W_ample ⊆ (G.neighborFinset u₀).erase w₀`.
If `y ∉ (univ.erase u₀ \ W_ample).image ψ` satisfies
`G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ)` for all `w ∈ W_ample` and is adjacent in
`H` to `ψ w` for all `w ∈ (G.neighborFinset u₀).erase w₀ \ W_ample`, then there exists
`φ ∈ copyFunSet G w₀ H` such that `φ u₀ = y` and `φ v = ψ v` for all `v ∈ univ.erase u₀ \ W_ample`. -/
lemma exists_copyFunSet_neighbor_of_sdiff_le
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ (G.neighborFinset u₀).erase w₀)
    {y : W} (hy : y ∉ (univ.erase u₀ \ W_ample).image ψ)
    (hy_ample : ∀ w ∈ W_ample, G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ))
    (hy_adj_rem : ∀ w ∈ (G.neighborFinset u₀).erase w₀ \ W_ample, H.Adj y (ψ w)) :
    ∃ φ ∈ copyFunSet G w₀ H,
      φ u₀ = y ∧
      ∀ v ∈ univ.erase u₀ \ W_ample, φ v = ψ v := by
  have : Nonempty W := ⟨y⟩
  let W_rem : Finset V := G.neighborFinset u₀ \ W_ample
  let R' : Finset V := univ.erase u₀ \ G.neighborFinset u₀
  let F : V → Finset W := fun w => (H.neighborFinset y ∩ candSet G H u₀ w ψ) \ W_rem.image ψ
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  have hW_sub_N : W_ample ⊆ G.neighborFinset u₀ := Subset.trans hW_sub (erase_subset _ _)
  have h_card_split : #W_ample + #W_rem = G.degree u₀ := by
    rw [← card_neighborFinset_eq_degree, add_comm]
    exact card_sdiff_add_card_eq_card hW_sub_N
  have hF_card : ∀ w ∈ W_ample, #W_ample ≤ #(F w) := by
    intro w hw
    have h1 := hy_ample w hw
    have h2 : #(W_rem.image ψ) ≤ #W_rem := card_image_le
    have h3 : #(H.neighborFinset y ∩ candSet G H u₀ w ψ) ≤ #(F w) + #(W_rem.image ψ) := by
      have h_sub : H.neighborFinset y ∩ candSet G H u₀ w ψ ⊆ F w ∪ W_rem.image ψ := by
        intro z hz
        by_cases hz_in : z ∈ W_rem.image ψ
        · exact mem_union_right _ hz_in
        · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hz_in⟩)
      exact le_trans (card_le_card h_sub) (card_union_le _ _)
    omega
  rcases exists_injOn_of_card_le W_ample F hF_card with ⟨g, hg_inj, hg_mem⟩
  let φ : V → W := fun v =>
    if v = u₀ then y
    else if v ∈ W_ample then g v
    else ψ v
  have hφ_u₀ : φ u₀ = y := by simp [φ]
  have hφ_ample : ∀ w ∈ W_ample, φ w = g w := by
    intro w hw
    have hw_ne : w ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w).mp (hW_sub_N hw))).symm
    dsimp [φ]
    rw [if_neg hw_ne, if_pos hw]
  have hφ_other : ∀ v : V, v ≠ u₀ → v ∉ W_ample → φ v = ψ v := by
    intro v hv₀ hvW
    dsimp [φ]
    rw [if_neg hv₀, if_neg hvW]
  have hg_Ny : ∀ w ∈ W_ample, H.Adj y (g w) := by
    intro w hw
    exact (H.mem_neighborFinset y (g w)).mp (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem w hw)).1).1
  have hg_ne_y : ∀ w ∈ W_ample, g w ≠ y := fun w hw h_eq =>
    H.loopless.irrefl y (h_eq ▸ hg_Ny w hw)
  have hg_not_rem : ∀ w ∈ W_ample, g w ∉ W_rem.image ψ :=
    fun w hw => (Finset.mem_sdiff.mp (hg_mem w hw)).2
  have hg_not_R' : ∀ w ∈ W_ample, g w ∉ R'.image ψ := by
    intro w hw
    have h_cand := (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem w hw)).1).2
    rw [candSet, mem_filter] at h_cand
    exact h_cand.2.1
  have hg_not_other : ∀ w ∈ W_ample, g w ∉ (univ.erase u₀ \ W_ample).image ψ := by
    intro w hw h_im
    rcases mem_image.mp h_im with ⟨v, hv_mem, hv_eq⟩
    rcases Finset.mem_sdiff.mp hv_mem with ⟨hv_er, hv_not_W⟩
    by_cases hv_N : v ∈ G.neighborFinset u₀
    · exact hg_not_rem w hw (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv_N, hv_not_W⟩, hv_eq⟩)
    · exact hg_not_R' w hw (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv_er, hv_N⟩, hv_eq⟩)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_cases ha₀ : a = u₀
    · subst ha₀
      rw [hφ_u₀] at hab
      by_cases hb₀ : b = a
      · exact hb₀.symm
      · by_cases hbW : b ∈ W_ample
        · rw [hφ_ample b hbW] at hab
          exact absurd hab.symm (hg_ne_y b hbW)
        · rw [hφ_other b hb₀ hbW] at hab
          exact absurd (hab ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb₀, mem_univ b⟩, hbW⟩)) hy
    · by_cases hb₀ : b = u₀
      · subst hb₀
        rw [hφ_u₀] at hab
        by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW] at hab
          exact absurd hab (hg_ne_y a haW)
        · rw [hφ_other a ha₀ haW] at hab
          exact absurd (hab.symm ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha₀, mem_univ a⟩, haW⟩)) hy
      · by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW] at hab
          by_cases hbW : b ∈ W_ample
          · rw [hφ_ample b hbW] at hab
            exact hg_inj a haW b hbW hab
          · rw [hφ_other b hb₀ hbW] at hab
            exact absurd (hab ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb₀, mem_univ b⟩, hbW⟩))
              (hg_not_other a haW)
        · rw [hφ_other a ha₀ haW] at hab
          by_cases hbW : b ∈ W_ample
          · rw [hφ_ample b hbW] at hab
            exact absurd (hab.symm ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha₀, mem_univ a⟩, haW⟩))
              (hg_not_other b hbW)
          · rw [hφ_other b hb₀ hbW] at hab
            exact hψ_inj hab
  have hφ_hom : ∀ a b : V, (G.deleteIncidenceSet w₀).Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab
    rcases deleteIncidenceSet_adj.mp hab with ⟨hab_G, haw₀, hbw₀⟩
    by_cases ha₀ : a = u₀
    · subst ha₀
      have hb_er : b ∈ (G.neighborFinset a).erase w₀ :=
        mem_erase.mpr ⟨hbw₀, (G.mem_neighborFinset a b).mpr hab_G⟩
      by_cases hbW : b ∈ W_ample
      · rw [hφ_u₀, hφ_ample b hbW]
        exact hg_Ny b hbW
      · have hb₀ : b ≠ a := (G.ne_of_adj hab_G).symm
        rw [hφ_u₀, hφ_other b hb₀ hbW]
        exact hy_adj_rem b (Finset.mem_sdiff.mpr ⟨hb_er, hbW⟩)
    · by_cases hb₀ : b = u₀
      · subst hb₀
        have ha_er : a ∈ (G.neighborFinset b).erase w₀ :=
          mem_erase.mpr ⟨haw₀, (G.mem_neighborFinset b a).mpr hab_G.symm⟩
        by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW, hφ_u₀]
          exact (hg_Ny a haW).symm
        · rw [hφ_other a ha₀ haW, hφ_u₀]
          exact (hy_adj_rem a (Finset.mem_sdiff.mpr ⟨ha_er, haW⟩)).symm
      · by_cases haW : a ∈ W_ample
        · have haN : a ∈ G.neighborFinset u₀ := hW_sub_N haW
          have hb_er : b ∈ (G.neighborFinset a).erase u₀ :=
            mem_erase.mpr ⟨hb₀, (G.mem_neighborFinset a b).mpr hab_G⟩
          have hb_R' : b ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip haN hb_er
          have hb_not_W : b ∉ W_ample := fun h => (Finset.mem_sdiff.mp hb_R').2 (hW_sub_N h)
          rw [hφ_ample a haW, hφ_other b hb₀ hb_not_W]
          have h_cand := (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem a haW)).1).2
          rw [candSet, mem_filter] at h_cand
          exact h_cand.2.2 b hb_er
        · by_cases hbW : b ∈ W_ample
          · have hbN : b ∈ G.neighborFinset u₀ := hW_sub_N hbW
            have ha_er : a ∈ (G.neighborFinset b).erase u₀ :=
              mem_erase.mpr ⟨ha₀, (G.mem_neighborFinset b a).mpr hab_G.symm⟩
            have ha_R' : a ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip hbN ha_er
            rw [hφ_other a ha₀ haW, hφ_ample b hbW]
            have h_cand := (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem b hbW)).1).2
            rw [candSet, mem_filter] at h_cand
            exact (h_cand.2.2 a ha_er).symm
          · rw [hφ_other a ha₀ haW, hφ_other b hb₀ hbW]
            exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hab_G, ha₀, hb₀⟩)
  refine ⟨φ, mem_copyFunSet_iff.mpr ⟨hφ_inj, hφ_hom⟩, hφ_u₀, ?_⟩
  intro v hv
  rcases Finset.mem_sdiff.mp hv with ⟨hv_er, hv_not_W⟩
  exact hφ_other v (mem_erase.mp hv_er).1 hv_not_W

/-- **Universal Partial-Common-Neighborhood Greedy-SDR Obstruction Theorem**:
Let `G` be a bipartite graph, `H` be a `G`-free graph, `ψ ∈ copyFunSet G u₀ H`, and
`W_ample ⊆ G.neighborFinset u₀`. If `y ∈ W` avoids `(univ.erase u₀ \ W_ample).image ψ` and is
adjacent in `H` to `ψ u` for every fixed neighbor `u ∈ G.neighborFinset u₀ \ W_ample` (i.e. `y` lies
in the common neighborhood of `ψ(G.neighborFinset u₀ \ W_ample)`), then there must exist some
ample neighbor `u ∈ W_ample` such that
`#(H.neighborFinset y ∩ candSet G H u₀ u ψ) < G.degree u₀`. -/
lemma exists_mem_sdiff_neighborFinset_card_inter_candSet_lt
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ G.neighborFinset u₀)
    {y : W} (hy : y ∉ (univ.erase u₀ \ W_ample).image ψ)
    (hy_adj_rem : ∀ u ∈ G.neighborFinset u₀ \ W_ample, H.Adj y (ψ u)) :
    ∃ u ∈ W_ample, #(H.neighborFinset y ∩ candSet G H u₀ u ψ) < G.degree u₀ := by
  by_contra h_all
  have hy_ample : ∀ w ∈ W_ample, G.degree u₀ ≤ #(H.neighborFinset y ∩ candSet G H u₀ w ψ) := by
    intro w hw
    exact not_lt.mp fun h_lt => h_all ⟨w, hw, h_lt⟩
  have : Nonempty W := ⟨y⟩
  let W_rem : Finset V := G.neighborFinset u₀ \ W_ample
  let R' : Finset V := univ.erase u₀ \ G.neighborFinset u₀
  let F : V → Finset W := fun w => (H.neighborFinset y ∩ candSet G H u₀ w ψ) \ W_rem.image ψ
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  have h_card_split : #W_ample + #W_rem = G.degree u₀ := by
    rw [← card_neighborFinset_eq_degree, add_comm]
    exact card_sdiff_add_card_eq_card hW_sub
  have hF_card : ∀ w ∈ W_ample, #W_ample ≤ #(F w) := by
    intro w hw
    have h1 := hy_ample w hw
    have h2 : #(W_rem.image ψ) ≤ #W_rem := card_image_le
    have h3 : #(H.neighborFinset y ∩ candSet G H u₀ w ψ) ≤ #(F w) + #(W_rem.image ψ) := by
      have h_sub : H.neighborFinset y ∩ candSet G H u₀ w ψ ⊆ F w ∪ W_rem.image ψ := by
        intro z hz
        by_cases hz_in : z ∈ W_rem.image ψ
        · exact mem_union_right _ hz_in
        · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hz_in⟩)
      exact le_trans (card_le_card h_sub) (card_union_le _ _)
    omega
  rcases exists_injOn_of_card_le W_ample F hF_card with ⟨g, hg_inj, hg_mem⟩
  let φ : V → W := fun v =>
    if v = u₀ then y
    else if v ∈ W_ample then g v
    else ψ v
  have hφ_u₀ : φ u₀ = y := by simp [φ]
  have hφ_ample : ∀ w ∈ W_ample, φ w = g w := by
    intro w hw
    have hw_ne : w ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w).mp (hW_sub hw))).symm
    dsimp [φ]
    rw [if_neg hw_ne, if_pos hw]
  have hφ_other : ∀ v : V, v ≠ u₀ → v ∉ W_ample → φ v = ψ v := by
    intro v hv₀ hvW
    dsimp [φ]
    rw [if_neg hv₀, if_neg hvW]
  have hg_Ny : ∀ w ∈ W_ample, H.Adj y (g w) := by
    intro w hw
    exact (H.mem_neighborFinset y (g w)).mp (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem w hw)).1).1
  have hg_ne_y : ∀ w ∈ W_ample, g w ≠ y := fun w hw h_eq =>
    H.loopless.irrefl y (h_eq ▸ hg_Ny w hw)
  have hg_not_rem : ∀ w ∈ W_ample, g w ∉ W_rem.image ψ :=
    fun w hw => (Finset.mem_sdiff.mp (hg_mem w hw)).2
  have hg_not_R' : ∀ w ∈ W_ample, g w ∉ R'.image ψ := by
    intro w hw
    have h_cand := (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem w hw)).1).2
    rw [candSet, mem_filter] at h_cand
    exact h_cand.2.1
  have hg_not_other : ∀ w ∈ W_ample, g w ∉ (univ.erase u₀ \ W_ample).image ψ := by
    intro w hw h_im
    rcases mem_image.mp h_im with ⟨v, hv_mem, hv_eq⟩
    rcases Finset.mem_sdiff.mp hv_mem with ⟨hv_er, hv_not_W⟩
    by_cases hv_N : v ∈ G.neighborFinset u₀
    · exact hg_not_rem w hw (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv_N, hv_not_W⟩, hv_eq⟩)
    · exact hg_not_R' w hw (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv_er, hv_N⟩, hv_eq⟩)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_cases ha₀ : a = u₀
    · subst ha₀
      rw [hφ_u₀] at hab
      by_cases hb₀ : b = a
      · exact hb₀.symm
      · by_cases hbW : b ∈ W_ample
        · rw [hφ_ample b hbW] at hab
          exact absurd hab.symm (hg_ne_y b hbW)
        · rw [hφ_other b hb₀ hbW] at hab
          exact absurd (hab ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb₀, mem_univ b⟩, hbW⟩)) hy
    · by_cases hb₀ : b = u₀
      · subst hb₀
        rw [hφ_u₀] at hab
        by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW] at hab
          exact absurd hab (hg_ne_y a haW)
        · rw [hφ_other a ha₀ haW] at hab
          exact absurd (hab.symm ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha₀, mem_univ a⟩, haW⟩)) hy
      · by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW] at hab
          by_cases hbW : b ∈ W_ample
          · rw [hφ_ample b hbW] at hab
            exact hg_inj a haW b hbW hab
          · rw [hφ_other b hb₀ hbW] at hab
            exact absurd (hab ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb₀, mem_univ b⟩, hbW⟩))
              (hg_not_other a haW)
        · rw [hφ_other a ha₀ haW] at hab
          by_cases hbW : b ∈ W_ample
          · rw [hφ_ample b hbW] at hab
            exact absurd (hab.symm ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha₀, mem_univ a⟩, haW⟩))
              (hg_not_other b hbW)
          · rw [hφ_other b hb₀ hbW] at hab
            exact hψ_inj hab
  have hφ_hom : ∀ a b : V, G.Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab_G
    by_cases ha₀ : a = u₀
    · subst ha₀
      have hb_N : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab_G
      by_cases hbW : b ∈ W_ample
      · rw [hφ_u₀, hφ_ample b hbW]
        exact hg_Ny b hbW
      · have hb₀ : b ≠ a := (G.ne_of_adj hab_G).symm
        rw [hφ_u₀, hφ_other b hb₀ hbW]
        exact hy_adj_rem b (Finset.mem_sdiff.mpr ⟨hb_N, hbW⟩)
    · by_cases hb₀ : b = u₀
      · subst hb₀
        have ha_N : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab_G.symm
        by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW, hφ_u₀]
          exact (hg_Ny a haW).symm
        · rw [hφ_other a ha₀ haW, hφ_u₀]
          exact (hy_adj_rem a (Finset.mem_sdiff.mpr ⟨ha_N, haW⟩)).symm
      · by_cases haW : a ∈ W_ample
        · have haN : a ∈ G.neighborFinset u₀ := hW_sub haW
          have hb_er : b ∈ (G.neighborFinset a).erase u₀ :=
            mem_erase.mpr ⟨hb₀, (G.mem_neighborFinset a b).mpr hab_G⟩
          have hb_R' : b ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip haN hb_er
          have hb_not_W : b ∉ W_ample := fun h => (Finset.mem_sdiff.mp hb_R').2 (hW_sub h)
          rw [hφ_ample a haW, hφ_other b hb₀ hb_not_W]
          have h_cand := (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem a haW)).1).2
          rw [candSet, mem_filter] at h_cand
          exact h_cand.2.2 b hb_er
        · by_cases hbW : b ∈ W_ample
          · have hbN : b ∈ G.neighborFinset u₀ := hW_sub hbW
            have ha_er : a ∈ (G.neighborFinset b).erase u₀ :=
              mem_erase.mpr ⟨ha₀, (G.mem_neighborFinset b a).mpr hab_G.symm⟩
            rw [hφ_other a ha₀ haW, hφ_ample b hbW]
            have h_cand := (mem_inter.mp (Finset.mem_sdiff.mp (hg_mem b hbW)).1).2
            rw [candSet, mem_filter] at h_cand
            exact (h_cand.2.2 a ha_er).symm
          · rw [hφ_other a ha₀ haW, hφ_other b hb₀ hbW]
            exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hab_G, ha₀, hb₀⟩)
  exact hH_free ⟨⟨⟨φ, @hφ_hom⟩, hφ_inj⟩⟩

/-- **Joint Candidate Intersection Degree Bound**:
Let `G` be a bipartite graph, `H` be a `G`-free graph, `ψ ∈ copyFunSet G u₀ H`, and
`W_ample ⊆ G.neighborFinset u₀`. If `X ⊆ W` satisfies `X ⊆ candSet G H u₀ w ψ` for all
`w ∈ W_ample`, then for every vertex `y ∉ (univ.erase u₀ \ W_ample).image ψ` that is adjacent in `H`
to `ψ u` for all `u ∈ G.neighborFinset u₀ \ W_ample`, we have
`#(H.neighborFinset y ∩ X) < G.degree u₀` (provided `W_ample` is nonempty, or `G.degree u₀ > 0`). -/
lemma card_inter_lt_degree_of_subset_candSet_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ G.neighborFinset u₀)
    {X : Finset W} (hX : ∀ w ∈ W_ample, X ⊆ candSet G H u₀ w ψ)
    {y : W} (hy : y ∉ (univ.erase u₀ \ W_ample).image ψ)
    (hy_adj_rem : ∀ u ∈ G.neighborFinset u₀ \ W_ample, H.Adj y (ψ u)) :
    #(H.neighborFinset y ∩ X) < G.degree u₀ := by
  rcases exists_mem_sdiff_neighborFinset_card_inter_candSet_lt
    h_bip hH_free hψ hW_sub hy hy_adj_rem with ⟨w, hw, hw_lt⟩
  exact lt_of_le_of_lt (card_le_card (inter_subset_inter_left (hX w hw))) hw_lt

/-- **Bipartite Edge-Counting Bound Between Joint Candidates and Partial Common Neighborhood**:
Let `G` be a bipartite graph, `H` be a `G`-free graph, `ψ ∈ copyFunSet G u₀ H`, and
`W_ample ⊆ G.neighborFinset u₀`. Suppose `X ⊆ W` satisfies `X ⊆ candSet G H u₀ w ψ` for all
`w ∈ W_ample`, `Y ⊆ W` lies in the common neighborhood of `ψ(G.neighborFinset u₀ \ W_ample)`, and
every `x ∈ X` has at least `d_Y` neighbors in `Y`. Then
`#X * (d_Y - Fintype.card V) ≤ #Y * G.degree u₀`. -/
lemma mul_sub_card_le_mul_of_subset_candSet_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ G.neighborFinset u₀)
    {X Y : Finset W} (hX : ∀ w ∈ W_ample, X ⊆ candSet G H u₀ w ψ)
    (hY : ∀ y ∈ Y, ∀ u ∈ G.neighborFinset u₀ \ W_ample, H.Adj y (ψ u))
    {d_Y : ℕ} (hd : ∀ x ∈ X, d_Y ≤ #(H.neighborFinset x ∩ Y)) :
    #X * (d_Y - Fintype.card V) ≤ #Y * G.degree u₀ := by
  let R_im := (univ.erase u₀ \ W_ample).image ψ
  let Y' := Y \ R_im
  have hR_card : #R_im ≤ Fintype.card V :=
    le_trans card_image_le (card_le_univ _)
  have h_lhs : #X * (d_Y - Fintype.card V) ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ Y') := by
    calc #X * (d_Y - Fintype.card V)
      _ = ∑ _x ∈ X, (d_Y - Fintype.card V) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ Y') := by
          apply sum_le_sum
          intro x hx
          have hx_deg := hd x hx
          have h_sub : H.neighborFinset x ∩ Y ⊆ (H.neighborFinset x ∩ Y') ∪ R_im := by
            intro y hy
            rcases mem_inter.mp hy with ⟨hyN, hyY⟩
            by_cases hyR : y ∈ R_im
            · exact mem_union_right _ hyR
            · exact mem_union_left _ (mem_inter.mpr ⟨hyN, Finset.mem_sdiff.mpr ⟨hyY, hyR⟩⟩)
          have h1 : #(H.neighborFinset x ∩ Y) ≤ #(H.neighborFinset x ∩ Y') + #R_im :=
            le_trans (card_le_card h_sub) (card_union_le _ _)
          omega
  have h_upper : (∑ y ∈ Y', #(H.neighborFinset y ∩ X)) ≤ #Y * G.degree u₀ := by
    calc (∑ y ∈ Y', #(H.neighborFinset y ∩ X))
      _ ≤ ∑ _ ∈ Y', G.degree u₀ := by
        apply sum_le_sum
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyY, hy_not_R⟩
        exact le_of_lt (card_inter_lt_degree_of_subset_candSet_sdiff
          h_bip hH_free hψ hW_sub hX hy_not_R (hY y hyY))
      _ = #Y' * G.degree u₀ := by rw [sum_const, smul_eq_mul]
      _ ≤ #Y * G.degree u₀ := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  rw [← sum_inter_neighborFinset_comm] at h_lhs
  exact le_trans h_lhs h_upper

/-- **Sharpened Partial-Common-Neighborhood Greedy-SDR Obstruction Theorem**:
Let `G` be a bipartite graph, `H` be a `G`-free graph, `ψ ∈ copyFunSet G u₀ H`, and
`W_ample ⊆ G.neighborFinset u₀`. If `y ∈ W` avoids `(univ.erase u₀ \ W_ample).image ψ` and is
adjacent in `H` to `ψ u` for every fixed neighbor `u ∈ G.neighborFinset u₀ \ W_ample`, then there
must exist some `w ∈ W_ample` such that
`#(H.neighborFinset y ∩ (candSet G H u₀ w ψ \ (G.neighborFinset u₀ \ W_ample).image ψ)) < #W_ample`. -/
lemma exists_mem_sdiff_neighborFinset_card_inter_candSet_sdiff_lt
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ G.neighborFinset u₀)
    {y : W} (hy : y ∉ (univ.erase u₀ \ W_ample).image ψ)
    (hy_adj_rem : ∀ u ∈ G.neighborFinset u₀ \ W_ample, H.Adj y (ψ u)) :
    ∃ w ∈ W_ample,
      #(H.neighborFinset y ∩ (candSet G H u₀ w ψ \ (G.neighborFinset u₀ \ W_ample).image ψ)) <
        #W_ample := by
  by_contra h_all
  have : Nonempty W := ⟨y⟩
  let W_rem : Finset V := G.neighborFinset u₀ \ W_ample
  let R' : Finset V := univ.erase u₀ \ G.neighborFinset u₀
  let F : V → Finset W := fun w =>
    H.neighborFinset y ∩ (candSet G H u₀ w ψ \ W_rem.image ψ)
  have hF_card : ∀ w ∈ W_ample, #W_ample ≤ #(F w) := by
    intro w hw
    exact not_lt.mp fun h_lt => h_all ⟨w, hw, h_lt⟩
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  rcases exists_injOn_of_card_le W_ample F hF_card with ⟨g, hg_inj, hg_mem⟩
  let φ : V → W := fun v =>
    if v = u₀ then y
    else if v ∈ W_ample then g v
    else ψ v
  have hφ_u₀ : φ u₀ = y := by simp [φ]
  have hφ_ample : ∀ w ∈ W_ample, φ w = g w := by
    intro w hw
    have hw_ne : w ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ w).mp (hW_sub hw))).symm
    dsimp [φ]
    rw [if_neg hw_ne, if_pos hw]
  have hφ_other : ∀ v : V, v ≠ u₀ → v ∉ W_ample → φ v = ψ v := by
    intro v hv₀ hvW
    dsimp [φ]
    rw [if_neg hv₀, if_neg hvW]
  have hg_Ny : ∀ w ∈ W_ample, H.Adj y (g w) := by
    intro w hw
    exact (H.mem_neighborFinset y (g w)).mp (mem_inter.mp (hg_mem w hw)).1
  have hg_ne_y : ∀ w ∈ W_ample, g w ≠ y := fun w hw h_eq =>
    H.loopless.irrefl y (h_eq ▸ hg_Ny w hw)
  have hg_not_rem : ∀ w ∈ W_ample, g w ∉ W_rem.image ψ :=
    fun w hw => (Finset.mem_sdiff.mp (mem_inter.mp (hg_mem w hw)).2).2
  have hg_not_R' : ∀ w ∈ W_ample, g w ∉ R'.image ψ := by
    intro w hw
    have h_cand := (Finset.mem_sdiff.mp (mem_inter.mp (hg_mem w hw)).2).1
    rw [candSet, mem_filter] at h_cand
    exact h_cand.2.1
  have hg_not_other : ∀ w ∈ W_ample, g w ∉ (univ.erase u₀ \ W_ample).image ψ := by
    intro w hw h_im
    rcases mem_image.mp h_im with ⟨v, hv_mem, hv_eq⟩
    rcases Finset.mem_sdiff.mp hv_mem with ⟨hv_er, hv_not_W⟩
    by_cases hv_N : v ∈ G.neighborFinset u₀
    · exact hg_not_rem w hw (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv_N, hv_not_W⟩, hv_eq⟩)
    · exact hg_not_R' w hw (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv_er, hv_N⟩, hv_eq⟩)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_cases ha₀ : a = u₀
    · subst ha₀
      rw [hφ_u₀] at hab
      by_cases hb₀ : b = a
      · exact hb₀.symm
      · by_cases hbW : b ∈ W_ample
        · rw [hφ_ample b hbW] at hab
          exact absurd hab.symm (hg_ne_y b hbW)
        · rw [hφ_other b hb₀ hbW] at hab
          exact absurd (hab ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb₀, mem_univ b⟩, hbW⟩)) hy
    · by_cases hb₀ : b = u₀
      · subst hb₀
        rw [hφ_u₀] at hab
        by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW] at hab
          exact absurd hab (hg_ne_y a haW)
        · rw [hφ_other a ha₀ haW] at hab
          exact absurd (hab.symm ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha₀, mem_univ a⟩, haW⟩)) hy
      · by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW] at hab
          by_cases hbW : b ∈ W_ample
          · rw [hφ_ample b hbW] at hab
            exact hg_inj a haW b hbW hab
          · rw [hφ_other b hb₀ hbW] at hab
            exact absurd (hab ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb₀, mem_univ b⟩, hbW⟩))
              (hg_not_other a haW)
        · rw [hφ_other a ha₀ haW] at hab
          by_cases hbW : b ∈ W_ample
          · rw [hφ_ample b hbW] at hab
            exact absurd (hab.symm ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha₀, mem_univ a⟩, haW⟩))
              (hg_not_other b hbW)
          · rw [hφ_other b hb₀ hbW] at hab
            exact hψ_inj hab
  have hφ_hom : ∀ a b : V, G.Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab_G
    by_cases ha₀ : a = u₀
    · subst ha₀
      have hb_N : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab_G
      by_cases hbW : b ∈ W_ample
      · rw [hφ_u₀, hφ_ample b hbW]
        exact hg_Ny b hbW
      · have hb₀ : b ≠ a := (G.ne_of_adj hab_G).symm
        rw [hφ_u₀, hφ_other b hb₀ hbW]
        exact hy_adj_rem b (Finset.mem_sdiff.mpr ⟨hb_N, hbW⟩)
    · by_cases hb₀ : b = u₀
      · subst hb₀
        have ha_N : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab_G.symm
        by_cases haW : a ∈ W_ample
        · rw [hφ_ample a haW, hφ_u₀]
          exact (hg_Ny a haW).symm
        · rw [hφ_other a ha₀ haW, hφ_u₀]
          exact (hy_adj_rem a (Finset.mem_sdiff.mpr ⟨ha_N, haW⟩)).symm
      · by_cases haW : a ∈ W_ample
        · have haN : a ∈ G.neighborFinset u₀ := hW_sub haW
          have hb_er : b ∈ (G.neighborFinset a).erase u₀ :=
            mem_erase.mpr ⟨hb₀, (G.mem_neighborFinset a b).mpr hab_G⟩
          have hb_R' : b ∈ R' := erase_neighborFinset_subset_sdiff_of_isBipartite h_bip haN hb_er
          have hb_not_W : b ∉ W_ample := fun h => (Finset.mem_sdiff.mp hb_R').2 (hW_sub h)
          rw [hφ_ample a haW, hφ_other b hb₀ hb_not_W]
          have h_cand := (Finset.mem_sdiff.mp (mem_inter.mp (hg_mem a haW)).2).1
          rw [candSet, mem_filter] at h_cand
          exact h_cand.2.2 b hb_er
        · by_cases hbW : b ∈ W_ample
          · have hbN : b ∈ G.neighborFinset u₀ := hW_sub hbW
            have ha_er : a ∈ (G.neighborFinset b).erase u₀ :=
              mem_erase.mpr ⟨ha₀, (G.mem_neighborFinset b a).mpr hab_G.symm⟩
            rw [hφ_other a ha₀ haW, hφ_ample b hbW]
            have h_cand := (Finset.mem_sdiff.mp (mem_inter.mp (hg_mem b hbW)).2).1
            rw [candSet, mem_filter] at h_cand
            exact (h_cand.2.2 a ha_er).symm
          · rw [hφ_other a ha₀ haW, hφ_other b hb₀ hbW]
            exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hab_G, ha₀, hb₀⟩)
  exact hH_free ⟨⟨⟨φ, @hφ_hom⟩, hφ_inj⟩⟩

/-- **Sharpened Joint Candidate Intersection Degree Bound (`< #W_ample`)**:
If `X ⊆ candSet G H u₀ w ψ \ (G.neighborFinset u₀ \ W_ample).image ψ` for all `w ∈ W_ample`, then
every vertex `y ∉ (univ.erase u₀ \ W_ample).image ψ` in the common neighborhood of
`ψ(G.neighborFinset u₀ \ W_ample)` has `#(H.neighborFinset y ∩ X) < #W_ample` (in particular,
`#(H.neighborFinset y ∩ X) ≤ #W_ample - 1`). -/
lemma card_inter_lt_card_of_subset_candSet_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ G.neighborFinset u₀)
    {X : Finset W}
    (hX : ∀ w ∈ W_ample, X ⊆ candSet G H u₀ w ψ \ (G.neighborFinset u₀ \ W_ample).image ψ)
    {y : W} (hy : y ∉ (univ.erase u₀ \ W_ample).image ψ)
    (hy_adj_rem : ∀ u ∈ G.neighborFinset u₀ \ W_ample, H.Adj y (ψ u)) :
    #(H.neighborFinset y ∩ X) < #W_ample := by
  rcases exists_mem_sdiff_neighborFinset_card_inter_candSet_sdiff_lt
    h_bip hH_free hψ hW_sub hy hy_adj_rem with ⟨w, hw, hw_lt⟩
  exact lt_of_le_of_lt (card_le_card (inter_subset_inter_left (hX w hw))) hw_lt

/-- **Sharpened Bipartite Edge-Counting Bound (`#X * (d_Y - q) ≤ #Y * (#W_ample - 1)`)**:
If `X ⊆ candSet G H u₀ w ψ \ (G.neighborFinset u₀ \ W_ample).image ψ` for all `w ∈ W_ample`,
`Y` lies in the common neighborhood of `ψ(G.neighborFinset u₀ \ W_ample)`, and every `x ∈ X` has
at least `d_Y` neighbors in `Y`, then
`#X * (d_Y - Fintype.card V) ≤ #Y * (#W_ample - 1)`. -/
lemma mul_sub_card_le_mul_pred_of_subset_candSet_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ G.neighborFinset u₀)
    {X Y : Finset W}
    (hX : ∀ w ∈ W_ample, X ⊆ candSet G H u₀ w ψ \ (G.neighborFinset u₀ \ W_ample).image ψ)
    (hY : ∀ y ∈ Y, ∀ u ∈ G.neighborFinset u₀ \ W_ample, H.Adj y (ψ u))
    {d_Y : ℕ} (hd : ∀ x ∈ X, d_Y ≤ #(H.neighborFinset x ∩ Y)) :
    #X * (d_Y - Fintype.card V) ≤ #Y * (#W_ample - 1) := by
  let R_im := (univ.erase u₀ \ W_ample).image ψ
  let Y' := Y \ R_im
  have hR_card : #R_im ≤ Fintype.card V :=
    le_trans card_image_le (card_le_univ _)
  have h_lhs : #X * (d_Y - Fintype.card V) ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ Y') := by
    calc #X * (d_Y - Fintype.card V)
      _ = ∑ _x ∈ X, (d_Y - Fintype.card V) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ X, #(H.neighborFinset x ∩ Y') := by
          apply sum_le_sum
          intro x hx
          have hx_deg := hd x hx
          have h_sub : H.neighborFinset x ∩ Y ⊆ (H.neighborFinset x ∩ Y') ∪ R_im := by
            intro y hy
            rcases mem_inter.mp hy with ⟨hyN, hyY⟩
            by_cases hyR : y ∈ R_im
            · exact mem_union_right _ hyR
            · exact mem_union_left _ (mem_inter.mpr ⟨hyN, Finset.mem_sdiff.mpr ⟨hyY, hyR⟩⟩)
          have h1 : #(H.neighborFinset x ∩ Y) ≤ #(H.neighborFinset x ∩ Y') + #R_im :=
            le_trans (card_le_card h_sub) (card_union_le _ _)
          omega
  have h_upper : (∑ y ∈ Y', #(H.neighborFinset y ∩ X)) ≤ #Y * (#W_ample - 1) := by
    calc (∑ y ∈ Y', #(H.neighborFinset y ∩ X))
      _ ≤ ∑ _ ∈ Y', (#W_ample - 1) := by
        apply sum_le_sum
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyY, hy_not_R⟩
        have h_lt := card_inter_lt_card_of_subset_candSet_sdiff
          h_bip hH_free hψ hW_sub hX hy_not_R (hY y hyY)
        omega
      _ = #Y' * (#W_ample - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ #Y * (#W_ample - 1) := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  rw [← sum_inter_neighborFinset_comm] at h_lhs
  exact le_trans h_lhs h_upper

/-- **Rectangle Bounded-Degree Sparsity Theorem**:
For any `ψ ∈ copyFunSet G u₀ H`, `w₀ ∈ G.neighborFinset u₀`, and any candidate
`x ∈ candSet G H u₀ w₀ ψ \ ((G.neighborFinset u₀).erase w₀).image ψ`, every neighbor of `x` in the
common neighborhood `Y` of `ψ((G.neighborFinset u₀).erase w₀)` must lie in
`(univ.erase u₀ \ {w₀}).image ψ`; in particular, `#(H.neighborFinset x ∩ Y) ≤ Fintype.card V`. -/
lemma card_inter_common_neighbor_le_of_mem_candSet_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} (hw₀ : w₀ ∈ G.neighborFinset u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {x : W} (hx : x ∈ candSet G H u₀ w₀ ψ \ ((G.neighborFinset u₀).erase w₀).image ψ)
    {Y : Finset W} (hY : ∀ y ∈ Y, ∀ u ∈ (G.neighborFinset u₀).erase w₀, H.Adj y (ψ u)) :
    #(H.neighborFinset x ∩ Y) ≤ Fintype.card V := by
  have h_sub : H.neighborFinset x ∩ Y ⊆ (univ.erase u₀ \ {w₀}).image ψ := by
    intro y hy
    rcases mem_inter.mp hy with ⟨hyN, hyY⟩
    by_contra hy_not_im
    have hW_sub : ({w₀} : Finset V) ⊆ G.neighborFinset u₀ := singleton_subset_iff.mpr hw₀
    have h_sdiff_eq : G.neighborFinset u₀ \ {w₀} = (G.neighborFinset u₀).erase w₀ :=
      sdiff_singleton_eq_erase w₀ (G.neighborFinset u₀)
    have hX : ∀ w ∈ ({w₀} : Finset V),
        ({x} : Finset W) ⊆ candSet G H u₀ w ψ \ (G.neighborFinset u₀ \ {w₀}).image ψ := by
      intro w hw
      rw [mem_singleton.mp hw, h_sdiff_eq]
      exact singleton_subset_iff.mpr hx
    have h_lt := card_inter_lt_card_of_subset_candSet_sdiff h_bip hH_free hψ hW_sub hX hy_not_im
      (fun u hu => hY y hyY u (h_sdiff_eq ▸ hu))
    have h_mem : x ∈ H.neighborFinset y ∩ {x} :=
      mem_inter.mpr ⟨(H.mem_neighborFinset y x).mpr ((H.mem_neighborFinset x y).mp hyN).symm,
        mem_singleton_self x⟩
    have h_pos : 1 ≤ #(H.neighborFinset y ∩ {x}) := card_pos.mpr ⟨x, h_mem⟩
    rw [card_singleton] at h_lt
    omega
  exact le_trans (card_le_card h_sub) (le_trans card_image_le (card_le_univ _))

/-- **Two-Step Partial-Common-Neighborhood Obstruction Theorem**:
Let `G` be a bipartite graph, `H` be a `G`-free graph, `v₂ ∈ G.neighborFinset v₁`, and
`ψ ∈ copyFunSet G v₁ H`. Suppose `y₂ ∈ candSet G H v₂ v₁ ψ` avoids `(univ.erase v₁).image ψ`,
and `W_ample ⊆ (G.neighborFinset v₂).erase v₁`. Then for every `y₃` avoiding
`((univ.erase v₁).erase v₂ \ W_ample).image ψ` that is adjacent in `H` to `y₂` and to `ψ u'`
for all `u' ∈ (G.neighborFinset v₂).erase v₁ \ W_ample`, there exists `w ∈ W_ample` such that
`#(H.neighborFinset y₃ ∩ candSet G H v₂ w ψ) < G.degree v₂`. -/
lemma exists_mem_sdiff_neighborFinset_card_inter_candSet_lt_of_mem_candSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁).image ψ)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ (G.neighborFinset v₂).erase v₁)
    {y₃ : W} (hy₃ : y₃ ∉ ((univ.erase v₁).erase v₂ \ W_ample).image ψ)
    (hadj₂₃ : H.Adj y₃ y₂)
    (hy₃_adj_rem : ∀ u' ∈ (G.neighborFinset v₂).erase v₁ \ W_ample, H.Adj y₃ (ψ u')) :
    ∃ w ∈ W_ample, #(H.neighborFinset y₃ ∩ candSet G H v₂ w ψ) < G.degree v₂ := by
  rcases update_hole_mem_copyFunSet_of_mem_candSet h_bip hv₂ hψ hy₂_cand hy₂_not_im with
    ⟨hψ'_mem, hψ'_cand⟩
  let ψ' := Function.update ψ v₁ y₂
  have hW_sub_N : W_ample ⊆ G.neighborFinset v₂ := Subset.trans hW_sub (erase_subset _ _)
  have hy₃_not_im' : y₃ ∉ (univ.erase v₂ \ W_ample).image ψ' := by
    intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_mem, hv_eq⟩
    rcases Finset.mem_sdiff.mp hv_mem with ⟨hv_er₂, hv_not_W⟩
    by_cases hv₁ : v = v₁
    · subst hv₁
      simp only [ψ', Function.update_self] at hv_eq
      exact H.ne_of_adj hadj₂₃ hv_eq.symm
    · simp only [ψ', Function.update_of_ne hv₁] at hv_eq
      have hv_er₁₂ : v ∈ (univ.erase v₁).erase v₂ \ W_ample :=
        Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hv_er₂).1, mem_erase.mpr ⟨hv₁, mem_univ v⟩⟩,
          hv_not_W⟩
      exact hy₃ (mem_image.mpr ⟨v, hv_er₁₂, hv_eq⟩)
  have hy₃_adj_rem' : ∀ u' ∈ G.neighborFinset v₂ \ W_ample, H.Adj y₃ (ψ' u') := by
    intro u' hu'
    rcases Finset.mem_sdiff.mp hu' with ⟨hu'_N, hu'_not_W⟩
    by_cases hu'₁ : u' = v₁
    · subst hu'₁
      simp only [ψ', Function.update_self]
      exact hadj₂₃
    · simp only [ψ', Function.update_of_ne hu'₁]
      exact hy₃_adj_rem u' (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu'₁, hu'_N⟩, hu'_not_W⟩)
  rcases exists_mem_sdiff_neighborFinset_card_inter_candSet_lt
    h_bip hH_free hψ'_mem hW_sub_N hy₃_not_im' hy₃_adj_rem' with ⟨w, hw, hw_lt⟩
  rw [hψ'_cand w (hW_sub_N hw)] at hw_lt
  exact ⟨w, hw, hw_lt⟩

/-- **Bipartite Dual-Candidate Non-Adjacency Theorem**:
For any edge `v₁ ~ v₂` of a bipartite graph `G` and any `ψ ∈ copyFunSet G v₁ H` in a `G`-free
graph `H`, if `y₂ ∈ candSet G H v₂ v₁ ψ` avoids `(univ.erase v₁).image ψ` and
`y₃ ∈ candSet G H v₁ v₂ ψ` avoids `((G.neighborFinset v₁).erase v₂).image ψ`, then
`¬ H.Adj y₃ y₂`. -/
lemma not_adj_of_mem_candSet_swap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ y₃ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁ \ G.neighborFinset v₁).image ψ)
    (hy₃_cand : y₃ ∈ candSet G H v₁ v₂ ψ)
    (hy₃_not_im : y₃ ∉ ((G.neighborFinset v₁).erase v₂).image ψ) :
    ¬ H.Adj y₃ y₂ := by
  intro hadj₂₃
  rw [candSet, mem_filter] at hy₂_cand
  have h_sub := (inter_candSet_subset_image_erase hH_free hv₂ hψ hy₂_not_im hy₂_cand.2.2).1
  exact hy₃_not_im (h_sub (mem_inter.mpr ⟨(H.mem_neighborFinset y₂ y₃).mpr hadj₂₃.symm, hy₃_cand⟩))

/-- **Dual-Candidate Neighborhood Intersection Bound**:
For any edge `v₁ ~ v₂` of a bipartite graph `G`, `ψ ∈ copyFunSet G v₁ H` in a `G`-free graph `H`,
and `y₂ ∈ candSet G H v₂ v₁ ψ` avoiding `(univ.erase v₁ \ G.neighborFinset v₁).image ψ`, we have
`H.neighborFinset y₂ ∩ candSet G H v₁ v₂ ψ ⊆ ((G.neighborFinset v₁).erase v₂).image ψ` and
`#(H.neighborFinset y₂ ∩ candSet G H v₁ v₂ ψ) < G.degree v₁`. -/
lemma card_inter_candSet_swap_lt
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁ \ G.neighborFinset v₁).image ψ) :
    #(H.neighborFinset y₂ ∩ candSet G H v₁ v₂ ψ) < G.degree v₁ := by
  rw [candSet, mem_filter] at hy₂_cand
  exact (inter_candSet_subset_image_erase hH_free hv₂ hψ hy₂_not_im hy₂_cand.2.2).2

/-- **Sharpened Two-Step Partial-Common-Neighborhood Obstruction Theorem (`< #W_ample`)**:
Let `G` be a bipartite graph, `H` be a `G`-free graph, `v₂ ∈ G.neighborFinset v₁`, and
`ψ ∈ copyFunSet G v₁ H`. Suppose `y₂ ∈ candSet G H v₂ v₁ ψ` avoids `(univ.erase v₁).image ψ`,
and `W_ample ⊆ (G.neighborFinset v₂).erase v₁`. Then for every `y₃` avoiding
`((univ.erase v₁).erase v₂ \ W_ample).image ψ` that is adjacent in `H` to `y₂` and to `ψ u'`
for all `u' ∈ (G.neighborFinset v₂).erase v₁ \ W_ample`, there exists `w ∈ W_ample` such that
`#(H.neighborFinset y₃ ∩ (candSet G H v₂ w ψ \ insert y₂ (((G.neighborFinset v₂).erase v₁ \ W_ample).image ψ))) < #W_ample`. -/
lemma exists_mem_sdiff_neighborFinset_card_inter_candSet_sdiff_lt_of_mem_candSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁).image ψ)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ (G.neighborFinset v₂).erase v₁)
    {y₃ : W} (hy₃ : y₃ ∉ ((univ.erase v₁).erase v₂ \ W_ample).image ψ)
    (hadj₂₃ : H.Adj y₃ y₂)
    (hy₃_adj_rem : ∀ u' ∈ (G.neighborFinset v₂).erase v₁ \ W_ample, H.Adj y₃ (ψ u')) :
    ∃ w ∈ W_ample,
      #(H.neighborFinset y₃ ∩
        (candSet G H v₂ w ψ \ insert y₂ (((G.neighborFinset v₂).erase v₁ \ W_ample).image ψ))) <
        #W_ample := by
  rcases update_hole_mem_copyFunSet_of_mem_candSet h_bip hv₂ hψ hy₂_cand hy₂_not_im with
    ⟨hψ'_mem, hψ'_cand⟩
  let ψ' := Function.update ψ v₁ y₂
  have hW_sub_N : W_ample ⊆ G.neighborFinset v₂ := Subset.trans hW_sub (erase_subset _ _)
  have hy₃_not_im' : y₃ ∉ (univ.erase v₂ \ W_ample).image ψ' := by
    intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_mem, hv_eq⟩
    rcases Finset.mem_sdiff.mp hv_mem with ⟨hv_er₂, hv_not_W⟩
    by_cases hv₁ : v = v₁
    · subst hv₁
      simp only [ψ', Function.update_self] at hv_eq
      exact H.ne_of_adj hadj₂₃ hv_eq.symm
    · simp only [ψ', Function.update_of_ne hv₁] at hv_eq
      have hv_er₁₂ : v ∈ (univ.erase v₁).erase v₂ \ W_ample :=
        Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hv_er₂).1, mem_erase.mpr ⟨hv₁, mem_univ v⟩⟩,
          hv_not_W⟩
      exact hy₃ (mem_image.mpr ⟨v, hv_er₁₂, hv_eq⟩)
  have hy₃_adj_rem' : ∀ u' ∈ G.neighborFinset v₂ \ W_ample, H.Adj y₃ (ψ' u') := by
    intro u' hu'
    rcases Finset.mem_sdiff.mp hu' with ⟨hu'_N, hu'_not_W⟩
    by_cases hu'₁ : u' = v₁
    · subst hu'₁
      simp only [ψ', Function.update_self]
      exact hadj₂₃
    · simp only [ψ', Function.update_of_ne hu'₁]
      exact hy₃_adj_rem u' (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu'₁, hu'_N⟩, hu'_not_W⟩)
  rcases exists_mem_sdiff_neighborFinset_card_inter_candSet_sdiff_lt
    h_bip hH_free hψ'_mem hW_sub_N hy₃_not_im' hy₃_adj_rem' with ⟨w, hw, hw_lt⟩
  rw [hψ'_cand w (hW_sub_N hw)] at hw_lt
  have h_im_sub : (G.neighborFinset v₂ \ W_ample).image ψ' ⊆
      insert y₂ (((G.neighborFinset v₂).erase v₁ \ W_ample).image ψ) := by
    intro z hz
    rcases mem_image.mp hz with ⟨u', hu', rfl⟩
    rcases Finset.mem_sdiff.mp hu' with ⟨hu'_N, hu'_not_W⟩
    by_cases hu'₁ : u' = v₁
    · subst hu'₁
      simp only [ψ', Function.update_self]
      exact mem_insert_self y₂ _
    · simp only [ψ', Function.update_of_ne hu'₁]
      exact mem_insert_of_mem (mem_image.mpr
        ⟨u', Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu'₁, hu'_N⟩, hu'_not_W⟩, rfl⟩)
  have h_sub_inter :
      H.neighborFinset y₃ ∩
        (candSet G H v₂ w ψ \ insert y₂ (((G.neighborFinset v₂).erase v₁ \ W_ample).image ψ)) ⊆
      H.neighborFinset y₃ ∩ (candSet G H v₂ w ψ \ (G.neighborFinset v₂ \ W_ample).image ψ') :=
    inter_subset_inter_left (sdiff_subset_sdiff Subset.rfl h_im_sub)
  exact ⟨w, hw, lt_of_le_of_lt (card_le_card h_sub_inter) hw_lt⟩

/-- **Two-Step Candidate Codegree Bound (`W_ample = {v₃}`)**:
For any 2-edge path `v₁ - v₂ - v₃` in a bipartite graph `G` (`v₂ ∈ G.neighborFinset v₁` and
`v₃ ∈ (G.neighborFinset v₂).erase v₁`), any `ψ ∈ copyFunSet G v₁ H` in a `G`-free graph `H`,
any `y₂ ∈ candSet G H v₂ v₁ ψ` avoiding `(univ.erase v₁).image ψ`, and any
`y₄ ∈ candSet G H v₂ v₃ ψ \ insert y₂ ((((G.neighborFinset v₂).erase v₁).erase v₃).image ψ)`,
every common neighbor `y₃ ∈ H.neighborFinset y₂ ∩ H.neighborFinset y₄` that is also adjacent in `H`
to `ψ u'` for all `u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃` must lie in
`((univ.erase v₁).erase v₂ \ {v₃}).image ψ`; in particular, for any `Y` in the common neighborhood
of `ψ(((G.neighborFinset v₂).erase v₁).erase v₃)`,
`#(H.neighborFinset y₂ ∩ H.neighborFinset y₄ ∩ Y) ≤ Fintype.card V`. -/
lemma card_inter_neighborFinset_candSet_two_step_le
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ v₃ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    (hv₃ : v₃ ∈ (G.neighborFinset v₂).erase v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ y₄ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁).image ψ)
    (hy₄ : y₄ ∈ candSet G H v₂ v₃ ψ \
      insert y₂ ((((G.neighborFinset v₂).erase v₁).erase v₃).image ψ))
    {Y : Finset W}
    (hY : ∀ y ∈ Y, ∀ u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃, H.Adj y (ψ u')) :
    #(H.neighborFinset y₂ ∩ H.neighborFinset y₄ ∩ Y) ≤ Fintype.card V := by
  have h_sdiff_eq : (G.neighborFinset v₂).erase v₁ \ {v₃} =
      ((G.neighborFinset v₂).erase v₁).erase v₃ :=
    sdiff_singleton_eq_erase v₃ ((G.neighborFinset v₂).erase v₁)
  have h_sub : H.neighborFinset y₂ ∩ H.neighborFinset y₄ ∩ Y ⊆
      ((univ.erase v₁).erase v₂ \ {v₃}).image ψ := by
    intro y₃ hy₃
    rcases mem_inter.mp hy₃ with ⟨hy₃_24, hy₃_Y⟩
    rcases mem_inter.mp hy₃_24 with ⟨hy₃_N₂, hy₃_N₄⟩
    by_contra hy₃_not_im
    have hadj₂₃ : H.Adj y₃ y₂ := ((H.mem_neighborFinset y₂ y₃).mp hy₃_N₂).symm
    have hadj₃₄ : H.Adj y₃ y₄ := ((H.mem_neighborFinset y₄ y₃).mp hy₃_N₄).symm
    have hW_sub : ({v₃} : Finset V) ⊆ (G.neighborFinset v₂).erase v₁ :=
      singleton_subset_iff.mpr hv₃
    rcases exists_mem_sdiff_neighborFinset_card_inter_candSet_sdiff_lt_of_mem_candSet
      h_bip hH_free hv₂ hψ hy₂_cand hy₂_not_im hW_sub hy₃_not_im hadj₂₃
      (fun u' hu' => hY y₃ hy₃_Y u' (h_sdiff_eq ▸ hu')) with ⟨w, hw, hw_lt⟩
    rw [mem_singleton.mp hw, h_sdiff_eq, card_singleton] at hw_lt
    have hy₄_mem : y₄ ∈ H.neighborFinset y₃ ∩
        (candSet G H v₂ v₃ ψ \ insert y₂ ((((G.neighborFinset v₂).erase v₁).erase v₃).image ψ)) :=
      mem_inter.mpr ⟨(H.mem_neighborFinset y₃ y₄).mpr hadj₃₄, hy₄⟩
    have h_pos : 1 ≤ #(H.neighborFinset y₃ ∩
        (candSet G H v₂ v₃ ψ \ insert y₂ ((((G.neighborFinset v₂).erase v₁).erase v₃).image ψ))) :=
      card_pos.mpr ⟨y₄, hy₄_mem⟩
    omega
  exact le_trans (card_le_card h_sub) (le_trans card_image_le (card_le_univ _))

/-- **Two-Step Candidate Neighborhood-Union Disjointness Theorem**:
For any 2-edge path `v₁ - v₂ - v₃` in a bipartite graph `G` (`v₂ ∈ G.neighborFinset v₁` and
`v₃ ∈ (G.neighborFinset v₂).erase v₁`), any `ψ ∈ copyFunSet G v₁ H` in a `G`-free graph `H`,
and any disjoint sets `X₁ ⊆ candSet G H v₂ v₁ ψ \ (univ.erase v₁).image ψ` and
`X₃ ⊆ candSet G H v₂ v₃ ψ \ (((G.neighborFinset v₂).erase v₁).erase v₃).image ψ`,
the intersection of the full neighborhoods `X₁.biUnion H.neighborFinset` and
`X₃.biUnion H.neighborFinset` inside the common neighborhood `Y` of
`ψ(((G.neighborFinset v₂).erase v₁).erase v₃)` is contained in
`((univ.erase v₁).erase v₂ \ {v₃}).image ψ`, and hence has cardinality at most `Fintype.card V`. -/
lemma card_inter_biUnion_neighborFinset_candSet_two_step_le
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ v₃ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    (hv₃ : v₃ ∈ (G.neighborFinset v₂).erase v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {X₁ X₃ : Finset W}
    (hX₁ : X₁ ⊆ candSet G H v₂ v₁ ψ \ (univ.erase v₁).image ψ)
    (hX₃ : X₃ ⊆ candSet G H v₂ v₃ ψ \ (((G.neighborFinset v₂).erase v₁).erase v₃).image ψ)
    (h_disj : Disjoint X₁ X₃)
    {Y : Finset W}
    (hY : ∀ y ∈ Y, ∀ u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃, H.Adj y (ψ u')) :
    #((X₁.biUnion (fun x => H.neighborFinset x)) ∩
      (X₃.biUnion (fun x => H.neighborFinset x)) ∩ Y) ≤ Fintype.card V := by
  have h_sdiff_eq : (G.neighborFinset v₂).erase v₁ \ {v₃} =
      ((G.neighborFinset v₂).erase v₁).erase v₃ :=
    sdiff_singleton_eq_erase v₃ ((G.neighborFinset v₂).erase v₁)
  have h_sub : (X₁.biUnion (fun x => H.neighborFinset x)) ∩
      (X₃.biUnion (fun x => H.neighborFinset x)) ∩ Y ⊆
      ((univ.erase v₁).erase v₂ \ {v₃}).image ψ := by
    intro y₃ hy₃
    rcases mem_inter.mp hy₃ with ⟨hy₃_13, hy₃_Y⟩
    rcases mem_inter.mp hy₃_13 with ⟨hy₃_1, hy₃_3⟩
    rcases mem_biUnion.mp hy₃_1 with ⟨y₂, hy₂_X₁, hy₃_N₂⟩
    rcases mem_biUnion.mp hy₃_3 with ⟨y₄, hy₄_X₃, hy₃_N₄⟩
    rcases Finset.mem_sdiff.mp (hX₁ hy₂_X₁) with ⟨hy₂_cand, hy₂_not_im⟩
    rcases Finset.mem_sdiff.mp (hX₃ hy₄_X₃) with ⟨hy₄_cand, hy₄_not_im⟩
    have hy₄_ne_y₂ : y₄ ≠ y₂ := fun h_eq =>
      Finset.disjoint_left.mp h_disj hy₂_X₁ (h_eq ▸ hy₄_X₃)
    have hy₄_mem : y₄ ∈ candSet G H v₂ v₃ ψ \
        insert y₂ ((((G.neighborFinset v₂).erase v₁).erase v₃).image ψ) := by
      rw [Finset.mem_sdiff]
      refine ⟨hy₄_cand, ?_⟩
      intro h_ins
      rcases mem_insert.mp h_ins with h_eq | h_im
      · exact hy₄_ne_y₂ h_eq
      · exact hy₄_not_im h_im
    by_contra hy₃_not_im
    have hadj₂₃ : H.Adj y₃ y₂ := ((H.mem_neighborFinset y₂ y₃).mp hy₃_N₂).symm
    have hadj₃₄ : H.Adj y₃ y₄ := ((H.mem_neighborFinset y₄ y₃).mp hy₃_N₄).symm
    have hW_sub : ({v₃} : Finset V) ⊆ (G.neighborFinset v₂).erase v₁ :=
      singleton_subset_iff.mpr hv₃
    rcases exists_mem_sdiff_neighborFinset_card_inter_candSet_sdiff_lt_of_mem_candSet
      h_bip hH_free hv₂ hψ hy₂_cand hy₂_not_im hW_sub hy₃_not_im hadj₂₃
      (fun u' hu' => hY y₃ hy₃_Y u' (h_sdiff_eq ▸ hu')) with ⟨w, hw, hw_lt⟩
    rw [mem_singleton.mp hw, h_sdiff_eq, card_singleton] at hw_lt
    have hy₄_inter : y₄ ∈ H.neighborFinset y₃ ∩
        (candSet G H v₂ v₃ ψ \ insert y₂ ((((G.neighborFinset v₂).erase v₁).erase v₃).image ψ)) :=
      mem_inter.mpr ⟨(H.mem_neighborFinset y₃ y₄).mpr hadj₃₄, hy₄_mem⟩
    have h_pos : 1 ≤ #(H.neighborFinset y₃ ∩
        (candSet G H v₂ v₃ ψ \ insert y₂ ((((G.neighborFinset v₂).erase v₁).erase v₃).image ψ))) :=
      card_pos.mpr ⟨y₄, hy₄_inter⟩
    omega
  exact le_trans (card_le_card h_sub) (le_trans card_image_le (card_le_univ _))

/-- **Stepwise Candidate Characterization Under `Function.update`**:
For any 2-edge path `v₁ - v₂ - v₃` in `G` (`v₂ ∈ G.neighborFinset v₁` and
`v₃ ∈ (G.neighborFinset v₂).erase v₁`), if `y₃ ∉ ((univ.erase v₁).erase v₂).image ψ`
is adjacent in `H` to `y₂` and to `ψ u'` for all `u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃`,
then `y₃ ∈ candSet G H v₃ v₂ (Function.update ψ v₁ y₂)`. -/
lemma mem_candSet_update_of_adj
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {v₁ v₂ v₃ : V} (hv₃ : v₃ ∈ (G.neighborFinset v₂).erase v₁)
    {ψ : V → W} {y₂ y₃ : W}
    (hy₃_not_im : y₃ ∉ ((univ.erase v₁).erase v₂).image ψ)
    (hadj₂₃ : H.Adj y₃ y₂)
    (hy₃_adj_rem : ∀ u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃, H.Adj y₃ (ψ u')) :
    y₃ ∈ candSet G H v₃ v₂ (Function.update ψ v₁ y₂) := by
  rw [candSet, mem_filter]
  refine ⟨mem_univ y₃, ?_, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
    rcases Finset.mem_sdiff.mp hv_sdiff with ⟨_, hv_not_N₃⟩
    have hv₂_N₃ : v₂ ∈ G.neighborFinset v₃ :=
      (G.mem_neighborFinset v₃ v₂).mpr ((G.mem_neighborFinset v₂ v₃).mp (mem_erase.mp hv₃).2).symm
    have hv_ne₂ : v ≠ v₂ := fun h_eq => hv_not_N₃ (h_eq ▸ hv₂_N₃)
    by_cases hv₁ : v = v₁
    · subst hv₁
      simp only [Function.update_self] at hv_eq
      exact H.ne_of_adj hadj₂₃ hv_eq.symm
    · simp only [Function.update_of_ne hv₁] at hv_eq
      exact hy₃_not_im (mem_image.mpr ⟨v, mem_erase.mpr ⟨hv_ne₂, mem_erase.mpr ⟨hv₁, mem_univ v⟩⟩,
        hv_eq⟩)
  · intro u' hu'
    rcases mem_erase.mp hu' with ⟨hu'_ne₃, hu'_N⟩
    by_cases hu'₁ : u' = v₁
    · subst hu'₁
      simp only [Function.update_self]
      exact hadj₂₃
    · simp only [Function.update_of_ne hu'₁]
      exact hy₃_adj_rem u' (mem_erase.mpr ⟨hu'_ne₃, mem_erase.mpr ⟨hu'₁, hu'_N⟩⟩)

/-- **Two-Step Iterative Hole-Shifting Theorem**:
For any 2-edge path `v₁ - v₂ - v₃` in a bipartite graph `G`, `ψ ∈ copyFunSet G v₁ H`,
`y₂ ∈ candSet G H v₂ v₁ ψ` avoiding `(univ.erase v₁).image ψ`, and `y₃` avoiding
`((univ.erase v₁).erase v₂).image ψ` that is adjacent in `H` to `y₂` and to `ψ u'` for all
`u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃`, the two-step updated map
`Function.update (Function.update ψ v₁ y₂) v₂ y₃` belongs to `copyFunSet G v₃ H` and preserves
`candSet G H v₃ u''` for every `u'' ∈ G.neighborFinset v₃`. -/
lemma update_two_step_mem_copyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {v₁ v₂ v₃ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    (hv₃ : v₃ ∈ (G.neighborFinset v₂).erase v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ y₃ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁).image ψ)
    (hy₃_not_im : y₃ ∉ ((univ.erase v₁).erase v₂).image ψ)
    (hadj₂₃ : H.Adj y₃ y₂)
    (hy₃_adj_rem : ∀ u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃, H.Adj y₃ (ψ u')) :
    Function.update (Function.update ψ v₁ y₂) v₂ y₃ ∈ copyFunSet G v₃ H ∧
    ∀ u'' ∈ G.neighborFinset v₃,
      candSet G H v₃ u'' (Function.update (Function.update ψ v₁ y₂) v₂ y₃) =
      candSet G H v₃ u'' (Function.update ψ v₁ y₂) := by
  rcases update_hole_mem_copyFunSet_of_mem_candSet h_bip hv₂ hψ hy₂_cand hy₂_not_im with
    ⟨hψ₁_mem, _⟩
  have hy₃_cand : y₃ ∈ candSet G H v₃ v₂ (Function.update ψ v₁ y₂) :=
    mem_candSet_update_of_adj hv₃ hy₃_not_im hadj₂₃ hy₃_adj_rem
  have hy₃_not_im₁ : y₃ ∉ (univ.erase v₂).image (Function.update ψ v₁ y₂) := by
    intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_er₂, hv_eq⟩
    by_cases hv₁ : v = v₁
    · subst hv₁
      simp only [Function.update_self] at hv_eq
      exact H.ne_of_adj hadj₂₃ hv_eq.symm
    · simp only [Function.update_of_ne hv₁] at hv_eq
      exact hy₃_not_im (mem_image.mpr ⟨v, mem_erase.mpr ⟨(mem_erase.mp hv_er₂).1,
        mem_erase.mpr ⟨hv₁, mem_univ v⟩⟩, hv_eq⟩)
  exact update_hole_mem_copyFunSet_of_mem_candSet h_bip (mem_erase.mp hv₃).2
    hψ₁_mem hy₃_cand hy₃_not_im₁

/-- **Candidate Persistence Under Non-Adjacent Hole Update**:
If `¬ G.Adj u'' v₁`, then updating `ψ` at `v₁` to `y₂` preserves every candidate in
`candSet G H v₃ u'' ψ` except possibly `y₂` itself:
`candSet G H v₃ u'' ψ \ {y₂} ⊆ candSet G H v₃ u'' (Function.update ψ v₁ y₂)`. -/
lemma candSet_sdiff_singleton_subset_candSet_update
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {v₁ v₃ u'' : V} (h_not_adj : ¬ G.Adj u'' v₁)
    (ψ : V → W) (y₂ : W) :
    candSet G H v₃ u'' ψ \ {y₂} ⊆ candSet G H v₃ u'' (Function.update ψ v₁ y₂) := by
  intro z hz
  rcases Finset.mem_sdiff.mp hz with ⟨hz_cand, hz_ne⟩
  have hz_ne_y₂ : z ≠ y₂ := mem_singleton.not.mp hz_ne
  rw [candSet, mem_filter] at hz_cand ⊢
  refine ⟨mem_univ z, ?_, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
    by_cases hv₁ : v = v₁
    · subst hv₁
      simp only [Function.update_self] at hv_eq
      exact hz_ne_y₂ hv_eq.symm
    · simp only [Function.update_of_ne hv₁] at hv_eq
      exact hz_cand.2.1 (mem_image.mpr ⟨v, hv_sdiff, hv_eq⟩)
  · intro v hv
    have hv_ne₁ : v ≠ v₁ := by
      intro rfl
      exact h_not_adj ((G.mem_neighborFinset u'' v).mp (mem_erase.mp hv).2)
    simp only [Function.update_of_ne hv_ne₁]
    exact hz_cand.2.2 v hv

/-- **Three-Step Partial-Common-Neighborhood Obstruction Theorem**:
Let `v₁ - v₂ - v₃` be a 2-edge path in a bipartite graph `G` (`v₂ ∈ G.neighborFinset v₁` and
`v₃ ∈ (G.neighborFinset v₂).erase v₁`), and let `W_ample ⊆ (G.neighborFinset v₃).erase v₂` satisfy
`∀ w ∈ W_ample, ¬ G.Adj w v₁`. Suppose `ψ ∈ copyFunSet G v₁ H` in a `G`-free graph `H`,
`y₂ ∈ candSet G H v₂ v₁ ψ` avoids `(univ.erase v₁).image ψ`, `y₃` avoids
`((univ.erase v₁).erase v₂).image ψ` and is adjacent in `H` to `y₂` and to `ψ u'` for all
`u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃`, and `y₄` avoids
`insert y₂ (((univ.erase v₁).erase v₂).erase v₃ \ W_ample).image ψ` and is adjacent in `H` to `y₃`
and to `ψ u''` for all `u'' ∈ (G.neighborFinset v₃).erase v₂ \ W_ample`. Then there exists
`w ∈ W_ample` such that
`#(H.neighborFinset y₄ ∩ (candSet G H v₃ w ψ \ insert y₂ (insert y₃ (((G.neighborFinset v₃).erase v₂ \ W_ample).image ψ)))) < #W_ample`. -/
lemma exists_mem_sdiff_neighborFinset_card_inter_candSet_sdiff_lt_of_three_step
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ v₃ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    (hv₃ : v₃ ∈ (G.neighborFinset v₂).erase v₁)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ (G.neighborFinset v₃).erase v₂)
    (hW_not_adj : ∀ w ∈ W_ample, ¬ G.Adj w v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ y₃ y₄ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁).image ψ)
    (hy₃_not_im : y₃ ∉ ((univ.erase v₁).erase v₂).image ψ)
    (hadj₂₃ : H.Adj y₃ y₂)
    (hy₃_adj_rem : ∀ u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃, H.Adj y₃ (ψ u'))
    (hy₄_not_im : y₄ ∉ insert y₂ ((((univ.erase v₁).erase v₂).erase v₃ \ W_ample).image ψ))
    (hadj₃₄ : H.Adj y₄ y₃)
    (hy₄_adj_rem : ∀ u'' ∈ (G.neighborFinset v₃).erase v₂ \ W_ample, H.Adj y₄ (ψ u'')) :
    ∃ w ∈ W_ample,
      #(H.neighborFinset y₄ ∩
        (candSet G H v₃ w ψ \
          insert y₂ (insert y₃ (((G.neighborFinset v₃).erase v₂ \ W_ample).image ψ)))) <
        #W_ample := by
  rcases update_two_step_mem_copyFunSet h_bip hv₂ hv₃ hψ hy₂_cand hy₂_not_im
    hy₃_not_im hadj₂₃ hy₃_adj_rem with ⟨hψ₂_mem, hψ₂_cand⟩
  let ψ₁ := Function.update ψ v₁ y₂
  let ψ₂ := Function.update ψ₁ v₂ y₃
  have hW_sub_N₃ : W_ample ⊆ G.neighborFinset v₃ := Subset.trans hW_sub (erase_subset _ _)
  have hy₄_not_im₂ : y₄ ∉ (univ.erase v₃ \ W_ample).image ψ₂ := by
    intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_mem, hv_eq⟩
    rcases Finset.mem_sdiff.mp hv_mem with ⟨hv_er₃, hv_not_W⟩
    by_cases hv₂_eq : v = v₂
    · subst hv₂_eq
      simp only [ψ₂, Function.update_self] at hv_eq
      exact H.ne_of_adj hadj₃₄ hv_eq.symm
    · simp only [ψ₂, Function.update_of_ne hv₂_eq] at hv_eq
      by_cases hv₁_eq : v = v₁
      · subst hv₁_eq
        simp only [ψ₁, Function.update_self] at hv_eq
        exact hy₄_not_im (hv_eq ▸ mem_insert_self y₂ _)
      · simp only [ψ₁, Function.update_of_ne hv₁_eq] at hv_eq
        have hv_mem' : v ∈ ((univ.erase v₁).erase v₂).erase v₃ \ W_ample :=
          Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hv_er₃).1,
            mem_erase.mpr ⟨hv₂_eq, mem_erase.mpr ⟨hv₁_eq, mem_univ v⟩⟩⟩, hv_not_W⟩
        exact hy₄_not_im (mem_insert_of_mem (mem_image.mpr ⟨v, hv_mem', hv_eq⟩))
  have hy₄_adj_rem₂ : ∀ u'' ∈ G.neighborFinset v₃ \ W_ample, H.Adj y₄ (ψ₂ u'') := by
    intro u'' hu''
    rcases Finset.mem_sdiff.mp hu'' with ⟨hu''_N₃, hu''_not_W⟩
    by_cases hu''₂ : u'' = v₂
    · subst hu''₂
      simp only [ψ₂, Function.update_self]
      exact hadj₃₄
    · have hu''_ne₁ : u'' ≠ v₁ := by
        intro rfl
        exact not_adj_of_isBipartite_of_adj_of_adj h_bip
          ((G.mem_neighborFinset u'' v₂).mp hv₂)
          ((G.mem_neighborFinset v₂ v₃).mp (mem_erase.mp hv₃).2)
          ((G.mem_neighborFinset v₃ u'').mp hu''_N₃).symm
      simp only [ψ₂, ψ₁, Function.update_of_ne hu''₂, Function.update_of_ne hu''_ne₁]
      exact hy₄_adj_rem u'' (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu''₂, hu''_N₃⟩, hu''_not_W⟩)
  rcases exists_mem_sdiff_neighborFinset_card_inter_candSet_sdiff_lt
    h_bip hH_free hψ₂_mem hW_sub_N₃ hy₄_not_im₂ hy₄_adj_rem₂ with ⟨w, hw, hw_lt⟩
  rw [hψ₂_cand w (hW_sub_N₃ hw)] at hw_lt
  have h_sub_cand :
      candSet G H v₃ w ψ \
        insert y₂ (insert y₃ (((G.neighborFinset v₃).erase v₂ \ W_ample).image ψ)) ⊆
      candSet G H v₃ w ψ₁ \ (G.neighborFinset v₃ \ W_ample).image ψ₂ := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hz_cand, hz_not_ins⟩
    have hz_ne_y₂ : z ≠ y₂ := fun h_eq => hz_not_ins (h_eq.symm ▸ mem_insert_self y₂ _)
    have hz_cand₁ : z ∈ candSet G H v₃ w ψ₁ :=
      candSet_sdiff_singleton_subset_candSet_update (hW_not_adj w hw) ψ y₂
        (Finset.mem_sdiff.mpr ⟨hz_cand, mem_singleton.not.mpr hz_ne_y₂⟩)
    rw [Finset.mem_sdiff]
    refine ⟨hz_cand₁, ?_⟩
    intro h_im₂
    rcases mem_image.mp h_im₂ with ⟨u'', hu''_sdiff, rfl⟩
    rcases Finset.mem_sdiff.mp hu''_sdiff with ⟨hu''_N₃, hu''_not_W⟩
    by_cases hu''₂ : u'' = v₂
    · subst hu''₂
      simp only [ψ₂, Function.update_self] at hz_not_ins
      exact hz_not_ins (mem_insert_of_mem (mem_insert_self y₃ _))
    · by_cases hu''₁ : u'' = v₁
      · subst hu''₁
        simp only [ψ₂, ψ₁, Function.update_of_ne hu''₂, Function.update_self] at hz_not_ins
        exact hz_not_ins (mem_insert_self y₂ _)
      · simp only [ψ₂, ψ₁, Function.update_of_ne hu''₂, Function.update_of_ne hu''₁] at hz_not_ins
        exact hz_not_ins (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
          ⟨u'', Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu''₂, hu''_N₃⟩, hu''_not_W⟩, rfl⟩)))
  exact ⟨w, hw, lt_of_le_of_lt (card_le_card (inter_subset_inter_left h_sub_cand)) hw_lt⟩

/-- **Three-Step Path Non-Adjacency Theorem (`W_ample = {v₄}`)**:
Along any 3-edge path `v₁ - v₂ - v₃ - v₄` in a bipartite graph `G` with `¬ G.Adj v₄ v₁`,
no 3-edge walk `y₂ - y₃ - y₄ - y₅` in a `G`-free graph `H` can connect a candidate
`y₂ ∈ candSet G H v₂ v₁ ψ \ (univ.erase v₁).image ψ` to a candidate
`y₅ ∈ candSet G H v₃ v₄ ψ \ insert y₂ (insert y₃ ((((G.neighborFinset v₃).erase v₂).erase v₄).image ψ))`
via intermediate vertices `y₃` (in the common neighborhood of `ψ(((G.neighborFinset v₂).erase v₁).erase v₃)`
avoiding `((univ.erase v₁).erase v₂).image ψ`) and `y₄` (in the common neighborhood of
`ψ(((G.neighborFinset v₃).erase v₂).erase v₄)` avoiding
`insert y₂ ((((univ.erase v₁).erase v₂).erase v₃ \ {v₄}).image ψ)`). -/
lemma not_adj_of_three_step_candSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ v₃ v₄ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    (hv₃ : v₃ ∈ (G.neighborFinset v₂).erase v₁)
    (hv₄ : v₄ ∈ (G.neighborFinset v₃).erase v₂)
    (h_not_adj : ¬ G.Adj v₄ v₁)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ y₃ y₄ y₅ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁).image ψ)
    (hy₃_not_im : y₃ ∉ ((univ.erase v₁).erase v₂).image ψ)
    (hadj₂₃ : H.Adj y₃ y₂)
    (hy₃_adj_rem : ∀ u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃, H.Adj y₃ (ψ u'))
    (hy₄_not_im : y₄ ∉ insert y₂ ((((univ.erase v₁).erase v₂).erase v₃ \ {v₄}).image ψ))
    (hadj₃₄ : H.Adj y₄ y₃)
    (hy₄_adj_rem : ∀ u'' ∈ ((G.neighborFinset v₃).erase v₂).erase v₄, H.Adj y₄ (ψ u''))
    (hy₅ : y₅ ∈ candSet G H v₃ v₄ ψ \
      insert y₂ (insert y₃ ((((G.neighborFinset v₃).erase v₂).erase v₄).image ψ))) :
    ¬ H.Adj y₄ y₅ := by
  intro hadj₄₅
  have h_sdiff_eq : (G.neighborFinset v₃).erase v₂ \ {v₄} =
      ((G.neighborFinset v₃).erase v₂).erase v₄ :=
    sdiff_singleton_eq_erase v₄ ((G.neighborFinset v₃).erase v₂)
  have hW_sub : ({v₄} : Finset V) ⊆ (G.neighborFinset v₃).erase v₂ :=
    singleton_subset_iff.mpr hv₄
  have hW_not_adj : ∀ w ∈ ({v₄} : Finset V), ¬ G.Adj w v₁ := by
    intro w hw
    rw [mem_singleton.mp hw]
    exact h_not_adj
  rcases exists_mem_sdiff_neighborFinset_card_inter_candSet_sdiff_lt_of_three_step
    h_bip hH_free hv₂ hv₃ hW_sub hW_not_adj hψ hy₂_cand hy₂_not_im hy₃_not_im hadj₂₃
    hy₃_adj_rem hy₄_not_im hadj₃₄ (fun u'' hu'' => hy₄_adj_rem u'' (h_sdiff_eq ▸ hu''))
    with ⟨w, hw, hw_lt⟩
  rw [mem_singleton.mp hw, h_sdiff_eq, card_singleton] at hw_lt
  have hy₅_mem : y₅ ∈ H.neighborFinset y₄ ∩
      (candSet G H v₃ v₄ ψ \
        insert y₂ (insert y₃ ((((G.neighborFinset v₃).erase v₂).erase v₄).image ψ))) :=
    mem_inter.mpr ⟨(H.mem_neighborFinset y₄ y₅).mpr hadj₄₅, hy₅⟩
  have h_pos : 1 ≤ #(H.neighborFinset y₄ ∩
      (candSet G H v₃ v₄ ψ \
        insert y₂ (insert y₃ ((((G.neighborFinset v₃).erase v₂).erase v₄).image ψ)))) :=
    card_pos.mpr ⟨y₅, hy₅_mem⟩
  omega

/-- **Unconditional Candidate Persistence Under Hole Update (Including 4-Cycles)**:
For any `v₁, v₃, u'' : V`, `ψ : V → W`, and `y₂ : W`, every vertex in
`H.neighborFinset y₂ ∩ candSet G H v₃ u'' ψ` automatically belongs to
`candSet G H v₃ u'' (Function.update ψ v₁ y₂)`, without any non-adjacency assumption between
`u''` and `v₁`. -/
lemma inter_neighborFinset_candSet_subset_candSet_update
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (v₁ v₃ u'' : V) (ψ : V → W) (y₂ : W) :
    H.neighborFinset y₂ ∩ candSet G H v₃ u'' ψ ⊆
      candSet G H v₃ u'' (Function.update ψ v₁ y₂) := by
  intro z hz
  rcases mem_inter.mp hz with ⟨hz_N₂, hz_cand⟩
  have hadj_z₂ : H.Adj z y₂ := ((H.mem_neighborFinset y₂ z).mp hz_N₂).symm
  have hz_ne_y₂ : z ≠ y₂ := H.ne_of_adj hadj_z₂
  rw [candSet, mem_filter] at hz_cand ⊢
  refine ⟨mem_univ z, ?_, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
    by_cases hv₁ : v = v₁
    · subst hv₁
      simp only [Function.update_self] at hv_eq
      exact hz_ne_y₂ hv_eq.symm
    · simp only [Function.update_of_ne hv₁] at hv_eq
      exact hz_cand.2.1 (mem_image.mpr ⟨v, hv_sdiff, hv_eq⟩)
  · intro v hv
    by_cases hv₁ : v = v₁
    · subst hv₁
      simp only [Function.update_self]
      exact hadj_z₂
    · simp only [Function.update_of_ne hv₁]
      exact hz_cand.2.2 v hv

/-- **Unconditional Three-Step Obstruction Theorem (Including 4-Cycles)**:
For any 2-edge path `v₁ - v₂ - v₃` in a bipartite graph `G` and any
`W_ample ⊆ (G.neighborFinset v₃).erase v₂` (even when vertices of `W_ample` are adjacent to `v₁`),
if `ψ ∈ copyFunSet G v₁ H` in a `G`-free graph `H`, `y₂ ∈ candSet G H v₂ v₁ ψ` avoids
`(univ.erase v₁).image ψ`, `y₃` avoids `((univ.erase v₁).erase v₂).image ψ` and is adjacent in `H`
to `y₂` and `ψ(((G.neighborFinset v₂).erase v₁).erase v₃)`, and `y₄` avoids
`insert y₂ ((((univ.erase v₁).erase v₂).erase v₃ \ W_ample).image ψ)` and is adjacent in `H` to `y₃`
and `ψ((G.neighborFinset v₃).erase v₂ \ W_ample)`, then there exists `w ∈ W_ample` such that
`#(H.neighborFinset y₄ ∩ H.neighborFinset y₂ ∩ (candSet G H v₃ w ψ \ insert y₃ (((G.neighborFinset v₃).erase v₂ \ W_ample).image ψ))) < #W_ample`. -/
lemma exists_mem_sdiff_neighborFinset_card_inter_neighborFinset_candSet_sdiff_lt_of_three_step
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ v₃ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    (hv₃ : v₃ ∈ (G.neighborFinset v₂).erase v₁)
    {W_ample : Finset V} (hW_sub : W_ample ⊆ (G.neighborFinset v₃).erase v₂)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ y₃ y₄ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁).image ψ)
    (hy₃_not_im : y₃ ∉ ((univ.erase v₁).erase v₂).image ψ)
    (hadj₂₃ : H.Adj y₃ y₂)
    (hy₃_adj_rem : ∀ u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃, H.Adj y₃ (ψ u'))
    (hy₄_not_im : y₄ ∉ insert y₂ ((((univ.erase v₁).erase v₂).erase v₃ \ W_ample).image ψ))
    (hadj₃₄ : H.Adj y₄ y₃)
    (hy₄_adj_rem : ∀ u'' ∈ (G.neighborFinset v₃).erase v₂ \ W_ample, H.Adj y₄ (ψ u'')) :
    ∃ w ∈ W_ample,
      #(H.neighborFinset y₄ ∩ H.neighborFinset y₂ ∩
        (candSet G H v₃ w ψ \
          insert y₃ (((G.neighborFinset v₃).erase v₂ \ W_ample).image ψ))) <
        #W_ample := by
  rcases update_two_step_mem_copyFunSet h_bip hv₂ hv₃ hψ hy₂_cand hy₂_not_im
    hy₃_not_im hadj₂₃ hy₃_adj_rem with ⟨hψ₂_mem, hψ₂_cand⟩
  let ψ₁ := Function.update ψ v₁ y₂
  let ψ₂ := Function.update ψ₁ v₂ y₃
  have hW_sub_N₃ : W_ample ⊆ G.neighborFinset v₃ := Subset.trans hW_sub (erase_subset _ _)
  have hy₄_not_im₂ : y₄ ∉ (univ.erase v₃ \ W_ample).image ψ₂ := by
    intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_mem, hv_eq⟩
    rcases Finset.mem_sdiff.mp hv_mem with ⟨hv_er₃, hv_not_W⟩
    by_cases hv₂_eq : v = v₂
    · subst hv₂_eq
      simp only [ψ₂, Function.update_self] at hv_eq
      exact H.ne_of_adj hadj₃₄ hv_eq.symm
    · simp only [ψ₂, Function.update_of_ne hv₂_eq] at hv_eq
      by_cases hv₁_eq : v = v₁
      · subst hv₁_eq
        simp only [ψ₁, Function.update_self] at hv_eq
        exact hy₄_not_im (hv_eq ▸ mem_insert_self y₂ _)
      · simp only [ψ₁, Function.update_of_ne hv₁_eq] at hv_eq
        have hv_mem' : v ∈ ((univ.erase v₁).erase v₂).erase v₃ \ W_ample :=
          Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hv_er₃).1,
            mem_erase.mpr ⟨hv₂_eq, mem_erase.mpr ⟨hv₁_eq, mem_univ v⟩⟩⟩, hv_not_W⟩
        exact hy₄_not_im (mem_insert_of_mem (mem_image.mpr ⟨v, hv_mem', hv_eq⟩))
  have hy₄_adj_rem₂ : ∀ u'' ∈ G.neighborFinset v₃ \ W_ample, H.Adj y₄ (ψ₂ u'') := by
    intro u'' hu''
    rcases Finset.mem_sdiff.mp hu'' with ⟨hu''_N₃, hu''_not_W⟩
    by_cases hu''₂ : u'' = v₂
    · subst hu''₂
      simp only [ψ₂, Function.update_self]
      exact hadj₃₄
    · have hu''_ne₁ : u'' ≠ v₁ := by
        intro rfl
        exact not_adj_of_isBipartite_of_adj_of_adj h_bip
          ((G.mem_neighborFinset u'' v₂).mp hv₂)
          ((G.mem_neighborFinset v₂ v₃).mp (mem_erase.mp hv₃).2)
          ((G.mem_neighborFinset v₃ u'').mp hu''_N₃).symm
      simp only [ψ₂, ψ₁, Function.update_of_ne hu''₂, Function.update_of_ne hu''_ne₁]
      exact hy₄_adj_rem u'' (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu''₂, hu''_N₃⟩, hu''_not_W⟩)
  rcases exists_mem_sdiff_neighborFinset_card_inter_candSet_sdiff_lt
    h_bip hH_free hψ₂_mem hW_sub_N₃ hy₄_not_im₂ hy₄_adj_rem₂ with ⟨w, hw, hw_lt⟩
  rw [hψ₂_cand w (hW_sub_N₃ hw)] at hw_lt
  have h_sub_inter :
      H.neighborFinset y₄ ∩ H.neighborFinset y₂ ∩
        (candSet G H v₃ w ψ \ insert y₃ (((G.neighborFinset v₃).erase v₂ \ W_ample).image ψ)) ⊆
      H.neighborFinset y₄ ∩ (candSet G H v₃ w ψ₁ \ (G.neighborFinset v₃ \ W_ample).image ψ₂) := by
    intro z hz
    rcases mem_inter.mp hz with ⟨hz_42, hz_sdiff⟩
    rcases mem_inter.mp hz_42 with ⟨hz_N₄, hz_N₂⟩
    rcases Finset.mem_sdiff.mp hz_sdiff with ⟨hz_cand, hz_not_ins⟩
    have hz_ne_y₂ : z ≠ y₂ := H.ne_of_adj ((H.mem_neighborFinset y₂ z).mp hz_N₂).symm
    have hz_cand₁ : z ∈ candSet G H v₃ w ψ₁ :=
      inter_neighborFinset_candSet_subset_candSet_update v₁ v₃ w ψ y₂
        (mem_inter.mpr ⟨hz_N₂, hz_cand⟩)
    refine mem_inter.mpr ⟨hz_N₄, Finset.mem_sdiff.mpr ⟨hz_cand₁, ?_⟩⟩
    intro h_im₂
    rcases mem_image.mp h_im₂ with ⟨u'', hu''_sdiff, rfl⟩
    rcases Finset.mem_sdiff.mp hu''_sdiff with ⟨hu''_N₃, hu''_not_W⟩
    by_cases hu''₂ : u'' = v₂
    · subst hu''₂
      simp only [ψ₂, Function.update_self] at hz_not_ins
      exact hz_not_ins (mem_insert_self y₃ _)
    · by_cases hu''₁ : u'' = v₁
      · subst hu''₁
        simp only [ψ₂, ψ₁, Function.update_of_ne hu''₂, Function.update_self] at hz_ne_y₂
        exact hz_ne_y₂ rfl
      · simp only [ψ₂, ψ₁, Function.update_of_ne hu''₂, Function.update_of_ne hu''₁] at hz_not_ins
        exact hz_not_ins (mem_insert_of_mem (mem_image.mpr
          ⟨u'', Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu''₂, hu''_N₃⟩, hu''_not_W⟩, rfl⟩))
  exact ⟨w, hw, lt_of_le_of_lt (card_le_card h_sub_inter) hw_lt⟩

/-- **Unconditional Three-Step / 4-Cycle Empty-Intersection Theorem (`W_ample = {v₄}`)**:
For any 3-edge path `v₁ - v₂ - v₃ - v₄` in a bipartite graph `G` (even if `G.Adj v₄ v₁`),
and any `ψ ∈ copyFunSet G v₁ H` in a `G`-free graph `H`, if `y₂ ∈ candSet G H v₂ v₁ ψ` avoids
`(univ.erase v₁).image ψ`, `y₃` avoids `((univ.erase v₁).erase v₂).image ψ` and is adjacent in `H`
to `y₂` and `ψ(((G.neighborFinset v₂).erase v₁).erase v₃)`, and `y₄` avoids
`insert y₂ ((((univ.erase v₁).erase v₂).erase v₃ \ {v₄}).image ψ)` and is adjacent in `H` to `y₃`
and `ψ(((G.neighborFinset v₃).erase v₂).erase v₄)`, then
`H.neighborFinset y₄ ∩ H.neighborFinset y₂ ∩ (candSet G H v₃ v₄ ψ \ insert y₃ ((((G.neighborFinset v₃).erase v₂).erase v₄).image ψ)) = ∅`. -/
lemma inter_neighborFinset_candSet_three_step_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {v₁ v₂ v₃ v₄ : V} (hv₂ : v₂ ∈ G.neighborFinset v₁)
    (hv₃ : v₃ ∈ (G.neighborFinset v₂).erase v₁)
    (hv₄ : v₄ ∈ (G.neighborFinset v₃).erase v₂)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G v₁ H)
    {y₂ y₃ y₄ : W} (hy₂_cand : y₂ ∈ candSet G H v₂ v₁ ψ)
    (hy₂_not_im : y₂ ∉ (univ.erase v₁).image ψ)
    (hy₃_not_im : y₃ ∉ ((univ.erase v₁).erase v₂).image ψ)
    (hadj₂₃ : H.Adj y₃ y₂)
    (hy₃_adj_rem : ∀ u' ∈ ((G.neighborFinset v₂).erase v₁).erase v₃, H.Adj y₃ (ψ u'))
    (hy₄_not_im : y₄ ∉ insert y₂ ((((univ.erase v₁).erase v₂).erase v₃ \ {v₄}).image ψ))
    (hadj₃₄ : H.Adj y₄ y₃)
    (hy₄_adj_rem : ∀ u'' ∈ ((G.neighborFinset v₃).erase v₂).erase v₄, H.Adj y₄ (ψ u'')) :
    H.neighborFinset y₄ ∩ H.neighborFinset y₂ ∩
      (candSet G H v₃ v₄ ψ \
        insert y₃ ((((G.neighborFinset v₃).erase v₂).erase v₄).image ψ)) = ∅ := by
  have h_sdiff_eq : (G.neighborFinset v₃).erase v₂ \ {v₄} =
      ((G.neighborFinset v₃).erase v₂).erase v₄ :=
    sdiff_singleton_eq_erase v₄ ((G.neighborFinset v₃).erase v₂)
  have hW_sub : ({v₄} : Finset V) ⊆ (G.neighborFinset v₃).erase v₂ :=
    singleton_subset_iff.mpr hv₄
  rcases exists_mem_sdiff_neighborFinset_card_inter_neighborFinset_candSet_sdiff_lt_of_three_step
    h_bip hH_free hv₂ hv₃ hW_sub hψ hy₂_cand hy₂_not_im hy₃_not_im hadj₂₃
    hy₃_adj_rem hy₄_not_im hadj₃₄ (fun u'' hu'' => hy₄_adj_rem u'' (h_sdiff_eq ▸ hu''))
    with ⟨w, hw, hw_lt⟩
  rw [mem_singleton.mp hw, h_sdiff_eq, card_singleton, Nat.lt_one_iff, card_eq_zero] at hw_lt
  exact hw_lt

/-- **Boundary Candidate Set (`boundaryCandSet`)**:
Given an active subset `S_active ⊆ V` and a base map `ψ : V → W`, `boundaryCandSet G H S_active ψ a`
is the set of vertices `x ∈ W` that avoid the fixed footprint `(univ \ S_active).image ψ` and are
adjacent in `H` to `ψ b` for every boundary neighbor `b ∈ G.neighborFinset a \ S_active`. -/
def boundaryCandSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S_active : Finset V) (ψ : V → W) (a : V) : Finset W :=
  univ.filter fun x =>
    x ∉ (univ \ S_active).image ψ ∧
    ∀ b ∈ G.neighborFinset a \ S_active, H.Adj x (ψ b)

/-- **Boundary Gluing Map (`glueBoundaryMap`)**:
Replaces `ψ` by `g` on `S_active` and keeps `ψ` fixed on `univ \ S_active`. -/
def glueBoundaryMap (S_active : Finset V) (ψ g : V → W) (v : V) : W :=
  if v ∈ S_active then g v else ψ v

/-- **Universal Boundary Gluing Obstruction Theorem**:
Let `H` be a `G`-free graph, `ψ ∈ copyFunSet G u₀ H`, and `S_active ⊆ V` with `u₀ ∈ S_active`.
Then no map `g : V → W` can simultaneously be injective on `S_active`, map every `a ∈ S_active`
into `boundaryCandSet G H S_active ψ a`, and preserve adjacency on `G[S_active]`. -/
lemma not_exists_hom_boundaryCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active)
    (g : V → W)
    (hg_inj : ∀ a ∈ S_active, ∀ b ∈ S_active, g a = g b → a = b)
    (hg_cand : ∀ a ∈ S_active, g a ∈ boundaryCandSet G H S_active ψ a)
    (hg_hom : ∀ a ∈ S_active, ∀ b ∈ S_active, G.Adj a b → H.Adj (g a) (g b)) :
    False := by
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  let φ := glueBoundaryMap S_active ψ g
  have h_not_u₀ : ∀ v : V, v ∉ S_active → v ≠ u₀ := fun v hv h_eq => hv (h_eq ▸ hu₀)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    dsimp [φ, glueBoundaryMap] at hab
    by_cases ha : a ∈ S_active
    · rw [if_pos ha] at hab
      by_cases hb : b ∈ S_active
      · rw [if_pos hb] at hab
        exact hg_inj a ha b hb hab
      · rw [if_neg hb] at hab
        have h_cand := hg_cand a ha
        rw [boundaryCandSet, mem_filter] at h_cand
        exact absurd (hab ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_univ b, hb⟩))
          h_cand.2.1
    · rw [if_neg ha] at hab
      by_cases hb : b ∈ S_active
      · rw [if_pos hb] at hab
        have h_cand := hg_cand b hb
        rw [boundaryCandSet, mem_filter] at h_cand
        exact absurd (hab.symm ▸ mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨mem_univ a, ha⟩))
          h_cand.2.1
      · rw [if_neg hb] at hab
        exact hψ_inj hab
  have hφ_hom : ∀ a b : V, G.Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab
    dsimp [φ, glueBoundaryMap]
    by_cases ha : a ∈ S_active
    · rw [if_pos ha]
      by_cases hb : b ∈ S_active
      · rw [if_pos hb]
        exact hg_hom a ha b hb hab
      · rw [if_neg hb]
        have h_cand := hg_cand a ha
        rw [boundaryCandSet, mem_filter] at h_cand
        exact h_cand.2.2 b (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hb⟩)
    · rw [if_neg ha]
      by_cases hb : b ∈ S_active
      · rw [if_pos hb]
        have h_cand := hg_cand b hb
        rw [boundaryCandSet, mem_filter] at h_cand
        exact (h_cand.2.2 a (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, ha⟩)).symm
      · rw [if_neg hb]
        exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hab, h_not_u₀ a ha, h_not_u₀ b hb⟩)
  exact hH_free ⟨⟨⟨φ, @hφ_hom⟩, hφ_inj⟩⟩

/-- **Universal Boundary Hole-Shifting Theorem**:
Let `ψ ∈ copyFunSet G u₀ H` and `S_active ⊆ V` with `u₀ ∈ S_active` and `w₀ ∈ S_active`.
If `g : V → W` is injective on `S_active.erase w₀`, maps every `a ∈ S_active.erase w₀` into
`boundaryCandSet G H S_active ψ a \ {ψ w₀}`, and preserves adjacency on `G[S_active.erase w₀]`, then
`glueBoundaryMap (S_active.erase w₀) ψ g ∈ copyFunSet G w₀ H`. -/
lemma glueBoundaryMap_mem_copyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active)
    (g : V → W)
    (hg_inj : ∀ a ∈ S_active.erase w₀, ∀ b ∈ S_active.erase w₀, g a = g b → a = b)
    (hg_cand : ∀ a ∈ S_active.erase w₀, g a ∈ boundaryCandSet G H S_active ψ a \ {ψ w₀})
    (hg_hom : ∀ a ∈ S_active.erase w₀, ∀ b ∈ S_active.erase w₀, G.Adj a b → H.Adj (g a) (g b)) :
    glueBoundaryMap (S_active.erase w₀) ψ g ∈ copyFunSet G w₀ H := by
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  let S' := S_active.erase w₀
  let φ := glueBoundaryMap S' ψ g
  have h_not_u₀ : ∀ v : V, v ≠ w₀ → v ∉ S' → v ≠ u₀ := by
    intro v hvw₀ hvS' rfl
    exact hvS' (mem_erase.mpr ⟨hvw₀, hu₀⟩)
  have h_not_S : ∀ v : V, v ≠ w₀ → v ∉ S' → v ∉ S_active := by
    intro v hvw₀ hvS' hvS
    exact hvS' (mem_erase.mpr ⟨hvw₀, hvS⟩)
  rw [mem_copyFunSet_iff]
  refine ⟨?_, ?_⟩
  · intro a b hab
    dsimp [φ, glueBoundaryMap] at hab
    by_cases haS : a ∈ S'
    · rw [if_pos haS] at hab
      by_cases hbS : b ∈ S'
      · rw [if_pos hbS] at hab
        exact hg_inj a haS b hbS hab
      · rw [if_neg hbS] at hab
        rcases Finset.mem_sdiff.mp (hg_cand a haS) with ⟨h_cand, h_ne_w₀⟩
        by_cases hbw₀ : b = w₀
        · subst hbw₀
          exact absurd hab (mem_singleton.not.mp h_ne_w₀)
        · rw [boundaryCandSet, mem_filter] at h_cand
          exact absurd (hab ▸ mem_image_of_mem ψ
            (Finset.mem_sdiff.mpr ⟨mem_univ b, h_not_S b hbw₀ hbS⟩)) h_cand.2.1
    · rw [if_neg haS] at hab
      by_cases hbS : b ∈ S'
      · rw [if_pos hbS] at hab
        rcases Finset.mem_sdiff.mp (hg_cand b hbS) with ⟨h_cand, h_ne_w₀⟩
        by_cases haw₀ : a = w₀
        · subst haw₀
          exact absurd hab.symm (mem_singleton.not.mp h_ne_w₀)
        · rw [boundaryCandSet, mem_filter] at h_cand
          exact absurd (hab.symm ▸ mem_image_of_mem ψ
            (Finset.mem_sdiff.mpr ⟨mem_univ a, h_not_S a haw₀ haS⟩)) h_cand.2.1
      · rw [if_neg hbS] at hab
        exact hψ_inj hab
  · intro a b hab
    rcases deleteIncidenceSet_adj.mp hab with ⟨hab_G, haw₀, hbw₀⟩
    dsimp [φ, glueBoundaryMap]
    by_cases haS : a ∈ S'
    · rw [if_pos haS]
      by_cases hbS : b ∈ S'
      · rw [if_pos hbS]
        exact hg_hom a haS b hbS hab_G
      · rw [if_neg hbS]
        have h_cand := (Finset.mem_sdiff.mp (hg_cand a haS)).1
        rw [boundaryCandSet, mem_filter] at h_cand
        exact h_cand.2.2 b (Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset a b).mpr hab_G, h_not_S b hbw₀ hbS⟩)
    · rw [if_neg haS]
      by_cases hbS : b ∈ S'
      · rw [if_pos hbS]
        have h_cand := (Finset.mem_sdiff.mp (hg_cand b hbS)).1
        rw [boundaryCandSet, mem_filter] at h_cand
        exact (h_cand.2.2 a (Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset b a).mpr hab_G.symm, h_not_S a haw₀ haS⟩)).symm
      · rw [if_neg hbS]
        exact hψ_hom a b (deleteIncidenceSet_adj.mpr
          ⟨hab_G, h_not_u₀ a haw₀ haS, h_not_u₀ b hbw₀ hbS⟩)

/-- **Relative Induced Subgraph Embedding Space (`relIndCopyFunSet`)**:
Given an active subset `S_active ⊆ V`, a base map `ψ : V → W`, and a subset `R ⊆ S_active`,
`relIndCopyFunSet G H S_active ψ R` is the set of maps `g : V → W` that are injective homomorphisms
on `G[R]`, map every `a ∈ R` into `boundaryCandSet G H S_active ψ a`, and agree with `ψ` outside `R`. -/
def relIndCopyFunSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S_active : Finset V) (ψ : V → W) (R : Finset V) : Finset (V → W) :=
  univ.filter fun g =>
    (∀ u ∈ R, ∀ v ∈ R, g u = g v → u = v) ∧
    (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → H.Adj (g u) (g v)) ∧
    (∀ u ∈ R, g u ∈ boundaryCandSet G H S_active ψ u) ∧
    (∀ v ∉ R, g v = ψ v)

/-- **Relative Single-Vertex Extension Candidate Fiber (`relIndCandSet`)**:
For `g ∈ relIndCopyFunSet G H S_active ψ R` and `v₁ ∉ R`, `relIndCandSet G H S_active ψ R v₁ g`
is the set of vertices `x ∈ boundaryCandSet G H S_active ψ v₁` avoiding `R.image g` and adjacent in
`H` to `g z` for all `z ∈ G.neighborFinset v₁ ∩ R`. -/
def relIndCandSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S_active : Finset V) (ψ : V → W) (R : Finset V) (v₁ : V) (g : V → W) : Finset W :=
  univ.filter fun x =>
    x ∈ boundaryCandSet G H S_active ψ v₁ ∧
    x ∉ R.image g ∧
    ∀ z ∈ G.neighborFinset v₁ ∩ R, H.Adj x (g z)

lemma mem_relIndCopyFunSet_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active : Finset V} {ψ : V → W} {R : Finset V} {g : V → W} :
    g ∈ relIndCopyFunSet G H S_active ψ R ↔
      (∀ u ∈ R, ∀ v ∈ R, g u = g v → u = v) ∧
      (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → H.Adj (g u) (g v)) ∧
      (∀ u ∈ R, g u ∈ boundaryCandSet G H S_active ψ u) ∧
      (∀ v ∉ R, g v = ψ v) := by
  simp [relIndCopyFunSet]

/-- At `R = ∅`, `relIndCopyFunSet G H S_active ψ ∅` is the singleton `{ψ}` of cardinality `1`. -/
lemma card_relIndCopyFunSet_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S_active : Finset V) (ψ : V → W) :
    #(relIndCopyFunSet G H S_active ψ ∅) = 1 := by
  have h_eq : relIndCopyFunSet G H S_active ψ ∅ = {ψ} := by
    ext g
    rw [mem_relIndCopyFunSet_iff, mem_singleton]
    simp [funext_iff]
  rw [h_eq, card_singleton]

/-- Characterization of single-vertex extensions in `relIndCopyFunSet`:
`Function.update g v₁ x ∈ relIndCopyFunSet G H S_active ψ (insert v₁ R) ↔ x ∈ relIndCandSet G H S_active ψ R v₁ g`. -/
lemma update_mem_relIndCopyFunSet_insert_iff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {ψ g : V → W} (hg : g ∈ relIndCopyFunSet G H S_active ψ R) (x : W) :
    Function.update g v₁ x ∈ relIndCopyFunSet G H S_active ψ (insert v₁ R) ↔
      x ∈ relIndCandSet G H S_active ψ R v₁ g := by
  rcases mem_relIndCopyFunSet_iff.mp hg with ⟨hg_inj, hg_hom, hg_cand, hg_base⟩
  rw [mem_relIndCopyFunSet_iff, relIndCandSet, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨h_inj, h_hom, h_cand, _⟩
    refine ⟨?_, ?_, ?_⟩
    · have h1 := h_cand v₁ (mem_insert_self v₁ R)
      simpa only [Function.update_self] using h1
    · intro h_im
      rcases mem_image.mp h_im with ⟨u, huR, hu_eq⟩
      have hu_ne : u ≠ v₁ := fun h => hv₁ (h ▸ huR)
      have h_eq : Function.update g v₁ x u = Function.update g v₁ x v₁ := by
        simp only [Function.update_of_ne hu_ne, Function.update_self, hu_eq]
      exact hu_ne (h_inj u (mem_insert_of_mem huR) v₁ (mem_insert_self v₁ R) h_eq)
    · intro z hz
      rcases mem_inter.mp hz with ⟨hz_adj, hzR⟩
      have hz_ne : z ≠ v₁ := fun h => hv₁ (h ▸ hzR)
      have hH_adj := h_hom v₁ (mem_insert_self v₁ R) z (mem_insert_of_mem hzR)
        ((G.mem_neighborFinset v₁ z).mp hz_adj)
      simpa only [Function.update_self, Function.update_of_ne hz_ne] using hH_adj
  · rintro ⟨hx_cand, hx_not_im, hx_adj⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haR <;> rcases mem_insert.mp hb with rfl | hbR
      · rfl
      · have hb_ne : b ≠ a := fun h => hv₁ (h ▸ hbR)
        simp only [Function.update_self, Function.update_of_ne hb_ne] at hab
        exact absurd (hab ▸ mem_image_of_mem g hbR) hx_not_im
      · have ha_ne : a ≠ b := fun h => hv₁ (h ▸ haR)
        simp only [Function.update_of_ne ha_ne, Function.update_self] at hab
        exact absurd (hab.symm ▸ mem_image_of_mem g haR) hx_not_im
      · have ha_ne : a ≠ v₁ := fun h => hv₁ (h ▸ haR)
        have hb_ne : b ≠ v₁ := fun h => hv₁ (h ▸ hbR)
        simp only [Function.update_of_ne ha_ne, Function.update_of_ne hb_ne] at hab
        exact hg_inj a haR b hbR hab
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haR <;> rcases mem_insert.mp hb with rfl | hbR
      · exact absurd hab (G.loopless.irrefl _)
      · have hb_ne : b ≠ a := fun h => hv₁ (h ▸ hbR)
        simp only [Function.update_self, Function.update_of_ne hb_ne]
        exact hx_adj b (mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hbR⟩)
      · have ha_ne : a ≠ b := fun h => hv₁ (h ▸ haR)
        simp only [Function.update_of_ne ha_ne, Function.update_self]
        exact (hx_adj a (mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haR⟩)).symm
      · have ha_ne : a ≠ v₁ := fun h => hv₁ (h ▸ haR)
        have hb_ne : b ≠ v₁ := fun h => hv₁ (h ▸ hbR)
        simp only [Function.update_of_ne ha_ne, Function.update_of_ne hb_ne]
        exact hg_hom a haR b hbR hab
    · intro u hu
      rcases mem_insert.mp hu with rfl | huR
      · simpa only [Function.update_self] using hx_cand
      · have hu_ne : u ≠ v₁ := fun h => hv₁ (h ▸ huR)
        simpa only [Function.update_of_ne hu_ne] using hg_cand u huR
    · intro v hv
      have hv_ne : v ≠ v₁ := fun h => hv (h ▸ mem_insert_self v₁ R)
      have hv_not_R : v ∉ R := fun h => hv (mem_insert_of_mem h)
      simp only [Function.update_of_ne hv_ne, hg_base v hv_not_R]

/-- **Exact Fiber Sum Identity for `relIndCopyFunSet`**:
For any `R : Finset V` and `v₁ ∉ R`,
`#(relIndCopyFunSet G H S_active ψ (insert v₁ R)) = ∑ g ∈ relIndCopyFunSet G H S_active ψ R, #(relIndCandSet G H S_active ψ R v₁ g)`. -/
lemma card_relIndCopyFunSet_insert_eq_sum
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S_active : Finset V) (ψ : V → W)
    {R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R) :
    #(relIndCopyFunSet G H S_active ψ (insert v₁ R)) =
      ∑ g ∈ relIndCopyFunSet G H S_active ψ R, #(relIndCandSet G H S_active ψ R v₁ g) := by
  let M₀ := relIndCopyFunSet G H S_active ψ R
  let F : (V → W) → Finset (V → W) := fun g =>
    (relIndCandSet G H S_active ψ R v₁ g).image (fun x => Function.update g v₁ x)
  have h_eq_biUnion : relIndCopyFunSet G H S_active ψ (insert v₁ R) = M₀.biUnion F := by
    ext g'
    rw [mem_biUnion]
    constructor
    · intro hg'
      rcases mem_relIndCopyFunSet_iff.mp hg' with ⟨hg'_inj, hg'_hom, hg'_cand, hg'_base⟩
      let g := Function.update g' v₁ (ψ v₁)
      have hg_eq_on : ∀ u ∈ R, g u = g' u := by
        intro u hu
        have hu_ne : u ≠ v₁ := fun h => hv₁ (h ▸ hu)
        exact Function.update_of_ne hu_ne (ψ v₁) g'
      have hg_mem : g ∈ M₀ := by
        rw [mem_relIndCopyFunSet_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          rw [hg_eq_on a ha, hg_eq_on b hb] at hab
          exact hg'_inj a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
        · intro a ha b hb hab
          rw [hg_eq_on a ha, hg_eq_on b hb]
          exact hg'_hom a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
        · intro u hu
          rw [hg_eq_on u hu]
          exact hg'_cand u (mem_insert_of_mem hu)
        · intro v hv
          by_cases hv_eq : v = v₁
          · subst hv_eq
            exact Function.update_self v (ψ v) g'
          · dsimp only [g]
            rw [Function.update_of_ne hv_eq]
            exact hg'_base v (fun h_in => by
              rcases mem_insert.mp h_in with rfl | hR
              · exact hv_eq rfl
              · exact hv hR)
      have hg'_upd : Function.update g v₁ (g' v₁) = g' := by
        ext v
        by_cases hv_eq : v = v₁
        · subst hv_eq
          exact Function.update_self v (g' v) g
        · simp only [g, Function.update_of_ne hv_eq]
      have hx_cand : g' v₁ ∈ relIndCandSet G H S_active ψ R v₁ g := by
        rw [← update_mem_relIndCopyFunSet_insert_iff hv₁ hg_mem (g' v₁), hg'_upd]
        exact hg'
      exact ⟨g, hg_mem, mem_image.mpr ⟨g' v₁, hx_cand, hg'_upd⟩⟩
    · rintro ⟨g, hg_mem, hg'_F⟩
      rcases mem_image.mp hg'_F with ⟨x, hx_cand, rfl⟩
      exact (update_mem_relIndCopyFunSet_insert_iff hv₁ hg_mem x).mpr hx_cand
  have h_disj : Set.PairwiseDisjoint (M₀ : Set (V → W)) F := by
    intro g₁ hg₁ g₂ hg₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g' hg'₁ hg'₂
    rcases mem_image.mp hg'₁ with ⟨x₁, _, rfl⟩
    rcases mem_image.mp hg'₂ with ⟨x₂, _, h_eq⟩
    have h₁_base := (mem_relIndCopyFunSet_iff.mp hg₁).2.2.2 v₁ hv₁
    have h₂_base := (mem_relIndCopyFunSet_iff.mp hg₂).2.2.2 v₁ hv₁
    have h_eq_g : g₁ = g₂ := by
      ext v
      by_cases hv_eq : v = v₁
      · subst hv_eq
        exact h₁_base.trans h₂_base.symm
      · have h_v := congr_fun h_eq v
        simpa only [Function.update_of_ne hv_eq] using h_v.symm
    exact hne h_eq_g
  rw [h_eq_biUnion, card_biUnion h_disj]
  refine sum_congr rfl (fun g _ => ?_)
  apply card_image_of_injective
  intro x₁ x₂ h_eq
  have h_v₁ := congr_fun h_eq v₁
  simpa only [Function.update_self] using h_v₁

/-- **Relative Embedding Space Obstruction at `R = S_active`**:
If `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, and `u₀ ∈ S_active`, then
`relIndCopyFunSet G H S_active ψ S_active = ∅` and
`#(relIndCopyFunSet G H S_active ψ S_active) = 0`. -/
lemma card_relIndCopyFunSet_self_eq_zero
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) :
    #(relIndCopyFunSet G H S_active ψ S_active) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro g hg
  rcases mem_relIndCopyFunSet_iff.mp hg with ⟨hg_inj, hg_hom, hg_cand, _⟩
  exact not_exists_hom_boundaryCandSet hH_free hψ hu₀ g hg_inj hg_cand hg_hom

/-- **Universal Empty Closing-Fiber Theorem for `relIndCopyFunSet`**:
If `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀ ∈ S_active`, `w₀ ∈ S_active`, and
`g ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`, then
`relIndCandSet G H S_active ψ (S_active.erase w₀) w₀ g = ∅`. -/
lemma relIndCandSet_erase_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {g : V → W} (hg : g ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)) :
    relIndCandSet G H S_active ψ (S_active.erase w₀) w₀ g = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have h_upd := (update_mem_relIndCopyFunSet_insert_iff (notMem_erase w₀ S_active) hg x).mpr hx
  rw [insert_erase hw₀] at h_upd
  have h_zero := card_relIndCopyFunSet_self_eq_zero hH_free hψ hu₀
  have h_pos : 1 ≤ #(relIndCopyFunSet G H S_active ψ S_active) :=
    card_pos.mpr ⟨_, h_upd⟩
  omega

/-- Upper bound for `relIndCopyFunSet` when adding `v₁ ∉ R`: if
`#(relIndCandSet G H S_active ψ R v₁ g) ≤ D` for all `g ∈ relIndCopyFunSet G H S_active ψ R`, then
`#(relIndCopyFunSet G H S_active ψ (insert v₁ R)) ≤ #(relIndCopyFunSet G H S_active ψ R) * D`. -/
lemma card_relIndCopyFunSet_insert_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {ψ : V → W} {D : ℕ}
    (hD : ∀ g ∈ relIndCopyFunSet G H S_active ψ R,
      #(relIndCandSet G H S_active ψ R v₁ g) ≤ D) :
    #(relIndCopyFunSet G H S_active ψ (insert v₁ R)) ≤
      #(relIndCopyFunSet G H S_active ψ R) * D := by
  rw [card_relIndCopyFunSet_insert_eq_sum G H S_active ψ hv₁]
  calc ∑ g ∈ relIndCopyFunSet G H S_active ψ R, #(relIndCandSet G H S_active ψ R v₁ g)
    _ ≤ ∑ _ ∈ relIndCopyFunSet G H S_active ψ R, D := sum_le_sum hD
    _ = #(relIndCopyFunSet G H S_active ψ R) * D := by rw [sum_const, smul_eq_mul]

/-- Lower bound for `relIndCopyFunSet` when adding `v₁ ∉ R`: if
`d ≤ #(relIndCandSet G H S_active ψ R v₁ g)` for all `g ∈ relIndCopyFunSet G H S_active ψ R`, then
`#(relIndCopyFunSet G H S_active ψ R) * d ≤ #(relIndCopyFunSet G H S_active ψ (insert v₁ R))`. -/
lemma card_relIndCopyFunSet_insert_ge
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {ψ : V → W} {d : ℕ}
    (hd : ∀ g ∈ relIndCopyFunSet G H S_active ψ R,
      d ≤ #(relIndCandSet G H S_active ψ R v₁ g)) :
    #(relIndCopyFunSet G H S_active ψ R) * d ≤
      #(relIndCopyFunSet G H S_active ψ (insert v₁ R)) := by
  rw [card_relIndCopyFunSet_insert_eq_sum G H S_active ψ hv₁]
  calc #(relIndCopyFunSet G H S_active ψ R) * d
    _ = ∑ _ ∈ relIndCopyFunSet G H S_active ψ R, d := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ g ∈ relIndCopyFunSet G H S_active ψ R, #(relIndCandSet G H S_active ψ R v₁ g) :=
      sum_le_sum hd

/-- At a singleton `{v₁}`, `#(relIndCopyFunSet G H S_active ψ {v₁}) = #(boundaryCandSet G H S_active ψ v₁)`. -/
lemma card_relIndCopyFunSet_singleton
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S_active : Finset V) (ψ : V → W) (v₁ : V) :
    #(relIndCopyFunSet G H S_active ψ {v₁}) = #(boundaryCandSet G H S_active ψ v₁) := by
  have h_ins : ({v₁} : Finset V) = insert v₁ ∅ := rfl
  rw [h_ins, card_relIndCopyFunSet_insert_eq_sum G H S_active ψ (notMem_empty v₁)]
  have h_emp : relIndCopyFunSet G H S_active ψ ∅ = {ψ} := by
    ext g
    rw [mem_relIndCopyFunSet_iff, mem_singleton]
    simp [funext_iff]
  rw [h_emp, sum_singleton]
  congr 1
  ext x
  simp [relIndCandSet]

/-- **Internal Leaf Expansion Theorem for `relIndCopyFunSet`**:
If `v₁ ∉ R` has no boundary neighbors outside `S_active` (`G.neighborFinset v₁ ⊆ S_active`), has a
unique neighbor `z₀` in `R` (`G.neighborFinset v₁ ∩ R = {z₀}`), and `d_min ≤ H.degree (g z₀)` for
all `g ∈ relIndCopyFunSet G H S_active ψ R`, then
`#(relIndCopyFunSet G H S_active ψ R) * (d_min - Fintype.card V) ≤ #(relIndCopyFunSet G H S_active ψ (insert v₁ R))`. -/
lemma card_relIndCopyFunSet_insert_internal_leaf_ge
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R : Finset V} (hR_sub : R ⊆ S_active)
    {v₁ z₀ : V} (hv₁ : v₁ ∉ R)
    (h_int : G.neighborFinset v₁ ⊆ S_active)
    (h_leaf : G.neighborFinset v₁ ∩ R = {z₀})
    {ψ : V → W} {d_min : ℕ}
    (hd_min : ∀ g ∈ relIndCopyFunSet G H S_active ψ R, d_min ≤ H.degree (g z₀)) :
    #(relIndCopyFunSet G H S_active ψ R) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ (insert v₁ R)) := by
  apply card_relIndCopyFunSet_insert_ge hv₁
  intro g hg
  have h_sdiff_empty : G.neighborFinset v₁ \ S_active = ∅ := sdiff_eq_empty_iff_subset.mpr h_int
  let E := (univ \ S_active).image ψ ∪ R.image g
  have h_sub_cand : H.neighborFinset (g z₀) \ E ⊆ relIndCandSet G H S_active ψ R v₁ g := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx_N, hx_not_E⟩
    rw [relIndCandSet, mem_filter]
    refine ⟨mem_univ x, ?_, fun h_R => hx_not_E (mem_union_right _ h_R), ?_⟩
    · rw [boundaryCandSet, mem_filter, h_sdiff_empty]
      exact ⟨mem_univ x, fun h_im => hx_not_E (mem_union_left _ h_im), fun b hb => (notMem_empty b hb).elim⟩
    · intro z hz
      rw [h_leaf, mem_singleton] at hz
      subst hz
      exact ((H.mem_neighborFinset (g z) x).mp hx_N).symm
  have hE_sub : E ⊆ univ.image g := by
    intro x hx
    rcases mem_union.mp hx with hx_ψ | hx_g
    · rcases mem_image.mp hx_ψ with ⟨v, hv_sdiff, rfl⟩
      have hv_not_R : v ∉ R := fun hR => (Finset.mem_sdiff.mp hv_sdiff).2 (hR_sub hR)
      rw [← (mem_relIndCopyFunSet_iff.mp hg).2.2.2 v hv_not_R]
      exact mem_image_of_mem g (mem_univ v)
    · exact image_subset_image (subset_univ R) hx_g
  have hE_le : #E ≤ Fintype.card V :=
    le_trans (card_le_card hE_sub) (le_trans card_image_le (card_le_univ _))
  have h_sub_N : H.neighborFinset (g z₀) ⊆ (H.neighborFinset (g z₀) \ E) ∪ E := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact mem_union_right _ hxE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxE⟩)
  have h1 := le_trans (card_le_card h_sub_N) (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h1
  have h2 := card_le_card h_sub_cand
  have h3 := hd_min g hg
  omega

/-- **Boundary-Root Singleton Lower Bound for `relIndCopyFunSet`**:
If `v₁` has a unique boundary neighbor `b₀` outside `S_active`
(`G.neighborFinset v₁ \ S_active = {b₀}`), then
`H.degree (ψ b₀) - Fintype.card V ≤ #(relIndCopyFunSet G H S_active ψ {v₁})`. -/
lemma card_relIndCopyFunSet_singleton_ge_of_boundary_leaf
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active : Finset V} {v₁ b₀ : V}
    (h_bndry : G.neighborFinset v₁ \ S_active = {b₀})
    (ψ : V → W) :
    H.degree (ψ b₀) - Fintype.card V ≤ #(relIndCopyFunSet G H S_active ψ {v₁}) := by
  rw [card_relIndCopyFunSet_singleton]
  let E := (univ \ S_active).image ψ
  have h_sub : H.neighborFinset (ψ b₀) \ E ⊆ boundaryCandSet G H S_active ψ v₁ := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx_N, hx_not_E⟩
    rw [boundaryCandSet, mem_filter, h_bndry]
    refine ⟨mem_univ x, hx_not_E, fun b hb => ?_⟩
    rw [mem_singleton] at hb
    subst hb
    exact ((H.mem_neighborFinset (ψ b) x).mp hx_N).symm
  have hE_le : #E ≤ Fintype.card V := le_trans card_image_le (card_le_univ _)
  have h_sub_N : H.neighborFinset (ψ b₀) ⊆ (H.neighborFinset (ψ b₀) \ E) ∪ E := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact mem_union_right _ hxE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxE⟩)
  have h1 := le_trans (card_le_card h_sub_N) (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h1
  have h2 := card_le_card h_sub
  omega

/-- **Direct Hole-Shift Membership for `relIndCopyFunSet` at `S_active.erase w₀`**:
If `ψ ∈ copyFunSet G u₀ H`, `u₀ ∈ S_active`,
`g ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`, and `ψ w₀ ∉ (S_active.erase w₀).image g`,
then `g ∈ copyFunSet G w₀ H`. -/
lemma mem_copyFunSet_of_mem_relIndCopyFunSet_erase
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active)
    {g : V → W} (hg : g ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hw₀_not_im : ψ w₀ ∉ (S_active.erase w₀).image g) :
    g ∈ copyFunSet G w₀ H := by
  rcases mem_relIndCopyFunSet_iff.mp hg with ⟨hg_inj, hg_hom, hg_cand, hg_base⟩
  have h_glue_eq : glueBoundaryMap (S_active.erase w₀) ψ g = g := by
    ext v
    dsimp [glueBoundaryMap]
    by_cases hv : v ∈ S_active.erase w₀
    · rw [if_pos hv]
    · rw [if_neg hv, hg_base v hv]
  rw [← h_glue_eq]
  apply glueBoundaryMap_mem_copyFunSet hψ hu₀ g hg_inj _ hg_hom
  intro a ha
  refine Finset.mem_sdiff.mpr ⟨hg_cand a ha, mem_singleton.not.mpr ?_⟩
  intro h_eq
  exact hw₀_not_im (mem_image.mpr ⟨a, ha, h_eq⟩)

/-- **Closing Common-Neighborhood Footprint Inclusion for `relIndCopyFunSet`**:
If `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀ ∈ S_active`, `w₀ ∈ S_active`, and
`g ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`, then every `x ∈ boundaryCandSet G H S_active ψ w₀`
that is adjacent in `H` to `g z` for all `z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀` must belong
to `(S_active.erase w₀).image g`. -/
lemma mem_image_of_mem_boundaryCandSet_of_mem_relIndCopyFunSet_erase
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {g : V → W} (hg : g ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {x : W} (hx_bndry : x ∈ boundaryCandSet G H S_active ψ w₀)
    (hx_adj : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀, H.Adj x (g z)) :
    x ∈ (S_active.erase w₀).image g := by
  by_contra hx_not_im
  have hx_rel : x ∈ relIndCandSet G H S_active ψ (S_active.erase w₀) w₀ g := by
    rw [relIndCandSet, mem_filter]
    exact ⟨mem_univ x, hx_bndry, hx_not_im, hx_adj⟩
  have h_emp := relIndCandSet_erase_eq_empty hH_free hψ hu₀ hw₀ hg
  rw [h_emp] at hx_rel
  exact notMem_empty x hx_rel

/-- **Closing Single-Neighbor Degree Bound for `relIndCopyFunSet`**:
If `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀ ∈ S_active`, `w₀ ∈ S_active`,
`G.neighborFinset w₀ ∩ S_active.erase w₀ = {z₀}`, and
`g ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`, then
`H.neighborFinset (g z₀) ∩ boundaryCandSet G H S_active ψ w₀ ⊆ (S_active.erase w₀).image g` and
`#(H.neighborFinset (g z₀) ∩ boundaryCandSet G H S_active ψ w₀) ≤ #(S_active.erase w₀)`. -/
lemma card_inter_boundaryCandSet_le_of_mem_relIndCopyFunSet_erase
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (h_leaf : G.neighborFinset w₀ ∩ S_active.erase w₀ = {z₀})
    {g : V → W} (hg : g ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)) :
    #(H.neighborFinset (g z₀) ∩ boundaryCandSet G H S_active ψ w₀) ≤ #(S_active.erase w₀) := by
  have h_sub : H.neighborFinset (g z₀) ∩ boundaryCandSet G H S_active ψ w₀ ⊆
      (S_active.erase w₀).image g := by
    intro x hx
    rcases mem_inter.mp hx with ⟨hx_N, hx_bndry⟩
    apply mem_image_of_mem_boundaryCandSet_of_mem_relIndCopyFunSet_erase
      hH_free hψ hu₀ hw₀ hg hx_bndry
    intro z hz
    rw [h_leaf, mem_singleton] at hz
    subst hz
    exact ((H.mem_neighborFinset (g z) x).mp hx_N).symm
  exact le_trans (card_le_card h_sub) card_image_le

/-- **Proper Ample Kernel Existence Theorem**:
For any family `I : Finset (V → W)`, any root set `R₀ : Finset V`, and any branching parameter
`k : ℕ`, if `#(I.image (resMap R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V < #I`, then there
exists a proper subset `R₁ ⊂ univ` with `R₀ ⊆ R₁` and `φ ∈ I` such that
`resMap R₁ φ ∈ minimalAmpleSet I k R₀ R₁` (in particular, `univ \ R₁` is nonempty and
`resMap R₁ φ ∈ ampleSet I k R₁`). -/
lemma exists_proper_minimalAmpleSet_of_card_gt
    {I : Finset (V → W)} (k : ℕ) (R₀ : Finset V)
    (h_gt : #(I.image (resMap R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V < #I) :
    ∃ R₁ : Finset V, R₀ ⊆ R₁ ∧ R₁ ⊂ univ ∧
      ∃ φ ∈ I, resMap R₁ φ ∈ minimalAmpleSet I k R₀ R₁ := by
  by_contra h_none
  have h_in_univ : I.image (resMap univ) ⊆ minimalAmpleSet I k R₀ univ := by
    intro σ hσ
    rcases mem_image.mp hσ with ⟨φ, hφ_I, rfl⟩
    rcases exists_minimal_ample_superset k R₀ hφ_I with ⟨R₁, hR₀_R₁, h_ample, h_min⟩
    have h_mem_min : resMap R₁ φ ∈ minimalAmpleSet I k R₀ R₁ :=
      resMap_mem_minimalAmpleSet_of_minimal h_ample h_min
    by_cases hR₁_univ : R₁ = univ
    · subst hR₁_univ
      exact h_mem_min
    · exfalso
      exact h_none ⟨R₁, hR₀_R₁, ssubset_univ_iff.mpr hR₁_univ, φ, hφ_I, h_mem_min⟩
  have h_inj_univ : Function.Injective (resMap (W := W) (univ : Finset V)) := by
    intro φ₁ φ₂ h_eq
    ext v
    have hv := congr_fun h_eq v
    simpa only [resMap, mem_univ, if_true, Option.some.injEq] using hv
  have h_card_I : #I ≤ #(minimalAmpleSet I k R₀ univ) := by
    rw [← card_image_of_injective I h_inj_univ]
    exact card_le_card h_in_univ
  have h_proj_sub : (minimalAmpleSet I k R₀ univ).image (projMap R₀) ⊆ I.image (resMap R₀) := by
    intro τ hτ
    rcases mem_image.mp hτ with ⟨σ, hσ_min, rfl⟩
    have h_in_im := (mem_ampleSet_iff.mp (mem_filter.mp hσ_min).1).1
    rcases mem_image.mp h_in_im with ⟨φ, hφ_I, rfl⟩
    rw [projMap_resMap (subset_univ R₀) φ]
    exact mem_image_of_mem (resMap R₀) hφ_I
  have h_bound := card_le_mul_card_image_projMap (subset_univ R₀) Subset.rfl (I := I) (k := k)
  have h_le : #(minimalAmpleSet I k R₀ univ) ≤
      #(I.image (resMap R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V :=
    le_trans h_bound (Nat.mul_le_mul_right _ (card_le_card h_proj_sub))
  omega

/-- **Proper Ample Kernel Existence for `relIndCopyFunSet`**:
For any `I ⊆ relIndCopyFunSet G H S_active ψ R` and `k : ℕ`, if
`(Fintype.card V * k + 1) ^ Fintype.card V < #I`, then there exists a proper subset `R₁ ⊂ univ`
with `univ \ R ⊆ R₁` (so `∅ ⊂ univ \ R₁ ⊆ R`) and `g ∈ I` such that
`resMap R₁ g ∈ minimalAmpleSet I k (univ \ R) R₁`. -/
lemma exists_proper_minimalAmpleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R : Finset V} {ψ : V → W}
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ R)
    (k : ℕ) (h_gt : (Fintype.card V * k + 1) ^ Fintype.card V < #I) :
    ∃ R₁ : Finset V, univ \ R ⊆ R₁ ∧ R₁ ⊂ univ ∧
      ∃ g ∈ I, resMap R₁ g ∈ minimalAmpleSet I k (univ \ R) R₁ := by
  have h_im_le : #(I.image (resMap (univ \ R))) ≤ 1 := by
    have h_sub : I.image (resMap (univ \ R)) ⊆ {resMap (univ \ R) ψ} := by
      intro σ hσ
      rcases mem_image.mp hσ with ⟨g, hg_I, rfl⟩
      rw [mem_singleton, resMap_eq_iff]
      intro v hv
      exact (mem_relIndCopyFunSet_iff.mp (hI hg_I)).2.2.2 v (Finset.mem_sdiff.mp hv).2
    exact le_trans (card_le_card h_sub) (by rw [card_singleton])
  have h_gt' : #(I.image (resMap (univ \ R))) * (Fintype.card V * k + 1) ^ Fintype.card V < #I :=
    lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right ((Fintype.card V * k + 1) ^ Fintype.card V) h_im_le) h_gt
  exact exists_proper_minimalAmpleSet_of_card_gt k (univ \ R) h_gt'

/-- **Automatic Boundary Candidate Membership of `ψ w₀`**:
For any `ψ ∈ copyFunSet G u₀ H` and any active set `S_active ⊆ V` with `u₀ ∈ S_active`,
`w₀ ∈ S_active`, and `w₀ ≠ u₀`, the original vertex `ψ w₀` automatically belongs to
`boundaryCandSet G H S_active ψ w₀`. -/
lemma mem_boundaryCandSet_self
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} (hw₀_ne : w₀ ≠ u₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active) :
    ψ w₀ ∈ boundaryCandSet G H S_active ψ w₀ := by
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  rw [boundaryCandSet, mem_filter]
  refine ⟨mem_univ _, ?_, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
    have hv_eq_w₀ : v = w₀ := hψ_inj hv_eq
    subst hv_eq_w₀
    exact (Finset.mem_sdiff.mp hv_sdiff).2 hw₀
  · intro b hb
    rcases Finset.mem_sdiff.mp hb with ⟨hb_N, hb_not_S⟩
    have hb_ne_u₀ : b ≠ u₀ := fun h_eq => hb_not_S (h_eq ▸ hu₀)
    exact hψ_hom w₀ b (deleteIncidenceSet_adj.mpr
      ⟨(G.mem_neighborFinset w₀ b).mp hb_N, hw₀_ne, hb_ne_u₀⟩)

/-- **Ample-Kernel Closing-Footprint Contraction Theorem**:
Let `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀ ∈ S_active`, `w₀ ∈ S_active`, and
`I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`. Suppose `resMap R₁ g₀ ∈ ampleSet I k R₁`
with `1 ≤ k`, and all active neighbors of `w₀` lie in `R₁`
(`G.neighborFinset w₀ ∩ S_active.erase w₀ ⊆ R₁`). Then every `x ∈ boundaryCandSet G H S_active ψ w₀`
adjacent in `H` to `g₀ z` for all `z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀` must belong to the
fixed kernel footprint `(S_active.erase w₀ ∩ R₁).image g₀`. -/
lemma mem_image_inter_of_mem_ampleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {k : ℕ} (hk : 1 ≤ k) {g₀ : V → W}
    (h_ample : resMap R₁ g₀ ∈ ampleSet I k R₁)
    (hN_sub : G.neighborFinset w₀ ∩ S_active.erase w₀ ⊆ R₁)
    {x : W} (hx_bndry : x ∈ boundaryCandSet G H S_active ψ w₀)
    (hx_adj : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀, H.Adj x (g₀ z)) :
    x ∈ (S_active.erase w₀ ∩ R₁).image g₀ := by
  have h_is := (mem_ampleSet_iff.mp h_ample).2
  have h_card_Z : #({x} : Finset W) ≤ k := by
    rw [card_singleton]
    exact hk
  rcases h_is {x} h_card_Z with ⟨g, hg_I, hg_res, hg_avoid⟩
  have h_agree : ∀ v ∈ R₁, g v = g₀ v := resMap_eq_iff.mp hg_res
  have hx_adj_g : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀, H.Adj x (g z) := by
    intro z hz
    rw [h_agree z (hN_sub hz)]
    exact hx_adj z hz
  have hx_im := mem_image_of_mem_boundaryCandSet_of_mem_relIndCopyFunSet_erase
    hH_free hψ hu₀ hw₀ (hI hg_I) hx_bndry hx_adj_g
  rcases mem_image.mp hx_im with ⟨v, hv_S', rfl⟩
  have hv_R₁ : v ∈ R₁ := by
    by_contra hv_not_R₁
    exact hg_avoid v hv_not_R₁ (mem_singleton_self (g v))
  rw [h_agree v hv_R₁]
  exact mem_image_of_mem g₀ (mem_inter.mpr ⟨hv_S', hv_R₁⟩)

/-- **Ample-Neighbor Existence Theorem for `relIndCopyFunSet`**:
Under the hypotheses of `mem_image_inter_of_mem_ampleSet_relIndCopyFunSet`, if there exists a
vertex `x ∈ boundaryCandSet G H S_active ψ w₀ \ (S_active.erase w₀ ∩ R₁).image g₀` that is adjacent
in `H` to `g₀ z` for all `z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀`, then at least one active
neighbor `z₀ ∈ G.neighborFinset w₀ ∩ S_active.erase w₀` must lie in the ample complement
`univ \ R₁` (`z₀ ∉ R₁`). -/
lemma exists_mem_neighborFinset_notMem_of_mem_ampleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {k : ℕ} (hk : 1 ≤ k) {g₀ : V → W}
    (h_ample : resMap R₁ g₀ ∈ ampleSet I k R₁)
    {x : W} (hx_bndry : x ∈ boundaryCandSet G H S_active ψ w₀)
    (hx_not_im : x ∉ (S_active.erase w₀ ∩ R₁).image g₀)
    (hx_adj : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀, H.Adj x (g₀ z)) :
    ∃ z₀ ∈ G.neighborFinset w₀ ∩ S_active.erase w₀, z₀ ∉ R₁ := by
  by_contra h_all
  have hN_sub : G.neighborFinset w₀ ∩ S_active.erase w₀ ⊆ R₁ := by
    intro z hz
    by_contra hz_not_R₁
    exact h_all ⟨z, hz, hz_not_R₁⟩
  exact hx_not_im (mem_image_inter_of_mem_ampleSet_relIndCopyFunSet
    hH_free hψ hu₀ hw₀ hI hk h_ample hN_sub hx_bndry hx_adj)

/-- **Ample Coordinate Projection Lower Bound (`k < #X₀`)**:
If `resMap R₁ φ₀ ∈ ampleSet I k R₁` and `z₀ ∉ R₁`, then the coordinate projection of the `R₁`-fiber
`{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}` at `z₀` has cardinality strictly greater than `k`:
`k < #({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}.image (fun φ => φ z₀))`. -/
lemma lt_card_image_eval_of_mem_ampleSet
    {I : Finset (V → W)} {k : ℕ} {R₁ : Finset V} {φ₀ : V → W}
    (h_ample : resMap R₁ φ₀ ∈ ampleSet I k R₁)
    {z₀ : V} (hz₀ : z₀ ∉ R₁) :
    k < #({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}.image (fun φ => φ z₀)) := by
  by_contra h_not_lt
  have h_le : #({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}.image (fun φ => φ z₀)) ≤ k :=
    not_lt.mp h_not_lt
  rcases (mem_ampleSet_iff.mp h_ample).2 _ h_le with ⟨φ, hφ_I, hφ_res, hφ_avoid⟩
  have hφ_mem : φ ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ φ₀} :=
    mem_filter.mpr ⟨hφ_I, hφ_res⟩
  exact hφ_avoid z₀ hz₀ (mem_image_of_mem (fun φ => φ z₀) hφ_mem)

/-- **Ample Coordinate Fiber Sparsity Into Closing Boundary Candidates**:
Let `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀, w₀ ∈ S_active`, and
`I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`. Suppose `z₀ ∈ G.neighborFinset w₀ ∩ S_active.erase w₀`
and all other active neighbors of `w₀` lie in `R₁`
(`(G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ ⊆ R₁`). Then for every `g₀ : V → W` and every
`y ∈ ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)` and any `Y ⊆ boundaryCandSet G H S_active ψ w₀`
in the common neighborhood of `g₀((G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀)`, we have
`#(H.neighborFinset y ∩ Y) ≤ #(S_active.erase w₀)`. -/
lemma card_inter_le_of_mem_image_eval_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ ⊆ R₁)
    {g₀ : V → W} {Y : Finset W} (hY_bndry : Y ⊆ boundaryCandSet G H S_active ψ w₀)
    (hY_adj : ∀ x ∈ Y, ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀, H.Adj x (g₀ z))
    {y : W} (hy : y ∈ ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) :
    #(H.neighborFinset y ∩ Y) ≤ #(S_active.erase w₀) := by
  rcases mem_image.mp hy with ⟨g, hg_filt, rfl⟩
  rcases mem_filter.mp hg_filt with ⟨hg_I, hg_res⟩
  have h_agree : ∀ v ∈ R₁, g v = g₀ v := resMap_eq_iff.mp hg_res
  have h_sub : H.neighborFinset (g z₀) ∩ Y ⊆ (S_active.erase w₀).image g := by
    intro x hx
    rcases mem_inter.mp hx with ⟨hx_N, hx_Y⟩
    apply mem_image_of_mem_boundaryCandSet_of_mem_relIndCopyFunSet_erase
      hH_free hψ hu₀ hw₀ (hI hg_I) (hY_bndry hx_Y)
    intro z hz
    by_cases hz_eq : z = z₀
    · subst hz_eq
      exact ((H.mem_neighborFinset (g z) x).mp hx_N).symm
    · have hz_er : z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ :=
        mem_erase.mpr ⟨hz_eq, hz⟩
      rw [h_agree z (hN_sub hz_er)]
      exact hY_adj x hx_Y z hz_er
  exact le_trans (card_le_card h_sub) card_image_le

/-- **Rank-1 Ample Fiber Complete Bipartite Non-Adjacency Theorem**:
Suppose `S_active.erase w₀ \ R₁ ⊆ {z₀}` (so `z₀` is the only active vertex outside `R₁`).
Then for the coordinate fiber `X₀ := ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)`
and any `Y ⊆ boundaryCandSet G H S_active ψ w₀` in the common neighborhood of
`g₀((G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀)`, the entire neighborhood union
`(X₀.biUnion (fun y => H.neighborFinset y)) ∩ Y` is contained in the fixed footprint
`((S_active.erase w₀).erase z₀).image g₀` (of cardinality `< #(S_active.erase w₀)`). -/
lemma biUnion_neighborFinset_inter_subset_of_sdiff_subset_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (h_sdiff : S_active.erase w₀ \ R₁ ⊆ {z₀})
    {g₀ : V → W} {Y : Finset W} (hY_bndry : Y ⊆ boundaryCandSet G H S_active ψ w₀)
    (hY_adj : ∀ x ∈ Y, ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀, H.Adj x (g₀ z)) :
    ((({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)).biUnion
      (fun y => H.neighborFinset y)) ∩ Y ⊆
      ((S_active.erase w₀).erase z₀).image g₀ := by
  have h_er_sub : (S_active.erase w₀).erase z₀ ⊆ R₁ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨hv_ne, hv_S'⟩
    by_contra hv_not_R₁
    have hv_in : v ∈ ({z₀} : Finset V) := h_sdiff (Finset.mem_sdiff.mpr ⟨hv_S', hv_not_R₁⟩)
    exact hv_ne (mem_singleton.mp hv_in)
  intro x hx
  rcases mem_inter.mp hx with ⟨hx_bi, hx_Y⟩
  rcases mem_biUnion.mp hx_bi with ⟨y, hy_X₀, hx_Ny⟩
  rcases mem_image.mp hy_X₀ with ⟨g, hg_filt, rfl⟩
  rcases mem_filter.mp hg_filt with ⟨hg_I, hg_res⟩
  have h_agree : ∀ v ∈ R₁, g v = g₀ v := resMap_eq_iff.mp hg_res
  have hx_im : x ∈ (S_active.erase w₀).image g := by
    apply mem_image_of_mem_boundaryCandSet_of_mem_relIndCopyFunSet_erase
      hH_free hψ hu₀ hw₀ (hI hg_I) (hY_bndry hx_Y)
    intro z hz
    by_cases hz_eq : z = z₀
    · subst hz_eq
      exact ((H.mem_neighborFinset (g z) x).mp hx_Ny).symm
    · have hz_er : z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ :=
        mem_erase.mpr ⟨hz_eq, hz⟩
      have hz_S'_er : z ∈ (S_active.erase w₀).erase z₀ :=
        mem_erase.mpr ⟨hz_eq, (mem_inter.mp hz).2⟩
      rw [h_agree z (h_er_sub hz_S'_er)]
      exact hY_adj x hx_Y z hz_er
  rcases mem_image.mp hx_im with ⟨v, hv_S', rfl⟩
  have hv_ne_z₀ : v ≠ z₀ := by
    intro rfl
    exact H.loopless.irrefl (g v) ((H.mem_neighborFinset (g v) (g v)).mp hx_Ny)
  have hv_er : v ∈ (S_active.erase w₀).erase z₀ := mem_erase.mpr ⟨hv_ne_z₀, hv_S'⟩
  rw [h_agree v (h_er_sub hv_er)]
  exact mem_image_of_mem g₀ hv_er

/-- **Cardinality Bound for Rank-1 Ample Fiber Neighborhood Union**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_of_sdiff_subset_singleton`,
`#(((({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)).biUnion (fun y => H.neighborFinset y)) ∩ Y) ≤ #((S_active.erase w₀).erase z₀)`. -/
lemma card_biUnion_neighborFinset_inter_le_of_sdiff_subset_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (h_sdiff : S_active.erase w₀ \ R₁ ⊆ {z₀})
    {g₀ : V → W} {Y : Finset W} (hY_bndry : Y ⊆ boundaryCandSet G H S_active ψ w₀)
    (hY_adj : ∀ x ∈ Y, ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀, H.Adj x (g₀ z)) :
    #(((({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)).biUnion
      (fun y => H.neighborFinset y)) ∩ Y) ≤
      #((S_active.erase w₀).erase z₀) := by
  have h_sub := biUnion_neighborFinset_inter_subset_of_sdiff_subset_singleton
    hH_free hψ hu₀ hw₀ hI h_sdiff hY_bndry hY_adj
  exact le_trans (card_le_card h_sub) card_image_le

/-- **Active-Complement Footprint Localization for `relIndCopyFunSet`**:
Under the hypotheses of `card_inter_le_of_mem_image_eval_relIndCopyFunSet`, if
`x ∈ Y \ (S_active.erase w₀ ∩ R₁).image g₀` and `g ∈ I` satisfies `resMap R₁ g = resMap R₁ g₀`
and `H.Adj x (g z₀)`, then `x` must lie in `((S_active.erase w₀ \ R₁).erase z₀).image g`. -/
lemma mem_image_sdiff_erase_of_adj_of_mem_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ ⊆ R₁)
    {g₀ g : V → W} (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀)
    {Y : Finset W} (hY_bndry : Y ⊆ boundaryCandSet G H S_active ψ w₀)
    (hY_adj : ∀ x ∈ Y, ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀, H.Adj x (g₀ z))
    {x : W} (hx_Y : x ∈ Y) (hx_not_im : x ∉ (S_active.erase w₀ ∩ R₁).image g₀)
    (hadj : H.Adj x (g z₀)) :
    x ∈ ((S_active.erase w₀ \ R₁).erase z₀).image g := by
  have h_agree : ∀ v ∈ R₁, g v = g₀ v := resMap_eq_iff.mp hg_res
  have hx_im : x ∈ (S_active.erase w₀).image g := by
    apply mem_image_of_mem_boundaryCandSet_of_mem_relIndCopyFunSet_erase
      hH_free hψ hu₀ hw₀ (hI hg_I) (hY_bndry hx_Y)
    intro z hz
    by_cases hz_eq : z = z₀
    · subst hz_eq
      exact hadj
    · have hz_er : z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ :=
        mem_erase.mpr ⟨hz_eq, hz⟩
      rw [h_agree z (hN_sub hz_er)]
      exact hY_adj x hx_Y z hz_er
  rcases mem_image.mp hx_im with ⟨v, hv_S', rfl⟩
  have hv_not_R₁ : v ∉ R₁ := by
    intro hv_R₁
    rw [h_agree v hv_R₁] at hx_not_im
    exact hx_not_im (mem_image_of_mem g₀ (mem_inter.mpr ⟨hv_S', hv_R₁⟩))
  have hv_ne_z₀ : v ≠ z₀ := by
    intro rfl
    exact H.loopless.irrefl (g v) hadj
  exact mem_image_of_mem g (mem_erase.mpr ⟨hv_ne_z₀, Finset.mem_sdiff.mpr ⟨hv_S', hv_not_R₁⟩⟩)

/-- **Bipartite Edge-Sum Bound Between Ample Coordinate Fiber and Closing Candidates**:
Under the hypotheses of `card_inter_le_of_mem_image_eval_relIndCopyFunSet`, for
`X₀ := ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)`, we have
`∑ x ∈ Y, #(H.neighborFinset x ∩ X₀) ≤ #X₀ * #(S_active.erase w₀)`. -/
lemma sum_inter_neighborFinset_le_mul_of_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ ⊆ R₁)
    {g₀ : V → W} {Y : Finset W} (hY_bndry : Y ⊆ boundaryCandSet G H S_active ψ w₀)
    (hY_adj : ∀ x ∈ Y, ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀, H.Adj x (g₀ z)) :
    let X₀ := ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)
    (∑ x ∈ Y, #(H.neighborFinset x ∩ X₀)) ≤ #X₀ * #(S_active.erase w₀) := by
  intro X₀
  rw [sum_inter_neighborFinset_comm]
  calc ∑ y ∈ X₀, #(H.neighborFinset y ∩ Y)
    _ ≤ ∑ _ ∈ X₀, #(S_active.erase w₀) := by
      apply sum_le_sum
      intro y hy
      exact card_inter_le_of_mem_image_eval_relIndCopyFunSet
        hH_free hψ hu₀ hw₀ hI hN_sub hY_bndry hY_adj hy
    _ = #X₀ * #(S_active.erase w₀) := by rw [sum_const, smul_eq_mul]

/-- **Maximal Proper Ample Kernel Theorem**:
If `#(I.image (resMap R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V < #I`, then there exists a
proper subset `R₁ ⊂ univ` with `R₀ ⊆ R₁` and `φ₀ ∈ I` such that:
1. `resMap R₁ φ₀ ∈ ampleSet I k R₁`, and
2. for every strict superset `R' ⊃ R₁` that is still a proper subset `R' ⊂ univ` and every `φ ∈ I`,
   `resMap R' φ ∉ ampleSet I k R'`. -/
lemma exists_maximal_proper_ampleSet_of_card_gt
    {I : Finset (V → W)} (k : ℕ) (R₀ : Finset V)
    (h_gt : #(I.image (resMap R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V < #I) :
    ∃ R₁ : Finset V, R₀ ⊆ R₁ ∧ R₁ ⊂ univ ∧
      (∃ φ₀ ∈ I, resMap R₁ φ₀ ∈ ampleSet I k R₁) ∧
      (∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R') := by
  classical
  rcases exists_proper_minimalAmpleSet_of_card_gt k R₀ h_gt with
    ⟨R_init, hR₀_init, hR_init_ssub, φ_init, hφ_init_I, hφ_init_min⟩
  have hφ_init_amp : resMap R_init φ_init ∈ ampleSet I k R_init :=
    (mem_filter.mp hφ_init_min).1
  let S_amp := (univ : Finset (Finset V)).filter fun R' =>
    R₀ ⊆ R' ∧ R' ⊂ univ ∧ ∃ φ ∈ I, resMap R' φ ∈ ampleSet I k R'
  have hS_nonempty : S_amp.Nonempty :=
    ⟨R_init, mem_filter.mpr ⟨mem_univ _, hR₀_init, hR_init_ssub, φ_init, hφ_init_I, hφ_init_amp⟩⟩
  rcases S_amp.exists_max_image card hS_nonempty with ⟨R₁, hR₁_mem, hR₁_max⟩
  rcases (mem_filter.mp hR₁_mem).2 with ⟨hR₀_R₁, hR₁_ssub, hR₁_amp⟩
  refine ⟨R₁, hR₀_R₁, hR₁_ssub, hR₁_amp, ?_⟩
  intro R' hR₁_R' hR'_ssub φ hφ_I h_amp'
  have hR'_mem : R' ∈ S_amp :=
    mem_filter.mpr ⟨mem_univ _, Subset.trans hR₀_R₁ hR₁_R'.1, hR'_ssub, φ, hφ_I, h_amp'⟩
  have h_le := hR₁_max R' hR'_mem
  have h_lt := card_lt_card hR₁_R'
  omega

/-- **Bounded Fiber Theorem Above a Maximal Proper Ample Set**:
If no proper subset `R' ⊂ univ` strictly containing `R₁` is `k`-ample for `I`, then for every
strict superset `R₂ ⊃ R₁` (in particular `R₂ = insert z₀ R₁` for any `z₀ ∉ R₁`) and every
`φ₀ : V → W`, the `R₂`-fiber `{φ ∈ I | resMap R₂ φ = resMap R₂ φ₀}` has cardinality at most
`(Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_fiber_gt_superset_le_of_maximal_proper_ampleSet
    {I : Finset (V → W)} {k : ℕ} {R₁ R₂ : Finset V} (hR₁_R₂ : R₁ ⊂ R₂)
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    (φ₀ : V → W) :
    #{φ ∈ I | resMap R₂ φ = resMap R₂ φ₀} ≤
      (Fintype.card V * k + 1) ^ Fintype.card V := by
  let F := {φ ∈ I | resMap R₂ φ = resMap R₂ φ₀}
  have h_in_min : F.image (resMap univ) ⊆
      {σ ∈ minimalAmpleSet I k R₂ univ | projMap R₂ σ = resMap R₂ φ₀} := by
    intro σ hσ
    rcases mem_image.mp hσ with ⟨φ, hφ_F, rfl⟩
    rcases mem_filter.mp hφ_F with ⟨hφ_I, hφ_res⟩
    have h_univ_amp : resMap univ φ ∈ ampleSet I k univ := by
      rw [mem_ampleSet_iff]
      refine ⟨mem_image_of_mem (resMap univ) hφ_I, fun Z _ => ⟨φ, hφ_I, rfl, ?_⟩⟩
      intro v hv
      exact (hv (mem_univ v)).elim
    have h_min : ∀ R' : Finset V, R₂ ⊆ R' → R' ⊂ univ → resMap R' φ ∉ ampleSet I k R' := by
      intro R' hR₂_R' hR'_ssub
      exact h_max R' (Finset.ssubset_of_ssubset_of_subset hR₁_R₂ hR₂_R') hR'_ssub φ hφ_I
    have h_mem_min := resMap_mem_minimalAmpleSet_of_minimal h_univ_amp h_min
    rw [mem_filter]
    refine ⟨h_mem_min, ?_⟩
    rw [projMap_resMap (subset_univ R₂) φ, hφ_res]
  have h_inj_univ : Function.Injective (resMap (W := W) (univ : Finset V)) := by
    intro φ₁ φ₂ h_eq
    ext v
    have hv := congr_fun h_eq v
    simpa only [resMap, mem_univ, if_true, Option.some.injEq] using hv
  calc #F
    _ = #(F.image (resMap univ)) := (card_image_of_injective F h_inj_univ).symm
    _ ≤ #{σ ∈ minimalAmpleSet I k R₂ univ | projMap R₂ σ = resMap R₂ φ₀} :=
      card_le_card h_in_min
    _ ≤ (Fintype.card V * k + 1) ^ Fintype.card V :=
      card_fiber_minimalAmpleSet_root_le I k (subset_univ R₂) (resMap R₂ φ₀)

/-- Restricting `I` to the `R₁`-fiber `{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}` preserves
`k`-ampleness of `resMap R₁ φ₀`. -/
lemma mem_ampleSet_filter_resMap
    {I : Finset (V → W)} {k : ℕ} {R₁ : Finset V} {φ₀ : V → W}
    (h_amp : resMap R₁ φ₀ ∈ ampleSet I k R₁) :
    resMap R₁ φ₀ ∈ ampleSet {φ ∈ I | resMap R₁ φ = resMap R₁ φ₀} k R₁ := by
  rw [mem_ampleSet_iff] at h_amp ⊢
  rcases h_amp with ⟨h_img, h_ext⟩
  rcases h_ext ∅ (by simp) with ⟨φ_base, hφ_base_I, hφ_base_res, -⟩
  refine ⟨mem_image.mpr ⟨φ_base, mem_filter.mpr ⟨hφ_base_I, hφ_base_res⟩, hφ_base_res⟩, ?_⟩
  intro Z hZ
  rcases h_ext Z hZ with ⟨φ, hφ_I, hφ_res, h_disj⟩
  exact ⟨φ, mem_filter.mpr ⟨hφ_I, hφ_res⟩, hφ_res, h_disj⟩

/-- Above a maximal proper `k`-ample set `R₁`, fixing both `resMap R₁ φ = resMap R₁ φ₀` and the
value `φ z₀ = y` at any single coordinate `z₀ ∉ R₁` leaves at most
`(Fintype.card V * k + 1) ^ Fintype.card V` functions in `I`. -/
lemma card_filter_resMap_eval_le_of_maximal_proper_ampleSet
    {I : Finset (V → W)} {k : ℕ} {R₁ : Finset V} {z₀ : V} (hz₀ : z₀ ∉ R₁)
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    (φ₀ : V → W) (y : W) :
    #{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀ ∧ φ z₀ = y} ≤
      (Fintype.card V * k + 1) ^ Fintype.card V := by
  classical
  let F_y := {φ ∈ I | resMap R₁ φ = resMap R₁ φ₀ ∧ φ z₀ = y}
  change #F_y ≤ (Fintype.card V * k + 1) ^ Fintype.card V
  by_cases h_nonempty : F_y.Nonempty
  · rcases h_nonempty with ⟨φ₁, hφ₁⟩
    rcases mem_filter.mp hφ₁ with ⟨hφ₁_I, hφ₁_res, hφ₁_z₀⟩
    have hR₁_ins : R₁ ⊂ insert z₀ R₁ := ssubset_insert hz₀
    have h_sub : F_y ⊆ {φ ∈ I | resMap (insert z₀ R₁) φ = resMap (insert z₀ R₁) φ₁} := by
      intro φ hφ
      rcases mem_filter.mp hφ with ⟨hφ_I, hφ_res, hφ_z₀⟩
      rw [mem_filter]
      refine ⟨hφ_I, ?_⟩
      ext v
      by_cases hv_z₀ : v = z₀
      · subst hv_z₀
        simp [resMap, hφ_z₀, hφ₁_z₀]
      · by_cases hv_R₁ : v ∈ R₁
        · have hv_eq := congr_fun (hφ_res.trans hφ₁_res.symm) v
          simp only [resMap, hv_R₁, if_true] at hv_eq
          simp [resMap, mem_insert, hv_z₀, hv_R₁, hv_eq]
        · simp [resMap, mem_insert, hv_z₀, hv_R₁]
    exact (card_le_card h_sub).trans
      (card_fiber_gt_superset_le_of_maximal_proper_ampleSet hR₁_ins h_max φ₁)
  · rw [not_nonempty_iff_eq_empty.mp h_nonempty, card_empty]
    exact Nat.zero_le _

/-- **Two-Sided Coordinate Projection Bound for Maximal Proper Ample Fibers**:
Above a maximal proper `k`-ample set `R₁`, for any coordinate `z₀ ∉ R₁` and any `φ₀ : V → W`,
the `R₁`-fiber `F₁ = {φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}` has cardinality at most
`#(F₁.image (fun φ => φ z₀)) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_filter_resMap_le_mul_card_image_eval_of_maximal_proper_ampleSet
    {I : Finset (V → W)} {k : ℕ} {R₁ : Finset V} {z₀ : V} (hz₀ : z₀ ∉ R₁)
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    (φ₀ : V → W) :
    #{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀} ≤
      #({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}.image (fun φ => φ z₀)) *
        (Fintype.card V * k + 1) ^ Fintype.card V := by
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}
  let X₀ := F₁.image (fun φ => φ z₀)
  calc #F₁
    _ = ∑ y ∈ X₀, #{φ ∈ F₁ | φ z₀ = y} :=
      card_eq_sum_card_image (fun φ => φ z₀) F₁
    _ ≤ ∑ _y ∈ X₀, (Fintype.card V * k + 1) ^ Fintype.card V := by
      apply sum_le_sum
      intro y _hy
      have h_eq : {φ ∈ F₁ | φ z₀ = y} = {φ ∈ I | resMap R₁ φ = resMap R₁ φ₀ ∧ φ z₀ = y} := by
        ext φ
        simp only [F₁, mem_filter, and_assoc]
      rw [h_eq]
      exact card_filter_resMap_eval_le_of_maximal_proper_ampleSet hz₀ h_max φ₀ y
    _ = #X₀ * (Fintype.card V * k + 1) ^ Fintype.card V := by
      rw [sum_const, smul_eq_mul]

/-- **Maximal Proper Ample Kernel Theorem for Relative Induced Embeddings**:
For any `I ⊆ relIndCopyFunSet G H S_active ψ R` with
`(Fintype.card V * k + 1) ^ Fintype.card V < #I`, there exists a maximal proper `k`-ample set
`R₁ ⊂ univ` with `univ \ R ⊆ R₁` and `φ₀ ∈ I` such that `resMap R₁ φ₀ ∈ ampleSet I k R₁` and no
proper superset `R' ⊃ R₁` (`R' ⊂ univ`) is `k`-ample for `I`. -/
lemma exists_maximal_proper_ampleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R : Finset V} {ψ : V → W}
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ R)
    (k : ℕ) (h_gt : (Fintype.card V * k + 1) ^ Fintype.card V < #I) :
    ∃ R₁ : Finset V, univ \ R ⊆ R₁ ∧ R₁ ⊂ univ ∧
      (∃ φ₀ ∈ I, resMap R₁ φ₀ ∈ ampleSet I k R₁) ∧
      (∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R') := by
  have h_im_le : #(I.image (resMap (univ \ R))) ≤ 1 := by
    have h_sub : I.image (resMap (univ \ R)) ⊆ {resMap (univ \ R) ψ} := by
      intro σ hσ
      rcases mem_image.mp hσ with ⟨g, hg_I, rfl⟩
      rw [mem_singleton, resMap_eq_iff]
      intro v hv
      exact (mem_relIndCopyFunSet_iff.mp (hI hg_I)).2.2.2 v (Finset.mem_sdiff.mp hv).2
    exact le_trans (card_le_card h_sub) (by rw [card_singleton])
  have h_gt' : #(I.image (resMap (univ \ R))) * (Fintype.card V * k + 1) ^ Fintype.card V < #I :=
    lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right ((Fintype.card V * k + 1) ^ Fintype.card V) h_im_le) h_gt
  exact exists_maximal_proper_ampleSet_of_card_gt k (univ \ R) h_gt'

/-- In any relative induced embedding family `I ⊆ relIndCopyFunSet G H S_active ψ R`, if `z₀ ∈ R`
is adjacent in `G` to a coordinate `r₀ ∈ R₁` with `r₀ ∈ R ∨ r₀ ∉ S_active`, then for every
`φ₀ ∈ I`, the `z₀`-projection of the `R₁`-fiber `{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}` is
contained in `H.neighborFinset (φ₀ r₀)`. -/
lemma image_eval_filter_resMap_subset_neighborFinset_of_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {z₀ r₀ : V} {ψ φ₀ : V → W} {S_active R R₁ : Finset V}
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ R)
    (hz₀ : z₀ ∈ R) (hr₀_adj : G.Adj z₀ r₀) (hr₀_R₁ : r₀ ∈ R₁)
    (hr₀_dom : r₀ ∈ R ∨ r₀ ∉ S_active) (hφ₀ : φ₀ ∈ I) :
    ({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}.image (fun φ => φ z₀)) ⊆
      H.neighborFinset (φ₀ r₀) := by
  intro y hy
  rcases mem_image.mp hy with ⟨φ, hφ_filt, rfl⟩
  rcases mem_filter.mp hφ_filt with ⟨hφ_I, hφ_res⟩
  have h_agree : ∀ v ∈ R₁, φ v = φ₀ v := resMap_eq_iff.mp hφ_res
  rcases mem_relIndCopyFunSet_iff.mp (hI hφ_I) with ⟨_, hφ_hom, hφ_bndry, _⟩
  rcases mem_relIndCopyFunSet_iff.mp (hI hφ₀) with ⟨_, _, _, hφ₀_fix⟩
  rw [H.mem_neighborFinset]
  by_cases hr₀_R : r₀ ∈ R
  · rw [← h_agree r₀ hr₀_R₁]
    exact hφ_hom r₀ hr₀_R z₀ hz₀ hr₀_adj.symm
  · have hr₀_not_S : r₀ ∉ S_active := hr₀_dom.resolve_left hr₀_R
    rw [hφ₀_fix r₀ hr₀_R]
    have hb_z₀ := hφ_bndry z₀ hz₀
    rw [boundaryCandSet, mem_filter] at hb_z₀
    exact (hb_z₀.2.2 r₀ (Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset z₀ r₀).mpr hr₀_adj, hr₀_not_S⟩)).symm

/-- **Degree-Bounded Maximal Proper Ample Fiber Theorem**:
In `I ⊆ relIndCopyFunSet G H S_active ψ R`, if `R₁` is a maximal proper `k`-ample set and
`z₀ ∈ R \ R₁` is adjacent in `G` to `r₀ ∈ R₁` with `r₀ ∈ R ∨ r₀ ∉ S_active`, then for every
`φ₀ ∈ I`, the `R₁`-fiber `{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}` has cardinality at most
`H.degree (φ₀ r₀) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_filter_resMap_le_degree_mul_of_maximal_proper_ampleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {z₀ r₀ : V} {ψ φ₀ : V → W} {S_active R R₁ : Finset V} {k : ℕ}
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ R)
    (hz₀_R : z₀ ∈ R) (hz₀_not_R₁ : z₀ ∉ R₁)
    (hr₀_adj : G.Adj z₀ r₀) (hr₀_R₁ : r₀ ∈ R₁)
    (hr₀_dom : r₀ ∈ R ∨ r₀ ∉ S_active) (hφ₀ : φ₀ ∈ I)
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R') :
    #{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀} ≤
      H.degree (φ₀ r₀) * (Fintype.card V * k + 1) ^ Fintype.card V := by
  have h_sub := image_eval_filter_resMap_subset_neighborFinset_of_relIndCopyFunSet
    hI hz₀_R hr₀_adj hr₀_R₁ hr₀_dom hφ₀
  have h_card_X₀ : #({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}.image (fun φ => φ z₀)) ≤
      H.degree (φ₀ r₀) := by
    rw [← H.card_neighborFinset_eq_degree]
    exact card_le_card h_sub
  calc #{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}
    _ ≤ #({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}.image (fun φ => φ z₀)) *
          (Fintype.card V * k + 1) ^ Fintype.card V :=
      card_filter_resMap_le_mul_card_image_eval_of_maximal_proper_ampleSet hz₀_not_R₁ h_max φ₀
    _ ≤ H.degree (φ₀ r₀) * (Fintype.card V * k + 1) ^ Fintype.card V :=
      Nat.mul_le_mul_right _ h_card_X₀

/-- **Ample-Boundary Degree Lower Bound Theorem**:
In `I ⊆ relIndCopyFunSet G H S_active ψ R`, if `resMap R₁ φ₀ ∈ ampleSet I k R₁` with `φ₀ ∈ I`,
and `z₀ ∈ R \ R₁` is adjacent in `G` to `r₀ ∈ R₁` with `r₀ ∈ R ∨ r₀ ∉ S_active`, then
`k < H.degree (φ₀ r₀)`. -/
lemma lt_degree_of_mem_ampleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {z₀ r₀ : V} {ψ φ₀ : V → W} {S_active R R₁ : Finset V} {k : ℕ}
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ R)
    (hz₀_R : z₀ ∈ R) (hz₀_not_R₁ : z₀ ∉ R₁)
    (hr₀_adj : G.Adj z₀ r₀) (hr₀_R₁ : r₀ ∈ R₁)
    (hr₀_dom : r₀ ∈ R ∨ r₀ ∉ S_active) (hφ₀ : φ₀ ∈ I)
    (h_amp : resMap R₁ φ₀ ∈ ampleSet I k R₁) :
    k < H.degree (φ₀ r₀) := by
  have h_lt := lt_card_image_eval_of_mem_ampleSet h_amp hz₀_not_R₁
  have h_sub := image_eval_filter_resMap_subset_neighborFinset_of_relIndCopyFunSet
    hI hz₀_R hr₀_adj hr₀_R₁ hr₀_dom hφ₀
  have h_le : #({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}.image (fun φ => φ z₀)) ≤ H.degree (φ₀ r₀) := by
    rw [← H.card_neighborFinset_eq_degree]
    exact card_le_card h_sub
  exact lt_of_lt_of_le h_lt h_le

/-- In `I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`, if `resMap R₁ φ₀ ∈ ampleSet I k R₁`
with `φ₀ ∈ I` and `H.degree (φ₀ r₀) ≤ k` for all `r₀ ∈ R₁.erase w₀`, then for every
`z₀ ∈ S_active.erase w₀ \ R₁`, all neighbors of `z₀` in `R₁` must lie in `{w₀}`
(`G.neighborFinset z₀ ∩ R₁ ⊆ {w₀}`). -/
lemma neighborFinset_inter_subset_singleton_of_mem_ampleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {w₀ z₀ : V} {ψ φ₀ : V → W} {S_active R₁ : Finset V} {k : ℕ}
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hz₀_R : z₀ ∈ S_active.erase w₀) (hz₀_not_R₁ : z₀ ∉ R₁)
    (hφ₀ : φ₀ ∈ I) (h_amp : resMap R₁ φ₀ ∈ ampleSet I k R₁)
    (h_deg : ∀ r₀ ∈ R₁.erase w₀, H.degree (φ₀ r₀) ≤ k) :
    G.neighborFinset z₀ ∩ R₁ ⊆ {w₀} := by
  intro r₀ hr₀
  rcases mem_inter.mp hr₀ with ⟨hr₀_N, hr₀_R₁⟩
  rw [mem_singleton]
  by_contra hr₀_ne
  have hr₀_er : r₀ ∈ R₁.erase w₀ := mem_erase.mpr ⟨hr₀_ne, hr₀_R₁⟩
  have hr₀_dom : r₀ ∈ S_active.erase w₀ ∨ r₀ ∉ S_active := by
    by_cases hr₀_S : r₀ ∈ S_active
    · exact Or.inl (mem_erase.mpr ⟨hr₀_ne, hr₀_S⟩)
    · exact Or.inr hr₀_S
  have h_lt := lt_degree_of_mem_ampleSet_relIndCopyFunSet
    hI hz₀_R hz₀_not_R₁ ((G.mem_neighborFinset z₀ r₀).mp hr₀_N) hr₀_R₁ hr₀_dom hφ₀ h_amp
  have h_le := h_deg r₀ hr₀_er
  omega

/-- **Base Copy Membership in `relIndCopyFunSet`**:
For any `ψ ∈ copyFunSet G u₀ H`, any `S_active : Finset V` with `u₀ ∈ S_active`, and any subset
`R ⊆ S_active.erase u₀`, the base map `ψ` itself belongs to `relIndCopyFunSet G H S_active ψ R`. -/
lemma mem_relIndCopyFunSet_self_of_subset_erase
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R : Finset V} (hu₀ : u₀ ∈ S_active) (hR : R ⊆ S_active.erase u₀) :
    ψ ∈ relIndCopyFunSet G H S_active ψ R := by
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  rw [mem_relIndCopyFunSet_iff]
  refine ⟨?_, ?_, ?_, fun _ _ => rfl⟩
  · intro u _ v _ huv
    exact hψ_inj huv
  · intro u hu v hv huv
    have hu_ne : u ≠ u₀ := (mem_erase.mp (hR hu)).1
    have hv_ne : v ≠ u₀ := (mem_erase.mp (hR hv)).1
    exact hψ_hom u v (deleteIncidenceSet_adj.mpr ⟨huv, hu_ne, hv_ne⟩)
  · intro u hu
    have hu_er := hR hu
    exact mem_boundaryCandSet_self (mem_erase.mp hu_er).1 hψ hu₀ (mem_erase.mp hu_er).2

/-- **Inclusion of Punctured `candSet` into `relIndCandSet` at `u₀`**:
For any `ψ : V → W` and `S_active R_base : Finset V` with `u₀ ∈ S_active`, `w₀ ∈ S_active`, and
`R_base ⊆ (S_active.erase u₀).erase w₀`, every punctured candidate
`x ∈ candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ` belongs to
`relIndCandSet G H S_active ψ R_base u₀ ψ`. -/
lemma candSet_sdiff_subset_relIndCandSet_self
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R_base : Finset V} {u₀ w₀ : V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR : R_base ⊆ (S_active.erase u₀).erase w₀) (ψ : V → W) :
    candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ ⊆
      relIndCandSet G H S_active ψ R_base u₀ ψ := by
  intro x hx
  rcases Finset.mem_sdiff.mp hx with ⟨hx_cand, hx_not_N⟩
  rw [candSet, mem_filter] at hx_cand
  rcases hx_cand with ⟨_, hx_not_R', hx_adj⟩
  have hx_not_er : x ∉ ((univ.erase w₀).erase u₀).image ψ := by
    intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_er, rfl⟩
    rcases mem_erase.mp hv_er with ⟨hv_ne_u₀, hv_er_w₀⟩
    by_cases hv_N : v ∈ G.neighborFinset w₀
    · exact hx_not_N (mem_image_of_mem ψ (mem_erase.mpr ⟨hv_ne_u₀, hv_N⟩))
    · exact hx_not_R' (mem_image_of_mem ψ (Finset.mem_sdiff.mpr ⟨hv_er_w₀, hv_N⟩))
  rw [relIndCandSet, mem_filter]
  refine ⟨mem_univ x, ?_, ?_, ?_⟩
  · rw [boundaryCandSet, mem_filter]
    refine ⟨mem_univ x, ?_, ?_⟩
    · intro h_im
      apply hx_not_er
      refine image_subset_image ?_ h_im
      intro v hv
      have hv_not_S := (Finset.mem_sdiff.mp hv).2
      exact mem_erase.mpr ⟨fun h => hv_not_S (h ▸ hu₀),
        mem_erase.mpr ⟨fun h => hv_not_S (h ▸ hw₀), mem_univ v⟩⟩
    · intro b hb
      rcases Finset.mem_sdiff.mp hb with ⟨hb_N, hb_not_S⟩
      exact hx_adj b (mem_erase.mpr ⟨fun h => hb_not_S (h ▸ hw₀), hb_N⟩)
  · intro h_im
    apply hx_not_er
    refine image_subset_image ?_ h_im
    intro v hv
    have hv_er := hR hv
    rcases mem_erase.mp hv_er with ⟨hv_ne_w₀, hv_er_u₀⟩
    rcases mem_erase.mp hv_er_u₀ with ⟨hv_ne_u₀, _⟩
    exact mem_erase.mpr ⟨hv_ne_u₀, mem_erase.mpr ⟨hv_ne_w₀, mem_univ v⟩⟩
  · intro z hz
    rcases mem_inter.mp hz with ⟨hz_N, hz_R⟩
    have hz_ne_w₀ : z ≠ w₀ := (mem_erase.mp (hR hz_R)).1
    exact hx_adj z (mem_erase.mpr ⟨hz_ne_w₀, hz_N⟩)

/-- Updating `ψ ∈ copyFunSet G u₀ H` at `u₀` by any
`x ∈ candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ` (where
`R_base ⊆ (S_active.erase u₀).erase w₀`, `u₀ ∈ S_active`, and `w₀ ∈ S_active`) produces a valid
relative induced embedding in `relIndCopyFunSet G H S_active ψ (insert u₀ R_base)`. -/
lemma update_mem_relIndCopyFunSet_insert_self_of_mem_candSet_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R_base : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR : R_base ⊆ (S_active.erase u₀).erase w₀)
    {x : W} (hx : x ∈ candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) :
    Function.update ψ u₀ x ∈ relIndCopyFunSet G H S_active ψ (insert u₀ R_base) := by
  have hR_sub_er : R_base ⊆ S_active.erase u₀ := Subset.trans hR (erase_subset _ _)
  have hψ_rel := mem_relIndCopyFunSet_self_of_subset_erase hψ hu₀ hR_sub_er
  have hu₀_not_R : u₀ ∉ R_base := fun h => (mem_erase.mp (hR_sub_er h)).1 rfl
  rw [update_mem_relIndCopyFunSet_insert_iff hu₀_not_R hψ_rel]
  exact candSet_sdiff_subset_relIndCandSet_self hu₀ hw₀ hR ψ hx

/-- **Lower Bound on `relIndCopyFunSet (insert u₀ R_base)` via Punctured `candSet`**:
For any `ψ ∈ copyFunSet G u₀ H` and `R_base ⊆ (S_active.erase u₀).erase w₀` (`u₀, w₀ ∈ S_active`),
`#(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) ≤ #(relIndCopyFunSet G H S_active ψ (insert u₀ R_base))`. -/
lemma card_candSet_sdiff_le_card_relIndCopyFunSet_insert
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R_base : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR : R_base ⊆ (S_active.erase u₀).erase w₀) :
    #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) ≤
      #(relIndCopyFunSet G H S_active ψ (insert u₀ R_base)) := by
  let C := candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ
  have h_sub : C.image (fun x => Function.update ψ u₀ x) ⊆
      relIndCopyFunSet G H S_active ψ (insert u₀ R_base) := by
    intro g hg
    rcases mem_image.mp hg with ⟨x, hx, rfl⟩
    exact update_mem_relIndCopyFunSet_insert_self_of_mem_candSet_sdiff hψ hu₀ hw₀ hR hx
  have h_inj : Function.Injective (fun x : W => Function.update ψ u₀ x) := by
    intro x₁ x₂ h_eq
    have h_u₀ := congr_fun h_eq u₀
    simpa only [Function.update_self] using h_u₀
  calc #C
    _ = #(C.image (fun x => Function.update ψ u₀ x)) := (card_image_of_injective C h_inj).symm
    _ ≤ #(relIndCopyFunSet G H S_active ψ (insert u₀ R_base)) := card_le_card h_sub

/-- Specializing `card_candSet_sdiff_le_card_relIndCopyFunSet_insert` to
`R_base = (S_active.erase u₀).erase w₀` (with `w₀ ≠ u₀`) gives
`#(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) ≤ #(relIndCopyFunSet G H S_active ψ (S_active.erase w₀))`. -/
lemma card_candSet_sdiff_le_card_relIndCopyFunSet_erase
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} (hw₀_ne : w₀ ≠ u₀) {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active) :
    #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) ≤
      #(relIndCopyFunSet G H S_active ψ (S_active.erase w₀)) := by
  have h_eq : insert u₀ ((S_active.erase u₀).erase w₀) = S_active.erase w₀ := by
    ext v
    simp only [mem_insert, mem_erase]
    constructor
    · rintro (rfl | ⟨hv_ne_w₀, _, hv_S⟩)
      · exact ⟨hw₀_ne.symm, hu₀⟩
      · exact ⟨hv_ne_w₀, hv_S⟩
    · rintro ⟨hv_ne_w₀, hv_S⟩
      by_cases hv_u₀ : v = u₀
      · exact Or.inl hv_u₀
      · exact Or.inr ⟨hv_ne_w₀, hv_u₀, hv_S⟩
  rw [← h_eq]
  exact card_candSet_sdiff_le_card_relIndCopyFunSet_insert hψ hu₀ hw₀ Subset.rfl

/-- Lower bound on `#(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ)` when
`u₀ ∈ G.neighborFinset w₀` and `(G.neighborFinset u₀).erase w₀ ⊆ {z₀}`:
`H.degree (ψ z₀) - Fintype.card V ≤ #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ)`. -/
lemma sub_card_le_card_candSet_sdiff_of_erase_subset_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ z₀ : V} (hu₀_N : u₀ ∈ G.neighborFinset w₀) (ψ : V → W)
    (hu₀_sub : (G.neighborFinset u₀).erase w₀ ⊆ {z₀}) :
    H.degree (ψ z₀) - Fintype.card V ≤
      #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) := by
  let E := ((univ.erase w₀).erase u₀).image ψ
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #((univ.erase w₀).erase u₀) := card_image_le
      _ ≤ #(univ : Finset V) := card_le_univ _
      _ = Fintype.card V := card_univ
  have h_inc : H.neighborFinset (ψ z₀) \ E ⊆
      candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx_N, hx_not_E⟩
    rw [Finset.mem_sdiff, candSet, mem_filter]
    refine ⟨⟨mem_univ x, ?_, ?_⟩, ?_⟩
    · intro h_im
      apply hx_not_E
      refine image_subset_image ?_ h_im
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hv_er_w₀, hv_not_N⟩
      exact mem_erase.mpr ⟨fun h => hv_not_N (h ▸ hu₀_N), hv_er_w₀⟩
    · intro z hz
      have hz_eq : z = z₀ := mem_singleton.mp (hu₀_sub hz)
      subst hz_eq
      exact ((H.mem_neighborFinset (ψ z) x).mp hx_N).symm
    · intro h_im
      apply hx_not_E
      refine image_subset_image ?_ h_im
      intro v hv
      rcases mem_erase.mp hv with ⟨hv_ne_u₀, hv_N⟩
      have hv_ne_w₀ : v ≠ w₀ := (G.ne_of_adj ((G.mem_neighborFinset w₀ v).mp hv_N)).symm
      exact mem_erase.mpr ⟨hv_ne_u₀, mem_erase.mpr ⟨hv_ne_w₀, mem_univ v⟩⟩
  have h_sub_union : H.neighborFinset (ψ z₀) ⊆ (H.neighborFinset (ψ z₀) \ E) ∪ E := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact mem_union_right _ hxE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxE⟩)
  have h1 := le_trans (card_le_card h_sub_union) (card_union_le _ _)
  have h2 := card_le_card h_inc
  rw [card_neighborFinset_eq_degree] at h1
  dsimp only [E] at h1 h2 hE
  omega

/-- Combining `sub_card_le_card_candSet_sdiff_of_erase_subset_singleton` and
`card_candSet_sdiff_le_card_relIndCopyFunSet_insert`: if `u₀ ∈ G.neighborFinset w₀` and
`(G.neighborFinset u₀).erase w₀ ⊆ {z₀}`, then for any `R_base ⊆ (S_active.erase u₀).erase w₀`
(`u₀, w₀ ∈ S_active`),
`H.degree (ψ z₀) - Fintype.card V ≤ #(relIndCopyFunSet G H S_active ψ (insert u₀ R_base))`. -/
lemma sub_card_le_card_relIndCopyFunSet_insert_of_erase_subset_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ z₀ : V} (hu₀_N : u₀ ∈ G.neighborFinset w₀)
    {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R_base : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR : R_base ⊆ (S_active.erase u₀).erase w₀)
    (hu₀_sub : (G.neighborFinset u₀).erase w₀ ⊆ {z₀}) :
    H.degree (ψ z₀) - Fintype.card V ≤
      #(relIndCopyFunSet G H S_active ψ (insert u₀ R_base)) :=
  le_trans (sub_card_le_card_candSet_sdiff_of_erase_subset_singleton hu₀_N ψ hu₀_sub)
    (card_candSet_sdiff_le_card_relIndCopyFunSet_insert hψ hu₀ hw₀ hR)

/-- If `resMap R₁ φ₀ ∈ ampleSet I k R₁` with `1 ≤ k`, and every `φ ∈ I` takes the same value `c₀`
at coordinate `v`, then `v ∈ R₁`. -/
lemma mem_of_forall_eval_eq_of_mem_ampleSet
    {I : Finset (V → W)} {k : ℕ} (hk : 1 ≤ k) {R₁ : Finset V} {φ₀ : V → W}
    (h_amp : resMap R₁ φ₀ ∈ ampleSet I k R₁)
    {v : V} {c₀ : W} (h_const : ∀ φ ∈ I, φ v = c₀) :
    v ∈ R₁ := by
  by_contra hv_not_R₁
  have h_lt := lt_card_image_eval_of_mem_ampleSet h_amp hv_not_R₁
  have h_sub : ({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}.image (fun φ => φ v)) ⊆ {c₀} := by
    intro y hy
    rcases mem_image.mp hy with ⟨φ, hφ_filt, rfl⟩
    rw [mem_singleton]
    exact h_const φ (mem_filter.mp hφ_filt).1
  have h_le : #({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}.image (fun φ => φ v)) ≤ 1 :=
    (card_le_card h_sub).trans (by rw [card_singleton])
  omega

/-- **Moving-Support Containment of the Ample Complement**:
If `resMap R₁ φ₀ ∈ ampleSet I k R₁` with `1 ≤ k` and every `φ ∈ I` agrees with a fixed map `ψ`
outside a moving coordinate set `M : Finset V` (`∀ φ ∈ I, ∀ v ∉ M, φ v = ψ v`), then
`univ \ M ⊆ R₁` and `univ \ R₁ ⊆ M`. -/
lemma sdiff_subset_of_forall_eval_eq_of_mem_ampleSet
    {I : Finset (V → W)} {k : ℕ} (hk : 1 ≤ k) {R₁ M : Finset V} {φ₀ ψ : V → W}
    (h_amp : resMap R₁ φ₀ ∈ ampleSet I k R₁)
    (h_const : ∀ φ ∈ I, ∀ v ∉ M, φ v = ψ v) :
    univ \ M ⊆ R₁ ∧ univ \ R₁ ⊆ M := by
  have h1 : univ \ M ⊆ R₁ := by
    intro v hv
    have hv_not_M : v ∉ M := (Finset.mem_sdiff.mp hv).2
    exact mem_of_forall_eval_eq_of_mem_ampleSet hk h_amp (fun φ hφ => h_const φ hφ v hv_not_M)
  refine ⟨h1, ?_⟩
  intro v hv
  have hv_not_R₁ : v ∉ R₁ := (Finset.mem_sdiff.mp hv).2
  by_contra hv_not_M
  exact hv_not_R₁ (h1 (Finset.mem_sdiff.mpr ⟨mem_univ v, hv_not_M⟩))

/-- **Maximal Proper Ample Kernel Theorem on a Moving Support `M`**:
If every `φ ∈ I` agrees with `ψ` outside `M : Finset V` (`∀ φ ∈ I, ∀ v ∉ M, φ v = ψ v`) and
`(Fintype.card V * k + 1) ^ Fintype.card V < #I`, then there exists a maximal proper `k`-ample set
`R₁ ⊂ univ` with `univ \ M ⊆ R₁` (so `∅ ⊂ univ \ R₁ ⊆ M`) and `φ₀ ∈ I` such that
`resMap R₁ φ₀ ∈ ampleSet I k R₁` and no proper superset `R' ⊃ R₁` (`R' ⊂ univ`) is `k`-ample for `I`. -/
lemma exists_maximal_proper_ampleSet_of_forall_eval_eq
    {I : Finset (V → W)} {M : Finset V} {ψ : V → W}
    (h_const : ∀ φ ∈ I, ∀ v ∉ M, φ v = ψ v)
    (k : ℕ) (h_gt : (Fintype.card V * k + 1) ^ Fintype.card V < #I) :
    ∃ R₁ : Finset V, univ \ M ⊆ R₁ ∧ R₁ ⊂ univ ∧ (univ \ R₁).Nonempty ∧ univ \ R₁ ⊆ M ∧
      (∃ φ₀ ∈ I, resMap R₁ φ₀ ∈ ampleSet I k R₁) ∧
      (∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R') := by
  have h_im_le : #(I.image (resMap (univ \ M))) ≤ 1 := by
    have h_sub : I.image (resMap (univ \ M)) ⊆ {resMap (univ \ M) ψ} := by
      intro σ hσ
      rcases mem_image.mp hσ with ⟨φ, hφ_I, rfl⟩
      rw [mem_singleton, resMap_eq_iff]
      intro v hv
      exact h_const φ hφ_I v (Finset.mem_sdiff.mp hv).2
    exact le_trans (card_le_card h_sub) (by rw [card_singleton])
  have h_gt' : #(I.image (resMap (univ \ M))) * (Fintype.card V * k + 1) ^ Fintype.card V < #I :=
    lt_of_le_of_lt
      (by simpa using Nat.mul_le_mul_right ((Fintype.card V * k + 1) ^ Fintype.card V) h_im_le)
      h_gt
  rcases exists_maximal_proper_ampleSet_of_card_gt k (univ \ M) h_gt' with
    ⟨R₁, hR₀_R₁, hR₁_ssub, h_amp, h_max⟩
  have h_nonempty : (univ \ R₁).Nonempty := sdiff_nonempty.mpr hR₁_ssub.2
  have h_sdiff_M : univ \ R₁ ⊆ M := by
    intro v hv
    have hv_not_R₁ : v ∉ R₁ := (Finset.mem_sdiff.mp hv).2
    by_contra hv_not_M
    exact hv_not_R₁ (hR₀_R₁ (Finset.mem_sdiff.mpr ⟨mem_univ v, hv_not_M⟩))
  exact ⟨R₁, hR₀_R₁, hR₁_ssub, h_nonempty, h_sdiff_M, h_amp, h_max⟩

/-- Single-coordinate ampleness criterion for `relIndCopyFunSet`: if `v₁ ∉ R`,
`g ∈ relIndCopyFunSet G H S_active ψ R`, and `k < #(relIndCandSet G H S_active ψ R v₁ g)`, then
`resMap (univ.erase v₁) g ∈ ampleSet (relIndCopyFunSet G H S_active ψ (insert v₁ R)) k (univ.erase v₁)`. -/
lemma resMap_erase_mem_ampleSet_relIndCopyFunSet_of_lt_card
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R : Finset V} {v₁ : V} (hv₁ : v₁ ∉ R)
    {ψ g : V → W} (hg : g ∈ relIndCopyFunSet G H S_active ψ R)
    {k : ℕ} (h_lt : k < #(relIndCandSet G H S_active ψ R v₁ g)) :
    resMap (univ.erase v₁) g ∈
      ampleSet (relIndCopyFunSet G H S_active ψ (insert v₁ R)) k (univ.erase v₁) := by
  let I := relIndCopyFunSet G H S_active ψ (insert v₁ R)
  let C := relIndCandSet G H S_active ψ R v₁ g
  have hC_nonempty : C.Nonempty := card_pos.mp (Nat.zero_lt_of_lt h_lt)
  rcases hC_nonempty with ⟨x₀, hx₀⟩
  have hg₀_mem : Function.update g v₁ x₀ ∈ I :=
    (update_mem_relIndCopyFunSet_insert_iff hv₁ hg x₀).mpr hx₀
  have hg₀_res : resMap (univ.erase v₁) (Function.update g v₁ x₀) = resMap (univ.erase v₁) g := by
    rw [resMap_eq_iff]
    intro v hv
    exact Function.update_of_ne (mem_erase.mp hv).1 x₀ g
  rw [mem_ampleSet_iff]
  refine ⟨hg₀_res ▸ mem_image_of_mem (resMap (univ.erase v₁)) hg₀_mem, ?_⟩
  intro Z hZ
  have hZ_lt : #Z < #C := lt_of_le_of_lt hZ h_lt
  rcases exists_mem_notMem_of_card_lt hZ_lt with ⟨x, hx_C, hx_not_Z⟩
  refine ⟨Function.update g v₁ x,
    (update_mem_relIndCopyFunSet_insert_iff hv₁ hg x).mpr hx_C, ?_, ?_⟩
  · rw [resMap_eq_iff]
    intro v hv
    exact Function.update_of_ne (mem_erase.mp hv).1 x g
  · intro v hv
    have hv_eq : v = v₁ := by
      by_contra hne
      exact hv (mem_erase.mpr ⟨hne, mem_univ v⟩)
    subst hv_eq
    simpa only [Function.update_self] using hx_not_Z

/-- **Dual Bounded-Degree Sparsity from Closing Candidates into Maximal Proper Ample Fibers**:
Under the hypotheses of `mem_image_sdiff_erase_of_adj_of_mem_relIndCopyFunSet`, if `R₁` is a
maximal proper `k`-ample set for `I`, then for every
`x ∈ Y \ (S_active.erase w₀ ∩ R₁).image g₀`, the number of neighbors of `x` in
`X₀ := ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)` is bounded by
`#((S_active.erase w₀ \ R₁).erase z₀) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_inter_image_eval_le_of_maximal_proper_ampleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ ⊆ R₁)
    {k : ℕ} (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    {g₀ : V → W} {Y : Finset W} (hY_bndry : Y ⊆ boundaryCandSet G H S_active ψ w₀)
    (hY_adj : ∀ x ∈ Y, ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀, H.Adj x (g₀ z))
    {x : W} (hx_Y : x ∈ Y) (hx_not_im : x ∉ (S_active.erase w₀ ∩ R₁).image g₀) :
    #(H.neighborFinset x ∩ (({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀))) ≤
      #((S_active.erase w₀ \ R₁).erase z₀) * (Fintype.card V * k + 1) ^ Fintype.card V := by
  let X₀ := ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)
  let S_rem := (S_active.erase w₀ \ R₁).erase z₀
  let F_v : V → Finset W := fun v =>
    ({φ ∈ I | resMap R₁ φ = resMap R₁ g₀ ∧ φ v = x}).image (fun φ => φ z₀)
  have h_sub : H.neighborFinset x ∩ X₀ ⊆ S_rem.biUnion F_v := by
    intro y hy
    rcases mem_inter.mp hy with ⟨hy_Nx, hy_X₀⟩
    rcases mem_image.mp hy_X₀ with ⟨g, hg_filt, rfl⟩
    rcases mem_filter.mp hg_filt with ⟨hg_I, hg_res⟩
    have hadj : H.Adj x (g z₀) := (H.mem_neighborFinset x (g z₀)).mp hy_Nx
    have hx_im := mem_image_sdiff_erase_of_adj_of_mem_relIndCopyFunSet
      hH_free hψ hu₀ hw₀ hI hN_sub hg_I hg_res hY_bndry hY_adj hx_Y hx_not_im hadj
    rcases mem_image.mp hx_im with ⟨v, hv_rem, hv_eq⟩
    rw [mem_biUnion]
    refine ⟨v, hv_rem, mem_image.mpr ⟨g, mem_filter.mpr ⟨hg_I, hg_res, hv_eq⟩, rfl⟩⟩
  calc #(H.neighborFinset x ∩ X₀)
    _ ≤ #(S_rem.biUnion F_v) := card_le_card h_sub
    _ ≤ ∑ v ∈ S_rem, #(F_v v) := card_biUnion_le
    _ ≤ ∑ _v ∈ S_rem, (Fintype.card V * k + 1) ^ Fintype.card V := by
      apply sum_le_sum
      intro v hv
      have hv_not_R₁ : v ∉ R₁ := (Finset.mem_sdiff.mp (mem_erase.mp hv).2).2
      exact card_image_le.trans
        (card_filter_resMap_eval_le_of_maximal_proper_ampleSet hv_not_R₁ h_max g₀ x)
    _ = #S_rem * (Fintype.card V * k + 1) ^ Fintype.card V := by
      rw [sum_const, smul_eq_mul]

/-- **General Active-Complement Footprint Localization (Arbitrary Number of Free Neighbors)**:
Let `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀, w₀ ∈ S_active`, and
`I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`. For any `R₁ : Finset V`, if `g ∈ I`
satisfies `resMap R₁ g = resMap R₁ g₀`, and `x ∈ boundaryCandSet G H S_active ψ w₀` with
`x ∉ (S_active.erase w₀ ∩ R₁).image g₀` is adjacent in `H` to `g₀ z` for all
`z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀ ∩ R₁` and to `g z` for all
`z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁`, then
`x ∈ ((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀).image g`. -/
lemma mem_image_sdiff_sdiff_of_forall_adj_of_mem_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {g₀ g : V → W} (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀)
    {x : W} (hx_bndry : x ∈ boundaryCandSet G H S_active ψ w₀)
    (hx_not_im : x ∉ (S_active.erase w₀ ∩ R₁).image g₀)
    (hx_adj_R₁ : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀ ∩ R₁, H.Adj x (g₀ z))
    (hx_adj_rem : ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)) :
    x ∈ ((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀).image g := by
  have h_agree : ∀ v ∈ R₁, g v = g₀ v := resMap_eq_iff.mp hg_res
  have hx_im : x ∈ (S_active.erase w₀).image g := by
    apply mem_image_of_mem_boundaryCandSet_of_mem_relIndCopyFunSet_erase
      hH_free hψ hu₀ hw₀ (hI hg_I) hx_bndry
    intro z hz
    by_cases hz_R₁ : z ∈ R₁
    · rw [h_agree z hz_R₁]
      exact hx_adj_R₁ z (mem_inter.mpr ⟨hz, hz_R₁⟩)
    · exact hx_adj_rem z (Finset.mem_sdiff.mpr ⟨hz, hz_R₁⟩)
  rcases mem_image.mp hx_im with ⟨v, hv_S', rfl⟩
  have hv_not_R₁ : v ∉ R₁ := by
    intro hv_R₁
    rw [h_agree v hv_R₁] at hx_not_im
    exact hx_not_im (mem_image_of_mem g₀ (mem_inter.mpr ⟨hv_S', hv_R₁⟩))
  have hv_not_N : v ∉ G.neighborFinset w₀ := by
    intro hv_N
    have hv_rem : v ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁ :=
      Finset.mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv_N, hv_S'⟩, hv_not_R₁⟩
    exact H.loopless.irrefl (g v) (hx_adj_rem v hv_rem)
  exact mem_image_of_mem g
    (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv_S', hv_not_R₁⟩, hv_not_N⟩)

/-- **Universal Closing-Degree Sparsity into Maximal Proper Ample Fibers**:
Under the hypotheses of `mem_image_sdiff_sdiff_of_forall_adj_of_mem_relIndCopyFunSet`, if `R₁` is
a maximal proper `k`-ample set for `I`, then the number of `g ∈ I` in the `R₁`-fiber of `g₀` such
that `H.Adj x (g z)` for all `z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁` is at most
`#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_filter_forall_adj_le_of_maximal_proper_ampleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {k : ℕ} (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    {g₀ : V → W} {x : W} (hx_bndry : x ∈ boundaryCandSet G H S_active ψ w₀)
    (hx_not_im : x ∉ (S_active.erase w₀ ∩ R₁).image g₀)
    (hx_adj_R₁ : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀ ∩ R₁, H.Adj x (g₀ z)) :
    #{g ∈ I | resMap R₁ g = resMap R₁ g₀ ∧
      ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ≤
      #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
        (Fintype.card V * k + 1) ^ Fintype.card V := by
  let S_nonN := (S_active.erase w₀ \ R₁) \ G.neighborFinset w₀
  let F_v : V → Finset (V → W) := fun v =>
    {φ ∈ I | resMap R₁ φ = resMap R₁ g₀ ∧ φ v = x}
  have h_sub : {g ∈ I | resMap R₁ g = resMap R₁ g₀ ∧
      ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ⊆
      S_nonN.biUnion F_v := by
    intro g hg
    rcases mem_filter.mp hg with ⟨hg_I, hg_res, hg_adj⟩
    have hx_im := mem_image_sdiff_sdiff_of_forall_adj_of_mem_relIndCopyFunSet
      hH_free hψ hu₀ hw₀ hI hg_I hg_res hx_bndry hx_not_im hx_adj_R₁ hg_adj
    rcases mem_image.mp hx_im with ⟨v, hv_nonN, hv_eq⟩
    rw [mem_biUnion]
    exact ⟨v, hv_nonN, mem_filter.mpr ⟨hg_I, hg_res, hv_eq⟩⟩
  calc #{g ∈ I | resMap R₁ g = resMap R₁ g₀ ∧
        ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}
    _ ≤ #(S_nonN.biUnion F_v) := card_le_card h_sub
    _ ≤ ∑ v ∈ S_nonN, #(F_v v) := card_biUnion_le
    _ ≤ ∑ _v ∈ S_nonN, (Fintype.card V * k + 1) ^ Fintype.card V := by
      apply sum_le_sum
      intro v hv
      have hv_not_R₁ : v ∉ R₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
      exact card_filter_resMap_eval_le_of_maximal_proper_ampleSet hv_not_R₁ h_max g₀ x
    _ = #S_nonN * (Fintype.card V * k + 1) ^ Fintype.card V := by
      rw [sum_const, smul_eq_mul]

/-- When all active coordinates outside `R₁` are neighbors of `w₀`
(`S_active.erase w₀ \ R₁ ⊆ G.neighborFinset w₀`), no `x ∈ boundaryCandSet G H S_active ψ w₀`
outside `(S_active.erase w₀ ∩ R₁).image g₀` that is adjacent in `H` to `g₀ z` for all
`z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀ ∩ R₁` can be adjacent to `g z` for all
`z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁`. -/
lemma not_forall_adj_of_sdiff_subset_neighborFinset_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (h_sub_N : S_active.erase w₀ \ R₁ ⊆ G.neighborFinset w₀)
    {g₀ g : V → W} (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀)
    {x : W} (hx_bndry : x ∈ boundaryCandSet G H S_active ψ w₀)
    (hx_not_im : x ∉ (S_active.erase w₀ ∩ R₁).image g₀)
    (hx_adj_R₁ : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀ ∩ R₁, H.Adj x (g₀ z)) :
    ¬ (∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)) := by
  intro hx_adj_rem
  have hx_im := mem_image_sdiff_sdiff_of_forall_adj_of_mem_relIndCopyFunSet
    hH_free hψ hu₀ hw₀ hI hg_I hg_res hx_bndry hx_not_im hx_adj_R₁ hx_adj_rem
  rcases mem_image.mp hx_im with ⟨v, hv_sdiff, _⟩
  rcases Finset.mem_sdiff.mp hv_sdiff with ⟨hv_in, hv_not_N⟩
  exact hv_not_N (h_sub_N hv_in)

/-- **Double-Counting Common-Neighborhood Sum Bound over a Maximal Proper Ample Fiber**:
Under the hypotheses of `card_filter_forall_adj_le_of_maximal_proper_ampleSet_relIndCopyFunSet`,
for any subset `Y ⊆ boundaryCandSet G H S_active ψ w₀ \ (S_active.erase w₀ ∩ R₁).image g₀` whose
elements are adjacent in `H` to `g₀ z` for all `z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀ ∩ R₁`,
`∑ g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}, #{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ≤ #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) * (Fintype.card V * k + 1) ^ Fintype.card V)`. -/
lemma sum_card_filter_forall_adj_le_of_maximal_proper_ampleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {k : ℕ} (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    {g₀ : V → W} {Y : Finset W}
    (hY_bndry : Y ⊆ boundaryCandSet G H S_active ψ w₀)
    (hY_disj : ∀ x ∈ Y, x ∉ (S_active.erase w₀ ∩ R₁).image g₀)
    (hY_adj : ∀ x ∈ Y, ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀ ∩ R₁, H.Adj x (g₀ z)) :
    (∑ g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀},
      #{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}) ≤
      #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
        (Fintype.card V * k + 1) ^ Fintype.card V) := by
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}
  let W_rem := (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁
  let P : (V → W) → W → Prop := fun g x => ∀ z ∈ W_rem, H.Adj x (g z)
  have h_comm : (∑ g ∈ F₁, #{x ∈ Y | P g x}) = ∑ x ∈ Y, #{g ∈ F₁ | P g x} := by
    simp_rw [card_filter]
    exact sum_comm
  rw [h_comm]
  calc (∑ x ∈ Y, #{g ∈ F₁ | P g x})
    _ ≤ ∑ _x ∈ Y, #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
          (Fintype.card V * k + 1) ^ Fintype.card V := by
      apply sum_le_sum
      intro x hx
      have h_eq : {g ∈ F₁ | P g x} =
          {g ∈ I | resMap R₁ g = resMap R₁ g₀ ∧ ∀ z ∈ W_rem, H.Adj x (g z)} := by
        ext g
        simp only [F₁, P, mem_filter, and_assoc]
      rw [h_eq]
      exact card_filter_forall_adj_le_of_maximal_proper_ampleSet_relIndCopyFunSet
        hH_free hψ hu₀ hw₀ hI h_max (hY_bndry hx) (hY_disj x hx) (hY_adj x hx)
    _ = #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
          (Fintype.card V * k + 1) ^ Fintype.card V) := by
      rw [sum_const, smul_eq_mul]

/-- **Universal Non-Adjacency Theorem for Relative Missing-Edge Candidate Pairs**:
Let `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀, w₀, z₀ ∈ S_active` with `G.Adj w₀ z₀`, and
`g ∈ relIndCopyFunSet G H S_active ψ ((S_active.erase w₀).erase z₀)`. Then for every
`y ∈ relIndCandSet G H S_active ψ ((S_active.erase w₀).erase z₀) z₀ g` and every
`x ∈ relIndCandSet G H S_active ψ ((S_active.erase w₀).erase z₀) w₀ g`, we have `¬ H.Adj y x`. -/
lemma not_adj_relIndCandSet_of_adj
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hadj_wz : G.Adj w₀ z₀)
    {g : V → W} (hg : g ∈ relIndCopyFunSet G H S_active ψ ((S_active.erase w₀).erase z₀))
    {y x : W}
    (hy : y ∈ relIndCandSet G H S_active ψ ((S_active.erase w₀).erase z₀) z₀ g)
    (hx : x ∈ relIndCandSet G H S_active ψ ((S_active.erase w₀).erase z₀) w₀ g) :
    ¬ H.Adj y x := by
  intro hadj_yx
  let R_prev := (S_active.erase w₀).erase z₀
  have hz₀_ne_w₀ : z₀ ≠ w₀ := (G.ne_of_adj hadj_wz).symm
  have hz₀_S' : z₀ ∈ S_active.erase w₀ := mem_erase.mpr ⟨hz₀_ne_w₀, hz₀⟩
  have hz₀_not_prev : z₀ ∉ R_prev := notMem_erase z₀ _
  have h_ins_eq : insert z₀ R_prev = S_active.erase w₀ := insert_erase hz₀_S'
  let g' := Function.update g z₀ y
  have hg'_mem : g' ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀) := by
    rw [← h_ins_eq]
    exact (update_mem_relIndCopyFunSet_insert_iff hz₀_not_prev hg y).mpr hy
  rw [relIndCandSet, mem_filter] at hx
  rcases hx with ⟨_, hx_bndry, hx_not_im, hx_adj_prev⟩
  have hx_mem_cand' : x ∈ relIndCandSet G H S_active ψ (S_active.erase w₀) w₀ g' := by
    rw [relIndCandSet, mem_filter]
    refine ⟨mem_univ x, hx_bndry, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_S', hv_eq⟩
      by_cases hv_z₀ : v = z₀
      · subst hv_z₀
        simp only [g', Function.update_self] at hv_eq
        exact H.loopless.irrefl x (hv_eq ▸ hadj_yx)
      · simp only [g', Function.update_of_ne hv_z₀] at hv_eq
        exact hx_not_im (mem_image.mpr ⟨v, mem_erase.mpr ⟨hv_z₀, hv_S'⟩, hv_eq⟩)
    · intro z hz
      rcases mem_inter.mp hz with ⟨hz_N, hz_S'⟩
      by_cases hz_z₀ : z = z₀
      · subst hz_z₀
        simp only [g', Function.update_self]
        exact hadj_yx.symm
      · simp only [g', Function.update_of_ne hz_z₀]
        exact hx_adj_prev z (mem_inter.mpr ⟨hz_N, mem_erase.mpr ⟨hz_z₀, hz_S'⟩⟩)
  rw [relIndCandSet_erase_eq_empty hH_free hψ hu₀ hw₀ hg'_mem] at hx_mem_cand'
  exact notMem_empty x hx_mem_cand'

/-- **Empty Neighborhood Intersection Theorem for Relative Missing-Edge Candidate Pairs**:
Under the hypotheses of `not_adj_relIndCandSet_of_adj`, the neighborhood union of
`relIndCandSet G H S_active ψ ((S_active.erase w₀).erase z₀) z₀ g` in `H` has empty intersection
with `relIndCandSet G H S_active ψ ((S_active.erase w₀).erase z₀) w₀ g`. -/
lemma biUnion_neighborFinset_inter_relIndCandSet_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hadj_wz : G.Adj w₀ z₀)
    {g : V → W} (hg : g ∈ relIndCopyFunSet G H S_active ψ ((S_active.erase w₀).erase z₀)) :
    (((relIndCandSet G H S_active ψ ((S_active.erase w₀).erase z₀) z₀ g).biUnion
      (fun y => H.neighborFinset y)) ∩
      relIndCandSet G H S_active ψ ((S_active.erase w₀).erase z₀) w₀ g) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rcases mem_inter.mp hx with ⟨hx_bi, hx_cand_w⟩
  rcases mem_biUnion.mp hx_bi with ⟨y, hy_cand_z, hx_Ny⟩
  exact not_adj_relIndCandSet_of_adj hH_free hψ hu₀ hw₀ hz₀ hadj_wz hg hy_cand_z hx_cand_w
    ((H.mem_neighborFinset y x).mp hx_Ny)

/-- If `z₀` is not adjacent to `z₁` in `G` (`¬ G.Adj z₀ z₁`), then any candidate
`y ∈ relIndCandSet G H S_active ψ R_base z₀ g₀` with `y ≠ t` remains in
`relIndCandSet G H S_active ψ (insert z₁ R_base) z₀ (Function.update g₀ z₁ t)`. -/
lemma mem_relIndCandSet_update_of_not_adj
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R_base : Finset V} {z₀ z₁ : V} (hnadj : ¬ G.Adj z₀ z₁)
    {ψ g₀ : V → W} {y t : W}
    (hy : y ∈ relIndCandSet G H S_active ψ R_base z₀ g₀) (hy_ne_t : y ≠ t) :
    y ∈ relIndCandSet G H S_active ψ (insert z₁ R_base) z₀ (Function.update g₀ z₁ t) := by
  rw [relIndCandSet, mem_filter] at hy ⊢
  rcases hy with ⟨_, hy_bndry, hy_not_im, hy_adj⟩
  refine ⟨mem_univ y, hy_bndry, ?_, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_ins, hv_eq⟩
    by_cases hv_z₁ : v = z₁
    · subst hv_z₁
      simp only [Function.update_self] at hv_eq
      exact hy_ne_t hv_eq.symm
    · simp only [Function.update_of_ne hv_z₁] at hv_eq
      have hv_R : v ∈ R_base := (mem_insert.mp hv_ins).resolve_left hv_z₁
      exact hy_not_im (mem_image.mpr ⟨v, hv_R, hv_eq⟩)
  · intro z hz
    rcases mem_inter.mp hz with ⟨hz_N, hz_ins⟩
    have hz_ne_z₁ : z ≠ z₁ := fun h => hnadj (h ▸ (G.mem_neighborFinset z₀ z).mp hz_N)
    simp only [Function.update_of_ne hz_ne_z₁]
    exact hy_adj z (mem_inter.mpr ⟨hz_N, (mem_insert.mp hz_ins).resolve_left hz_ne_z₁⟩)

/-- Any candidate `x ∈ relIndCandSet G H S_active ψ R_base w₀ g₀` with `H.Adj x t` belongs to
`relIndCandSet G H S_active ψ (insert z₁ R_base) w₀ (Function.update g₀ z₁ t)`. -/
lemma mem_relIndCandSet_update_of_adj
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R_base : Finset V} {w₀ z₁ : V}
    {ψ g₀ : V → W} {x t : W}
    (hx : x ∈ relIndCandSet G H S_active ψ R_base w₀ g₀) (hadj_xt : H.Adj x t) :
    x ∈ relIndCandSet G H S_active ψ (insert z₁ R_base) w₀ (Function.update g₀ z₁ t) := by
  rw [relIndCandSet, mem_filter] at hx ⊢
  rcases hx with ⟨_, hx_bndry, hx_not_im, hx_adj⟩
  refine ⟨mem_univ x, hx_bndry, ?_, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_ins, hv_eq⟩
    by_cases hv_z₁ : v = z₁
    · subst hv_z₁
      simp only [Function.update_self] at hv_eq
      exact H.loopless.irrefl x (hv_eq ▸ hadj_xt)
    · simp only [Function.update_of_ne hv_z₁] at hv_eq
      have hv_R : v ∈ R_base := (mem_insert.mp hv_ins).resolve_left hv_z₁
      exact hx_not_im (mem_image.mpr ⟨v, hv_R, hv_eq⟩)
  · intro z hz
    rcases mem_inter.mp hz with ⟨hz_N, hz_ins⟩
    by_cases hz_z₁ : z = z₁
    · subst hz_z₁
      simp only [Function.update_self]
      exact hadj_xt
    · simp only [Function.update_of_ne hz_z₁]
      exact hx_adj z (mem_inter.mpr ⟨hz_N, (mem_insert.mp hz_ins).resolve_left hz_z₁⟩)

/-- **Two-Step Relative Candidate Common-Neighborhood Disjointness Theorem**:
In a bipartite graph `G` and `G`-free graph `H`, let `ψ ∈ copyFunSet G u₀ H`,
`u₀, w₀, z₀, z₁ ∈ S_active` with `G.Adj w₀ z₀`, `G.Adj w₀ z₁`, `z₀ ≠ z₁`, and
`R_base := ((S_active.erase w₀).erase z₀).erase z₁`. Then for every
`g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`, every `y ∈ relIndCandSet G H S_active ψ R_base z₀ g₀`,
and every `t ∈ relIndCandSet G H S_active ψ R_base z₁ g₀` with `y ≠ t`, we have
`H.neighborFinset y ∩ H.neighborFinset t ∩ relIndCandSet G H S_active ψ R_base w₀ g₀ = ∅`. -/
lemma inter_neighborFinset_relIndCandSet_eq_empty_of_ne
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_zz : z₀ ≠ z₁)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁))
    {y t : W}
    (hy : y ∈ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    (ht : t ∈ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀)
    (hy_ne_t : y ≠ t) :
    H.neighborFinset y ∩ H.neighborFinset t ∩
      relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) w₀ g₀ = ∅ := by
  let R_prev := (S_active.erase w₀).erase z₀
  let R_base := R_prev.erase z₁
  have hz₁_ne_w₀ : z₁ ≠ w₀ := (G.ne_of_adj hadj_wz₁).symm
  have hz₁_prev : z₁ ∈ R_prev := mem_erase.mpr ⟨hne_zz.symm, mem_erase.mpr ⟨hz₁_ne_w₀, hz₁⟩⟩
  have hz₁_not_base : z₁ ∉ R_base := notMem_erase z₁ _
  have h_ins_eq : insert z₁ R_base = R_prev := insert_erase hz₁_prev
  have hnadj_zz : ¬ G.Adj z₀ z₁ :=
    not_adj_of_isBipartite_of_adj_of_adj h_bip hadj_wz₀.symm hadj_wz₁
  have hg_t : Function.update g₀ z₁ t ∈ relIndCopyFunSet G H S_active ψ R_prev := by
    rw [← h_ins_eq]
    exact (update_mem_relIndCopyFunSet_insert_iff hz₁_not_base hg₀ t).mpr ht
  have hy_prev : y ∈ relIndCandSet G H S_active ψ R_prev z₀ (Function.update g₀ z₁ t) := by
    rw [← h_ins_eq]
    exact mem_relIndCandSet_update_of_not_adj hnadj_zz hy hy_ne_t
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rcases mem_inter.mp hx with ⟨hx_Nt, hx_cand_w⟩
  rcases mem_inter.mp hx_Nt with ⟨hx_Ny, hx_Nt⟩
  have hx_prev : x ∈ relIndCandSet G H S_active ψ R_prev w₀ (Function.update g₀ z₁ t) := by
    rw [← h_ins_eq]
    exact mem_relIndCandSet_update_of_adj hx_cand_w ((H.mem_neighborFinset t x).mp hx_Nt).symm
  exact not_adj_relIndCandSet_of_adj hH_free hψ hu₀ hw₀ hz₀ hadj_wz₀ hg_t hy_prev hx_prev
    ((H.mem_neighborFinset y x).mp hx_Ny)

/-- Under the hypotheses of `inter_neighborFinset_relIndCandSet_eq_empty_of_ne`, if
`x ∈ relIndCandSet G H S_active ψ R_base w₀ g₀` is adjacent in `H` to
`y ∈ relIndCandSet G H S_active ψ R_base z₀ g₀`, then
`H.neighborFinset x ∩ relIndCandSet G H S_active ψ R_base z₁ g₀ ⊆ {y}` and has cardinality `≤ 1`. -/
lemma card_inter_relIndCandSet_le_one_of_adj
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_zz : z₀ ≠ z₁)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁))
    {x y : W}
    (hx : x ∈ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) w₀ g₀)
    (hy : y ∈ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    (hadj_xy : H.Adj x y) :
    H.neighborFinset x ∩
      relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀ ⊆ {y} ∧
    #(H.neighborFinset x ∩
      relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀) ≤ 1 := by
  have h_sub : H.neighborFinset x ∩
      relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀ ⊆ {y} := by
    intro t ht
    rcases mem_inter.mp ht with ⟨ht_Nx, ht_cand⟩
    rw [mem_singleton]
    by_contra ht_ne_y
    have h_emp := inter_neighborFinset_relIndCandSet_eq_empty_of_ne
      h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hg₀ hy ht_cand (Ne.symm ht_ne_y)
    have hx_mem : x ∈ H.neighborFinset y ∩ H.neighborFinset t ∩
        relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) w₀ g₀ :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨(H.mem_neighborFinset y x).mpr hadj_xy.symm,
        (H.mem_neighborFinset t x).mpr ((H.mem_neighborFinset x t).mp ht_Nx).symm⟩, hx⟩
    rw [h_emp] at hx_mem
    exact notMem_empty x hx_mem
  exact ⟨h_sub, (card_le_card h_sub).trans (by rw [card_singleton])⟩

/-- **Disjoint Candidate-Set Neighborhood Union Theorem**:
Under the hypotheses of `inter_neighborFinset_relIndCandSet_eq_empty_of_ne`, for any disjoint
subsets `X₀ ⊆ relIndCandSet G H S_active ψ R_base z₀ g₀` and
`X₁ ⊆ relIndCandSet G H S_active ψ R_base z₁ g₀` (`Disjoint X₀ X₁`), their neighborhood unions in
`H` have empty intersection inside `relIndCandSet G H S_active ψ R_base w₀ g₀`. -/
lemma biUnion_neighborFinset_inter_relIndCandSet_eq_empty_of_disjoint
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_zz : z₀ ≠ z₁)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁))
    {X₀ X₁ : Finset W}
    (hX₀ : X₀ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    (hX₁ : X₁ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀)
    (h_disj : Disjoint X₀ X₁) :
    (X₀.biUnion (fun y => H.neighborFinset y)) ∩
      (X₁.biUnion (fun t => H.neighborFinset t)) ∩
      relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) w₀ g₀ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rcases mem_inter.mp hx with ⟨hx_bi, hx_cand_w⟩
  rcases mem_inter.mp hx_bi with ⟨hx_bi₀, hx_bi₁⟩
  rcases mem_biUnion.mp hx_bi₀ with ⟨y, hy_X₀, hx_Ny⟩
  rcases mem_biUnion.mp hx_bi₁ with ⟨t, ht_X₁, hx_Nt⟩
  have hy_ne_t : y ≠ t := fun h => Finset.disjoint_left.mp h_disj hy_X₀ (h ▸ ht_X₁)
  have h_emp := inter_neighborFinset_relIndCandSet_eq_empty_of_ne
    h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hg₀ (hX₀ hy_X₀) (hX₁ ht_X₁) hy_ne_t
  have hx_mem : x ∈ H.neighborFinset y ∩ H.neighborFinset t ∩
      relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) w₀ g₀ :=
    mem_inter.mpr ⟨mem_inter.mpr ⟨hx_Ny, hx_Nt⟩, hx_cand_w⟩
  rw [h_emp] at hx_mem
  exact notMem_empty x hx_mem

/-- Under the hypotheses of `inter_neighborFinset_relIndCandSet_eq_empty_of_ne`, if
`x ∈ relIndCandSet G H S_active ψ R_base w₀ g₀` has two distinct neighbors
`y₁, y₂ ∈ relIndCandSet G H S_active ψ R_base z₀ g₀` (`y₁ ≠ y₂`), then `x` has no neighbors in
`relIndCandSet G H S_active ψ R_base z₁ g₀`. -/
lemma inter_relIndCandSet_eq_empty_of_adj_of_adj_of_ne
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_zz : z₀ ≠ z₁)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁))
    {x y₁ y₂ : W}
    (hx : x ∈ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) w₀ g₀)
    (hy₁ : y₁ ∈ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    (hy₂ : y₂ ∈ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    (hadj₁ : H.Adj x y₁) (hadj₂ : H.Adj x y₂) (hne_yy : y₁ ≠ y₂) :
    H.neighborFinset x ∩
      relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀ = ∅ := by
  have h₁ := (card_inter_relIndCandSet_le_one_of_adj
    h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hg₀ hx hy₁ hadj₁).1
  have h₂ := (card_inter_relIndCandSet_le_one_of_adj
    h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hg₀ hx hy₂ hadj₂).1
  rw [eq_empty_iff_forall_notMem]
  intro t ht
  have ht₁ : t = y₁ := mem_singleton.mp (h₁ ht)
  have ht₂ : t = y₂ := mem_singleton.mp (h₂ ht)
  exact hne_yy (ht₁.symm.trans ht₂)

/-- **Unit-Codegree Bipartite Expansion Bound for Relative Missing-Edge Candidates**:
Under the hypotheses of `card_inter_relIndCandSet_le_one_of_adj`, for any
`X₀ ⊆ relIndCandSet G H S_active ψ R_base z₀ g₀`,
`X₁ ⊆ relIndCandSet G H S_active ψ R_base z₁ g₀`, and
`Y ⊆ (X₀.biUnion (fun y => H.neighborFinset y)) ∩ relIndCandSet G H S_active ψ R_base w₀ g₀`,
if every `t ∈ X₁` has `d₁ ≤ #(H.neighborFinset t ∩ Y)`, then `#X₁ * d₁ ≤ #Y`. -/
lemma mul_le_card_of_subset_biUnion_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_zz : z₀ ≠ z₁)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁))
    {X₀ X₁ Y : Finset W}
    (hX₀ : X₀ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    (hX₁ : X₁ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀)
    (hY : Y ⊆ (X₀.biUnion (fun y => H.neighborFinset y)) ∩
      relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) w₀ g₀)
    {d₁ : ℕ} (hd₁ : ∀ t ∈ X₁, d₁ ≤ #(H.neighborFinset t ∩ Y)) :
    #X₁ * d₁ ≤ #Y := by
  have h_lower : #X₁ * d₁ ≤ ∑ t ∈ X₁, #(H.neighborFinset t ∩ Y) := by
    calc #X₁ * d₁
      _ = ∑ _ ∈ X₁, d₁ := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ X₁, #(H.neighborFinset t ∩ Y) := sum_le_sum hd₁
  rw [sum_inter_neighborFinset_comm] at h_lower
  have h_upper : (∑ x ∈ Y, #(H.neighborFinset x ∩ X₁)) ≤ #Y := by
    calc (∑ x ∈ Y, #(H.neighborFinset x ∩ X₁))
      _ ≤ ∑ _x ∈ Y, 1 := by
        apply sum_le_sum
        intro x hx
        rcases mem_inter.mp (hY hx) with ⟨hx_bi, hx_cand_w⟩
        rcases mem_biUnion.mp hx_bi with ⟨y, hy_X₀, hx_Ny⟩
        have h_le_one := (card_inter_relIndCandSet_le_one_of_adj
          h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hg₀ hx_cand_w (hX₀ hy_X₀)
          ((H.mem_neighborFinset y x).mp hx_Ny).symm).2
        exact (card_le_card (inter_subset_inter_left hX₁)).trans h_le_one
      _ = #Y := by rw [sum_const, smul_eq_mul, mul_one]
  exact le_trans h_lower h_upper

/-- **Universal Relative Bipartite Greedy-SDR Obstruction Theorem**:
In a bipartite graph `G` and `G`-free graph `H`, let `ψ ∈ copyFunSet G u₀ H`, `u₀, w₀ ∈ S_active`,
and `Z_w ⊆ G.neighborFinset w₀ ∩ S_active.erase w₀` be a nonempty subset of active neighbors of
`w₀`. Let `R_base := S_active.erase w₀ \ Z_w` and `g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`.
Then for every closing candidate `x ∈ relIndCandSet G H S_active ψ R_base w₀ g₀`, there exists
`z ∈ Z_w` such that
`#(H.neighborFinset x ∩ relIndCandSet G H S_active ψ R_base z g₀) < #Z_w`. -/
lemma exists_mem_card_inter_relIndCandSet_lt
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active Z_w : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hZ_sub : Z_w ⊆ G.neighborFinset w₀ ∩ S_active.erase w₀)
    {g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀ \ Z_w))
    {x : W} (hx : x ∈ relIndCandSet G H S_active ψ (S_active.erase w₀ \ Z_w) w₀ g₀) :
    ∃ z ∈ Z_w,
      #(H.neighborFinset x ∩ relIndCandSet G H S_active ψ (S_active.erase w₀ \ Z_w) z g₀) < #Z_w := by
  by_contra h_all
  have : Nonempty W := ⟨x⟩
  let R_base := S_active.erase w₀ \ Z_w
  let F : V → Finset W := fun z =>
    H.neighborFinset x ∩ relIndCandSet G H S_active ψ R_base z g₀
  have h_all' : ∀ z ∈ Z_w, #Z_w ≤ #(F z) := by
    intro z hz
    by_contra h_not_le
    exact h_all ⟨z, hz, not_le.mp h_not_le⟩
  rcases exists_injOn_of_card_le Z_w F h_all' with ⟨h, hh_inj, hh_mem⟩
  rcases mem_relIndCopyFunSet_iff.mp hg₀ with ⟨hg₀_inj, hg₀_hom, hg₀_bndry, hg₀_fix⟩
  rw [relIndCandSet, mem_filter] at hx
  rcases hx with ⟨_, hx_bndry, hx_not_R, hx_adj_R⟩
  have hw₀_not_Z : w₀ ∉ Z_w := fun hw => (mem_erase.mp (mem_inter.mp (hZ_sub hw)).2).1 rfl
  have hw₀_not_R : w₀ ∉ R_base := fun hw => (mem_erase.mp (Finset.mem_sdiff.mp hw).1).1 rfl
  let g_full : V → W := fun v =>
    if v = w₀ then x
    else if v ∈ Z_w then h v
    else g₀ v
  have hg_w₀ : g_full w₀ = x := by simp [g_full]
  have hg_Z : ∀ z ∈ Z_w, g_full z = h z := by
    intro z hz
    have hz_ne : z ≠ w₀ := fun h_eq => hw₀_not_Z (h_eq ▸ hz)
    simp [g_full, hz_ne, hz]
  have hg_other : ∀ v : V, v ≠ w₀ → v ∉ Z_w → g_full v = g₀ v := by
    intro v hv_ne hv_not_Z
    simp [g_full, hv_ne, hv_not_Z]
  have hh_Nx : ∀ z ∈ Z_w, H.Adj x (h z) := fun z hz =>
    (H.mem_neighborFinset x (h z)).mp (mem_inter.mp (hh_mem z hz)).1
  have hh_cand : ∀ z ∈ Z_w, h z ∈ relIndCandSet G H S_active ψ R_base z g₀ := fun z hz =>
    (mem_inter.mp (hh_mem z hz)).2
  have h_mem_R : ∀ v ∈ S_active, v ≠ w₀ → v ∉ Z_w → v ∈ R_base := fun v hv hv_ne hv_not_Z =>
    Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv_ne, hv⟩, hv_not_Z⟩
  have hg_full_mem : g_full ∈ relIndCopyFunSet G H S_active ψ S_active := by
    rw [mem_relIndCopyFunSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      by_cases ha_w : a = w₀
      · subst ha_w
        rw [hg_w₀] at hab
        by_cases hb_w : b = a
        · exact hb_w.symm
        · by_cases hb_Z : b ∈ Z_w
          · rw [hg_Z b hb_Z] at hab
            exact (H.loopless.irrefl x (hab ▸ hh_Nx b hb_Z)).elim
          · have hb_R := h_mem_R b hb hb_w hb_Z
            rw [hg_other b hb_w hb_Z] at hab
            exact (hx_not_R (hab ▸ mem_image_of_mem g₀ hb_R)).elim
      · by_cases hb_w : b = w₀
        · subst hb_w
          rw [hg_w₀] at hab
          by_cases ha_Z : a ∈ Z_w
          · rw [hg_Z a ha_Z] at hab
            exact (H.loopless.irrefl x (hab.symm ▸ hh_Nx a ha_Z)).elim
          · have ha_R := h_mem_R a ha ha_w ha_Z
            rw [hg_other a ha_w ha_Z] at hab
            exact (hx_not_R (hab.symm ▸ mem_image_of_mem g₀ ha_R)).elim
        · by_cases ha_Z : a ∈ Z_w
          · rw [hg_Z a ha_Z] at hab
            by_cases hb_Z : b ∈ Z_w
            · rw [hg_Z b hb_Z] at hab
              exact hh_inj a ha_Z b hb_Z hab
            · have hb_R := h_mem_R b hb hb_w hb_Z
              rw [hg_other b hb_w hb_Z] at hab
              have h_c := hh_cand a ha_Z
              rw [relIndCandSet, mem_filter] at h_c
              exact (h_c.2.2.1 (hab ▸ mem_image_of_mem g₀ hb_R)).elim
          · have ha_R := h_mem_R a ha ha_w ha_Z
            rw [hg_other a ha_w ha_Z] at hab
            by_cases hb_Z : b ∈ Z_w
            · rw [hg_Z b hb_Z] at hab
              have h_c := hh_cand b hb_Z
              rw [relIndCandSet, mem_filter] at h_c
              exact (h_c.2.2.1 (hab.symm ▸ mem_image_of_mem g₀ ha_R)).elim
            · have hb_R := h_mem_R b hb hb_w hb_Z
              rw [hg_other b hb_w hb_Z] at hab
              exact hg₀_inj a ha_R b hb_R hab
    · intro a ha b hb hab
      have hab_ne : a ≠ b := G.ne_of_adj hab
      by_cases ha_w : a = w₀
      · subst ha_w
        rw [hg_w₀]
        by_cases hb_Z : b ∈ Z_w
        · rw [hg_Z b hb_Z]
          exact hh_Nx b hb_Z
        · have hb_R := h_mem_R b hb hab_ne.symm hb_Z
          rw [hg_other b hab_ne.symm hb_Z]
          exact hx_adj_R b (mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hb_R⟩)
      · by_cases hb_w : b = w₀
        · subst hb_w
          rw [hg_w₀]
          by_cases ha_Z : a ∈ Z_w
          · rw [hg_Z a ha_Z]
            exact (hh_Nx a ha_Z).symm
          · have ha_R := h_mem_R a ha ha_w ha_Z
            rw [hg_other a ha_w ha_Z]
            exact (hx_adj_R a (mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, ha_R⟩)).symm
        · by_cases ha_Z : a ∈ Z_w
          · by_cases hb_Z : b ∈ Z_w
            · have ha_N : G.Adj w₀ a := (G.mem_neighborFinset w₀ a).mp (mem_inter.mp (hZ_sub ha_Z)).1
              have hb_N : G.Adj w₀ b := (G.mem_neighborFinset w₀ b).mp (mem_inter.mp (hZ_sub hb_Z)).1
              exact (not_adj_of_isBipartite_of_adj_of_adj h_bip ha_N.symm hb_N hab).elim
            · have hb_R := h_mem_R b hb hb_w hb_Z
              rw [hg_Z a ha_Z, hg_other b hb_w hb_Z]
              have h_c := hh_cand a ha_Z
              rw [relIndCandSet, mem_filter] at h_c
              exact h_c.2.2.2 b (mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hb_R⟩)
          · have ha_R := h_mem_R a ha ha_w ha_Z
            by_cases hb_Z : b ∈ Z_w
            · rw [hg_other a ha_w ha_Z, hg_Z b hb_Z]
              have h_c := hh_cand b hb_Z
              rw [relIndCandSet, mem_filter] at h_c
              exact (h_c.2.2.2 a (mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, ha_R⟩)).symm
            · have hb_R := h_mem_R b hb hb_w hb_Z
              rw [hg_other a ha_w ha_Z, hg_other b hb_w hb_Z]
              exact hg₀_hom a ha_R b hb_R hab
    · intro u hu
      by_cases hu_w : u = w₀
      · subst hu_w
        rw [hg_w₀]
        exact hx_bndry
      · by_cases hu_Z : u ∈ Z_w
        · rw [hg_Z u hu_Z]
          have h_c := hh_cand u hu_Z
          rw [relIndCandSet, mem_filter] at h_c
          exact h_c.2.1
        · rw [hg_other u hu_w hu_Z]
          exact hg₀_bndry u (h_mem_R u hu hu_w hu_Z)
    · intro v hv
      have hv_ne_w : v ≠ w₀ := fun h => hv (h ▸ hw₀)
      have hv_not_Z : v ∉ Z_w := fun h => hv (mem_of_mem_erase (mem_inter.mp (hZ_sub h)).2)
      have hv_not_R : v ∉ R_base := fun h =>
        hv (mem_of_mem_erase (Finset.mem_sdiff.mp h).1)
      rw [hg_other v hv_ne_w hv_not_Z, hg₀_fix v hv_not_R]
  have h_zero := card_relIndCopyFunSet_self_eq_zero hH_free hψ hu₀
  have h_pos : 1 ≤ #(relIndCopyFunSet G H S_active ψ S_active) := card_pos.mpr ⟨g_full, hg_full_mem⟩
  omega

/-- **Joint Relative Candidate Intersection Bound (`< #Z_w`)**:
Under the hypotheses of `exists_mem_card_inter_relIndCandSet_lt`, if `X : Finset W` satisfies
`X ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ \ Z_w) z g₀` for all `z ∈ Z_w`, then every
`x ∈ relIndCandSet G H S_active ψ (S_active.erase w₀ \ Z_w) w₀ g₀` satisfies
`#(H.neighborFinset x ∩ X) < #Z_w`. -/
lemma card_inter_lt_card_of_subset_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active Z_w : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hZ_sub : Z_w ⊆ G.neighborFinset w₀ ∩ S_active.erase w₀)
    {g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀ \ Z_w))
    {X : Finset W}
    (hX : ∀ z ∈ Z_w, X ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ \ Z_w) z g₀)
    {x : W} (hx : x ∈ relIndCandSet G H S_active ψ (S_active.erase w₀ \ Z_w) w₀ g₀) :
    #(H.neighborFinset x ∩ X) < #Z_w := by
  rcases exists_mem_card_inter_relIndCandSet_lt
    h_bip hH_free hψ hu₀ hw₀ hZ_sub hg₀ hx with ⟨z, hz, hz_lt⟩
  exact lt_of_le_of_lt (card_le_card (inter_subset_inter_left (hX z hz))) hz_lt

/-- **Relative Bipartite Edge-Counting Bound (`#X * d_Y ≤ #Y * (#Z_w - 1)`)**:
Under the hypotheses of `card_inter_lt_card_of_subset_relIndCandSet`, for any
`Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ \ Z_w) w₀ g₀`, if every `y ∈ X` has
`d_Y ≤ #(H.neighborFinset y ∩ Y)`, then `#X * d_Y ≤ #Y * (#Z_w - 1)`. -/
lemma mul_le_mul_pred_of_subset_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active Z_w : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hZ_sub : Z_w ⊆ G.neighborFinset w₀ ∩ S_active.erase w₀)
    {g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀ \ Z_w))
    {X Y : Finset W}
    (hX : ∀ z ∈ Z_w, X ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ \ Z_w) z g₀)
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ \ Z_w) w₀ g₀)
    {d_Y : ℕ} (hd_Y : ∀ y ∈ X, d_Y ≤ #(H.neighborFinset y ∩ Y)) :
    #X * d_Y ≤ #Y * (#Z_w - 1) := by
  have h_lower : #X * d_Y ≤ ∑ y ∈ X, #(H.neighborFinset y ∩ Y) := by
    calc #X * d_Y
      _ = ∑ _ ∈ X, d_Y := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ X, #(H.neighborFinset y ∩ Y) := sum_le_sum hd_Y
  rw [sum_inter_neighborFinset_comm] at h_lower
  have h_upper : (∑ x ∈ Y, #(H.neighborFinset x ∩ X)) ≤ #Y * (#Z_w - 1) := by
    calc (∑ x ∈ Y, #(H.neighborFinset x ∩ X))
      _ ≤ ∑ _x ∈ Y, (#Z_w - 1) := by
        apply sum_le_sum
        intro x hx
        have h_lt := card_inter_lt_card_of_subset_relIndCandSet
          h_bip hH_free hψ hu₀ hw₀ hZ_sub hg₀ hX (hY hx)
        omega
      _ = #Y * (#Z_w - 1) := by rw [sum_const, smul_eq_mul]
  exact le_trans h_lower h_upper

/-- **Punctured Relative Bipartite Greedy-SDR Obstruction Theorem**:
In a bipartite graph `G` and `G`-free graph `H`, let `ψ ∈ copyFunSet G u₀ H`, `u₀, w₀, z₀ ∈ S_active`
with `G.Adj w₀ z₀`, `Z_w ⊆ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀`,
`R_base := (S_active.erase w₀ \ Z_w).erase z₀`, and `g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`.
If `x ∈ relIndCandSet G H S_active ψ R_base w₀ g₀` and
`y ∈ relIndCandSet G H S_active ψ R_base z₀ g₀` satisfy `H.Adj x y`, then there exists `z ∈ Z_w`
such that
`#(H.neighborFinset x ∩ (relIndCandSet G H S_active ψ R_base z g₀).erase y) < #Z_w`. -/
lemma exists_mem_card_inter_erase_relIndCandSet_lt_of_adj
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active Z_w : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀)
    (hZ_sub : Z_w ⊆ (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀)
    {g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ ((S_active.erase w₀ \ Z_w).erase z₀))
    {x y : W}
    (hx : x ∈ relIndCandSet G H S_active ψ ((S_active.erase w₀ \ Z_w).erase z₀) w₀ g₀)
    (hy : y ∈ relIndCandSet G H S_active ψ ((S_active.erase w₀ \ Z_w).erase z₀) z₀ g₀)
    (hadj_xy : H.Adj x y) :
    ∃ z ∈ Z_w,
      #(H.neighborFinset x ∩
        (relIndCandSet G H S_active ψ ((S_active.erase w₀ \ Z_w).erase z₀) z g₀).erase y) < #Z_w := by
  let R_prev := S_active.erase w₀ \ Z_w
  let R_base := R_prev.erase z₀
  have hz₀_ne_w₀ : z₀ ≠ w₀ := (G.ne_of_adj hadj_wz₀).symm
  have hz₀_not_Z : z₀ ∉ Z_w := fun hz => (mem_erase.mp (hZ_sub hz)).1 rfl
  have hz₀_prev : z₀ ∈ R_prev :=
    Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hz₀_ne_w₀, hz₀⟩, hz₀_not_Z⟩
  have hz₀_not_base : z₀ ∉ R_base := notMem_erase z₀ _
  have h_ins_eq : insert z₀ R_base = R_prev := insert_erase hz₀_prev
  have hg_y : Function.update g₀ z₀ y ∈ relIndCopyFunSet G H S_active ψ R_prev := by
    rw [← h_ins_eq]
    exact (update_mem_relIndCopyFunSet_insert_iff hz₀_not_base hg₀ y).mpr hy
  have hx_prev : x ∈ relIndCandSet G H S_active ψ R_prev w₀ (Function.update g₀ z₀ y) := by
    rw [← h_ins_eq]
    exact mem_relIndCandSet_update_of_adj hx hadj_xy
  have hZ_sub' : Z_w ⊆ G.neighborFinset w₀ ∩ S_active.erase w₀ :=
    Subset.trans hZ_sub (erase_subset _ _)
  rcases exists_mem_card_inter_relIndCandSet_lt
    h_bip hH_free hψ hu₀ hw₀ hZ_sub' hg_y hx_prev with ⟨z, hz, hz_lt⟩
  refine ⟨z, hz, ?_⟩
  have hz_N : G.Adj w₀ z := (G.mem_neighborFinset w₀ z).mp (mem_inter.mp (hZ_sub' hz)).1
  have hnadj_zz₀ : ¬ G.Adj z z₀ :=
    not_adj_of_isBipartite_of_adj_of_adj h_bip hz_N.symm hadj_wz₀
  have h_er_sub : (relIndCandSet G H S_active ψ R_base z g₀).erase y ⊆
      relIndCandSet G H S_active ψ R_prev z (Function.update g₀ z₀ y) := by
    intro t ht
    rcases mem_erase.mp ht with ⟨ht_ne_y, ht_cand⟩
    rw [← h_ins_eq]
    exact mem_relIndCandSet_update_of_not_adj hnadj_zz₀ ht_cand ht_ne_y
  exact lt_of_le_of_lt (card_le_card (inter_subset_inter_left h_er_sub)) hz_lt

/-- **Three-Edge Induced Path (`P₄`) Relative Candidate Obstruction Theorem**:
In a bipartite graph `G` and `G`-free graph `H`, let `ψ ∈ copyFunSet G u₀ H`,
`u₀, z₀, w₀, r₀, t₀ ∈ S_active` with `G.Adj z₀ w₀`, `G.Adj z₀ r₀`, `G.Adj r₀ t₀`, `w₀ ≠ r₀`,
`z₀ ≠ t₀`, and `¬ G.Adj w₀ t₀`. Let `R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀`
and `g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`. Then for every
`u ∈ relIndCandSet G H S_active ψ R_base t₀ g₀`,
`s ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀`, and
`x ∈ (relIndCandSet G H S_active ψ R_base w₀ g₀).erase u` with `x ≠ s`, we have
`H.neighborFinset x ∩ H.neighborFinset s ∩ (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u = ∅`. -/
lemma inter_neighborFinset_relIndCandSet_four_path_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u s x : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    (hs : s ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    (hx : x ∈ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    (hx_ne_s : x ≠ s) :
    H.neighborFinset x ∩ H.neighborFinset s ∩
      (relIndCandSet G H S_active ψ
        ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) z₀ g₀).erase u = ∅ := by
  let R₁ := ((S_active.erase z₀).erase w₀).erase r₀
  let R_base := R₁.erase t₀
  have ht₀_ne_r₀ : t₀ ≠ r₀ := (G.ne_of_adj hadj_rt).symm
  have hnadj_wr : ¬ G.Adj w₀ r₀ :=
    not_adj_of_isBipartite_of_adj_of_adj h_bip hadj_zw.symm hadj_zr
  have ht₀_ne_w₀ : t₀ ≠ w₀ := by
    intro rfl
    exact hnadj_wr hadj_rt.symm
  have ht₀_R₁ : t₀ ∈ R₁ :=
    mem_erase.mpr ⟨ht₀_ne_r₀, mem_erase.mpr ⟨ht₀_ne_w₀, mem_erase.mpr ⟨hne_zt.symm, ht₀⟩⟩⟩
  have ht₀_not_base : t₀ ∉ R_base := notMem_erase t₀ _
  have h_ins_eq : insert t₀ R_base = R₁ := insert_erase ht₀_R₁
  have hg_u : Function.update g₀ t₀ u ∈ relIndCopyFunSet G H S_active ψ R₁ := by
    rw [← h_ins_eq]
    exact (update_mem_relIndCopyFunSet_insert_iff ht₀_not_base hg₀ u).mpr hu
  rcases mem_inter.mp hs with ⟨hs_Nu, hs_cand⟩
  have hs_R₁ : s ∈ relIndCandSet G H S_active ψ R₁ r₀ (Function.update g₀ t₀ u) := by
    rw [← h_ins_eq]
    exact mem_relIndCandSet_update_of_adj hs_cand ((H.mem_neighborFinset u s).mp hs_Nu).symm
  rcases mem_erase.mp hx with ⟨hx_ne_u, hx_cand⟩
  have hx_R₁ : x ∈ relIndCandSet G H S_active ψ R₁ w₀ (Function.update g₀ t₀ u) := by
    rw [← h_ins_eq]
    exact mem_relIndCandSet_update_of_not_adj hnadj_wt hx_cand hx_ne_u
  have hnadj_zt : ¬ G.Adj z₀ t₀ :=
    not_adj_of_isBipartite_of_adj_of_adj h_bip hadj_zr hadj_rt
  have hz₀_sub : (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u ⊆
      relIndCandSet G H S_active ψ R₁ z₀ (Function.update g₀ t₀ u) := by
    intro y hy
    rcases mem_erase.mp hy with ⟨hy_ne_u, hy_cand⟩
    rw [← h_ins_eq]
    exact mem_relIndCandSet_update_of_not_adj hnadj_zt hy_cand hy_ne_u
  have h_emp := inter_neighborFinset_relIndCandSet_eq_empty_of_ne
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ hadj_zw hadj_zr hne_wr hg_u hx_R₁ hs_R₁ hx_ne_s
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  rcases mem_inter.mp hy with ⟨hy_xs, hy_er⟩
  have hy_mem : y ∈ H.neighborFinset x ∩ H.neighborFinset s ∩
      relIndCandSet G H S_active ψ R₁ z₀ (Function.update g₀ t₀ u) :=
    mem_inter.mpr ⟨hy_xs, hz₀_sub hy_er⟩
  rw [h_emp] at hy_mem
  exact notMem_empty y hy_mem

/-- **Four-Cycle (`C₄`) Relative Candidate Obstruction Theorem**:
In a bipartite graph `G` and `G`-free graph `H`, let `ψ ∈ copyFunSet G u₀ H`,
`u₀, z₀, w₀, r₀, t₀ ∈ S_active` form a 4-cycle `z₀ - w₀ - t₀ - r₀ - z₀` (`G.Adj z₀ w₀`,
`G.Adj z₀ r₀`, `G.Adj r₀ t₀`, `G.Adj w₀ t₀`, `w₀ ≠ r₀`, `z₀ ≠ t₀`). Let
`R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀` and
`g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`. Then for every
`u ∈ relIndCandSet G H S_active ψ R_base t₀ g₀`,
`s ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀`, and
`x ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base w₀ g₀` with `x ≠ s`, we have
`H.neighborFinset x ∩ H.neighborFinset s ∩ (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u = ∅`. -/
lemma inter_neighborFinset_relIndCandSet_four_cycle_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hadj_wt : G.Adj w₀ t₀) (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u s x : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    (hs : s ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    (hx : x ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀)
    (hx_ne_s : x ≠ s) :
    H.neighborFinset x ∩ H.neighborFinset s ∩
      (relIndCandSet G H S_active ψ
        ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) z₀ g₀).erase u = ∅ := by
  let R₁ := ((S_active.erase z₀).erase w₀).erase r₀
  let R_base := R₁.erase t₀
  have ht₀_ne_r₀ : t₀ ≠ r₀ := (G.ne_of_adj hadj_rt).symm
  have ht₀_ne_w₀ : t₀ ≠ w₀ := (G.ne_of_adj hadj_wt).symm
  have ht₀_R₁ : t₀ ∈ R₁ :=
    mem_erase.mpr ⟨ht₀_ne_r₀, mem_erase.mpr ⟨ht₀_ne_w₀, mem_erase.mpr ⟨hne_zt.symm, ht₀⟩⟩⟩
  have ht₀_not_base : t₀ ∉ R_base := notMem_erase t₀ _
  have h_ins_eq : insert t₀ R_base = R₁ := insert_erase ht₀_R₁
  have hg_u : Function.update g₀ t₀ u ∈ relIndCopyFunSet G H S_active ψ R₁ := by
    rw [← h_ins_eq]
    exact (update_mem_relIndCopyFunSet_insert_iff ht₀_not_base hg₀ u).mpr hu
  rcases mem_inter.mp hs with ⟨hs_Nu, hs_cand⟩
  have hs_R₁ : s ∈ relIndCandSet G H S_active ψ R₁ r₀ (Function.update g₀ t₀ u) := by
    rw [← h_ins_eq]
    exact mem_relIndCandSet_update_of_adj hs_cand ((H.mem_neighborFinset u s).mp hs_Nu).symm
  rcases mem_inter.mp hx with ⟨hx_Nu, hx_cand⟩
  have hx_R₁ : x ∈ relIndCandSet G H S_active ψ R₁ w₀ (Function.update g₀ t₀ u) := by
    rw [← h_ins_eq]
    exact mem_relIndCandSet_update_of_adj hx_cand ((H.mem_neighborFinset u x).mp hx_Nu).symm
  have hnadj_zt : ¬ G.Adj z₀ t₀ :=
    not_adj_of_isBipartite_of_adj_of_adj h_bip hadj_zr hadj_rt
  have hz₀_sub : (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u ⊆
      relIndCandSet G H S_active ψ R₁ z₀ (Function.update g₀ t₀ u) := by
    intro y hy
    rcases mem_erase.mp hy with ⟨hy_ne_u, hy_cand⟩
    rw [← h_ins_eq]
    exact mem_relIndCandSet_update_of_not_adj hnadj_zt hy_cand hy_ne_u
  have h_emp := inter_neighborFinset_relIndCandSet_eq_empty_of_ne
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ hadj_zw hadj_zr hne_wr hg_u hx_R₁ hs_R₁ hx_ne_s
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  rcases mem_inter.mp hy with ⟨hy_xs, hy_er⟩
  have hy_mem : y ∈ H.neighborFinset x ∩ H.neighborFinset s ∩
      relIndCandSet G H S_active ψ R₁ z₀ (Function.update g₀ t₀ u) :=
    mem_inter.mpr ⟨hy_xs, hz₀_sub hy_er⟩
  rw [h_emp] at hy_mem
  exact notMem_empty y hy_mem

/-- Under the hypotheses of `inter_neighborFinset_relIndCandSet_four_path_eq_empty`, if
`y ∈ (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u` is adjacent in `H` to
`x ∈ (relIndCandSet G H S_active ψ R_base w₀ g₀).erase u`, then
`H.neighborFinset y ∩ (H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀) ⊆ {x}`
and has cardinality at most `1`. -/
lemma card_inter_relIndCandSet_four_path_le_one
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u x y : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    (hx : x ∈ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    (hy : y ∈ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) z₀ g₀).erase u)
    (hadj_yx : H.Adj y x) :
    H.neighborFinset y ∩ (H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀) ⊆ {x} ∧
    #(H.neighborFinset y ∩ (H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)) ≤ 1 := by
  let R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀
  have h_sub : H.neighborFinset y ∩
      (H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀) ⊆ {x} := by
    intro s hs
    rcases mem_inter.mp hs with ⟨hs_Ny, hs_Sr⟩
    rw [mem_singleton]
    by_contra hs_ne_x
    have h_emp := inter_neighborFinset_relIndCandSet_four_path_eq_empty
      h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
      hg₀ hu hs_Sr hx (Ne.symm hs_ne_x)
    have hy_mem : y ∈ H.neighborFinset x ∩ H.neighborFinset s ∩
        (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨(H.mem_neighborFinset x y).mpr hadj_yx.symm,
        (H.mem_neighborFinset s y).mpr ((H.mem_neighborFinset y s).mp hs_Ny).symm⟩, hy⟩
    rw [h_emp] at hy_mem
    exact notMem_empty y hy_mem
  exact ⟨h_sub, (card_le_card h_sub).trans (by rw [card_singleton])⟩

/-- **Unit-Codegree Expansion Bound for `P₄` Relative Candidate Sets**:
Under the hypotheses of `card_inter_relIndCandSet_four_path_le_one`, for any
`X_w ⊆ (relIndCandSet G H S_active ψ R_base w₀ g₀).erase u`,
`X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀`, and
`Y_z ⊆ (X_w.biUnion (fun x => H.neighborFinset x)) ∩ (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u`,
if every `s ∈ X_r` has `d_z ≤ #(H.neighborFinset s ∩ Y_z)`, then `#X_r * d_z ≤ #Y_z`. -/
lemma mul_le_card_of_four_path_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r Y_z : Finset W}
    (hX_w : X_w ⊆ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    (hX_r : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    (hY_z : Y_z ⊆ (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (relIndCandSet G H S_active ψ
        ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) z₀ g₀).erase u)
    {d_z : ℕ} (hd_z : ∀ s ∈ X_r, d_z ≤ #(H.neighborFinset s ∩ Y_z)) :
    #X_r * d_z ≤ #Y_z := by
  have h_lower : #X_r * d_z ≤ ∑ s ∈ X_r, #(H.neighborFinset s ∩ Y_z) := by
    calc #X_r * d_z
      _ = ∑ _ ∈ X_r, d_z := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ X_r, #(H.neighborFinset s ∩ Y_z) := sum_le_sum hd_z
  rw [sum_inter_neighborFinset_comm] at h_lower
  have h_upper : (∑ y ∈ Y_z, #(H.neighborFinset y ∩ X_r)) ≤ #Y_z := by
    calc (∑ y ∈ Y_z, #(H.neighborFinset y ∩ X_r))
      _ ≤ ∑ _y ∈ Y_z, 1 := by
        apply sum_le_sum
        intro y hy
        rcases mem_inter.mp (hY_z hy) with ⟨hy_bi, hy_cand_z⟩
        rcases mem_biUnion.mp hy_bi with ⟨x, hx_Xw, hy_Nx⟩
        have h_le_one := (card_inter_relIndCandSet_four_path_le_one
          h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
          hg₀ hu (hX_w hx_Xw) hy_cand_z ((H.mem_neighborFinset x y).mp hy_Nx).symm).2
        exact (card_le_card (inter_subset_inter_left hX_r)).trans h_le_one
      _ = #Y_z := by rw [sum_const, smul_eq_mul, mul_one]
  exact le_trans h_lower h_upper

/-- Under the hypotheses of `inter_neighborFinset_relIndCandSet_four_cycle_eq_empty`, if
`y ∈ (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u` is adjacent in `H` to
`x ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base w₀ g₀`, then
`H.neighborFinset y ∩ (H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀) ⊆ {x}`
and has cardinality at most `1`. -/
lemma card_inter_relIndCandSet_four_cycle_le_one
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hadj_wt : G.Adj w₀ t₀) (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u x y : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    (hx : x ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀)
    (hy : y ∈ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) z₀ g₀).erase u)
    (hadj_yx : H.Adj y x) :
    H.neighborFinset y ∩ (H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀) ⊆ {x} ∧
    #(H.neighborFinset y ∩ (H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)) ≤ 1 := by
  let R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀
  have h_sub : H.neighborFinset y ∩
      (H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀) ⊆ {x} := by
    intro s hs
    rcases mem_inter.mp hs with ⟨hs_Ny, hs_Sr⟩
    rw [mem_singleton]
    by_contra hs_ne_x
    have h_emp := inter_neighborFinset_relIndCandSet_four_cycle_eq_empty
      h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hadj_wt hne_wr hne_zt
      hg₀ hu hs_Sr hx (Ne.symm hs_ne_x)
    have hy_mem : y ∈ H.neighborFinset x ∩ H.neighborFinset s ∩
        (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨(H.mem_neighborFinset x y).mpr hadj_yx.symm,
        (H.mem_neighborFinset s y).mpr ((H.mem_neighborFinset y s).mp hs_Ny).symm⟩, hy⟩
    rw [h_emp] at hy_mem
    exact notMem_empty y hy_mem
  exact ⟨h_sub, (card_le_card h_sub).trans (by rw [card_singleton])⟩

/-- **Unit-Codegree Expansion Bound for `C₄` Relative Candidate Sets**:
Under the hypotheses of `card_inter_relIndCandSet_four_cycle_le_one`, for any
`X_w ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base w₀ g₀`,
`X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀`, and
`Y_z ⊆ (X_w.biUnion (fun x => H.neighborFinset x)) ∩ (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u`,
if every `s ∈ X_r` has `d_z ≤ #(H.neighborFinset s ∩ Y_z)`, then `#X_r * d_z ≤ #Y_z`. -/
lemma mul_le_card_of_four_cycle_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hadj_wt : G.Adj w₀ t₀) (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r Y_z : Finset W}
    (hX_w : X_w ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀)
    (hX_r : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    (hY_z : Y_z ⊆ (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (relIndCandSet G H S_active ψ
        ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) z₀ g₀).erase u)
    {d_z : ℕ} (hd_z : ∀ s ∈ X_r, d_z ≤ #(H.neighborFinset s ∩ Y_z)) :
    #X_r * d_z ≤ #Y_z := by
  have h_lower : #X_r * d_z ≤ ∑ s ∈ X_r, #(H.neighborFinset s ∩ Y_z) := by
    calc #X_r * d_z
      _ = ∑ _ ∈ X_r, d_z := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ X_r, #(H.neighborFinset s ∩ Y_z) := sum_le_sum hd_z
  rw [sum_inter_neighborFinset_comm] at h_lower
  have h_upper : (∑ y ∈ Y_z, #(H.neighborFinset y ∩ X_r)) ≤ #Y_z := by
    calc (∑ y ∈ Y_z, #(H.neighborFinset y ∩ X_r))
      _ ≤ ∑ _y ∈ Y_z, 1 := by
        apply sum_le_sum
        intro y hy
        rcases mem_inter.mp (hY_z hy) with ⟨hy_bi, hy_cand_z⟩
        rcases mem_biUnion.mp hy_bi with ⟨x, hx_Xw, hy_Nx⟩
        have h_le_one := (card_inter_relIndCandSet_four_cycle_le_one
          h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hadj_wt hne_wr hne_zt
          hg₀ hu (hX_w hx_Xw) hy_cand_z ((H.mem_neighborFinset x y).mp hy_Nx).symm).2
        exact (card_le_card (inter_subset_inter_left hX_r)).trans h_le_one
      _ = #Y_z := by rw [sum_const, smul_eq_mul, mul_one]
  exact le_trans h_lower h_upper

/-- **Universal Degree-1 Relative Candidate Set Inclusion**:
Let `R_base ⊆ S_active` and `g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`. If `z₀, r₀ : V` satisfy
`G.neighborFinset z₀ \ S_active ⊆ {r₀}` and `G.neighborFinset z₀ ∩ R_base ⊆ {r₀}`, then
`H.neighborFinset (g₀ r₀) \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ R_base z₀ g₀`. -/
lemma neighborFinset_sdiff_subset_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R_base : Finset V} (hR_sub : R_base ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R_base)
    {z₀ r₀ : V}
    (h_bndry : G.neighborFinset z₀ \ S_active ⊆ {r₀})
    (h_int : G.neighborFinset z₀ ∩ R_base ⊆ {r₀}) :
    H.neighborFinset (g₀ r₀) \ univ.image g₀ ⊆
      relIndCandSet G H S_active ψ R_base z₀ g₀ := by
  rcases mem_relIndCopyFunSet_iff.mp hg₀ with ⟨_, _, _, hg₀_fix⟩
  intro y hy
  rcases Finset.mem_sdiff.mp hy with ⟨hy_N, hy_not_im⟩
  have hadj_y : H.Adj y (g₀ r₀) := ((H.mem_neighborFinset (g₀ r₀) y).mp hy_N).symm
  rw [relIndCandSet, mem_filter]
  refine ⟨mem_univ y, ?_, ?_, ?_⟩
  · rw [boundaryCandSet, mem_filter]
    refine ⟨mem_univ y, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
      have hv_not_R : v ∉ R_base := fun hv_R => (Finset.mem_sdiff.mp hv_sdiff).2 (hR_sub hv_R)
      rw [← hg₀_fix v hv_not_R] at hv_eq
      exact hy_not_im (hv_eq ▸ mem_image_of_mem g₀ (mem_univ v))
    · intro b hb
      have hb_not_R : b ∉ R_base := fun hb_R => (Finset.mem_sdiff.mp hb).2 (hR_sub hb_R)
      have hb_eq : b = r₀ := mem_singleton.mp (h_bndry hb)
      rw [← hg₀_fix b hb_not_R, hb_eq]
      exact hadj_y
  · intro h_im
    exact hy_not_im (image_subset_image (subset_univ R_base) h_im)
  · intro z hz
    have hz_eq : z = r₀ := mem_singleton.mp (h_int hz)
    rw [hz_eq]
    exact hadj_y

/-- **Universal Degree-1 Relative Candidate Set Cardinality Lower Bound**:
Under the hypotheses of `neighborFinset_sdiff_subset_relIndCandSet`,
`H.degree (g₀ r₀) - Fintype.card V ≤ #(relIndCandSet G H S_active ψ R_base z₀ g₀)`. -/
lemma sub_card_le_card_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R_base : Finset V} (hR_sub : R_base ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R_base)
    {z₀ r₀ : V}
    (h_bndry : G.neighborFinset z₀ \ S_active ⊆ {r₀})
    (h_int : G.neighborFinset z₀ ∩ R_base ⊆ {r₀}) :
    H.degree (g₀ r₀) - Fintype.card V ≤
      #(relIndCandSet G H S_active ψ R_base z₀ g₀) := by
  let E := univ.image g₀
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ : Finset V) := card_image_le
      _ = Fintype.card V := card_univ
  have h_inc := neighborFinset_sdiff_subset_relIndCandSet hR_sub hg₀ h_bndry h_int
  have h_sub_union : H.neighborFinset (g₀ r₀) ⊆ (H.neighborFinset (g₀ r₀) \ E) ∪ E := by
    intro y hy
    by_cases hyE : y ∈ E
    · exact mem_union_right _ hyE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyE⟩)
  have h1 := le_trans (card_le_card h_sub_union) (card_union_le _ _)
  have h2 := card_le_card h_inc
  rw [card_neighborFinset_eq_degree] at h1
  dsimp only [E] at h1 h2 hE
  omega

/-- **Self-Membership of `ψ w₀` in `relIndCandSet`**:
For any `ψ ∈ copyFunSet G u₀ H`, any `S_active : Finset V` with `u₀ ∈ S_active`, any
`w₀ ∈ S_active.erase u₀`, and any `R_base ⊆ (S_active.erase u₀).erase w₀`, the original vertex
`ψ w₀` belongs to `relIndCandSet G H S_active ψ R_base w₀ ψ`. -/
lemma mem_relIndCandSet_self_of_subset_erase
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R_base : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active.erase u₀)
    (hR : R_base ⊆ (S_active.erase u₀).erase w₀) :
    ψ w₀ ∈ relIndCandSet G H S_active ψ R_base w₀ ψ := by
  have hR_sub : R_base ⊆ S_active.erase u₀ := Subset.trans hR (erase_subset _ _)
  have h_ins_sub : insert w₀ R_base ⊆ S_active.erase u₀ := insert_subset hw₀ hR_sub
  have hw₀_not_R : w₀ ∉ R_base := fun h => (mem_erase.mp (hR h)).1 rfl
  rw [← update_mem_relIndCopyFunSet_insert_iff hw₀_not_R
    (mem_relIndCopyFunSet_self_of_subset_erase hψ hu₀ hR_sub), Function.update_eq_self]
  exact mem_relIndCopyFunSet_self_of_subset_erase hψ hu₀ h_ins_sub

/-- More generally, for any `g₀ : V → W`, if `w₀ ∈ S_active.erase u₀`, `ψ w₀ ∉ R_base.image g₀`,
and `g₀` agrees with `ψ` on `G.neighborFinset w₀ ∩ R_base` (with `u₀ ∉ G.neighborFinset w₀ ∩ R_base`),
then `ψ w₀ ∈ relIndCandSet G H S_active ψ R_base w₀ g₀`. -/
lemma mem_relIndCandSet_apply_self_of_eqOn_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} {ψ g₀ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R_base : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active.erase u₀)
    (h_not_im : ψ w₀ ∉ R_base.image g₀)
    (hu₀_not_N : u₀ ∉ G.neighborFinset w₀ ∩ R_base)
    (h_eq_N : ∀ z ∈ G.neighborFinset w₀ ∩ R_base, g₀ z = ψ z) :
    ψ w₀ ∈ relIndCandSet G H S_active ψ R_base w₀ g₀ := by
  rcases mem_copyFunSet_iff.mp hψ with ⟨_, hψ_hom⟩
  rcases mem_erase.mp hw₀ with ⟨hw₀_ne, hw₀_S⟩
  rw [relIndCandSet, mem_filter]
  refine ⟨mem_univ (ψ w₀), mem_boundaryCandSet_self hw₀_ne hψ hu₀ hw₀_S, h_not_im, ?_⟩
  intro z hz
  rw [h_eq_N z hz]
  have hz_ne_u₀ : z ≠ u₀ := fun h => hu₀_not_N (h ▸ hz)
  exact hψ_hom w₀ z (deleteIncidenceSet_adj.mpr
    ⟨(G.mem_neighborFinset w₀ z).mp (mem_inter.mp hz).1, hw₀_ne, hz_ne_u₀⟩)

/-- **Characterization of `relIndCandSet` when `G.neighborFinset w₀ ∩ R = ∅`**:
If `w₀` has no neighbors in `R`, then `relIndCandSet G H S_active ψ R w₀ g` is simply
`boundaryCandSet G H S_active ψ w₀ \ R.image g`. -/
lemma relIndCandSet_eq_sdiff_of_inter_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R : Finset V} {ψ g : V → W} {w₀ : V}
    (h_empty : G.neighborFinset w₀ ∩ R = ∅) :
    relIndCandSet G H S_active ψ R w₀ g =
      boundaryCandSet G H S_active ψ w₀ \ R.image g := by
  ext y
  rw [relIndCandSet, mem_filter, Finset.mem_sdiff, h_empty]
  simp only [mem_univ, true_and, notMem_empty, IsEmpty.forall_iff, implies_true, and_true]

/-- **Characterization of `relIndCandSet` over the empty base `R = ∅`**:
`relIndCandSet G H S_active ψ ∅ w₀ g = boundaryCandSet G H S_active ψ w₀`. -/
@[simp]
lemma relIndCandSet_empty
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S_active : Finset V) (ψ : V → W) (w₀ : V) (g : V → W) :
    relIndCandSet G H S_active ψ ∅ w₀ g = boundaryCandSet G H S_active ψ w₀ := by
  rw [relIndCandSet_eq_sdiff_of_inter_eq_empty (inter_empty _), image_empty, sdiff_empty]

/-- **Characterization of `relIndCandSet` when `G.neighborFinset w₀ ∩ R = {s₀}`**:
If `w₀` has a unique neighbor `s₀` in `R`, then `relIndCandSet G H S_active ψ R w₀ g` is
`(boundaryCandSet G H S_active ψ w₀ ∩ H.neighborFinset (g s₀)) \ R.image g`. -/
lemma relIndCandSet_eq_inter_neighborFinset_sdiff_of_inter_eq_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R : Finset V} {ψ g : V → W} {w₀ s₀ : V}
    (h_sing : G.neighborFinset w₀ ∩ R = {s₀}) :
    relIndCandSet G H S_active ψ R w₀ g =
      (boundaryCandSet G H S_active ψ w₀ ∩ H.neighborFinset (g s₀)) \ R.image g := by
  ext y
  rw [relIndCandSet, mem_filter, Finset.mem_sdiff, mem_inter, h_sing]
  simp only [mem_univ, true_and, mem_singleton, forall_eq, H.mem_neighborFinset]
  constructor
  · rintro ⟨hy_b, hy_not_R, hadj⟩
    exact ⟨⟨hy_b, hadj.symm⟩, hy_not_R⟩
  · rintro ⟨⟨hy_b, hadj⟩, hy_not_R⟩
    exact ⟨hy_b, hy_not_R, hadj.symm⟩

/-- **Characterization of `boundaryCandSet` when `G.neighborFinset w₀ \ S_active = ∅`**:
If `w₀` has no boundary neighbors outside `S_active`, then `boundaryCandSet G H S_active ψ w₀`
is `univ \ (univ \ S_active).image ψ`. -/
lemma boundaryCandSet_eq_sdiff_of_sdiff_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active : Finset V} {ψ : V → W} {w₀ : V}
    (h_empty : G.neighborFinset w₀ \ S_active = ∅) :
    boundaryCandSet G H S_active ψ w₀ = univ \ (univ \ S_active).image ψ := by
  ext y
  rw [boundaryCandSet, mem_filter, Finset.mem_sdiff, h_empty]
  simp only [mem_univ, true_and, notMem_empty, IsEmpty.forall_iff, implies_true, and_true]

/-- **Characterization of `boundaryCandSet` when `G.neighborFinset w₀ \ S_active = {b₀}`**:
If `w₀` has a unique boundary neighbor `b₀` outside `S_active`, then
`boundaryCandSet G H S_active ψ w₀` is `H.neighborFinset (ψ b₀) \ (univ \ S_active).image ψ`. -/
lemma boundaryCandSet_eq_neighborFinset_sdiff_of_sdiff_eq_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active : Finset V} {ψ : V → W} {w₀ b₀ : V}
    (h_sing : G.neighborFinset w₀ \ S_active = {b₀}) :
    boundaryCandSet G H S_active ψ w₀ =
      H.neighborFinset (ψ b₀) \ (univ \ S_active).image ψ := by
  ext y
  rw [boundaryCandSet, mem_filter, Finset.mem_sdiff, h_sing]
  simp only [mem_univ, true_and, mem_singleton, forall_eq, H.mem_neighborFinset]
  constructor
  · rintro ⟨hy_not_im, hadj⟩
    exact ⟨hadj.symm, hy_not_im⟩
  · rintro ⟨hadj, hy_not_im⟩
    exact ⟨hy_not_im, hadj.symm⟩

/-- **Universal Degree-0 Relative Candidate Set Inclusion**:
Let `R_base ⊆ S_active` and `g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`. If `z₀ : V` satisfies
`G.neighborFinset z₀ ⊆ S_active \ R_base` (so `z₀` has no neighbors outside `S_active` and no
neighbors in `R_base`), then
`univ \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ R_base z₀ g₀`. -/
lemma univ_sdiff_subset_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R_base : Finset V} (hR_sub : R_base ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R_base)
    {z₀ : V} (hz₀_sub : G.neighborFinset z₀ ⊆ S_active \ R_base) :
    univ \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ R_base z₀ g₀ := by
  rcases mem_relIndCopyFunSet_iff.mp hg₀ with ⟨_, _, _, hg₀_fix⟩
  have h_bndry : G.neighborFinset z₀ \ S_active = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro b hb
    rcases Finset.mem_sdiff.mp hb with ⟨hb_N, hb_not_S⟩
    exact hb_not_S (Finset.mem_sdiff.mp (hz₀_sub hb_N)).1
  have h_int : G.neighborFinset z₀ ∩ R_base = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro b hb
    rcases mem_inter.mp hb with ⟨hb_N, hb_R⟩
    exact (Finset.mem_sdiff.mp (hz₀_sub hb_N)).2 hb_R
  rw [relIndCandSet_eq_sdiff_of_inter_eq_empty h_int,
    boundaryCandSet_eq_sdiff_of_sdiff_eq_empty h_bndry]
  intro y hy
  rcases Finset.mem_sdiff.mp hy with ⟨hy_univ, hy_not_im⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hy_univ, ?_⟩, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
    have hv_not_R : v ∉ R_base := fun hv_R => (Finset.mem_sdiff.mp hv_sdiff).2 (hR_sub hv_R)
    rw [← hg₀_fix v hv_not_R] at hv_eq
    exact hy_not_im (hv_eq ▸ mem_image_of_mem g₀ (mem_univ v))
  · intro h_im
    exact hy_not_im (image_subset_image (subset_univ R_base) h_im)

/-- **Universal Degree-0 Relative Candidate Set Cardinality Lower Bound**:
Under the hypotheses of `univ_sdiff_subset_relIndCandSet`,
`Fintype.card W - Fintype.card V ≤ #(relIndCandSet G H S_active ψ R_base z₀ g₀)`. -/
lemma sub_card_le_card_relIndCandSet_of_subset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R_base : Finset V} (hR_sub : R_base ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R_base)
    {z₀ : V} (hz₀_sub : G.neighborFinset z₀ ⊆ S_active \ R_base) :
    Fintype.card W - Fintype.card V ≤
      #(relIndCandSet G H S_active ψ R_base z₀ g₀) := by
  let E := univ.image g₀
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ : Finset V) := card_image_le
      _ = Fintype.card V := card_univ
  have h_inc := univ_sdiff_subset_relIndCandSet hR_sub hg₀ hz₀_sub
  have h_sub_union : (univ : Finset W) ⊆ (univ \ E) ∪ E := by
    intro y hy
    by_cases hyE : y ∈ E
    · exact mem_union_right _ hyE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyE⟩)
  have h1 := le_trans (card_le_card h_sub_union) (card_union_le _ _)
  have h2 := card_le_card h_inc
  rw [card_univ] at h1
  dsimp only [E] at h1 h2 hE
  omega

/-- **Degree-2 Vertex Codegree Bound for `P₃` Relative Candidate Sets**:
Under the hypotheses of `inter_neighborFinset_relIndCandSet_eq_empty_of_ne`, if the middle vertex
`w₀` has `G.neighborFinset w₀ ⊆ {z₀, z₁}`, then for any distinct candidates
`y ∈ relIndCandSet G H S_active ψ R_base z₀ g₀` and `t ∈ relIndCandSet G H S_active ψ R_base z₁ g₀`
(`y ≠ t`), their common neighborhood in `H` is contained in `univ.image g₀` and has cardinality
at most `Fintype.card V`. -/
lemma inter_neighborFinset_subset_image_of_relIndCandSet_of_subset_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_zz : z₀ ≠ z₁)
    (hw₀_deg2 : G.neighborFinset w₀ ⊆ {z₀, z₁})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁))
    {y t : W}
    (hy : y ∈ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    (ht : t ∈ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀)
    (hy_ne_t : y ≠ t) :
    H.neighborFinset y ∩ H.neighborFinset t ⊆ univ.image g₀ ∧
    #(H.neighborFinset y ∩ H.neighborFinset t) ≤ Fintype.card V := by
  let R_base := ((S_active.erase w₀).erase z₀).erase z₁
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _))
  have hw₀_sdiff : G.neighborFinset w₀ ⊆ S_active \ R_base := by
    intro v hv
    rcases mem_insert.mp (hw₀_deg2 hv) with rfl | hv_z₁
    · refine Finset.mem_sdiff.mpr ⟨hz₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
    · rw [mem_singleton.mp hv_z₁]
      exact Finset.mem_sdiff.mpr ⟨hz₁, notMem_erase z₁ _⟩
  have h_inc := univ_sdiff_subset_relIndCandSet hR_sub hg₀ hw₀_sdiff
  have h_emp := inter_neighborFinset_relIndCandSet_eq_empty_of_ne
    h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hg₀ hy ht hy_ne_t
  have h_sub : H.neighborFinset y ∩ H.neighborFinset t ⊆ univ.image g₀ := by
    intro x hx
    by_contra hx_not_im
    have hx_cand : x ∈ relIndCandSet G H S_active ψ R_base w₀ g₀ :=
      h_inc (Finset.mem_sdiff.mpr ⟨mem_univ x, hx_not_im⟩)
    have hx_mem : x ∈ H.neighborFinset y ∩ H.neighborFinset t ∩
        relIndCandSet G H S_active ψ R_base w₀ g₀ :=
      mem_inter.mpr ⟨hx, hx_cand⟩
    rw [h_emp] at hx_mem
    exact notMem_empty x hx_mem
  refine ⟨h_sub, ?_⟩
  calc #(H.neighborFinset y ∩ H.neighborFinset t)
    _ ≤ #(univ.image g₀) := card_le_card h_sub
    _ ≤ #(univ : Finset V) := card_image_le
    _ = Fintype.card V := card_univ

/-- **Degree-2 Vertex Codegree Bound for `P₄` Relative Candidate Sets**:
Under the hypotheses of `inter_neighborFinset_relIndCandSet_four_path_eq_empty`, if `z₀` has
`G.neighborFinset z₀ ⊆ {w₀, r₀}`, then `H.neighborFinset x ∩ H.neighborFinset s` is contained in
`insert u (univ.image g₀)` and has cardinality at most `Fintype.card V + 1`. -/
lemma inter_neighborFinset_subset_insert_image_of_four_path_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u s x : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    (hs : s ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    (hx : x ∈ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    (hx_ne_s : x ≠ s) :
    H.neighborFinset x ∩ H.neighborFinset s ⊆ insert u (univ.image g₀) ∧
    #(H.neighborFinset x ∩ H.neighborFinset s) ≤ Fintype.card V + 1 := by
  let R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _)
      (Subset.trans (erase_subset _ _) (erase_subset _ _)))
  have hz₀_sdiff : G.neighborFinset z₀ ⊆ S_active \ R_base := by
    intro v hv
    rcases mem_insert.mp (hz₀_deg2 hv) with rfl | hv_r₀
    · refine Finset.mem_sdiff.mpr ⟨hw₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
    · rw [mem_singleton.mp hv_r₀]
      refine Finset.mem_sdiff.mpr ⟨hr₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have h_inc := univ_sdiff_subset_relIndCandSet hR_sub hg₀ hz₀_sdiff
  have h_emp := inter_neighborFinset_relIndCandSet_four_path_eq_empty
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
    hg₀ hu hs hx hx_ne_s
  have h_sub : H.neighborFinset x ∩ H.neighborFinset s ⊆ insert u (univ.image g₀) := by
    intro y hy
    by_contra hy_not_ins
    have hy_ne_u : y ≠ u := fun h => hy_not_ins (h ▸ mem_insert_self y _)
    have hy_not_im : y ∉ univ.image g₀ := fun h => hy_not_ins (mem_insert_of_mem h)
    have hy_cand : y ∈ (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u :=
      mem_erase.mpr ⟨hy_ne_u, h_inc (Finset.mem_sdiff.mpr ⟨mem_univ y, hy_not_im⟩)⟩
    have hy_mem : y ∈ H.neighborFinset x ∩ H.neighborFinset s ∩
        (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u :=
      mem_inter.mpr ⟨hy, hy_cand⟩
    rw [h_emp] at hy_mem
    exact notMem_empty y hy_mem
  refine ⟨h_sub, ?_⟩
  calc #(H.neighborFinset x ∩ H.neighborFinset s)
    _ ≤ #(insert u (univ.image g₀)) := card_le_card h_sub
    _ ≤ #(univ.image g₀) + 1 := card_insert_le _ _
    _ ≤ #(univ : Finset V) + 1 := Nat.add_le_add_right card_image_le 1
    _ = Fintype.card V + 1 := by rw [card_univ]

/-- **Degree-2 Vertex Codegree Bound for `C₄` Relative Candidate Sets**:
Under the hypotheses of `inter_neighborFinset_relIndCandSet_four_cycle_eq_empty`, if `z₀` has
`G.neighborFinset z₀ ⊆ {w₀, r₀}`, then `H.neighborFinset x ∩ H.neighborFinset s` is contained in
`insert u (univ.image g₀)` and has cardinality at most `Fintype.card V + 1`. -/
lemma inter_neighborFinset_subset_insert_image_of_four_cycle_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hadj_wt : G.Adj w₀ t₀) (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u s x : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    (hs : s ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    (hx : x ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀)
    (hx_ne_s : x ≠ s) :
    H.neighborFinset x ∩ H.neighborFinset s ⊆ insert u (univ.image g₀) ∧
    #(H.neighborFinset x ∩ H.neighborFinset s) ≤ Fintype.card V + 1 := by
  let R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _)
      (Subset.trans (erase_subset _ _) (erase_subset _ _)))
  have hz₀_sdiff : G.neighborFinset z₀ ⊆ S_active \ R_base := by
    intro v hv
    rcases mem_insert.mp (hz₀_deg2 hv) with rfl | hv_r₀
    · refine Finset.mem_sdiff.mpr ⟨hw₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
    · rw [mem_singleton.mp hv_r₀]
      refine Finset.mem_sdiff.mpr ⟨hr₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have h_inc := univ_sdiff_subset_relIndCandSet hR_sub hg₀ hz₀_sdiff
  have h_emp := inter_neighborFinset_relIndCandSet_four_cycle_eq_empty
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hadj_wt hne_wr hne_zt
    hg₀ hu hs hx hx_ne_s
  have h_sub : H.neighborFinset x ∩ H.neighborFinset s ⊆ insert u (univ.image g₀) := by
    intro y hy
    by_contra hy_not_ins
    have hy_ne_u : y ≠ u := fun h => hy_not_ins (h ▸ mem_insert_self y _)
    have hy_not_im : y ∉ univ.image g₀ := fun h => hy_not_ins (mem_insert_of_mem h)
    have hy_cand : y ∈ (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u :=
      mem_erase.mpr ⟨hy_ne_u, h_inc (Finset.mem_sdiff.mpr ⟨mem_univ y, hy_not_im⟩)⟩
    have hy_mem : y ∈ H.neighborFinset x ∩ H.neighborFinset s ∩
        (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u :=
      mem_inter.mpr ⟨hy, hy_cand⟩
    rw [h_emp] at hy_mem
    exact notMem_empty y hy_mem
  refine ⟨h_sub, ?_⟩
  calc #(H.neighborFinset x ∩ H.neighborFinset s)
    _ ≤ #(insert u (univ.image g₀)) := card_le_card h_sub
    _ ≤ #(univ.image g₀) + 1 := card_insert_le _ _
    _ ≤ #(univ : Finset V) + 1 := Nat.add_le_add_right card_image_le 1
    _ = Fintype.card V + 1 := by rw [card_univ]

/-- **Degree-2 Vertex Neighborhood-Union Bound for `P₃` Relative Candidate Sets**:
Under the hypotheses of `biUnion_neighborFinset_inter_relIndCandSet_eq_empty_of_disjoint`, if
`G.neighborFinset w₀ ⊆ {z₀, z₁}`, then for any disjoint subsets
`X₀ ⊆ relIndCandSet G H S_active ψ R_base z₀ g₀` and
`X₁ ⊆ relIndCandSet G H S_active ψ R_base z₁ g₀` (`Disjoint X₀ X₁`), the intersection of their
neighborhood unions in `H` is contained in `univ.image g₀` and has cardinality at most
`Fintype.card V`. -/
lemma biUnion_neighborFinset_inter_subset_image_of_relIndCandSet_of_subset_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_zz : z₀ ≠ z₁)
    (hw₀_deg2 : G.neighborFinset w₀ ⊆ {z₀, z₁})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁))
    {X₀ X₁ : Finset W}
    (hX₀ : X₀ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    (hX₁ : X₁ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀)
    (h_disj : Disjoint X₀ X₁) :
    (X₀.biUnion (fun y => H.neighborFinset y)) ∩
      (X₁.biUnion (fun t => H.neighborFinset t)) ⊆ univ.image g₀ ∧
    #((X₀.biUnion (fun y => H.neighborFinset y)) ∩
      (X₁.biUnion (fun t => H.neighborFinset t))) ≤ Fintype.card V := by
  have h_sub : (X₀.biUnion (fun y => H.neighborFinset y)) ∩
      (X₁.biUnion (fun t => H.neighborFinset t)) ⊆ univ.image g₀ := by
    intro x hx
    rcases mem_inter.mp hx with ⟨hx₀, hx₁⟩
    rcases mem_biUnion.mp hx₀ with ⟨y, hy_X₀, hx_Ny⟩
    rcases mem_biUnion.mp hx₁ with ⟨t, ht_X₁, hx_Nt⟩
    have hy_ne_t : y ≠ t := fun h => Finset.disjoint_left.mp h_disj hy_X₀ (h ▸ ht_X₁)
    exact (inter_neighborFinset_subset_image_of_relIndCandSet_of_subset_pair
      h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hw₀_deg2 hg₀
      (hX₀ hy_X₀) (hX₁ ht_X₁) hy_ne_t).1 (mem_inter.mpr ⟨hx_Ny, hx_Nt⟩)
  refine ⟨h_sub, ?_⟩
  calc #((X₀.biUnion (fun y => H.neighborFinset y)) ∩
        (X₁.biUnion (fun t => H.neighborFinset t)))
    _ ≤ #(univ.image g₀) := card_le_card h_sub
    _ ≤ #(univ : Finset V) := card_image_le
    _ = Fintype.card V := card_univ

/-- **Disjoint Candidate-Set Neighborhood Union Theorem for `P₄`**:
Under the hypotheses of `inter_neighborFinset_relIndCandSet_four_path_eq_empty`, for any disjoint
subsets `X_w ⊆ (relIndCandSet G H S_active ψ R_base w₀ g₀).erase u` and
`X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀` (`Disjoint X_w X_r`),
their neighborhood unions in `H` have empty intersection inside
`(relIndCandSet G H S_active ψ R_base z₀ g₀).erase u`. -/
lemma biUnion_neighborFinset_inter_four_path_relIndCandSet_eq_empty_of_disjoint
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    (hX_r : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    (h_disj : Disjoint X_w X_r) :
    (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ∩
      (relIndCandSet G H S_active ψ
        ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) z₀ g₀).erase u = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  rcases mem_inter.mp hy with ⟨hy_bi, hy_cand_z⟩
  rcases mem_inter.mp hy_bi with ⟨hy_w, hy_r⟩
  rcases mem_biUnion.mp hy_w with ⟨x, hx_Xw, hy_Nx⟩
  rcases mem_biUnion.mp hy_r with ⟨s, hs_Xr, hy_Ns⟩
  have hx_ne_s : x ≠ s := fun h => Finset.disjoint_left.mp h_disj hx_Xw (h ▸ hs_Xr)
  have h_emp := inter_neighborFinset_relIndCandSet_four_path_eq_empty
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
    hg₀ hu (hX_r hs_Xr) (hX_w hx_Xw) hx_ne_s
  have hy_mem : y ∈ H.neighborFinset x ∩ H.neighborFinset s ∩
      (relIndCandSet G H S_active ψ
        ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) z₀ g₀).erase u :=
    mem_inter.mpr ⟨mem_inter.mpr ⟨hy_Nx, hy_Ns⟩, hy_cand_z⟩
  rw [h_emp] at hy_mem
  exact notMem_empty y hy_mem

/-- **Degree-2 Vertex Neighborhood-Union Bound for `P₄` Relative Candidate Sets**:
Under the hypotheses of `biUnion_neighborFinset_inter_four_path_relIndCandSet_eq_empty_of_disjoint`,
if `G.neighborFinset z₀ ⊆ {w₀, r₀}`, then the intersection of the neighborhood unions of `X_w` and
`X_r` in `H` is contained in `insert u (univ.image g₀)` and has cardinality at most
`Fintype.card V + 1`. -/
lemma biUnion_neighborFinset_inter_subset_insert_image_of_four_path_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    (hX_r : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    (h_disj : Disjoint X_w X_r) :
    (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ⊆ insert u (univ.image g₀) ∧
    #((X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s))) ≤ Fintype.card V + 1 := by
  have h_sub : (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ⊆ insert u (univ.image g₀) := by
    intro y hy
    rcases mem_inter.mp hy with ⟨hy_w, hy_r⟩
    rcases mem_biUnion.mp hy_w with ⟨x, hx_Xw, hy_Nx⟩
    rcases mem_biUnion.mp hy_r with ⟨s, hs_Xr, hy_Ns⟩
    have hx_ne_s : x ≠ s := fun h => Finset.disjoint_left.mp h_disj hx_Xw (h ▸ hs_Xr)
    exact (inter_neighborFinset_subset_insert_image_of_four_path_relIndCandSet
      h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
      hz₀_deg2 hg₀ hu (hX_r hs_Xr) (hX_w hx_Xw) hx_ne_s).1 (mem_inter.mpr ⟨hy_Nx, hy_Ns⟩)
  refine ⟨h_sub, ?_⟩
  calc #((X_w.biUnion (fun x => H.neighborFinset x)) ∩
        (X_r.biUnion (fun s => H.neighborFinset s)))
    _ ≤ #(insert u (univ.image g₀)) := card_le_card h_sub
    _ ≤ #(univ.image g₀) + 1 := card_insert_le _ _
    _ ≤ #(univ : Finset V) + 1 := Nat.add_le_add_right card_image_le 1
    _ = Fintype.card V + 1 := by rw [card_univ]

/-- **Disjoint Candidate-Set Neighborhood Union Theorem for `C₄`**:
Under the hypotheses of `inter_neighborFinset_relIndCandSet_four_cycle_eq_empty`, for any disjoint
subsets `X_w ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base w₀ g₀` and
`X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀` (`Disjoint X_w X_r`),
their neighborhood unions in `H` have empty intersection inside
`(relIndCandSet G H S_active ψ R_base z₀ g₀).erase u`. -/
lemma biUnion_neighborFinset_inter_four_cycle_relIndCandSet_eq_empty_of_disjoint
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hadj_wt : G.Adj w₀ t₀) (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀)
    (hX_r : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    (h_disj : Disjoint X_w X_r) :
    (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ∩
      (relIndCandSet G H S_active ψ
        ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) z₀ g₀).erase u = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  rcases mem_inter.mp hy with ⟨hy_bi, hy_cand_z⟩
  rcases mem_inter.mp hy_bi with ⟨hy_w, hy_r⟩
  rcases mem_biUnion.mp hy_w with ⟨x, hx_Xw, hy_Nx⟩
  rcases mem_biUnion.mp hy_r with ⟨s, hs_Xr, hy_Ns⟩
  have hx_ne_s : x ≠ s := fun h => Finset.disjoint_left.mp h_disj hx_Xw (h ▸ hs_Xr)
  have h_emp := inter_neighborFinset_relIndCandSet_four_cycle_eq_empty
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hadj_wt hne_wr hne_zt
    hg₀ hu (hX_r hs_Xr) (hX_w hx_Xw) hx_ne_s
  have hy_mem : y ∈ H.neighborFinset x ∩ H.neighborFinset s ∩
      (relIndCandSet G H S_active ψ
        ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) z₀ g₀).erase u :=
    mem_inter.mpr ⟨mem_inter.mpr ⟨hy_Nx, hy_Ns⟩, hy_cand_z⟩
  rw [h_emp] at hy_mem
  exact notMem_empty y hy_mem

/-- **Degree-2 Vertex Neighborhood-Union Bound for `C₄` Relative Candidate Sets**:
Under the hypotheses of `biUnion_neighborFinset_inter_four_cycle_relIndCandSet_eq_empty_of_disjoint`,
if `G.neighborFinset z₀ ⊆ {w₀, r₀}`, then the intersection of the neighborhood unions of `X_w` and
`X_r` in `H` is contained in `insert u (univ.image g₀)` and has cardinality at most
`Fintype.card V + 1`. -/
lemma biUnion_neighborFinset_inter_subset_insert_image_of_four_cycle_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hadj_wt : G.Adj w₀ t₀) (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀)
    (hX_r : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    (h_disj : Disjoint X_w X_r) :
    (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ⊆ insert u (univ.image g₀) ∧
    #((X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s))) ≤ Fintype.card V + 1 := by
  have h_sub : (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ⊆ insert u (univ.image g₀) := by
    intro y hy
    rcases mem_inter.mp hy with ⟨hy_w, hy_r⟩
    rcases mem_biUnion.mp hy_w with ⟨x, hx_Xw, hy_Nx⟩
    rcases mem_biUnion.mp hy_r with ⟨s, hs_Xr, hy_Ns⟩
    have hx_ne_s : x ≠ s := fun h => Finset.disjoint_left.mp h_disj hx_Xw (h ▸ hs_Xr)
    exact (inter_neighborFinset_subset_insert_image_of_four_cycle_relIndCandSet
      h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hadj_wt hne_wr hne_zt
      hz₀_deg2 hg₀ hu (hX_r hs_Xr) (hX_w hx_Xw) hx_ne_s).1 (mem_inter.mpr ⟨hy_Nx, hy_Ns⟩)
  refine ⟨h_sub, ?_⟩
  calc #((X_w.biUnion (fun x => H.neighborFinset x)) ∩
        (X_r.biUnion (fun s => H.neighborFinset s)))
    _ ≤ #(insert u (univ.image g₀)) := card_le_card h_sub
    _ ≤ #(univ.image g₀) + 1 := card_insert_le _ _
    _ ≤ #(univ : Finset V) + 1 := Nat.add_le_add_right card_image_le 1
    _ = Fintype.card V + 1 := by rw [card_univ]

/-- **Degree-2 Vertex Bipartite Expansion Bound for `P₃` Relative Candidate Sets**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_image_of_relIndCandSet_of_subset_pair`,
if every `t ∈ X₁` has `d₁ ≤ #(H.neighborFinset t ∩ (X₀.biUnion H.neighborFinset))`, then
`#X₁ * (d₁ - Fintype.card V) ≤ #(X₀.biUnion H.neighborFinset)`. -/
lemma mul_sub_card_le_card_biUnion_of_relIndCandSet_of_subset_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_zz : z₀ ≠ z₁)
    (hw₀_deg2 : G.neighborFinset w₀ ⊆ {z₀, z₁})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁))
    {X₀ X₁ : Finset W}
    (hX₀ : X₀ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    (hX₁ : X₁ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀)
    {d₁ : ℕ}
    (hd₁ : ∀ t ∈ X₁, d₁ ≤ #(H.neighborFinset t ∩ (X₀.biUnion (fun y => H.neighborFinset y)))) :
    #X₁ * (d₁ - Fintype.card V) ≤ #(X₀.biUnion (fun y => H.neighborFinset y)) := by
  let R_base := ((S_active.erase w₀).erase z₀).erase z₁
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _))
  have hw₀_sdiff : G.neighborFinset w₀ ⊆ S_active \ R_base := by
    intro v hv
    rcases mem_insert.mp (hw₀_deg2 hv) with rfl | hv_z₁
    · refine Finset.mem_sdiff.mpr ⟨hz₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
    · rw [mem_singleton.mp hv_z₁]
      exact Finset.mem_sdiff.mpr ⟨hz₁, notMem_erase z₁ _⟩
  have h_inc := univ_sdiff_subset_relIndCandSet hR_sub hg₀ hw₀_sdiff
  let E := univ.image g₀
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ : Finset V) := card_image_le
      _ = Fintype.card V := card_univ
  let Y := (X₀.biUnion (fun y => H.neighborFinset y)) \ E
  have hY_sub : Y ⊆ (X₀.biUnion (fun y => H.neighborFinset y)) ∩
      relIndCandSet G H S_active ψ R_base w₀ g₀ := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx_bi, hx_not_E⟩
    exact mem_inter.mpr ⟨hx_bi, h_inc (Finset.mem_sdiff.mpr ⟨mem_univ x, hx_not_E⟩)⟩
  have hd₁_Y : ∀ t ∈ X₁, d₁ - Fintype.card V ≤ #(H.neighborFinset t ∩ Y) := by
    intro t ht
    have h_sub_u : H.neighborFinset t ∩ (X₀.biUnion (fun y => H.neighborFinset y)) ⊆
        (H.neighborFinset t ∩ Y) ∪ E := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hx_Nt, hx_bi⟩
      by_cases hxE : x ∈ E
      · exact mem_union_right _ hxE
      · exact mem_union_left _ (mem_inter.mpr ⟨hx_Nt, Finset.mem_sdiff.mpr ⟨hx_bi, hxE⟩⟩)
    have h1 := le_trans (hd₁ t ht) (le_trans (card_le_card h_sub_u) (card_union_le _ _))
    omega
  calc #X₁ * (d₁ - Fintype.card V)
    _ ≤ #Y := mul_le_card_of_subset_biUnion_relIndCandSet
        h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hg₀ hX₀ hX₁ hY_sub hd₁_Y
    _ ≤ #(X₀.biUnion (fun y => H.neighborFinset y)) := card_le_card sdiff_subset

/-- **Degree-2 Vertex Bipartite Expansion Bound for `P₄` Relative Candidate Sets**:
Under the hypotheses of `inter_neighborFinset_subset_insert_image_of_four_path_relIndCandSet`,
for any `X_w ⊆ (relIndCandSet G H S_active ψ R_base w₀ g₀).erase u` and
`X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀`, if every `s ∈ X_r` has
`d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion H.neighborFinset))`, then
`#X_r * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion H.neighborFinset)`. -/
lemma mul_sub_card_le_card_biUnion_of_four_path_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    (hX_r : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    {d_z : ℕ}
    (hd_z : ∀ s ∈ X_r, d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)))) :
    #X_r * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion (fun x => H.neighborFinset x)) := by
  let R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _)
      (Subset.trans (erase_subset _ _) (erase_subset _ _)))
  have hz₀_sdiff : G.neighborFinset z₀ ⊆ S_active \ R_base := by
    intro v hv
    rcases mem_insert.mp (hz₀_deg2 hv) with rfl | hv_r₀
    · refine Finset.mem_sdiff.mpr ⟨hw₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
    · rw [mem_singleton.mp hv_r₀]
      refine Finset.mem_sdiff.mpr ⟨hr₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have h_inc := univ_sdiff_subset_relIndCandSet hR_sub hg₀ hz₀_sdiff
  let E := insert u (univ.image g₀)
  have hE : #E ≤ Fintype.card V + 1 := by
    calc #E ≤ #(univ.image g₀) + 1 := card_insert_le _ _
      _ ≤ #(univ : Finset V) + 1 := Nat.add_le_add_right card_image_le 1
      _ = Fintype.card V + 1 := by rw [card_univ]
  let Y_z := (X_w.biUnion (fun x => H.neighborFinset x)) \ E
  have hY_sub : Y_z ⊆ (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy_bi, hy_not_E⟩
    have hy_ne_u : y ≠ u := by rintro rfl; exact hy_not_E (mem_insert_self _ _)
    have hy_not_im : y ∉ univ.image g₀ := fun h => hy_not_E (mem_insert_of_mem h)
    exact mem_inter.mpr ⟨hy_bi,
      mem_erase.mpr ⟨hy_ne_u, h_inc (Finset.mem_sdiff.mpr ⟨mem_univ y, hy_not_im⟩)⟩⟩
  have hd_Y : ∀ s ∈ X_r, d_z - (Fintype.card V + 1) ≤ #(H.neighborFinset s ∩ Y_z) := by
    intro s hs
    have h_sub_u : H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)) ⊆
        (H.neighborFinset s ∩ Y_z) ∪ E := by
      intro y hy
      rcases mem_inter.mp hy with ⟨hy_Ns, hy_bi⟩
      by_cases hyE : y ∈ E
      · exact mem_union_right _ hyE
      · exact mem_union_left _ (mem_inter.mpr ⟨hy_Ns, Finset.mem_sdiff.mpr ⟨hy_bi, hyE⟩⟩)
    have h1 := le_trans (hd_z s hs) (le_trans (card_le_card h_sub_u) (card_union_le _ _))
    omega
  calc #X_r * (d_z - (Fintype.card V + 1))
    _ ≤ #Y_z := mul_le_card_of_four_path_relIndCandSet
        h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
        hg₀ hu hX_w hX_r hY_sub hd_Y
    _ ≤ #(X_w.biUnion (fun x => H.neighborFinset x)) := card_le_card sdiff_subset

/-- **Degree-2 Vertex Bipartite Expansion Bound for `C₄` Relative Candidate Sets**:
Under the hypotheses of `inter_neighborFinset_subset_insert_image_of_four_cycle_relIndCandSet`,
for any `X_w ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base w₀ g₀` and
`X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀`, if every `s ∈ X_r` has
`d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion H.neighborFinset))`, then
`#X_r * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion H.neighborFinset)`. -/
lemma mul_sub_card_le_card_biUnion_of_four_cycle_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hadj_wt : G.Adj w₀ t₀) (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀)
    (hX_r : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀)
    {d_z : ℕ}
    (hd_z : ∀ s ∈ X_r, d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)))) :
    #X_r * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion (fun x => H.neighborFinset x)) := by
  let R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _)
      (Subset.trans (erase_subset _ _) (erase_subset _ _)))
  have hz₀_sdiff : G.neighborFinset z₀ ⊆ S_active \ R_base := by
    intro v hv
    rcases mem_insert.mp (hz₀_deg2 hv) with rfl | hv_r₀
    · refine Finset.mem_sdiff.mpr ⟨hw₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
    · rw [mem_singleton.mp hv_r₀]
      refine Finset.mem_sdiff.mpr ⟨hr₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have h_inc := univ_sdiff_subset_relIndCandSet hR_sub hg₀ hz₀_sdiff
  let E := insert u (univ.image g₀)
  have hE : #E ≤ Fintype.card V + 1 := by
    calc #E ≤ #(univ.image g₀) + 1 := card_insert_le _ _
      _ ≤ #(univ : Finset V) + 1 := Nat.add_le_add_right card_image_le 1
      _ = Fintype.card V + 1 := by rw [card_univ]
  let Y_z := (X_w.biUnion (fun x => H.neighborFinset x)) \ E
  have hY_sub : Y_z ⊆ (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (relIndCandSet G H S_active ψ R_base z₀ g₀).erase u := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy_bi, hy_not_E⟩
    have hy_ne_u : y ≠ u := by rintro rfl; exact hy_not_E (mem_insert_self _ _)
    have hy_not_im : y ∉ univ.image g₀ := fun h => hy_not_E (mem_insert_of_mem h)
    exact mem_inter.mpr ⟨hy_bi,
      mem_erase.mpr ⟨hy_ne_u, h_inc (Finset.mem_sdiff.mpr ⟨mem_univ y, hy_not_im⟩)⟩⟩
  have hd_Y : ∀ s ∈ X_r, d_z - (Fintype.card V + 1) ≤ #(H.neighborFinset s ∩ Y_z) := by
    intro s hs
    have h_sub_u : H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)) ⊆
        (H.neighborFinset s ∩ Y_z) ∪ E := by
      intro y hy
      rcases mem_inter.mp hy with ⟨hy_Ns, hy_bi⟩
      by_cases hyE : y ∈ E
      · exact mem_union_right _ hyE
      · exact mem_union_left _ (mem_inter.mpr ⟨hy_Ns, Finset.mem_sdiff.mpr ⟨hy_bi, hyE⟩⟩)
    have h1 := le_trans (hd_z s hs) (le_trans (card_le_card h_sub_u) (card_union_le _ _))
    omega
  calc #X_r * (d_z - (Fintype.card V + 1))
    _ ≤ #Y_z := mul_le_card_of_four_cycle_relIndCandSet
        h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hadj_wt hne_wr hne_zt
        hg₀ hu hX_w hX_r hY_sub hd_Y
    _ ≤ #(X_w.biUnion (fun x => H.neighborFinset x)) := card_le_card sdiff_subset

/-- **Neighborhood Inclusion into `relIndCandSet` for `r₀` with `G.neighborFinset r₀ ⊆ {z₀, w₀, t₀}`**:
Let `z₀, w₀, r₀, t₀ ∈ S_active`, `R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀`,
and `g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`. If `G.neighborFinset r₀ ⊆ {z₀, w₀, t₀}`, then
for any `u : W`,
`H.neighborFinset u \ univ.image g₀ ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base r₀ g₀`. -/
lemma neighborFinset_sdiff_subset_inter_relIndCandSet_of_subset_triple
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {z₀ w₀ r₀ t₀ : V} {ψ g₀ : V → W}
    {S_active : Finset V} (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hr₀_sub : G.neighborFinset r₀ ⊆ {z₀, w₀, t₀})
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    (u : W) :
    H.neighborFinset u \ univ.image g₀ ⊆
      H.neighborFinset u ∩ relIndCandSet G H S_active ψ
        ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀ := by
  let R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _)
      (Subset.trans (erase_subset _ _) (erase_subset _ _)))
  have hr₀_sdiff : G.neighborFinset r₀ ⊆ S_active \ R_base := by
    intro v hv
    rcases mem_insert.mp (hr₀_sub hv) with rfl | hv_wt
    · refine Finset.mem_sdiff.mpr ⟨hz₀, fun h => ?_⟩
      exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2).1 rfl
    · rcases mem_insert.mp hv_wt with rfl | hv_t₀
      · refine Finset.mem_sdiff.mpr ⟨hw₀, fun h => ?_⟩
        exact (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
      · rw [mem_singleton.mp hv_t₀]
        exact Finset.mem_sdiff.mpr ⟨ht₀, notMem_erase t₀ _⟩
  have h_inc := univ_sdiff_subset_relIndCandSet hR_sub hg₀ hr₀_sdiff
  intro s hs
  rcases Finset.mem_sdiff.mp hs with ⟨hs_Nu, hs_not_im⟩
  exact mem_inter.mpr ⟨hs_Nu, h_inc (Finset.mem_sdiff.mpr ⟨mem_univ s, hs_not_im⟩)⟩

/-- **Subdivided-Edge (`P₄` with Two Degree-2 Vertices) Neighborhood-Union Bound**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_insert_image_of_four_path_relIndCandSet`,
if in addition `G.neighborFinset r₀ ⊆ {z₀, w₀, t₀}`, then for any
`X_w ⊆ (relIndCandSet G H S_active ψ R_base w₀ g₀).erase u` and any
`X_r ⊆ H.neighborFinset u \ univ.image g₀` with `Disjoint X_w X_r`, the intersection of their
neighborhood unions in `H` is contained in `insert u (univ.image g₀)` and has cardinality at most
`Fintype.card V + 1`. -/
lemma biUnion_neighborFinset_inter_subset_insert_image_of_four_path_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, w₀, t₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    (hX_r : X_r ⊆ H.neighborFinset u \ univ.image g₀)
    (h_disj : Disjoint X_w X_r) :
    (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ⊆ insert u (univ.image g₀) ∧
    #((X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s))) ≤ Fintype.card V + 1 := by
  have hX_r' : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀ :=
    Subset.trans hX_r
      (neighborFinset_sdiff_subset_inter_relIndCandSet_of_subset_triple
        hz₀ hw₀ ht₀ hr₀_deg2 hg₀ u)
  exact biUnion_neighborFinset_inter_subset_insert_image_of_four_path_relIndCandSet
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
    hz₀_deg2 hg₀ hu hX_w hX_r' h_disj

/-- **Subdivided-Edge (`C₄` with Two Degree-2 Vertices) Neighborhood-Union Bound**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_insert_image_of_four_cycle_relIndCandSet`,
if in addition `G.neighborFinset r₀ ⊆ {z₀, w₀, t₀}`, then for any
`X_w ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base w₀ g₀` and any
`X_r ⊆ H.neighborFinset u \ univ.image g₀` with `Disjoint X_w X_r`, the intersection of their
neighborhood unions in `H` is contained in `insert u (univ.image g₀)` and has cardinality at most
`Fintype.card V + 1`. -/
lemma biUnion_neighborFinset_inter_subset_insert_image_of_four_cycle_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hadj_wt : G.Adj w₀ t₀) (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, w₀, t₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀)
    (hX_r : X_r ⊆ H.neighborFinset u \ univ.image g₀)
    (h_disj : Disjoint X_w X_r) :
    (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ⊆ insert u (univ.image g₀) ∧
    #((X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s))) ≤ Fintype.card V + 1 := by
  have hX_r' : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀ :=
    Subset.trans hX_r
      (neighborFinset_sdiff_subset_inter_relIndCandSet_of_subset_triple
        hz₀ hw₀ ht₀ hr₀_deg2 hg₀ u)
  exact biUnion_neighborFinset_inter_subset_insert_image_of_four_cycle_relIndCandSet
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hadj_wt hne_wr hne_zt
    hz₀_deg2 hg₀ hu hX_w hX_r' h_disj

/-- **Subdivided-Edge (`P₄` with Two Degree-2 Vertices) Bipartite Expansion Bound**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_insert_image_of_four_path_deg2_pair`,
if every `s ∈ X_r` (`X_r ⊆ H.neighborFinset u \ univ.image g₀`) has
`d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion H.neighborFinset))`, then
`#X_r * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion H.neighborFinset)`. -/
lemma mul_sub_card_le_card_biUnion_of_four_path_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, w₀, t₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    (hX_r : X_r ⊆ H.neighborFinset u \ univ.image g₀)
    {d_z : ℕ}
    (hd_z : ∀ s ∈ X_r, d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)))) :
    #X_r * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion (fun x => H.neighborFinset x)) := by
  have hX_r' : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀ :=
    Subset.trans hX_r
      (neighborFinset_sdiff_subset_inter_relIndCandSet_of_subset_triple
        hz₀ hw₀ ht₀ hr₀_deg2 hg₀ u)
  exact mul_sub_card_le_card_biUnion_of_four_path_relIndCandSet
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
    hz₀_deg2 hg₀ hu hX_w hX_r' hd_z

/-- **Subdivided-Edge (`C₄` with Two Degree-2 Vertices) Bipartite Expansion Bound**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_insert_image_of_four_cycle_deg2_pair`,
if every `s ∈ X_r` (`X_r ⊆ H.neighborFinset u \ univ.image g₀`) has
`d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion H.neighborFinset))`, then
`#X_r * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion H.neighborFinset)`. -/
lemma mul_sub_card_le_card_biUnion_of_four_cycle_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hadj_wt : G.Adj w₀ t₀) (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, w₀, t₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀)
    (hX_r : X_r ⊆ H.neighborFinset u \ univ.image g₀)
    {d_z : ℕ}
    (hd_z : ∀ s ∈ X_r, d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)))) :
    #X_r * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion (fun x => H.neighborFinset x)) := by
  have hX_r' : X_r ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) r₀ g₀ :=
    Subset.trans hX_r
      (neighborFinset_sdiff_subset_inter_relIndCandSet_of_subset_triple
        hz₀ hw₀ ht₀ hr₀_deg2 hg₀ u)
  exact mul_sub_card_le_card_biUnion_of_four_cycle_relIndCandSet
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hadj_wt hne_wr hne_zt
    hz₀_deg2 hg₀ hu hX_w hX_r' hd_z

/-- **Single-Candidate 2-Step Neighborhood Disjointness for `P₄` with Two Degree-2 Vertices**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_insert_image_of_four_path_deg2_pair`,
for any single candidate `x ∈ (relIndCandSet G H S_active ψ R_base w₀ g₀).erase u`, the
intersection of `H.neighborFinset x` with the neighborhood union of
`H.neighborFinset u \ insert x (univ.image g₀)` is contained in `insert u (univ.image g₀)` and has
cardinality at most `Fintype.card V + 1`. -/
lemma neighborFinset_inter_biUnion_subset_insert_image_of_four_path_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, w₀, t₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u x : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    (hx : x ∈ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u) :
    H.neighborFinset x ∩
      ((H.neighborFinset u \ insert x (univ.image g₀)).biUnion (fun s => H.neighborFinset s)) ⊆
        insert u (univ.image g₀) ∧
    #(H.neighborFinset x ∩
      ((H.neighborFinset u \ insert x (univ.image g₀)).biUnion (fun s => H.neighborFinset s))) ≤
        Fintype.card V + 1 := by
  have hX_w : ({x} : Finset W) ⊆ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u :=
    singleton_subset_iff.mpr hx
  have hX_r : H.neighborFinset u \ insert x (univ.image g₀) ⊆
      H.neighborFinset u \ univ.image g₀ :=
    sdiff_subset_sdiff Subset.rfl (subset_insert x _)
  have h_disj : Disjoint ({x} : Finset W) (H.neighborFinset u \ insert x (univ.image g₀)) :=
    disjoint_singleton_left.mpr (fun h => (Finset.mem_sdiff.mp h).2 (mem_insert_self x _))
  have h_res := biUnion_neighborFinset_inter_subset_insert_image_of_four_path_deg2_pair
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
    hz₀_deg2 hr₀_deg2 hg₀ hu hX_w hX_r h_disj
  simpa only [singleton_biUnion] using h_res

/-- **Single-Candidate 2-Step Neighborhood Disjointness for `C₄` with Two Degree-2 Vertices**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_insert_image_of_four_cycle_deg2_pair`,
for any single candidate `x ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base w₀ g₀`, the
intersection of `H.neighborFinset x` with the neighborhood union of
`H.neighborFinset u \ insert x (univ.image g₀)` is contained in `insert u (univ.image g₀)` and has
cardinality at most `Fintype.card V + 1`. -/
lemma neighborFinset_inter_biUnion_subset_insert_image_of_four_cycle_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hadj_wt : G.Adj w₀ t₀) (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, w₀, t₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u x : W}
    (hu : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀)
    (hx : x ∈ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀) :
    H.neighborFinset x ∩
      ((H.neighborFinset u \ insert x (univ.image g₀)).biUnion (fun s => H.neighborFinset s)) ⊆
        insert u (univ.image g₀) ∧
    #(H.neighborFinset x ∩
      ((H.neighborFinset u \ insert x (univ.image g₀)).biUnion (fun s => H.neighborFinset s))) ≤
        Fintype.card V + 1 := by
  have hX_w : ({x} : Finset W) ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀ :=
    singleton_subset_iff.mpr hx
  have hX_r : H.neighborFinset u \ insert x (univ.image g₀) ⊆
      H.neighborFinset u \ univ.image g₀ :=
    sdiff_subset_sdiff Subset.rfl (subset_insert x _)
  have h_disj : Disjoint ({x} : Finset W) (H.neighborFinset u \ insert x (univ.image g₀)) :=
    disjoint_singleton_left.mpr (fun h => (Finset.mem_sdiff.mp h).2 (mem_insert_self x _))
  have h_res := biUnion_neighborFinset_inter_subset_insert_image_of_four_cycle_deg2_pair
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hadj_wt hne_wr hne_zt
    hz₀_deg2 hr₀_deg2 hg₀ hu hX_w hX_r h_disj
  simpa only [singleton_biUnion] using h_res

/-- **Universal `candSet` Inclusion into `relIndCandSet`**:
Let `R_base ⊆ S_active`, `w₀ ∈ S_active` with `w₀ ∉ R_base`, and
`g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`. If `g₀` agrees with `ψ` on
`G.neighborFinset u₀ ∩ R_base`, then
`candSet G H w₀ u₀ ψ \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ R_base u₀ g₀`. -/
lemma candSet_sdiff_image_subset_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R_base : Finset V} (hR_sub : R_base ⊆ S_active)
    {u₀ w₀ : V} (hw₀_S : w₀ ∈ S_active) (hw₀_not_R : w₀ ∉ R_base)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R_base)
    (h_eq_N : ∀ z ∈ G.neighborFinset u₀ ∩ R_base, g₀ z = ψ z) :
    candSet G H w₀ u₀ ψ \ univ.image g₀ ⊆
      relIndCandSet G H S_active ψ R_base u₀ g₀ := by
  rcases mem_relIndCopyFunSet_iff.mp hg₀ with ⟨_, _, _, hg₀_fix⟩
  intro y hy
  rcases Finset.mem_sdiff.mp hy with ⟨hy_cand, hy_not_im⟩
  rw [candSet, mem_filter] at hy_cand
  rcases hy_cand with ⟨_, _, hy_adj⟩
  rw [relIndCandSet, mem_filter]
  refine ⟨mem_univ y, ?_, ?_, ?_⟩
  · rw [boundaryCandSet, mem_filter]
    refine ⟨mem_univ y, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
      have hv_not_R : v ∉ R_base := fun hv_R => (Finset.mem_sdiff.mp hv_sdiff).2 (hR_sub hv_R)
      rw [← hg₀_fix v hv_not_R] at hv_eq
      exact hy_not_im (hv_eq ▸ mem_image_of_mem g₀ (mem_univ v))
    · intro b hb
      rcases Finset.mem_sdiff.mp hb with ⟨hb_N, hb_not_S⟩
      have hb_ne_w₀ : b ≠ w₀ := fun h => hb_not_S (h ▸ hw₀_S)
      exact hy_adj b (mem_erase.mpr ⟨hb_ne_w₀, hb_N⟩)
  · intro h_im
    exact hy_not_im (image_subset_image (subset_univ R_base) h_im)
  · intro z hz
    rw [h_eq_N z hz]
    rcases mem_inter.mp hz with ⟨hz_N, hz_R⟩
    have hz_ne_w₀ : z ≠ w₀ := fun h => hw₀_not_R (h ▸ hz_R)
    exact hy_adj z (mem_erase.mpr ⟨hz_ne_w₀, hz_N⟩)

/-- **Degree-2 Neighbor Obstruction between `candSet G H w₀ u₀ ψ` and `H.neighborFinset (ψ z₁)`**:
In a bipartite graph `G` and `G`-free graph `H`, let `ψ ∈ copyFunSet G u₀ H` and let `w₀, z₁ : V`
satisfy `G.Adj w₀ u₀`, `G.Adj w₀ z₁`, `u₀ ≠ z₁`, and `G.neighborFinset w₀ ⊆ {u₀, z₁}`. Then
`((candSet G H w₀ u₀ ψ \ univ.image ψ).biUnion H.neighborFinset) ∩ H.neighborFinset (ψ z₁) ⊆ univ.image ψ`
and has cardinality at most `Fintype.card V`. -/
lemma biUnion_neighborFinset_candSet_sdiff_inter_neighborFinset_subset_image
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₁ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hadj_wu : G.Adj w₀ u₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_uz₁ : u₀ ≠ z₁)
    (hw₀_deg2 : G.neighborFinset w₀ ⊆ {u₀, z₁}) :
    ((candSet G H w₀ u₀ ψ \ univ.image ψ).biUnion (fun y => H.neighborFinset y)) ∩
      H.neighborFinset (ψ z₁) ⊆ univ.image ψ ∧
    #(((candSet G H w₀ u₀ ψ \ univ.image ψ).biUnion (fun y => H.neighborFinset y)) ∩
      H.neighborFinset (ψ z₁)) ≤ Fintype.card V := by
  let R_base : Finset V := (((univ : Finset V).erase w₀).erase u₀).erase z₁
  have hR_sub_er : R_base ⊆ (univ : Finset V).erase u₀ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨_, hv₁⟩
    rcases mem_erase.mp hv₁ with ⟨hv_ne_u, _⟩
    exact mem_erase.mpr ⟨hv_ne_u, mem_univ v⟩
  have hψ_rel : ψ ∈ relIndCopyFunSet G H univ ψ R_base :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ (mem_univ u₀) hR_sub_er
  have hw₀_not_R : w₀ ∉ R_base := by
    intro h
    exact (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
  have hX₀ : candSet G H w₀ u₀ ψ \ univ.image ψ ⊆
      relIndCandSet G H univ ψ R_base u₀ ψ :=
    candSet_sdiff_image_subset_relIndCandSet (subset_univ _) (mem_univ w₀) hw₀_not_R hψ_rel
      (fun _ _ => rfl)
  have hz₁_er : z₁ ∈ (univ : Finset V).erase u₀ := mem_erase.mpr ⟨hne_uz₁.symm, mem_univ z₁⟩
  have hR_sub_z₁ : R_base ⊆ ((univ : Finset V).erase u₀).erase z₁ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨hv_ne_z₁, hv₁⟩
    rcases mem_erase.mp hv₁ with ⟨hv_ne_u, _⟩
    exact mem_erase.mpr ⟨hv_ne_z₁, mem_erase.mpr ⟨hv_ne_u, mem_univ v⟩⟩
  have hz₁_cand : ψ z₁ ∈ relIndCandSet G H univ ψ R_base z₁ ψ :=
    mem_relIndCandSet_self_of_subset_erase hψ (mem_univ u₀) hz₁_er hR_sub_z₁
  have hX₁ : ({ψ z₁} : Finset W) ⊆ relIndCandSet G H univ ψ R_base z₁ ψ :=
    singleton_subset_iff.mpr hz₁_cand
  have h_disj : Disjoint (candSet G H w₀ u₀ ψ \ univ.image ψ) ({ψ z₁} : Finset W) :=
    disjoint_singleton_right.mpr (fun h => (Finset.mem_sdiff.mp h).2 (mem_image_of_mem ψ (mem_univ z₁)))
  have h_res := biUnion_neighborFinset_inter_subset_image_of_relIndCandSet_of_subset_pair
    h_bip hH_free hψ (mem_univ u₀) (mem_univ w₀) (mem_univ u₀) (mem_univ z₁)
    hadj_wu hadj_wz₁ hne_uz₁ hw₀_deg2 hψ_rel hX₀ hX₁ h_disj
  simpa only [singleton_biUnion] using h_res

/-- **Unconditional Subdivided-Edge Neighborhood-Union Bound for `candSet G H z₀ u₀ ψ`**:
In a bipartite graph `G` and `G`-free graph `H`, let `ψ ∈ copyFunSet G u₀ H` and let
`z₀, r₀, t₀ : V` form a 3-edge walk `(u₀, z₀, r₀, t₀)` (`G.Adj z₀ u₀`, `G.Adj z₀ r₀`,
`G.Adj r₀ t₀`, `u₀ ≠ r₀`, `z₀ ≠ t₀`) with `G.neighborFinset z₀ ⊆ {u₀, r₀}` and
`G.neighborFinset r₀ ⊆ {z₀, u₀, t₀}` (whether or not `G.Adj u₀ t₀` holds). Then for any disjoint
subsets `X_w ⊆ candSet G H z₀ u₀ ψ \ univ.image ψ` and
`X_r ⊆ H.neighborFinset (ψ t₀) \ univ.image ψ` (`Disjoint X_w X_r`), the intersection of their
neighborhood unions in `H` is contained in `univ.image ψ` and has cardinality at most
`Fintype.card V`. -/
lemma biUnion_neighborFinset_inter_subset_image_of_candSet_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hadj_zu : G.Adj z₀ u₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_ur : u₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {u₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, u₀, t₀})
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ candSet G H z₀ u₀ ψ \ univ.image ψ)
    (hX_r : X_r ⊆ H.neighborFinset (ψ t₀) \ univ.image ψ)
    (h_disj : Disjoint X_w X_r) :
    (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ⊆ univ.image ψ ∧
    #((X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s))) ≤ Fintype.card V := by
  let R_base : Finset V := ((((univ : Finset V).erase z₀).erase u₀).erase r₀).erase t₀
  have hR_sub_er : R_base ⊆ (univ : Finset V).erase u₀ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨_, hv₁⟩
    rcases mem_erase.mp hv₁ with ⟨_, hv₂⟩
    rcases mem_erase.mp hv₂ with ⟨hv_ne_u, _⟩
    exact mem_erase.mpr ⟨hv_ne_u, mem_univ v⟩
  have hψ_rel : ψ ∈ relIndCopyFunSet G H univ ψ R_base :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ (mem_univ u₀) hR_sub_er
  have hz₀_not_R : z₀ ∉ R_base := by
    intro h
    exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2).1 rfl
  have h_cand_sub : candSet G H z₀ u₀ ψ \ univ.image ψ ⊆
      relIndCandSet G H univ ψ R_base u₀ ψ :=
    candSet_sdiff_image_subset_relIndCandSet (subset_univ _) (mem_univ z₀) hz₀_not_R hψ_rel
      (fun _ _ => rfl)
  have ht₀_ne_u₀ : t₀ ≠ u₀ := by
    intro rfl
    exact not_adj_of_isBipartite_of_adj_of_adj h_bip hadj_zr.symm hadj_zu hadj_rt
  have ht₀_er : t₀ ∈ (univ : Finset V).erase u₀ := mem_erase.mpr ⟨ht₀_ne_u₀, mem_univ t₀⟩
  have hR_sub_t₀ : R_base ⊆ ((univ : Finset V).erase u₀).erase t₀ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨hv_ne_t₀, hv₁⟩
    exact mem_erase.mpr ⟨hv_ne_t₀, hR_sub_er hv⟩
  have hu : ψ t₀ ∈ relIndCandSet G H univ ψ R_base t₀ ψ :=
    mem_relIndCandSet_self_of_subset_erase hψ (mem_univ u₀) ht₀_er hR_sub_t₀
  have h_ins_eq : insert (ψ t₀) (univ.image ψ) = univ.image ψ :=
    insert_eq_of_mem (mem_image_of_mem ψ (mem_univ t₀))
  have h_sub : (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ⊆ univ.image ψ := by
    rw [← h_ins_eq]
    by_cases hadj_ut : G.Adj u₀ t₀
    · have hX_w' : X_w ⊆ H.neighborFinset (ψ t₀) ∩ relIndCandSet G H univ ψ R_base u₀ ψ := by
        intro x hx
        have hx_sdiff := hX_w hx
        rcases Finset.mem_sdiff.mp hx_sdiff with ⟨hx_cand, _⟩
        rw [candSet, mem_filter] at hx_cand
        have hadj_x : H.Adj x (ψ t₀) :=
          hx_cand.2.2 t₀ (mem_erase.mpr ⟨hne_zt.symm, (G.mem_neighborFinset u₀ t₀).mpr hadj_ut⟩)
        exact mem_inter.mpr ⟨(H.mem_neighborFinset (ψ t₀) x).mpr hadj_x.symm, h_cand_sub hx_sdiff⟩
      exact (biUnion_neighborFinset_inter_subset_insert_image_of_four_cycle_deg2_pair
        h_bip hH_free hψ (mem_univ u₀) (mem_univ z₀) (mem_univ u₀) (mem_univ r₀) (mem_univ t₀)
        hadj_zu hadj_zr hadj_rt hadj_ut hne_ur hne_zt hz₀_deg2 hr₀_deg2 hψ_rel hu hX_w' hX_r h_disj).1
    · have hX_w' : X_w ⊆ (relIndCandSet G H univ ψ R_base u₀ ψ).erase (ψ t₀) := by
        intro x hx
        have hx_sdiff := hX_w hx
        have hx_ne : x ≠ ψ t₀ := fun h =>
          (Finset.mem_sdiff.mp hx_sdiff).2 (h ▸ mem_image_of_mem ψ (mem_univ t₀))
        exact mem_erase.mpr ⟨hx_ne, h_cand_sub hx_sdiff⟩
      exact (biUnion_neighborFinset_inter_subset_insert_image_of_four_path_deg2_pair
        h_bip hH_free hψ (mem_univ u₀) (mem_univ z₀) (mem_univ u₀) (mem_univ r₀) (mem_univ t₀)
        hadj_zu hadj_zr hadj_rt hne_ur hne_zt hadj_ut hz₀_deg2 hr₀_deg2 hψ_rel hu hX_w' hX_r h_disj).1
  refine ⟨h_sub, ?_⟩
  calc #((X_w.biUnion (fun x => H.neighborFinset x)) ∩
        (X_r.biUnion (fun s => H.neighborFinset s)))
    _ ≤ #(univ.image ψ) := card_le_card h_sub
    _ ≤ #(univ : Finset V) := card_image_le
    _ = Fintype.card V := card_univ

/-- **Unconditional Subdivided-Edge Bipartite Expansion Bound for `candSet G H z₀ u₀ ψ`**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_image_of_candSet_deg2_pair` (without
assuming `Disjoint X_w X_r`), if every `s ∈ X_r` (`X_r ⊆ H.neighborFinset (ψ t₀) \ univ.image ψ`)
has `d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion H.neighborFinset))`, then
`#X_r * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion H.neighborFinset)`. -/
lemma mul_sub_card_le_card_biUnion_of_candSet_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hadj_zu : G.Adj z₀ u₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_ur : u₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {u₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, u₀, t₀})
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ candSet G H z₀ u₀ ψ \ univ.image ψ)
    (hX_r : X_r ⊆ H.neighborFinset (ψ t₀) \ univ.image ψ)
    {d_z : ℕ}
    (hd_z : ∀ s ∈ X_r, d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)))) :
    #X_r * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion (fun x => H.neighborFinset x)) := by
  let R_base : Finset V := ((((univ : Finset V).erase z₀).erase u₀).erase r₀).erase t₀
  have hR_sub_er : R_base ⊆ (univ : Finset V).erase u₀ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨_, hv₁⟩
    rcases mem_erase.mp hv₁ with ⟨_, hv₂⟩
    rcases mem_erase.mp hv₂ with ⟨hv_ne_u, _⟩
    exact mem_erase.mpr ⟨hv_ne_u, mem_univ v⟩
  have hψ_rel : ψ ∈ relIndCopyFunSet G H univ ψ R_base :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ (mem_univ u₀) hR_sub_er
  have hz₀_not_R : z₀ ∉ R_base := by
    intro h
    exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2).1 rfl
  have h_cand_sub : candSet G H z₀ u₀ ψ \ univ.image ψ ⊆
      relIndCandSet G H univ ψ R_base u₀ ψ :=
    candSet_sdiff_image_subset_relIndCandSet (subset_univ _) (mem_univ z₀) hz₀_not_R hψ_rel
      (fun _ _ => rfl)
  have ht₀_ne_u₀ : t₀ ≠ u₀ := by
    intro rfl
    exact not_adj_of_isBipartite_of_adj_of_adj h_bip hadj_zr.symm hadj_zu hadj_rt
  have ht₀_er : t₀ ∈ (univ : Finset V).erase u₀ := mem_erase.mpr ⟨ht₀_ne_u₀, mem_univ t₀⟩
  have hR_sub_t₀ : R_base ⊆ ((univ : Finset V).erase u₀).erase t₀ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨hv_ne_t₀, hv₁⟩
    exact mem_erase.mpr ⟨hv_ne_t₀, hR_sub_er hv⟩
  have hu : ψ t₀ ∈ relIndCandSet G H univ ψ R_base t₀ ψ :=
    mem_relIndCandSet_self_of_subset_erase hψ (mem_univ u₀) ht₀_er hR_sub_t₀
  by_cases hadj_ut : G.Adj u₀ t₀
  · have hX_w' : X_w ⊆ H.neighborFinset (ψ t₀) ∩ relIndCandSet G H univ ψ R_base u₀ ψ := by
      intro x hx
      have hx_sdiff := hX_w hx
      rcases Finset.mem_sdiff.mp hx_sdiff with ⟨hx_cand, _⟩
      rw [candSet, mem_filter] at hx_cand
      have hadj_x : H.Adj x (ψ t₀) :=
        hx_cand.2.2 t₀ (mem_erase.mpr ⟨hne_zt.symm, (G.mem_neighborFinset u₀ t₀).mpr hadj_ut⟩)
      exact mem_inter.mpr ⟨(H.mem_neighborFinset (ψ t₀) x).mpr hadj_x.symm, h_cand_sub hx_sdiff⟩
    exact mul_sub_card_le_card_biUnion_of_four_cycle_deg2_pair
      h_bip hH_free hψ (mem_univ u₀) (mem_univ z₀) (mem_univ u₀) (mem_univ r₀) (mem_univ t₀)
      hadj_zu hadj_zr hadj_rt hadj_ut hne_ur hne_zt hz₀_deg2 hr₀_deg2 hψ_rel hu hX_w' hX_r hd_z
  · have hX_w' : X_w ⊆ (relIndCandSet G H univ ψ R_base u₀ ψ).erase (ψ t₀) := by
      intro x hx
      have hx_sdiff := hX_w hx
      have hx_ne : x ≠ ψ t₀ := fun h =>
        (Finset.mem_sdiff.mp hx_sdiff).2 (h ▸ mem_image_of_mem ψ (mem_univ t₀))
      exact mem_erase.mpr ⟨hx_ne, h_cand_sub hx_sdiff⟩
    exact mul_sub_card_le_card_biUnion_of_four_path_deg2_pair
      h_bip hH_free hψ (mem_univ u₀) (mem_univ z₀) (mem_univ u₀) (mem_univ r₀) (mem_univ t₀)
      hadj_zu hadj_zr hadj_rt hne_ur hne_zt hadj_ut hz₀_deg2 hr₀_deg2 hψ_rel hu hX_w' hX_r hd_z

/-- **Single-Candidate 2-Step Neighborhood Disjointness for `candSet G H z₀ u₀ ψ`**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_image_of_candSet_deg2_pair`, for any
`x ∈ candSet G H z₀ u₀ ψ \ univ.image ψ`, the intersection of `H.neighborFinset x` with the
neighborhood union of `H.neighborFinset (ψ t₀) \ insert x (univ.image ψ)` is contained in
`univ.image ψ` and has cardinality at most `Fintype.card V`. -/
lemma neighborFinset_inter_biUnion_subset_image_of_candSet_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hadj_zu : G.Adj z₀ u₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_ur : u₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {u₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, u₀, t₀})
    {x : W} (hx : x ∈ candSet G H z₀ u₀ ψ \ univ.image ψ) :
    H.neighborFinset x ∩
      ((H.neighborFinset (ψ t₀) \ insert x (univ.image ψ)).biUnion (fun s => H.neighborFinset s)) ⊆
        univ.image ψ ∧
    #(H.neighborFinset x ∩
      ((H.neighborFinset (ψ t₀) \ insert x (univ.image ψ)).biUnion (fun s => H.neighborFinset s))) ≤
        Fintype.card V := by
  have hX_w : ({x} : Finset W) ⊆ candSet G H z₀ u₀ ψ \ univ.image ψ :=
    singleton_subset_iff.mpr hx
  have hX_r : H.neighborFinset (ψ t₀) \ insert x (univ.image ψ) ⊆
      H.neighborFinset (ψ t₀) \ univ.image ψ :=
    sdiff_subset_sdiff Subset.rfl (subset_insert x _)
  have h_disj : Disjoint ({x} : Finset W) (H.neighborFinset (ψ t₀) \ insert x (univ.image ψ)) :=
    disjoint_singleton_left.mpr (fun h => (Finset.mem_sdiff.mp h).2 (mem_insert_self x _))
  have h_res := biUnion_neighborFinset_inter_subset_image_of_candSet_deg2_pair
    h_bip hH_free hψ hadj_zu hadj_zr hadj_rt hne_ur hne_zt hz₀_deg2 hr₀_deg2 hX_w hX_r h_disj
  simpa only [singleton_biUnion] using h_res

/-- **Unconditional Subdivided-Edge 2-Step Neighborhood Disjointness at `u ∈ candSet G H r₀ u₀ ψ`**:
In a bipartite graph `G` and `G`-free graph `H`, let `ψ ∈ copyFunSet G u₀ H` and let
`w₀, z₀, r₀ : V` form a 3-edge walk `(w₀, z₀, r₀, u₀)` (`G.Adj z₀ w₀`, `G.Adj z₀ r₀`,
`G.Adj r₀ u₀`, `w₀ ≠ r₀`, `z₀ ≠ u₀`) with `G.neighborFinset z₀ ⊆ {w₀, r₀}` and
`G.neighborFinset r₀ ⊆ {z₀, w₀, u₀}` (whether or not `G.Adj w₀ u₀` holds). Then for any
`u ∈ candSet G H r₀ u₀ ψ \ univ.image ψ`, the intersection of `H.neighborFinset (ψ w₀)` with the
neighborhood union of `H.neighborFinset u \ univ.image ψ` is contained in `insert u (univ.image ψ)`
and has cardinality at most `Fintype.card V + 1`. -/
lemma neighborFinset_apply_inter_biUnion_subset_insert_image_of_candSet_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_ru : G.Adj r₀ u₀)
    (hne_wr : w₀ ≠ r₀) (hne_zu : z₀ ≠ u₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, w₀, u₀})
    {u : W} (hu_sdiff : u ∈ candSet G H r₀ u₀ ψ \ univ.image ψ) :
    H.neighborFinset (ψ w₀) ∩
      ((H.neighborFinset u \ univ.image ψ).biUnion (fun s => H.neighborFinset s)) ⊆
        insert u (univ.image ψ) ∧
    #(H.neighborFinset (ψ w₀) ∩
      ((H.neighborFinset u \ univ.image ψ).biUnion (fun s => H.neighborFinset s))) ≤
        Fintype.card V + 1 := by
  let R_base : Finset V := ((((univ : Finset V).erase z₀).erase w₀).erase r₀).erase u₀
  have hR_sub_er : R_base ⊆ (univ : Finset V).erase u₀ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨hv_ne_u, _⟩
    exact mem_erase.mpr ⟨hv_ne_u, mem_univ v⟩
  have hψ_rel : ψ ∈ relIndCopyFunSet G H univ ψ R_base :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ (mem_univ u₀) hR_sub_er
  have hr₀_not_R : r₀ ∉ R_base := by
    intro h
    exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hu : u ∈ relIndCandSet G H univ ψ R_base u₀ ψ :=
    candSet_sdiff_image_subset_relIndCandSet (subset_univ _) (mem_univ r₀) hr₀_not_R hψ_rel
      (fun _ _ => rfl) hu_sdiff
  have hw₀_ne_u₀ : w₀ ≠ u₀ := by
    intro rfl
    exact not_adj_of_isBipartite_of_adj_of_adj h_bip hadj_zr.symm hadj_zw hadj_ru
  have hw₀_er : w₀ ∈ (univ : Finset V).erase u₀ := mem_erase.mpr ⟨hw₀_ne_u₀, mem_univ w₀⟩
  have hR_sub_w₀ : R_base ⊆ ((univ : Finset V).erase u₀).erase w₀ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨hv_ne_u, hv₁⟩
    rcases mem_erase.mp hv₁ with ⟨_, hv₂⟩
    rcases mem_erase.mp hv₂ with ⟨hv_ne_w, _⟩
    exact mem_erase.mpr ⟨hv_ne_w, mem_erase.mpr ⟨hv_ne_u, mem_univ v⟩⟩
  have hw₀_cand : ψ w₀ ∈ relIndCandSet G H univ ψ R_base w₀ ψ :=
    mem_relIndCandSet_self_of_subset_erase hψ (mem_univ u₀) hw₀_er hR_sub_w₀
  have h_ins_eq : insert (ψ w₀) (univ.image ψ) = univ.image ψ :=
    insert_eq_of_mem (mem_image_of_mem ψ (mem_univ w₀))
  by_cases hadj_wu : G.Adj w₀ u₀
  · rcases Finset.mem_sdiff.mp hu_sdiff with ⟨hu_cand, _⟩
    rw [candSet, mem_filter] at hu_cand
    have hadj_uw : H.Adj u (ψ w₀) :=
      hu_cand.2.2 w₀ (mem_erase.mpr ⟨hne_wr, (G.mem_neighborFinset u₀ w₀).mpr hadj_wu.symm⟩)
    have hx : ψ w₀ ∈ H.neighborFinset u ∩ relIndCandSet G H univ ψ R_base w₀ ψ :=
      mem_inter.mpr ⟨(H.mem_neighborFinset u (ψ w₀)).mpr hadj_uw, hw₀_cand⟩
    have h_res := neighborFinset_inter_biUnion_subset_insert_image_of_four_cycle_deg2_pair
      h_bip hH_free hψ (mem_univ u₀) (mem_univ z₀) (mem_univ w₀) (mem_univ r₀) (mem_univ u₀)
      hadj_zw hadj_zr hadj_ru hadj_wu hne_wr hne_zu hz₀_deg2 hr₀_deg2 hψ_rel hu hx
    simpa only [h_ins_eq] using h_res
  · have hx_ne_u : ψ w₀ ≠ u := fun h =>
      (Finset.mem_sdiff.mp hu_sdiff).2 (h ▸ mem_image_of_mem ψ (mem_univ w₀))
    have hx : ψ w₀ ∈ (relIndCandSet G H univ ψ R_base w₀ ψ).erase u :=
      mem_erase.mpr ⟨hx_ne_u, hw₀_cand⟩
    have h_res := neighborFinset_inter_biUnion_subset_insert_image_of_four_path_deg2_pair
      h_bip hH_free hψ (mem_univ u₀) (mem_univ z₀) (mem_univ w₀) (mem_univ r₀) (mem_univ u₀)
      hadj_zw hadj_zr hadj_ru hne_wr hne_zu hadj_wu hz₀_deg2 hr₀_deg2 hψ_rel hu hx
    simpa only [h_ins_eq] using h_res

/-- **Full-Neighborhood Subdivided-Edge Bipartite Expansion Bound**:
Under the hypotheses of `mul_sub_card_le_card_biUnion_of_candSet_deg2_pair`, if every
`s ∈ H.neighborFinset (ψ t₀) \ univ.image ψ` has
`d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion H.neighborFinset))`, then
`(H.degree (ψ t₀) - Fintype.card V) * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion H.neighborFinset)`. -/
lemma degree_sub_card_mul_le_card_biUnion_of_candSet_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hadj_zu : G.Adj z₀ u₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_ur : u₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {u₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, u₀, t₀})
    {X_w : Finset W}
    (hX_w : X_w ⊆ candSet G H z₀ u₀ ψ \ univ.image ψ)
    {d_z : ℕ}
    (hd_z : ∀ s ∈ H.neighborFinset (ψ t₀) \ univ.image ψ,
      d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)))) :
    (H.degree (ψ t₀) - Fintype.card V) * (d_z - (Fintype.card V + 1)) ≤
      #(X_w.biUnion (fun x => H.neighborFinset x)) := by
  let X_r := H.neighborFinset (ψ t₀) \ univ.image ψ
  let E := univ.image ψ
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ : Finset V) := card_image_le
      _ = Fintype.card V := card_univ
  have h_sub_u : H.neighborFinset (ψ t₀) ⊆ X_r ∪ E := by
    intro s hs
    by_cases hsE : s ∈ E
    · exact mem_union_right _ hsE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, hsE⟩)
  have h1 := le_trans (card_le_card h_sub_u) (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h1
  have hX_r_ge : H.degree (ψ t₀) - Fintype.card V ≤ #X_r := by omega
  calc (H.degree (ψ t₀) - Fintype.card V) * (d_z - (Fintype.card V + 1))
    _ ≤ #X_r * (d_z - (Fintype.card V + 1)) := Nat.mul_le_mul_right _ hX_r_ge
    _ ≤ #(X_w.biUnion (fun x => H.neighborFinset x)) :=
        mul_sub_card_le_card_biUnion_of_candSet_deg2_pair
          h_bip hH_free hψ hadj_zu hadj_zr hadj_rt hne_ur hne_zt hz₀_deg2 hr₀_deg2
          hX_w Subset.rfl hd_z

/-- **Existence of a Low-Codegree Neighbor of `ψ t₀` for a Subdivided Edge**:
Under the hypotheses of `degree_sub_card_mul_le_card_biUnion_of_candSet_deg2_pair`, if
`#(X_w.biUnion H.neighborFinset) < (H.degree (ψ t₀) - Fintype.card V) * d_z`, then there exists
`s ∈ H.neighborFinset (ψ t₀) \ univ.image ψ` such that
`#(H.neighborFinset s ∩ (X_w.biUnion H.neighborFinset)) < d_z + (Fintype.card V + 1)`. -/
lemma exists_mem_neighborFinset_sdiff_card_inter_biUnion_lt_of_candSet_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ r₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hadj_zu : G.Adj z₀ u₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_ur : u₀ ≠ r₀) (hne_zt : z₀ ≠ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {u₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, u₀, t₀})
    {X_w : Finset W}
    (hX_w : X_w ⊆ candSet G H z₀ u₀ ψ \ univ.image ψ)
    {d_z : ℕ}
    (h_lt : #(X_w.biUnion (fun x => H.neighborFinset x)) <
      (H.degree (ψ t₀) - Fintype.card V) * d_z) :
    ∃ s ∈ H.neighborFinset (ψ t₀) \ univ.image ψ,
      #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x))) <
        d_z + (Fintype.card V + 1) := by
  by_contra h_all
  have hd_z : ∀ s ∈ H.neighborFinset (ψ t₀) \ univ.image ψ,
      d_z + (Fintype.card V + 1) ≤
        #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x))) := by
    intro s hs
    by_contra h_not
    exact h_all ⟨s, hs, Nat.lt_of_not_le h_not⟩
  have h_le := degree_sub_card_mul_le_card_biUnion_of_candSet_deg2_pair
    h_bip hH_free hψ hadj_zu hadj_zr hadj_rt hne_ur hne_zt hz₀_deg2 hr₀_deg2 hX_w hd_z
  rw [Nat.add_sub_cancel] at h_le
  exact Nat.lt_irrefl _ (lt_of_lt_of_le h_lt h_le)

/-- **Codimension-3 Neighborhood Inclusion into `relIndCandSet` for `G.neighborFinset z₁ ⊆ {w₀, z₀, r₀}`**:
Let `R_base := ((S_active.erase w₀).erase z₀).erase z₁` with `w₀, z₀ ∈ S_active` and
`g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`. If `G.neighborFinset z₁ ⊆ {w₀, z₀, r₀}`, then
`H.neighborFinset (g₀ r₀) \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ R_base z₁ g₀`. -/
lemma neighborFinset_sdiff_subset_relIndCandSet_of_subset_triple
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {w₀ z₀ z₁ r₀ : V} {ψ g₀ : V → W}
    {S_active : Finset V} (hw₀ : w₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hz₁_sub : G.neighborFinset z₁ ⊆ {w₀, z₀, r₀})
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁)) :
    H.neighborFinset (g₀ r₀) \ univ.image g₀ ⊆
      relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀ := by
  let R_base := ((S_active.erase w₀).erase z₀).erase z₁
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _))
  have h_bndry : G.neighborFinset z₁ \ S_active ⊆ {r₀} := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_N, hv_not_S⟩
    rcases mem_insert.mp (hz₁_sub hv_N) with rfl | hv_zr
    · exact (hv_not_S hw₀).elim
    · rcases mem_insert.mp hv_zr with rfl | hv_r₀
      · exact (hv_not_S hz₀).elim
      · exact hv_r₀
  have h_int : G.neighborFinset z₁ ∩ R_base ⊆ {r₀} := by
    intro v hv
    rcases mem_inter.mp hv with ⟨hv_N, hv_R⟩
    rcases mem_insert.mp (hz₁_sub hv_N) with rfl | hv_zr
    · exact ((mem_erase.mp (mem_erase.mp (mem_erase.mp hv_R).2).2).1 rfl).elim
    · rcases mem_insert.mp hv_zr with rfl | hv_r₀
      · exact ((mem_erase.mp (mem_erase.mp hv_R).2).1 rfl).elim
      · exact hv_r₀
  exact neighborFinset_sdiff_subset_relIndCandSet hR_sub hg₀ h_bndry h_int

/-- **Codimension-3 Subdivided-Edge Bipartite Expansion Bound for Relative Candidate Sets**:
Under the hypotheses of `mul_sub_card_le_card_biUnion_of_relIndCandSet_of_subset_pair`, if in
addition `G.neighborFinset z₁ ⊆ {w₀, z₀, r₀}`, then for any
`X₀ ⊆ relIndCandSet G H S_active ψ R_base z₀ g₀` and any `X₁ ⊆ H.neighborFinset (g₀ r₀) \ univ.image g₀`,
if every `t ∈ X₁` has `d₁ ≤ #(H.neighborFinset t ∩ (X₀.biUnion H.neighborFinset))`, we have
`#X₁ * (d₁ - Fintype.card V) ≤ #(X₀.biUnion H.neighborFinset)`. -/
lemma mul_sub_card_le_card_biUnion_of_relIndCandSet_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ r₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_zz : z₀ ≠ z₁)
    (hw₀_deg2 : G.neighborFinset w₀ ⊆ {z₀, z₁})
    (hz₁_deg2 : G.neighborFinset z₁ ⊆ {w₀, z₀, r₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁))
    {X₀ X₁ : Finset W}
    (hX₀ : X₀ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    (hX₁ : X₁ ⊆ H.neighborFinset (g₀ r₀) \ univ.image g₀)
    {d₁ : ℕ}
    (hd₁ : ∀ t ∈ X₁, d₁ ≤ #(H.neighborFinset t ∩ (X₀.biUnion (fun y => H.neighborFinset y)))) :
    #X₁ * (d₁ - Fintype.card V) ≤ #(X₀.biUnion (fun y => H.neighborFinset y)) := by
  have hX₁' : X₁ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₁ g₀ :=
    Subset.trans hX₁ (neighborFinset_sdiff_subset_relIndCandSet_of_subset_triple hw₀ hz₀ hz₁_deg2 hg₀)
  exact mul_sub_card_le_card_biUnion_of_relIndCandSet_of_subset_pair
    h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hw₀_deg2 hg₀ hX₀ hX₁' hd₁

/-- **Full-Neighborhood Codimension-3 Subdivided-Edge Bipartite Expansion Bound**:
Under the hypotheses of `mul_sub_card_le_card_biUnion_of_relIndCandSet_deg2_pair`, if every
`t ∈ H.neighborFinset (g₀ r₀) \ univ.image g₀` has
`d₁ ≤ #(H.neighborFinset t ∩ (X₀.biUnion H.neighborFinset))`, then
`(H.degree (g₀ r₀) - Fintype.card V) * (d₁ - Fintype.card V) ≤ #(X₀.biUnion H.neighborFinset)`. -/
lemma degree_sub_card_mul_le_card_biUnion_of_relIndCandSet_deg2_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ r₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hne_zz : z₀ ≠ z₁)
    (hw₀_deg2 : G.neighborFinset w₀ ⊆ {z₀, z₁})
    (hz₁_deg2 : G.neighborFinset z₁ ⊆ {w₀, z₀, r₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁))
    {X₀ : Finset W}
    (hX₀ : X₀ ⊆ relIndCandSet G H S_active ψ (((S_active.erase w₀).erase z₀).erase z₁) z₀ g₀)
    {d₁ : ℕ}
    (hd₁ : ∀ t ∈ H.neighborFinset (g₀ r₀) \ univ.image g₀,
      d₁ ≤ #(H.neighborFinset t ∩ (X₀.biUnion (fun y => H.neighborFinset y)))) :
    (H.degree (g₀ r₀) - Fintype.card V) * (d₁ - Fintype.card V) ≤
      #(X₀.biUnion (fun y => H.neighborFinset y)) := by
  let X₁ := H.neighborFinset (g₀ r₀) \ univ.image g₀
  let E := univ.image g₀
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ : Finset V) := card_image_le
      _ = Fintype.card V := card_univ
  have h_sub_u : H.neighborFinset (g₀ r₀) ⊆ X₁ ∪ E := by
    intro t ht
    by_cases htE : t ∈ E
    · exact mem_union_right _ htE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, htE⟩)
  have h1 := le_trans (card_le_card h_sub_u) (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h1
  have hX₁_ge : H.degree (g₀ r₀) - Fintype.card V ≤ #X₁ := by omega
  calc (H.degree (g₀ r₀) - Fintype.card V) * (d₁ - Fintype.card V)
    _ ≤ #X₁ * (d₁ - Fintype.card V) := Nat.mul_le_mul_right _ hX₁_ge
    _ ≤ #(X₀.biUnion (fun y => H.neighborFinset y)) :=
        mul_sub_card_le_card_biUnion_of_relIndCandSet_deg2_pair
          h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hw₀_deg2 hz₁_deg2
          hg₀ hX₀ Subset.rfl hd₁

/-- **Codimension-4 Neighborhood Inclusion into `relIndCandSet` for `G.neighborFinset t₀ ⊆ {z₀, w₀, r₀, s₀}`**:
Let `R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀` with `z₀, w₀, r₀ ∈ S_active` and
`g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`. If `G.neighborFinset t₀ ⊆ {z₀, w₀, r₀, s₀}`, then
`H.neighborFinset (g₀ s₀) \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ R_base t₀ g₀`. -/
lemma neighborFinset_sdiff_subset_relIndCandSet_of_subset_quadruple
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {z₀ w₀ r₀ t₀ s₀ : V} {ψ g₀ : V → W}
    {S_active : Finset V} (hz₀ : z₀ ∈ S_active) (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active)
    (ht₀_sub : G.neighborFinset t₀ ⊆ {z₀, w₀, r₀, s₀})
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀)) :
    H.neighborFinset (g₀ s₀) \ univ.image g₀ ⊆
      relIndCandSet G H S_active ψ
        ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀ := by
  let R_base := (((S_active.erase z₀).erase w₀).erase r₀).erase t₀
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _)
      (Subset.trans (erase_subset _ _) (erase_subset _ _)))
  have h_bndry : G.neighborFinset t₀ \ S_active ⊆ {s₀} := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_N, hv_not_S⟩
    rcases mem_insert.mp (ht₀_sub hv_N) with rfl | hv_wrs
    · exact (hv_not_S hz₀).elim
    · rcases mem_insert.mp hv_wrs with rfl | hv_rs
      · exact (hv_not_S hw₀).elim
      · rcases mem_insert.mp hv_rs with rfl | hv_s₀
        · exact (hv_not_S hr₀).elim
        · exact hv_s₀
  have h_int : G.neighborFinset t₀ ∩ R_base ⊆ {s₀} := by
    intro v hv
    rcases mem_inter.mp hv with ⟨hv_N, hv_R⟩
    rcases mem_insert.mp (ht₀_sub hv_N) with rfl | hv_wrs
    · exact ((mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hv_R).2).2).2).1 rfl).elim
    · rcases mem_insert.mp hv_wrs with rfl | hv_rs
      · exact ((mem_erase.mp (mem_erase.mp (mem_erase.mp hv_R).2).2).1 rfl).elim
      · rcases mem_insert.mp hv_rs with rfl | hv_s₀
        · exact ((mem_erase.mp (mem_erase.mp hv_R).2).1 rfl).elim
        · exact hv_s₀
  exact neighborFinset_sdiff_subset_relIndCandSet hR_sub hg₀ h_bndry h_int

/-- **Codimension-4 Three-Degree-2-Vertex (`P₅`) Neighborhood-Union Bound**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_insert_image_of_four_path_deg2_pair`,
if in addition `G.neighborFinset t₀ ⊆ {z₀, w₀, r₀, s₀}`, then for any
`u ∈ H.neighborFinset (g₀ s₀) \ univ.image g₀`, any
`X_w ⊆ (relIndCandSet G H S_active ψ R_base w₀ g₀).erase u`, and any
`X_r ⊆ H.neighborFinset u \ univ.image g₀` with `Disjoint X_w X_r`, the intersection of their
neighborhood unions in `H` is contained in `insert u (univ.image g₀)` and has cardinality at most
`Fintype.card V + 1`. -/
lemma biUnion_neighborFinset_inter_subset_insert_image_of_four_path_deg2_triple
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, w₀, t₀})
    (ht₀_deg2 : G.neighborFinset t₀ ⊆ {z₀, w₀, r₀, s₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ H.neighborFinset (g₀ s₀) \ univ.image g₀)
    {X_w X_r : Finset W}
    (hX_w : X_w ⊆ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    (hX_r : X_r ⊆ H.neighborFinset u \ univ.image g₀)
    (h_disj : Disjoint X_w X_r) :
    (X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s)) ⊆ insert u (univ.image g₀) ∧
    #((X_w.biUnion (fun x => H.neighborFinset x)) ∩
      (X_r.biUnion (fun s => H.neighborFinset s))) ≤ Fintype.card V + 1 := by
  have hu' : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀ :=
    neighborFinset_sdiff_subset_relIndCandSet_of_subset_quadruple hz₀ hw₀ hr₀ ht₀_deg2 hg₀ hu
  exact biUnion_neighborFinset_inter_subset_insert_image_of_four_path_deg2_pair
    h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
    hz₀_deg2 hr₀_deg2 hg₀ hu' hX_w hX_r h_disj

/-- **Full-Neighborhood Three-Degree-2-Vertex (`P₅`) Bipartite Expansion Bound**:
Under the hypotheses of `biUnion_neighborFinset_inter_subset_insert_image_of_four_path_deg2_triple`,
if every `s ∈ H.neighborFinset u \ univ.image g₀` has
`d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion H.neighborFinset))`, then
`(H.degree u - Fintype.card V) * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion H.neighborFinset)`. -/
lemma degree_sub_card_mul_le_card_biUnion_of_four_path_deg2_triple
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ w₀ r₀ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hz₀ : z₀ ∈ S_active)
    (hw₀ : w₀ ∈ S_active) (hr₀ : r₀ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_zw : G.Adj z₀ w₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_wr : w₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hnadj_wt : ¬ G.Adj w₀ t₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {w₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, w₀, t₀})
    (ht₀_deg2 : G.neighborFinset t₀ ⊆ {z₀, w₀, r₀, s₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀))
    {u : W}
    (hu : u ∈ H.neighborFinset (g₀ s₀) \ univ.image g₀)
    {X_w : Finset W}
    (hX_w : X_w ⊆ (relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) w₀ g₀).erase u)
    {d_z : ℕ}
    (hd_z : ∀ s ∈ H.neighborFinset u \ univ.image g₀,
      d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)))) :
    (H.degree u - Fintype.card V) * (d_z - (Fintype.card V + 1)) ≤
      #(X_w.biUnion (fun x => H.neighborFinset x)) := by
  have hu' : u ∈ relIndCandSet G H S_active ψ
      ((((S_active.erase z₀).erase w₀).erase r₀).erase t₀) t₀ g₀ :=
    neighborFinset_sdiff_subset_relIndCandSet_of_subset_quadruple hz₀ hw₀ hr₀ ht₀_deg2 hg₀ hu
  let X_r := H.neighborFinset u \ univ.image g₀
  let E := univ.image g₀
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ : Finset V) := card_image_le
      _ = Fintype.card V := card_univ
  have h_sub_u : H.neighborFinset u ⊆ X_r ∪ E := by
    intro s hs
    by_cases hsE : s ∈ E
    · exact mem_union_right _ hsE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, hsE⟩)
  have h1 := le_trans (card_le_card h_sub_u) (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h1
  have hX_r_ge : H.degree u - Fintype.card V ≤ #X_r := by omega
  calc (H.degree u - Fintype.card V) * (d_z - (Fintype.card V + 1))
    _ ≤ #X_r * (d_z - (Fintype.card V + 1)) := Nat.mul_le_mul_right _ hX_r_ge
    _ ≤ #(X_w.biUnion (fun x => H.neighborFinset x)) :=
        mul_sub_card_le_card_biUnion_of_four_path_deg2_pair
          h_bip hH_free hψ hu₀ hz₀ hw₀ hr₀ ht₀ hadj_zw hadj_zr hadj_rt hne_wr hne_zt hnadj_wt
          hz₀_deg2 hr₀_deg2 hg₀ hu' hX_w Subset.rfl hd_z

/-- **Three-Degree-2-Vertex (`P₅`) Subdivided-Edge Bipartite Expansion Bound for `candSet`**:
In a bipartite graph `G` and `G`-free graph `H`, let `ψ ∈ copyFunSet G u₀ H` and let
`z₀, r₀, t₀, s₀ : V` satisfy `G.Adj z₀ u₀`, `G.Adj z₀ r₀`, `G.Adj r₀ t₀`, `u₀ ≠ r₀`, `z₀ ≠ t₀`,
`u₀ ≠ s₀`, `G.neighborFinset z₀ ⊆ {u₀, r₀}`, `G.neighborFinset r₀ ⊆ {z₀, u₀, t₀}`, and
`G.neighborFinset t₀ ⊆ {r₀, s₀}`. Then for any `u ∈ H.neighborFinset (ψ s₀) \ univ.image ψ` and
any `X_w ⊆ (candSet G H z₀ u₀ ψ \ univ.image ψ).erase u`, if every
`s ∈ H.neighborFinset u \ univ.image ψ` has
`d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion H.neighborFinset))`, we have
`(H.degree u - Fintype.card V) * (d_z - (Fintype.card V + 1)) ≤ #(X_w.biUnion H.neighborFinset)`. -/
lemma degree_sub_card_mul_le_card_biUnion_of_candSet_deg2_triple
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ r₀ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hadj_zu : G.Adj z₀ u₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_ur : u₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hne_us : u₀ ≠ s₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {u₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, u₀, t₀})
    (ht₀_deg2 : G.neighborFinset t₀ ⊆ {r₀, s₀})
    {u : W} (hu : u ∈ H.neighborFinset (ψ s₀) \ univ.image ψ)
    {X_w : Finset W}
    (hX_w : X_w ⊆ (candSet G H z₀ u₀ ψ \ univ.image ψ).erase u)
    {d_z : ℕ}
    (hd_z : ∀ s ∈ H.neighborFinset u \ univ.image ψ,
      d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)))) :
    (H.degree u - Fintype.card V) * (d_z - (Fintype.card V + 1)) ≤
      #(X_w.biUnion (fun x => H.neighborFinset x)) := by
  let R_base : Finset V := ((((univ : Finset V).erase z₀).erase u₀).erase r₀).erase t₀
  have hR_sub_er : R_base ⊆ (univ : Finset V).erase u₀ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨_, hv₁⟩
    rcases mem_erase.mp hv₁ with ⟨_, hv₂⟩
    rcases mem_erase.mp hv₂ with ⟨hv_ne_u, _⟩
    exact mem_erase.mpr ⟨hv_ne_u, mem_univ v⟩
  have hψ_rel : ψ ∈ relIndCopyFunSet G H univ ψ R_base :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ (mem_univ u₀) hR_sub_er
  have hz₀_not_R : z₀ ∉ R_base := by
    intro h
    exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2).1 rfl
  have h_cand_sub : candSet G H z₀ u₀ ψ \ univ.image ψ ⊆
      relIndCandSet G H univ ψ R_base u₀ ψ :=
    candSet_sdiff_image_subset_relIndCandSet (subset_univ _) (mem_univ z₀) hz₀_not_R hψ_rel
      (fun _ _ => rfl)
  have hX_w' : X_w ⊆ (relIndCandSet G H univ ψ R_base u₀ ψ).erase u :=
    Subset.trans hX_w (erase_subset_erase u h_cand_sub)
  have hnadj_ut : ¬ G.Adj u₀ t₀ := by
    intro hadj_ut
    have hu_mem : u₀ ∈ ({r₀, s₀} : Finset V) :=
      ht₀_deg2 ((G.mem_neighborFinset t₀ u₀).mpr hadj_ut.symm)
    rcases mem_insert.mp hu_mem with rfl | hu_s
    · exact hne_ur rfl
    · exact hne_us (mem_singleton.mp hu_s)
  have ht₀_deg2' : G.neighborFinset t₀ ⊆ {z₀, u₀, r₀, s₀} := by
    intro v hv
    exact mem_insert_of_mem (mem_insert_of_mem (ht₀_deg2 hv))
  exact degree_sub_card_mul_le_card_biUnion_of_four_path_deg2_triple
    h_bip hH_free hψ (mem_univ u₀) (mem_univ z₀) (mem_univ u₀) (mem_univ r₀) (mem_univ t₀)
    hadj_zu hadj_zr hadj_rt hne_ur hne_zt hnadj_ut hz₀_deg2 hr₀_deg2 ht₀_deg2' hψ_rel hu hX_w' hd_z

/-- **Universal Degree-2 Path-Advancement Step in `relIndCopyFunSet`**:
Let `R_base ⊆ S_active`, `r₀ ∉ R_base`, and `g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`.
If `G.neighborFinset r₀ \ S_active ⊆ {t₀}` and `G.neighborFinset r₀ ∩ R_base ⊆ {t₀}`, then for
every `u ∈ H.neighborFinset (g₀ t₀) \ univ.image g₀`:
1. `Function.update g₀ r₀ u ∈ relIndCopyFunSet G H S_active ψ (insert r₀ R_base)`,
2. `univ.image (Function.update g₀ r₀ u) ⊆ insert u (univ.image g₀)`,
3. for every `w₀ : V` with `¬ G.Adj w₀ r₀`,
   `(relIndCandSet G H S_active ψ R_base w₀ g₀).erase u ⊆
     relIndCandSet G H S_active ψ (insert r₀ R_base) w₀ (Function.update g₀ r₀ u)`, and
4. for every `w₀ : V` with `G.Adj w₀ r₀`,
   `H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base w₀ g₀ ⊆
     relIndCandSet G H S_active ψ (insert r₀ R_base) w₀ (Function.update g₀ r₀ u)`. -/
lemma update_mem_relIndCopyFunSet_insert_of_neighborFinset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R_base : Finset V} (hR_sub : R_base ⊆ S_active)
    {r₀ t₀ : V} (hr₀_not_R : r₀ ∉ R_base)
    (h_bndry : G.neighborFinset r₀ \ S_active ⊆ {t₀})
    (h_int : G.neighborFinset r₀ ∩ R_base ⊆ {t₀})
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R_base)
    {u : W} (hu : u ∈ H.neighborFinset (g₀ t₀) \ univ.image g₀) :
    Function.update g₀ r₀ u ∈ relIndCopyFunSet G H S_active ψ (insert r₀ R_base) ∧
    univ.image (Function.update g₀ r₀ u) ⊆ insert u (univ.image g₀) ∧
    (∀ w₀ : V, ¬ G.Adj w₀ r₀ →
      (relIndCandSet G H S_active ψ R_base w₀ g₀).erase u ⊆
        relIndCandSet G H S_active ψ (insert r₀ R_base) w₀ (Function.update g₀ r₀ u)) ∧
    (∀ w₀ : V, G.Adj w₀ r₀ →
      H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base w₀ g₀ ⊆
        relIndCandSet G H S_active ψ (insert r₀ R_base) w₀ (Function.update g₀ r₀ u)) := by
  have hu_cand : u ∈ relIndCandSet G H S_active ψ R_base r₀ g₀ :=
    neighborFinset_sdiff_subset_relIndCandSet hR_sub hg₀ h_bndry h_int hu
  refine ⟨(update_mem_relIndCopyFunSet_insert_iff hr₀_not_R hg₀ u).mpr hu_cand, ?_, ?_, ?_⟩
  · intro y hy
    rcases mem_image.mp hy with ⟨v, _, rfl⟩
    by_cases hv : v = r₀
    · subst hv
      rw [Function.update_self]
      exact mem_insert_self u _
    · rw [Function.update_of_ne hv]
      exact mem_insert_of_mem (mem_image_of_mem g₀ (mem_univ v))
  · intro w₀ hnadj_wr x hx
    rcases mem_erase.mp hx with ⟨hx_ne_u, hx_cand⟩
    exact mem_relIndCandSet_update_of_not_adj hnadj_wr hx_cand hx_ne_u
  · intro w₀ hadj_wr x hx
    rcases mem_inter.mp hx with ⟨hx_Nu, hx_cand⟩
    exact mem_relIndCandSet_update_of_adj hx_cand ((H.mem_neighborFinset u x).mp hx_Nu).symm

/-- **Sharpened Three-Degree-2-Vertex (`P₅`) Expansion Bound via Path-Advancement**:
By advancing `g₀` to `g₁ := Function.update g₀ t₀ u` via
`update_mem_relIndCopyFunSet_insert_of_neighborFinset_sdiff` and applying
`degree_sub_card_mul_le_card_biUnion_of_relIndCandSet_deg2_pair` directly to `g₁`, the subtracted
constant in `d₁ - Fintype.card V` never increases beyond `Fintype.card V`:
`(H.degree u - Fintype.card V) * (d₁ - Fintype.card V) ≤ #(X₀.biUnion H.neighborFinset)`. -/
lemma degree_sub_card_mul_le_card_biUnion_of_relIndCandSet_deg2_triple
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hadj_z₁t₀ : G.Adj z₁ t₀)
    (hne_zz : z₀ ≠ z₁) (hne_wt₀ : w₀ ≠ t₀) (hnadj_z₀t₀ : ¬ G.Adj z₀ t₀)
    (hw₀_deg2 : G.neighborFinset w₀ ⊆ {z₀, z₁})
    (hz₁_deg2 : G.neighborFinset z₁ ⊆ {w₀, z₀, t₀})
    (ht₀_deg2 : G.neighborFinset t₀ ⊆ {w₀, z₀, z₁, s₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase w₀).erase z₀).erase z₁).erase t₀))
    {u : W} (hu : u ∈ H.neighborFinset (g₀ s₀) \ univ.image g₀)
    {X₀ : Finset W}
    (hX₀ : X₀ ⊆ (relIndCandSet G H S_active ψ
      ((((S_active.erase w₀).erase z₀).erase z₁).erase t₀) z₀ g₀).erase u)
    {d₁ : ℕ}
    (hd₁ : ∀ t ∈ H.neighborFinset u \ univ.image g₀,
      d₁ ≤ #(H.neighborFinset t ∩ (X₀.biUnion (fun y => H.neighborFinset y)))) :
    (H.degree u - Fintype.card V) * (d₁ - Fintype.card V) ≤
      #(X₀.biUnion (fun y => H.neighborFinset y)) := by
  let R₁ := ((S_active.erase w₀).erase z₀).erase z₁
  let R_base := R₁.erase t₀
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _)
      (Subset.trans (erase_subset _ _) (erase_subset _ _)))
  have ht₀_ne_z₁ : t₀ ≠ z₁ := (G.ne_of_adj hadj_z₁t₀).symm
  have ht₀_ne_z₀ : t₀ ≠ z₀ := by
    intro rfl
    exact not_adj_of_isBipartite_of_adj_of_adj h_bip hadj_wz₁.symm hadj_wz₀ hadj_z₁t₀
  have ht₀_R₁ : t₀ ∈ R₁ :=
    mem_erase.mpr ⟨ht₀_ne_z₁, mem_erase.mpr ⟨ht₀_ne_z₀, mem_erase.mpr ⟨hne_wt₀.symm, ht₀⟩⟩⟩
  have ht₀_not_base : t₀ ∉ R_base := notMem_erase t₀ _
  have h_ins_eq : insert t₀ R_base = R₁ := insert_erase ht₀_R₁
  have h_bndry : G.neighborFinset t₀ \ S_active ⊆ {s₀} := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_N, hv_not_S⟩
    rcases mem_insert.mp (ht₀_deg2 hv_N) with rfl | hv_zzs
    · exact (hv_not_S hw₀).elim
    · rcases mem_insert.mp hv_zzs with rfl | hv_zs
      · exact (hv_not_S hz₀).elim
      · rcases mem_insert.mp hv_zs with rfl | hv_s₀
        · exact (hv_not_S hz₁).elim
        · exact hv_s₀
  have h_int : G.neighborFinset t₀ ∩ R_base ⊆ {s₀} := by
    intro v hv
    rcases mem_inter.mp hv with ⟨hv_N, hv_R⟩
    rcases mem_insert.mp (ht₀_deg2 hv_N) with rfl | hv_zzs
    · exact ((mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hv_R).2).2).2).1 rfl).elim
    · rcases mem_insert.mp hv_zzs with rfl | hv_zs
      · exact ((mem_erase.mp (mem_erase.mp (mem_erase.mp hv_R).2).2).1 rfl).elim
      · rcases mem_insert.mp hv_zs with rfl | hv_s₀
        · exact ((mem_erase.mp (mem_erase.mp hv_R).2).1 rfl).elim
        · exact hv_s₀
  rcases update_mem_relIndCopyFunSet_insert_of_neighborFinset_sdiff
    hR_sub ht₀_not_base h_bndry h_int hg₀ hu with ⟨hg₁, h_im_sub, h_cand_not_adj, _⟩
  rw [h_ins_eq] at hg₁
  have hX₀_R₁ : X₀ ⊆ relIndCandSet G H S_active ψ R₁ z₀ (Function.update g₀ t₀ u) := by
    rw [← h_ins_eq]
    exact Subset.trans hX₀ (h_cand_not_adj z₀ hnadj_z₀t₀)
  let X₁ := H.neighborFinset u \ univ.image g₀
  have hX₁_sub : X₁ ⊆ H.neighborFinset (Function.update g₀ t₀ u t₀) \
      univ.image (Function.update g₀ t₀ u) := by
    rw [Function.update_self]
    intro t ht
    rcases Finset.mem_sdiff.mp ht with ⟨ht_Nu, ht_not_im⟩
    have ht_ne_u : t ≠ u := (H.ne_of_adj ((H.mem_neighborFinset u t).mp ht_Nu)).symm
    refine Finset.mem_sdiff.mpr ⟨ht_Nu, fun h_im₁ => ?_⟩
    rcases mem_insert.mp (h_im_sub h_im₁) with rfl | h_im₀
    · exact ht_ne_u rfl
    · exact ht_not_im h_im₀
  let E := univ.image g₀
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ : Finset V) := card_image_le
      _ = Fintype.card V := card_univ
  have h_sub_u : H.neighborFinset u ⊆ X₁ ∪ E := by
    intro t ht
    by_cases htE : t ∈ E
    · exact mem_union_right _ htE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, htE⟩)
  have h1 := le_trans (card_le_card h_sub_u) (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h1
  have hX₁_ge : H.degree u - Fintype.card V ≤ #X₁ := by omega
  calc (H.degree u - Fintype.card V) * (d₁ - Fintype.card V)
    _ ≤ #X₁ * (d₁ - Fintype.card V) := Nat.mul_le_mul_right _ hX₁_ge
    _ ≤ #(X₀.biUnion (fun y => H.neighborFinset y)) :=
        mul_sub_card_le_card_biUnion_of_relIndCandSet_deg2_pair
          h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hw₀_deg2 hz₁_deg2
          hg₁ hX₀_R₁ hX₁_sub hd₁

/-- **Sharpened Four-Cycle (`C₄`) + Degree-2 Step Expansion Bound via Path-Advancement**:
Under the same hypotheses as `degree_sub_card_mul_le_card_biUnion_of_relIndCandSet_deg2_triple`,
except with `G.Adj z₀ t₀` and `X₀ ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ R_base z₀ g₀`,
advancing `g₀` to `Function.update g₀ t₀ u` yields
`(H.degree u - Fintype.card V) * (d₁ - Fintype.card V) ≤ #(X₀.biUnion H.neighborFinset)`. -/
lemma degree_sub_card_mul_le_card_biUnion_of_relIndCandSet_deg2_triple_adj
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ z₁ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hz₀ : z₀ ∈ S_active) (hz₁ : z₁ ∈ S_active) (ht₀ : t₀ ∈ S_active)
    (hadj_wz₀ : G.Adj w₀ z₀) (hadj_wz₁ : G.Adj w₀ z₁) (hadj_z₁t₀ : G.Adj z₁ t₀)
    (hne_zz : z₀ ≠ z₁) (hne_wt₀ : w₀ ≠ t₀) (hadj_z₀t₀ : G.Adj z₀ t₀)
    (hw₀_deg2 : G.neighborFinset w₀ ⊆ {z₀, z₁})
    (hz₁_deg2 : G.neighborFinset z₁ ⊆ {w₀, z₀, t₀})
    (ht₀_deg2 : G.neighborFinset t₀ ⊆ {w₀, z₀, z₁, s₀})
    {g₀ : V → W}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ
      ((((S_active.erase w₀).erase z₀).erase z₁).erase t₀))
    {u : W} (hu : u ∈ H.neighborFinset (g₀ s₀) \ univ.image g₀)
    {X₀ : Finset W}
    (hX₀ : X₀ ⊆ H.neighborFinset u ∩ relIndCandSet G H S_active ψ
      ((((S_active.erase w₀).erase z₀).erase z₁).erase t₀) z₀ g₀)
    {d₁ : ℕ}
    (hd₁ : ∀ t ∈ H.neighborFinset u \ univ.image g₀,
      d₁ ≤ #(H.neighborFinset t ∩ (X₀.biUnion (fun y => H.neighborFinset y)))) :
    (H.degree u - Fintype.card V) * (d₁ - Fintype.card V) ≤
      #(X₀.biUnion (fun y => H.neighborFinset y)) := by
  let R₁ := ((S_active.erase w₀).erase z₀).erase z₁
  let R_base := R₁.erase t₀
  have hR_sub : R_base ⊆ S_active :=
    Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _)
      (Subset.trans (erase_subset _ _) (erase_subset _ _)))
  have ht₀_ne_z₁ : t₀ ≠ z₁ := (G.ne_of_adj hadj_z₁t₀).symm
  have ht₀_ne_z₀ : t₀ ≠ z₀ := (G.ne_of_adj hadj_z₀t₀).symm
  have ht₀_R₁ : t₀ ∈ R₁ :=
    mem_erase.mpr ⟨ht₀_ne_z₁, mem_erase.mpr ⟨ht₀_ne_z₀, mem_erase.mpr ⟨hne_wt₀.symm, ht₀⟩⟩⟩
  have ht₀_not_base : t₀ ∉ R_base := notMem_erase t₀ _
  have h_ins_eq : insert t₀ R_base = R₁ := insert_erase ht₀_R₁
  have h_bndry : G.neighborFinset t₀ \ S_active ⊆ {s₀} := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_N, hv_not_S⟩
    rcases mem_insert.mp (ht₀_deg2 hv_N) with rfl | hv_zzs
    · exact (hv_not_S hw₀).elim
    · rcases mem_insert.mp hv_zzs with rfl | hv_zs
      · exact (hv_not_S hz₀).elim
      · rcases mem_insert.mp hv_zs with rfl | hv_s₀
        · exact (hv_not_S hz₁).elim
        · exact hv_s₀
  have h_int : G.neighborFinset t₀ ∩ R_base ⊆ {s₀} := by
    intro v hv
    rcases mem_inter.mp hv with ⟨hv_N, hv_R⟩
    rcases mem_insert.mp (ht₀_deg2 hv_N) with rfl | hv_zzs
    · exact ((mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hv_R).2).2).2).1 rfl).elim
    · rcases mem_insert.mp hv_zzs with rfl | hv_zs
      · exact ((mem_erase.mp (mem_erase.mp (mem_erase.mp hv_R).2).2).1 rfl).elim
      · rcases mem_insert.mp hv_zs with rfl | hv_s₀
        · exact ((mem_erase.mp (mem_erase.mp hv_R).2).1 rfl).elim
        · exact hv_s₀
  rcases update_mem_relIndCopyFunSet_insert_of_neighborFinset_sdiff
    hR_sub ht₀_not_base h_bndry h_int hg₀ hu with ⟨hg₁, h_im_sub, _, h_cand_adj⟩
  rw [h_ins_eq] at hg₁
  have hX₀_R₁ : X₀ ⊆ relIndCandSet G H S_active ψ R₁ z₀ (Function.update g₀ t₀ u) := by
    rw [← h_ins_eq]
    exact Subset.trans hX₀ (h_cand_adj z₀ hadj_z₀t₀)
  let X₁ := H.neighborFinset u \ univ.image g₀
  have hX₁_sub : X₁ ⊆ H.neighborFinset (Function.update g₀ t₀ u t₀) \
      univ.image (Function.update g₀ t₀ u) := by
    rw [Function.update_self]
    intro t ht
    rcases Finset.mem_sdiff.mp ht with ⟨ht_Nu, ht_not_im⟩
    have ht_ne_u : t ≠ u := (H.ne_of_adj ((H.mem_neighborFinset u t).mp ht_Nu)).symm
    refine Finset.mem_sdiff.mpr ⟨ht_Nu, fun h_im₁ => ?_⟩
    rcases mem_insert.mp (h_im_sub h_im₁) with rfl | h_im₀
    · exact ht_ne_u rfl
    · exact ht_not_im h_im₀
  let E := univ.image g₀
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ : Finset V) := card_image_le
      _ = Fintype.card V := card_univ
  have h_sub_u : H.neighborFinset u ⊆ X₁ ∪ E := by
    intro t ht
    by_cases htE : t ∈ E
    · exact mem_union_right _ htE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, htE⟩)
  have h1 := le_trans (card_le_card h_sub_u) (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h1
  have hX₁_ge : H.degree u - Fintype.card V ≤ #X₁ := by omega
  calc (H.degree u - Fintype.card V) * (d₁ - Fintype.card V)
    _ ≤ #X₁ * (d₁ - Fintype.card V) := Nat.mul_le_mul_right _ hX₁_ge
    _ ≤ #(X₀.biUnion (fun y => H.neighborFinset y)) :=
        mul_sub_card_le_card_biUnion_of_relIndCandSet_deg2_pair
          h_bip hH_free hψ hu₀ hw₀ hz₀ hz₁ hadj_wz₀ hadj_wz₁ hne_zz hw₀_deg2 hz₁_deg2
          hg₁ hX₀_R₁ hX₁_sub hd₁

/-- **Universal Degree-2 Erase-Step Theorem for `relIndCopyFunSet`**:
Let `R₁ ⊆ S_active`, `t₀ ∈ R₁`, and `G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {s₀}`.
Then for any `g₀ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀)` and any
`u ∈ H.neighborFinset (g₀ s₀) \ univ.image g₀`:
1. `Function.update g₀ t₀ u ∈ relIndCopyFunSet G H S_active ψ R₁`,
2. `H.neighborFinset u \ univ.image g₀ ⊆
     H.neighborFinset (Function.update g₀ t₀ u t₀) \ univ.image (Function.update g₀ t₀ u)`,
3. for every `z₀ : V` with `¬ G.Adj z₀ t₀`,
   `(relIndCandSet G H S_active ψ (R₁.erase t₀) z₀ g₀).erase u ⊆
     relIndCandSet G H S_active ψ R₁ z₀ (Function.update g₀ t₀ u)`, and
4. for every `z₀ : V` with `G.Adj z₀ t₀`,
   `H.neighborFinset u ∩ relIndCandSet G H S_active ψ (R₁.erase t₀) z₀ g₀ ⊆
     relIndCandSet G H S_active ψ R₁ z₀ (Function.update g₀ t₀ u)`. -/
lemma relIndCopyFunSet_of_erase_deg2_step
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R₁ : Finset V} (hR₁_sub : R₁ ⊆ S_active)
    {t₀ s₀ : V} (ht₀_R₁ : t₀ ∈ R₁)
    (ht₀_deg2 : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {s₀})
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀))
    {u : W} (hu : u ∈ H.neighborFinset (g₀ s₀) \ univ.image g₀) :
    Function.update g₀ t₀ u ∈ relIndCopyFunSet G H S_active ψ R₁ ∧
    H.neighborFinset u \ univ.image g₀ ⊆
      H.neighborFinset (Function.update g₀ t₀ u t₀) \ univ.image (Function.update g₀ t₀ u) ∧
    (∀ z₀ : V, ¬ G.Adj z₀ t₀ →
      (relIndCandSet G H S_active ψ (R₁.erase t₀) z₀ g₀).erase u ⊆
        relIndCandSet G H S_active ψ R₁ z₀ (Function.update g₀ t₀ u)) ∧
    (∀ z₀ : V, G.Adj z₀ t₀ →
      H.neighborFinset u ∩ relIndCandSet G H S_active ψ (R₁.erase t₀) z₀ g₀ ⊆
        relIndCandSet G H S_active ψ R₁ z₀ (Function.update g₀ t₀ u)) := by
  have hR_base_sub : R₁.erase t₀ ⊆ S_active := Subset.trans (erase_subset _ _) hR₁_sub
  have ht₀_not_base : t₀ ∉ R₁.erase t₀ := notMem_erase t₀ _
  have h_ins_eq : insert t₀ (R₁.erase t₀) = R₁ := insert_erase ht₀_R₁
  have h_bndry : G.neighborFinset t₀ \ S_active ⊆ {s₀} := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_N, hv_not_S⟩
    rcases mem_union.mp (ht₀_deg2 hv_N) with hv_sdiff | hv_s₀
    · exact (hv_not_S (Finset.mem_sdiff.mp hv_sdiff).1).elim
    · exact hv_s₀
  have h_int : G.neighborFinset t₀ ∩ R₁.erase t₀ ⊆ {s₀} := by
    intro v hv
    rcases mem_inter.mp hv with ⟨hv_N, hv_R⟩
    rcases mem_union.mp (ht₀_deg2 hv_N) with hv_sdiff | hv_s₀
    · exact ((Finset.mem_sdiff.mp hv_sdiff).2 (erase_subset _ _ hv_R)).elim
    · exact hv_s₀
  rcases update_mem_relIndCopyFunSet_insert_of_neighborFinset_sdiff
    hR_base_sub ht₀_not_base h_bndry h_int hg₀ hu with
    ⟨hg₁, h_im_sub, h_cand_not_adj, h_cand_adj⟩
  rw [h_ins_eq] at hg₁ h_cand_not_adj h_cand_adj
  refine ⟨hg₁, ?_, h_cand_not_adj, h_cand_adj⟩
  rw [Function.update_self]
  intro t ht
  rcases Finset.mem_sdiff.mp ht with ⟨ht_Nu, ht_not_im⟩
  have ht_ne_u : t ≠ u := (H.ne_of_adj ((H.mem_neighborFinset u t).mp ht_Nu)).symm
  refine Finset.mem_sdiff.mpr ⟨ht_Nu, fun h_im₁ => ?_⟩
  rcases mem_insert.mp (h_im_sub h_im₁) with rfl | h_im₀
  · exact ht_ne_u rfl
  · exact ht_not_im h_im₀

/-- **Sharpened Three-Degree-2-Vertex (`P₅`) Subdivided-Edge Expansion Bound for `candSet`**:
Under the hypotheses of `degree_sub_card_mul_le_card_biUnion_of_candSet_deg2_triple`, both factors
have subtracted constant `Fintype.card V`:
`(H.degree u - Fintype.card V) * (d_z - Fintype.card V) ≤ #(X_w.biUnion H.neighborFinset)`. -/
lemma degree_sub_card_mul_le_card_biUnion_of_candSet_deg2_triple_sharp
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ r₀ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    (hadj_zu : G.Adj z₀ u₀) (hadj_zr : G.Adj z₀ r₀) (hadj_rt : G.Adj r₀ t₀)
    (hne_ur : u₀ ≠ r₀) (hne_zt : z₀ ≠ t₀) (hne_us : u₀ ≠ s₀)
    (hz₀_deg2 : G.neighborFinset z₀ ⊆ {u₀, r₀})
    (hr₀_deg2 : G.neighborFinset r₀ ⊆ {z₀, u₀, t₀})
    (ht₀_deg2 : G.neighborFinset t₀ ⊆ {r₀, s₀})
    {u : W} (hu : u ∈ H.neighborFinset (ψ s₀) \ univ.image ψ)
    {X_w : Finset W}
    (hX_w : X_w ⊆ (candSet G H z₀ u₀ ψ \ univ.image ψ).erase u)
    {d_z : ℕ}
    (hd_z : ∀ s ∈ H.neighborFinset u \ univ.image ψ,
      d_z ≤ #(H.neighborFinset s ∩ (X_w.biUnion (fun x => H.neighborFinset x)))) :
    (H.degree u - Fintype.card V) * (d_z - Fintype.card V) ≤
      #(X_w.biUnion (fun x => H.neighborFinset x)) := by
  let R_base : Finset V := ((((univ : Finset V).erase z₀).erase u₀).erase r₀).erase t₀
  have hR_sub_er : R_base ⊆ (univ : Finset V).erase u₀ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨_, hv₁⟩
    rcases mem_erase.mp hv₁ with ⟨_, hv₂⟩
    rcases mem_erase.mp hv₂ with ⟨hv_ne_u, _⟩
    exact mem_erase.mpr ⟨hv_ne_u, mem_univ v⟩
  have hψ_rel : ψ ∈ relIndCopyFunSet G H univ ψ R_base :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ (mem_univ u₀) hR_sub_er
  have hz₀_not_R : z₀ ∉ R_base := by
    intro h
    exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2).1 rfl
  have h_cand_sub : candSet G H z₀ u₀ ψ \ univ.image ψ ⊆
      relIndCandSet G H univ ψ R_base u₀ ψ :=
    candSet_sdiff_image_subset_relIndCandSet (subset_univ _) (mem_univ z₀) hz₀_not_R hψ_rel
      (fun _ _ => rfl)
  have hX_w' : X_w ⊆ (relIndCandSet G H univ ψ R_base u₀ ψ).erase u :=
    Subset.trans hX_w (erase_subset_erase u h_cand_sub)
  have hnadj_ut : ¬ G.Adj u₀ t₀ := by
    intro hadj_ut
    have hu_mem : u₀ ∈ ({r₀, s₀} : Finset V) :=
      ht₀_deg2 ((G.mem_neighborFinset t₀ u₀).mpr hadj_ut.symm)
    rcases mem_insert.mp hu_mem with rfl | hu_s
    · exact hne_ur rfl
    · exact hne_us (mem_singleton.mp hu_s)
  have ht₀_deg2' : G.neighborFinset t₀ ⊆ {z₀, u₀, r₀, s₀} := by
    intro v hv
    exact mem_insert_of_mem (mem_insert_of_mem (ht₀_deg2 hv))
  exact degree_sub_card_mul_le_card_biUnion_of_relIndCandSet_deg2_triple
    h_bip hH_free hψ (mem_univ u₀) (mem_univ z₀) (mem_univ u₀) (mem_univ r₀) (mem_univ t₀)
    hadj_zu hadj_zr hadj_rt hne_ur hne_zt hnadj_ut hz₀_deg2 hr₀_deg2 ht₀_deg2' hψ_rel hu hX_w' hd_z

/-- **Degree-0 Erase-Step Multiplicity Lower Bound for `relIndCopyFunSet`**:
Let `R₁ ⊆ S_active`, `t₀ ∈ R₁`, and `G.neighborFinset t₀ ⊆ S_active \ R₁`. Then
`#(relIndCopyFunSet G H S_active ψ (R₁.erase t₀)) * (Fintype.card W - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_relIndCopyFunSet_erase_mul_le_of_subset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R₁ : Finset V} (hR₁_sub : R₁ ⊆ S_active)
    {t₀ : V} (ht₀_R₁ : t₀ ∈ R₁)
    (ht₀_sub : G.neighborFinset t₀ ⊆ S_active \ R₁)
    (ψ : V → W) :
    #(relIndCopyFunSet G H S_active ψ (R₁.erase t₀)) *
      (Fintype.card W - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR_base_sub : R₁.erase t₀ ⊆ S_active := Subset.trans (erase_subset _ _) hR₁_sub
  have ht₀_not_base : t₀ ∉ R₁.erase t₀ := notMem_erase t₀ _
  have h_ins_eq : insert t₀ (R₁.erase t₀) = R₁ := insert_erase ht₀_R₁
  have ht₀_sdiff : G.neighborFinset t₀ ⊆ S_active \ R₁.erase t₀ :=
    Subset.trans ht₀_sub (sdiff_subset_sdiff Subset.rfl (erase_subset _ _))
  have h_sum := card_relIndCopyFunSet_insert_eq_sum G H S_active ψ ht₀_not_base
  rw [h_ins_eq] at h_sum
  rw [h_sum]
  calc #(relIndCopyFunSet G H S_active ψ (R₁.erase t₀)) *
        (Fintype.card W - Fintype.card V)
    _ = ∑ _g₀ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀),
          (Fintype.card W - Fintype.card V) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ g₀ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀),
          #(relIndCandSet G H S_active ψ (R₁.erase t₀) t₀ g₀) := by
        apply sum_le_sum
        intro g₀ hg₀
        exact sub_card_le_card_relIndCandSet_of_subset_sdiff hR_base_sub hg₀ ht₀_sdiff

/-- **Degree-1 Erase-Step Multiplicity Lower Bound for `relIndCopyFunSet`**:
Let `R₁ ⊆ S_active`, `t₀ ∈ R₁`, and `G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {s₀}`. If every
`g₀ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀)` satisfies `d_min ≤ H.degree (g₀ s₀)`, then
`#(relIndCopyFunSet G H S_active ψ (R₁.erase t₀)) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_relIndCopyFunSet_erase_mul_le_of_subset_union_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R₁ : Finset V} (hR₁_sub : R₁ ⊆ S_active)
    {t₀ s₀ : V} (ht₀_R₁ : t₀ ∈ R₁)
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {s₀})
    {ψ : V → W} {d_min : ℕ}
    (hd_min : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀),
      d_min ≤ H.degree (g₀ s₀)) :
    #(relIndCopyFunSet G H S_active ψ (R₁.erase t₀)) *
      (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR_base_sub : R₁.erase t₀ ⊆ S_active := Subset.trans (erase_subset _ _) hR₁_sub
  have ht₀_not_base : t₀ ∉ R₁.erase t₀ := notMem_erase t₀ _
  have h_ins_eq : insert t₀ (R₁.erase t₀) = R₁ := insert_erase ht₀_R₁
  have h_bndry : G.neighborFinset t₀ \ S_active ⊆ {s₀} := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_N, hv_not_S⟩
    rcases mem_union.mp (ht₀_sub hv_N) with hv_sdiff | hv_s₀
    · exact (hv_not_S (Finset.mem_sdiff.mp hv_sdiff).1).elim
    · exact hv_s₀
  have h_int : G.neighborFinset t₀ ∩ R₁.erase t₀ ⊆ {s₀} := by
    intro v hv
    rcases mem_inter.mp hv with ⟨hv_N, hv_R⟩
    rcases mem_union.mp (ht₀_sub hv_N) with hv_sdiff | hv_s₀
    · exact ((Finset.mem_sdiff.mp hv_sdiff).2 (erase_subset _ _ hv_R)).elim
    · exact hv_s₀
  have h_sum := card_relIndCopyFunSet_insert_eq_sum G H S_active ψ ht₀_not_base
  rw [h_ins_eq] at h_sum
  rw [h_sum]
  calc #(relIndCopyFunSet G H S_active ψ (R₁.erase t₀)) *
        (d_min - Fintype.card V)
    _ = ∑ _g₀ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀),
          (d_min - Fintype.card V) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ g₀ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀),
          #(relIndCandSet G H S_active ψ (R₁.erase t₀) t₀ g₀) := by
        apply sum_le_sum
        intro g₀ hg₀
        exact le_trans (Nat.sub_le_sub_right (hd_min g₀ hg₀) _)
          (sub_card_le_card_relIndCandSet hR_base_sub hg₀ h_bndry h_int)

/-- **Two-Step Degree-1 Erase-Multiplicity Lower Bound for `relIndCopyFunSet`**:
Let `R₁ ⊆ S_active`, `t₁, t₀ ∈ R₁` with `t₁ ≠ t₀`, `G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₀}`,
and `G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₁, s₀}`. If every vertex in `H` along the chain has
degree at least `d_min`, then
`#(relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀)) * (d_min - Fintype.card V) *
  (d_min - Fintype.card V) ≤ #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_relIndCopyFunSet_erase_two_mul_le_of_subset_union_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R₁ : Finset V} (hR₁_sub : R₁ ⊆ S_active)
    {t₁ t₀ s₀ : V} (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁) (hne : t₁ ≠ t₀)
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₁, s₀})
    {ψ : V → W} {d_min : ℕ}
    (hd_min₀ : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀),
      d_min ≤ H.degree (g₀ s₀))
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₁),
      d_min ≤ H.degree (g₁ t₀)) :
    #(relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀)) *
      (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR₀_sub : R₁.erase t₁ ⊆ S_active := Subset.trans (erase_subset _ _) hR₁_sub
  have ht₀_R₀ : t₀ ∈ R₁.erase t₁ := mem_erase.mpr ⟨hne.symm, ht₀_R₁⟩
  have ht₀_sub' : G.neighborFinset t₀ ⊆ (S_active \ R₁.erase t₁) ∪ {s₀} := by
    intro v hv
    rcases mem_union.mp (ht₀_sub hv) with hv_sdiff | hv_pair
    · exact mem_union_left _
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv_sdiff).1,
          fun h => (Finset.mem_sdiff.mp hv_sdiff).2 (erase_subset _ _ h)⟩)
    · rcases mem_insert.mp hv_pair with rfl | hv_s₀
      · exact mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hR₁_sub ht₁_R₁, notMem_erase v _⟩)
      · exact mem_union_right _ hv_s₀
  have h_step0 := card_relIndCopyFunSet_erase_mul_le_of_subset_union_singleton
    hR₀_sub ht₀_R₀ ht₀_sub' hd_min₀
  have h_step1 := card_relIndCopyFunSet_erase_mul_le_of_subset_union_singleton
    hR₁_sub ht₁_R₁ ht₁_sub hd_min₁
  exact le_trans (Nat.mul_le_mul_right (d_min - Fintype.card V) h_step0) h_step1

/-- **Two-Step Degree-1 Erase-Multiplicity Lower Bound from a Base Copy `ψ`**:
Under the hypotheses of `card_relIndCopyFunSet_erase_two_mul_le_of_subset_union_singleton`, if
`ψ ∈ copyFunSet G u₀ H` with `u₀ ∈ S_active` and `(R₁.erase t₁).erase t₀ ⊆ S_active.erase u₀`, then
`(d_min - Fintype.card V) * (d_min - Fintype.card V) ≤ #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma mul_sub_card_le_card_relIndCopyFunSet_of_erase_two_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ t₁ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hR₁_sub : R₁ ⊆ S_active)
    (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁) (hne : t₁ ≠ t₀)
    (h_base : (R₁.erase t₁).erase t₀ ⊆ S_active.erase u₀)
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₁, s₀})
    {d_min : ℕ}
    (hd_min₀ : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀),
      d_min ≤ H.degree (g₀ s₀))
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₁),
      d_min ≤ H.degree (g₁ t₀)) :
    (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hψ_mem : ψ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀) :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ hu₀ h_base
  have h_pos : 1 ≤ #(relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀)) :=
    card_pos.mpr ⟨ψ, hψ_mem⟩
  have h_step := card_relIndCopyFunSet_erase_two_mul_le_of_subset_union_singleton
    hR₁_sub ht₁_R₁ ht₀_R₁ hne ht₁_sub ht₀_sub hd_min₀ hd_min₁
  calc (d_min - Fintype.card V) * (d_min - Fintype.card V)
    _ = 1 * (d_min - Fintype.card V) * (d_min - Fintype.card V) := by ring
    _ ≤ #(relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀)) *
          (d_min - Fintype.card V) * (d_min - Fintype.card V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_pos)
    _ ≤ #(relIndCopyFunSet G H S_active ψ R₁) := h_step

/-- **Degree-0 Erase-Multiplicity Lower Bound from a Base Copy `ψ`**:
Under the hypotheses of `card_relIndCopyFunSet_erase_mul_le_of_subset_sdiff`, if
`ψ ∈ copyFunSet G u₀ H` with `u₀ ∈ S_active` and `R₁.erase t₀ ⊆ S_active.erase u₀`, then
`Fintype.card W - Fintype.card V ≤ #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma sub_card_le_card_relIndCopyFunSet_of_erase_subset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hR₁_sub : R₁ ⊆ S_active)
    (ht₀_R₁ : t₀ ∈ R₁) (h_base : R₁.erase t₀ ⊆ S_active.erase u₀)
    (ht₀_sub : G.neighborFinset t₀ ⊆ S_active \ R₁) :
    Fintype.card W - Fintype.card V ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hψ_mem : ψ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀) :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ hu₀ h_base
  have h_pos : 1 ≤ #(relIndCopyFunSet G H S_active ψ (R₁.erase t₀)) :=
    card_pos.mpr ⟨ψ, hψ_mem⟩
  have h_step := card_relIndCopyFunSet_erase_mul_le_of_subset_sdiff (H := H) hR₁_sub ht₀_R₁ ht₀_sub ψ
  calc Fintype.card W - Fintype.card V
    _ = 1 * (Fintype.card W - Fintype.card V) := (Nat.one_mul _).symm
    _ ≤ #(relIndCopyFunSet G H S_active ψ (R₁.erase t₀)) *
          (Fintype.card W - Fintype.card V) := Nat.mul_le_mul_right _ h_pos
    _ ≤ #(relIndCopyFunSet G H S_active ψ R₁) := h_step

/-- **Degree-1 Erase-Multiplicity Lower Bound from a Base Copy `ψ`**:
Under the hypotheses of `card_relIndCopyFunSet_erase_mul_le_of_subset_union_singleton`, if
`ψ ∈ copyFunSet G u₀ H` with `u₀ ∈ S_active` and `R₁.erase t₀ ⊆ S_active.erase u₀`, then
`d_min - Fintype.card V ≤ #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma sub_card_le_card_relIndCopyFunSet_of_erase_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hR₁_sub : R₁ ⊆ S_active)
    (ht₀_R₁ : t₀ ∈ R₁) (h_base : R₁.erase t₀ ⊆ S_active.erase u₀)
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {s₀})
    {d_min : ℕ}
    (hd_min : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀),
      d_min ≤ H.degree (g₀ s₀)) :
    d_min - Fintype.card V ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hψ_mem : ψ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀) :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ hu₀ h_base
  have h_pos : 1 ≤ #(relIndCopyFunSet G H S_active ψ (R₁.erase t₀)) :=
    card_pos.mpr ⟨ψ, hψ_mem⟩
  have h_step := card_relIndCopyFunSet_erase_mul_le_of_subset_union_singleton
    hR₁_sub ht₀_R₁ ht₀_sub hd_min
  calc d_min - Fintype.card V
    _ = 1 * (d_min - Fintype.card V) := (Nat.one_mul _).symm
    _ ≤ #(relIndCopyFunSet G H S_active ψ (R₁.erase t₀)) *
          (d_min - Fintype.card V) := Nat.mul_le_mul_right _ h_pos
    _ ≤ #(relIndCopyFunSet G H S_active ψ R₁) := h_step

/-- **Three-Step Degree-1 Erase-Multiplicity Lower Bound for `relIndCopyFunSet`**:
Let `R₁ ⊆ S_active`, `t₂, t₁, t₀ ∈ R₁` pairwise distinct, with
`G.neighborFinset t₂ ⊆ (S_active \ R₁) ∪ {t₁}`,
`G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₂, t₀}`, and
`G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₂, t₁, s₀}`.
If every vertex in `H` along the chain has degree at least `d_min`, then
`#(relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀)) *
  (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_relIndCopyFunSet_erase_three_mul_le_of_subset_union_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R₁ : Finset V} (hR₁_sub : R₁ ⊆ S_active)
    {t₂ t₁ t₀ s₀ : V} (ht₂_R₁ : t₂ ∈ R₁) (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁)
    (hne₂₁ : t₂ ≠ t₁) (hne₂₀ : t₂ ≠ t₀) (hne₁₀ : t₁ ≠ t₀)
    (ht₂_sub : G.neighborFinset t₂ ⊆ (S_active \ R₁) ∪ {t₁})
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₂, t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₂, t₁, s₀})
    {ψ : V → W} {d_min : ℕ}
    (hd_min₀ : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀),
      d_min ≤ H.degree (g₀ s₀))
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₂).erase t₁),
      d_min ≤ H.degree (g₁ t₀))
    (hd_min₂ : ∀ g₂ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₂),
      d_min ≤ H.degree (g₂ t₁)) :
    #(relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀)) *
      (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR₁'_sub : R₁.erase t₂ ⊆ S_active := Subset.trans (erase_subset _ _) hR₁_sub
  have ht₁_R₁' : t₁ ∈ R₁.erase t₂ := mem_erase.mpr ⟨hne₂₁.symm, ht₁_R₁⟩
  have ht₀_R₁' : t₀ ∈ R₁.erase t₂ := mem_erase.mpr ⟨hne₂₀.symm, ht₀_R₁⟩
  have ht₁_sub' : G.neighborFinset t₁ ⊆ (S_active \ R₁.erase t₂) ∪ {t₀} := by
    intro v hv
    rcases mem_union.mp (ht₁_sub hv) with hv_sdiff | hv_pair
    · exact mem_union_left _
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv_sdiff).1,
          fun h => (Finset.mem_sdiff.mp hv_sdiff).2 (erase_subset _ _ h)⟩)
    · rcases mem_insert.mp hv_pair with rfl | hv_t₀
      · exact mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hR₁_sub ht₂_R₁, notMem_erase v _⟩)
      · exact mem_union_right _ hv_t₀
  have ht₀_sub' : G.neighborFinset t₀ ⊆ (S_active \ R₁.erase t₂) ∪ {t₁, s₀} := by
    intro v hv
    rcases mem_union.mp (ht₀_sub hv) with hv_sdiff | hv_triple
    · exact mem_union_left _
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv_sdiff).1,
          fun h => (Finset.mem_sdiff.mp hv_sdiff).2 (erase_subset _ _ h)⟩)
    · rcases mem_insert.mp hv_triple with rfl | hv_pair
      · exact mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hR₁_sub ht₂_R₁, notMem_erase v _⟩)
      · exact mem_union_right _ hv_pair
  have h_step01 := card_relIndCopyFunSet_erase_two_mul_le_of_subset_union_singleton
    hR₁'_sub ht₁_R₁' ht₀_R₁' hne₁₀ ht₁_sub' ht₀_sub' hd_min₀ hd_min₁
  have h_step2 := card_relIndCopyFunSet_erase_mul_le_of_subset_union_singleton
    hR₁_sub ht₂_R₁ ht₂_sub hd_min₂
  exact le_trans (Nat.mul_le_mul_right (d_min - Fintype.card V) h_step01) h_step2

/-- **Three-Step Degree-1 Erase-Multiplicity Lower Bound from a Base Copy `ψ`**:
Under the hypotheses of `card_relIndCopyFunSet_erase_three_mul_le_of_subset_union_singleton`, if
`ψ ∈ copyFunSet G u₀ H` with `u₀ ∈ S_active` and `((R₁.erase t₂).erase t₁).erase t₀ ⊆ S_active.erase u₀`, then
`(d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma mul_sub_card_le_card_relIndCopyFunSet_of_erase_three_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ t₂ t₁ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hR₁_sub : R₁ ⊆ S_active)
    (ht₂_R₁ : t₂ ∈ R₁) (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁)
    (hne₂₁ : t₂ ≠ t₁) (hne₂₀ : t₂ ≠ t₀) (hne₁₀ : t₁ ≠ t₀)
    (h_base : ((R₁.erase t₂).erase t₁).erase t₀ ⊆ S_active.erase u₀)
    (ht₂_sub : G.neighborFinset t₂ ⊆ (S_active \ R₁) ∪ {t₁})
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₂, t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₂, t₁, s₀})
    {d_min : ℕ}
    (hd_min₀ : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀),
      d_min ≤ H.degree (g₀ s₀))
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₂).erase t₁),
      d_min ≤ H.degree (g₁ t₀))
    (hd_min₂ : ∀ g₂ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₂),
      d_min ≤ H.degree (g₂ t₁)) :
    (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hψ_mem : ψ ∈ relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀) :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ hu₀ h_base
  have h_pos : 1 ≤ #(relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀)) :=
    card_pos.mpr ⟨ψ, hψ_mem⟩
  have h_step := card_relIndCopyFunSet_erase_three_mul_le_of_subset_union_singleton
    hR₁_sub ht₂_R₁ ht₁_R₁ ht₀_R₁ hne₂₁ hne₂₀ hne₁₀ ht₂_sub ht₁_sub ht₀_sub hd_min₀ hd_min₁ hd_min₂
  calc (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V)
    _ = 1 * (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) := by ring
    _ ≤ #(relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀)) *
          (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_pos))
    _ ≤ #(relIndCopyFunSet G H S_active ψ R₁) := h_step

/-- **Detached Two-Vertex Component Erase-Multiplicity Lower Bound for `relIndCopyFunSet`**:
Let `R₁ ⊆ S_active`, `t₁, t₀ ∈ R₁` with `t₁ ≠ t₀`, `G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₀}`,
and `G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₁}`. If every `g₁ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₁)`
satisfies `d_min ≤ H.degree (g₁ t₀)`, then
`#(relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀)) *
  (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_relIndCopyFunSet_erase_two_mul_le_of_subset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R₁ : Finset V} (hR₁_sub : R₁ ⊆ S_active)
    {t₁ t₀ : V} (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁) (hne : t₁ ≠ t₀)
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₁})
    {ψ : V → W} {d_min : ℕ}
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₁),
      d_min ≤ H.degree (g₁ t₀)) :
    #(relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀)) *
      (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR₀_sub : R₁.erase t₁ ⊆ S_active := Subset.trans (erase_subset _ _) hR₁_sub
  have ht₀_R₀ : t₀ ∈ R₁.erase t₁ := mem_erase.mpr ⟨hne.symm, ht₀_R₁⟩
  have ht₀_sub' : G.neighborFinset t₀ ⊆ S_active \ R₁.erase t₁ := by
    intro v hv
    rcases mem_union.mp (ht₀_sub hv) with hv_sdiff | hv_t₁
    · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv_sdiff).1,
        fun h => (Finset.mem_sdiff.mp hv_sdiff).2 (erase_subset _ _ h)⟩
    · rw [mem_singleton.mp hv_t₁]
      exact Finset.mem_sdiff.mpr ⟨hR₁_sub ht₁_R₁, notMem_erase t₁ _⟩
  have h_step0 := card_relIndCopyFunSet_erase_mul_le_of_subset_sdiff
    (H := H) hR₀_sub ht₀_R₀ ht₀_sub' ψ
  have h_step1 := card_relIndCopyFunSet_erase_mul_le_of_subset_union_singleton
    hR₁_sub ht₁_R₁ ht₁_sub hd_min₁
  exact le_trans (Nat.mul_le_mul_right (d_min - Fintype.card V) h_step0) h_step1

/-- **Detached Two-Vertex Component Erase-Multiplicity Lower Bound from a Base Copy `ψ`**:
Under the hypotheses of `card_relIndCopyFunSet_erase_two_mul_le_of_subset_sdiff`, if
`ψ ∈ copyFunSet G u₀ H` with `u₀ ∈ S_active` and `(R₁.erase t₁).erase t₀ ⊆ S_active.erase u₀`, then
`(Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma mul_sub_card_le_card_relIndCopyFunSet_of_erase_two_subset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ t₁ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hR₁_sub : R₁ ⊆ S_active)
    (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁) (hne : t₁ ≠ t₀)
    (h_base : (R₁.erase t₁).erase t₀ ⊆ S_active.erase u₀)
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₁})
    {d_min : ℕ}
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₁),
      d_min ≤ H.degree (g₁ t₀)) :
    (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hψ_mem : ψ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀) :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ hu₀ h_base
  have h_pos : 1 ≤ #(relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀)) :=
    card_pos.mpr ⟨ψ, hψ_mem⟩
  have h_step := card_relIndCopyFunSet_erase_two_mul_le_of_subset_sdiff
    hR₁_sub ht₁_R₁ ht₀_R₁ hne ht₁_sub ht₀_sub hd_min₁
  calc (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V)
    _ = 1 * (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) := by ring
    _ ≤ #(relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀)) *
          (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_pos)
    _ ≤ #(relIndCopyFunSet G H S_active ψ R₁) := h_step

/-- **Detached Three-Vertex Component Erase-Multiplicity Lower Bound for `relIndCopyFunSet`**:
Let `R₁ ⊆ S_active`, `t₂, t₁, t₀ ∈ R₁` pairwise distinct, with
`G.neighborFinset t₂ ⊆ (S_active \ R₁) ∪ {t₁}`,
`G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₂, t₀}`, and
`G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₂, t₁}`.
If every vertex in `H` along the chain has degree at least `d_min`, then
`#(relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀)) *
  (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_relIndCopyFunSet_erase_three_mul_le_of_subset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R₁ : Finset V} (hR₁_sub : R₁ ⊆ S_active)
    {t₂ t₁ t₀ : V} (ht₂_R₁ : t₂ ∈ R₁) (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁)
    (hne₂₁ : t₂ ≠ t₁) (hne₂₀ : t₂ ≠ t₀) (hne₁₀ : t₁ ≠ t₀)
    (ht₂_sub : G.neighborFinset t₂ ⊆ (S_active \ R₁) ∪ {t₁})
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₂, t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₂, t₁})
    {ψ : V → W} {d_min : ℕ}
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₂).erase t₁),
      d_min ≤ H.degree (g₁ t₀))
    (hd_min₂ : ∀ g₂ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₂),
      d_min ≤ H.degree (g₂ t₁)) :
    #(relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀)) *
      (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR₁'_sub : R₁.erase t₂ ⊆ S_active := Subset.trans (erase_subset _ _) hR₁_sub
  have ht₁_R₁' : t₁ ∈ R₁.erase t₂ := mem_erase.mpr ⟨hne₂₁.symm, ht₁_R₁⟩
  have ht₀_R₁' : t₀ ∈ R₁.erase t₂ := mem_erase.mpr ⟨hne₂₀.symm, ht₀_R₁⟩
  have ht₁_sub' : G.neighborFinset t₁ ⊆ (S_active \ R₁.erase t₂) ∪ {t₀} := by
    intro v hv
    rcases mem_union.mp (ht₁_sub hv) with hv_sdiff | hv_pair
    · exact mem_union_left _
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv_sdiff).1,
          fun h => (Finset.mem_sdiff.mp hv_sdiff).2 (erase_subset _ _ h)⟩)
    · rcases mem_insert.mp hv_pair with rfl | hv_t₀
      · exact mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hR₁_sub ht₂_R₁, notMem_erase v _⟩)
      · exact mem_union_right _ hv_t₀
  have ht₀_sub' : G.neighborFinset t₀ ⊆ (S_active \ R₁.erase t₂) ∪ {t₁} := by
    intro v hv
    rcases mem_union.mp (ht₀_sub hv) with hv_sdiff | hv_pair
    · exact mem_union_left _
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv_sdiff).1,
          fun h => (Finset.mem_sdiff.mp hv_sdiff).2 (erase_subset _ _ h)⟩)
    · rcases mem_insert.mp hv_pair with rfl | hv_t₁
      · exact mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hR₁_sub ht₂_R₁, notMem_erase v _⟩)
      · exact mem_union_right _ hv_t₁
  have h_step01 := card_relIndCopyFunSet_erase_two_mul_le_of_subset_sdiff
    hR₁'_sub ht₁_R₁' ht₀_R₁' hne₁₀ ht₁_sub' ht₀_sub' hd_min₁
  have h_step2 := card_relIndCopyFunSet_erase_mul_le_of_subset_union_singleton
    hR₁_sub ht₂_R₁ ht₂_sub hd_min₂
  exact le_trans (Nat.mul_le_mul_right (d_min - Fintype.card V) h_step01) h_step2

/-- **Detached Three-Vertex Component Erase-Multiplicity Lower Bound from a Base Copy `ψ`**:
Under the hypotheses of `card_relIndCopyFunSet_erase_three_mul_le_of_subset_sdiff`, if
`ψ ∈ copyFunSet G u₀ H` with `u₀ ∈ S_active` and `((R₁.erase t₂).erase t₁).erase t₀ ⊆ S_active.erase u₀`, then
`(Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma mul_sub_card_le_card_relIndCopyFunSet_of_erase_three_subset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ t₂ t₁ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hR₁_sub : R₁ ⊆ S_active)
    (ht₂_R₁ : t₂ ∈ R₁) (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁)
    (hne₂₁ : t₂ ≠ t₁) (hne₂₀ : t₂ ≠ t₀) (hne₁₀ : t₁ ≠ t₀)
    (h_base : ((R₁.erase t₂).erase t₁).erase t₀ ⊆ S_active.erase u₀)
    (ht₂_sub : G.neighborFinset t₂ ⊆ (S_active \ R₁) ∪ {t₁})
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₂, t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₂, t₁})
    {d_min : ℕ}
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₂).erase t₁),
      d_min ≤ H.degree (g₁ t₀))
    (hd_min₂ : ∀ g₂ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₂),
      d_min ≤ H.degree (g₂ t₁)) :
    (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hψ_mem : ψ ∈ relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀) :=
    mem_relIndCopyFunSet_self_of_subset_erase hψ hu₀ h_base
  have h_pos : 1 ≤ #(relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀)) :=
    card_pos.mpr ⟨ψ, hψ_mem⟩
  have h_step := card_relIndCopyFunSet_erase_three_mul_le_of_subset_sdiff
    hR₁_sub ht₂_R₁ ht₁_R₁ ht₀_R₁ hne₂₁ hne₂₀ hne₁₀ ht₂_sub ht₁_sub ht₀_sub hd_min₁ hd_min₂
  calc (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V)
    _ = 1 * (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) := by ring
    _ ≤ #(relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀)) *
          (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_pos))
    _ ≤ #(relIndCopyFunSet G H S_active ψ R₁) := h_step

/-- **Universal Punctured `candSet` Lower Bound on `relIndCopyFunSet`**:
For any `ψ ∈ copyFunSet G u₀ H` and any `R_rem ⊆ S_active.erase w₀` (`u₀, w₀ ∈ S_active`) such
that `u₀ ∈ R_rem`, we have
`#(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) ≤
  #(relIndCopyFunSet G H S_active ψ R_rem)`. -/
lemma card_candSet_sdiff_le_card_relIndCopyFunSet_of_mem
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R_rem : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR_rem : R_rem ⊆ S_active.erase w₀) (hu₀_mem : u₀ ∈ R_rem) :
    #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) ≤
      #(relIndCopyFunSet G H S_active ψ R_rem) := by
  have h_ins : insert u₀ (R_rem.erase u₀) = R_rem := insert_erase hu₀_mem
  have h_sub : R_rem.erase u₀ ⊆ (S_active.erase u₀).erase w₀ := by
    intro v hv
    rcases mem_erase.mp hv with ⟨hv_ne_u₀, hv_R⟩
    rcases mem_erase.mp (hR_rem hv_R) with ⟨hv_ne_w₀, hv_S⟩
    exact mem_erase.mpr ⟨hv_ne_w₀, mem_erase.mpr ⟨hv_ne_u₀, hv_S⟩⟩
  rw [← h_ins]
  exact card_candSet_sdiff_le_card_relIndCopyFunSet_insert hψ hu₀ hw₀ h_sub

/-- **One-Step Sprouted `candSet` Lower Bound on `relIndCopyFunSet`**:
If `R₁ ⊆ S_active.erase w₀`, `u₀, t₀ ∈ R₁` with `u₀ ≠ t₀`, and
`G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {s₀}`, then
`#(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
  (d_min - Fintype.card V) ≤ #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_candSet_sdiff_mul_le_card_relIndCopyFunSet_of_erase_one
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR₁ : R₁ ⊆ S_active.erase w₀) (hu₀_R₁ : u₀ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁)
    (hne_ut : u₀ ≠ t₀)
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {s₀})
    {d_min : ℕ}
    (hd_min : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₀),
      d_min ≤ H.degree (g₀ s₀)) :
    #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
      (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR₁_sub : R₁ ⊆ S_active := Subset.trans hR₁ (erase_subset _ _)
  have h_base := card_candSet_sdiff_le_card_relIndCopyFunSet_of_mem hψ hu₀ hw₀
    (Subset.trans (erase_subset _ _) hR₁) (mem_erase.mpr ⟨hne_ut, hu₀_R₁⟩)
  have h_step := card_relIndCopyFunSet_erase_mul_le_of_subset_union_singleton
    hR₁_sub ht₀_R₁ ht₀_sub hd_min
  exact le_trans (Nat.mul_le_mul_right _ h_base) h_step

/-- **Two-Step Sprouted `candSet` Lower Bound on `relIndCopyFunSet`**:
If `R₁ ⊆ S_active.erase w₀`, `u₀, t₁, t₀ ∈ R₁` with `u₀ ≠ t₁`, `u₀ ≠ t₀`, `t₁ ≠ t₀`,
`G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₀}`, and
`G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₁, s₀}`, then
`#(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
  (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_candSet_sdiff_mul_le_card_relIndCopyFunSet_of_erase_two
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ t₁ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR₁ : R₁ ⊆ S_active.erase w₀) (hu₀_R₁ : u₀ ∈ R₁)
    (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁)
    (hne_ut₁ : u₀ ≠ t₁) (hne_ut₀ : u₀ ≠ t₀) (hne : t₁ ≠ t₀)
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₁, s₀})
    {d_min : ℕ}
    (hd_min₀ : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₁).erase t₀),
      d_min ≤ H.degree (g₀ s₀))
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₁),
      d_min ≤ H.degree (g₁ t₀)) :
    #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
      (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR₁_sub : R₁ ⊆ S_active := Subset.trans hR₁ (erase_subset _ _)
  have h_base := card_candSet_sdiff_le_card_relIndCopyFunSet_of_mem hψ hu₀ hw₀
    (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) hR₁))
    (mem_erase.mpr ⟨hne_ut₀, mem_erase.mpr ⟨hne_ut₁, hu₀_R₁⟩⟩)
  have h_step := card_relIndCopyFunSet_erase_two_mul_le_of_subset_union_singleton
    hR₁_sub ht₁_R₁ ht₀_R₁ hne ht₁_sub ht₀_sub hd_min₀ hd_min₁
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_base)) h_step

/-- **Three-Step Sprouted `candSet` Lower Bound on `relIndCopyFunSet`**:
If `R₁ ⊆ S_active.erase w₀`, `u₀, t₂, t₁, t₀ ∈ R₁` pairwise distinct, with
`G.neighborFinset t₂ ⊆ (S_active \ R₁) ∪ {t₁}`,
`G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₂, t₀}`, and
`G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₂, t₁, s₀}`, then
`#(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
  (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_candSet_sdiff_mul_le_card_relIndCopyFunSet_of_erase_three
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ t₂ t₁ t₀ s₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR₁ : R₁ ⊆ S_active.erase w₀) (hu₀_R₁ : u₀ ∈ R₁)
    (ht₂_R₁ : t₂ ∈ R₁) (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁)
    (hne_ut₂ : u₀ ≠ t₂) (hne_ut₁ : u₀ ≠ t₁) (hne_ut₀ : u₀ ≠ t₀)
    (hne₂₁ : t₂ ≠ t₁) (hne₂₀ : t₂ ≠ t₀) (hne₁₀ : t₁ ≠ t₀)
    (ht₂_sub : G.neighborFinset t₂ ⊆ (S_active \ R₁) ∪ {t₁})
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₂, t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₂, t₁, s₀})
    {d_min : ℕ}
    (hd_min₀ : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ (((R₁.erase t₂).erase t₁).erase t₀),
      d_min ≤ H.degree (g₀ s₀))
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₂).erase t₁),
      d_min ≤ H.degree (g₁ t₀))
    (hd_min₂ : ∀ g₂ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₂),
      d_min ≤ H.degree (g₂ t₁)) :
    #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
      (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR₁_sub : R₁ ⊆ S_active := Subset.trans hR₁ (erase_subset _ _)
  have h_base := card_candSet_sdiff_le_card_relIndCopyFunSet_of_mem hψ hu₀ hw₀
    (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) hR₁)))
    (mem_erase.mpr ⟨hne_ut₀, mem_erase.mpr ⟨hne_ut₁, mem_erase.mpr ⟨hne_ut₂, hu₀_R₁⟩⟩⟩)
  have h_step := card_relIndCopyFunSet_erase_three_mul_le_of_subset_union_singleton
    hR₁_sub ht₂_R₁ ht₁_R₁ ht₀_R₁ hne₂₁ hne₂₀ hne₁₀ ht₂_sub ht₁_sub ht₀_sub hd_min₀ hd_min₁ hd_min₂
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_base))) h_step

/-- **Detached One-Vertex Sprouted `candSet` Lower Bound on `relIndCopyFunSet`**:
If `R₁ ⊆ S_active.erase w₀`, `u₀, t₀ ∈ R₁` with `u₀ ≠ t₀`, and
`G.neighborFinset t₀ ⊆ S_active \ R₁`, then
`#(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
  (Fintype.card W - Fintype.card V) ≤ #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_candSet_sdiff_mul_le_card_relIndCopyFunSet_of_erase_one_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR₁ : R₁ ⊆ S_active.erase w₀) (hu₀_R₁ : u₀ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁)
    (hne_ut : u₀ ≠ t₀)
    (ht₀_sub : G.neighborFinset t₀ ⊆ S_active \ R₁) :
    #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
      (Fintype.card W - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR₁_sub : R₁ ⊆ S_active := Subset.trans hR₁ (erase_subset _ _)
  have h_base := card_candSet_sdiff_le_card_relIndCopyFunSet_of_mem hψ hu₀ hw₀
    (Subset.trans (erase_subset _ _) hR₁) (mem_erase.mpr ⟨hne_ut, hu₀_R₁⟩)
  have h_step := card_relIndCopyFunSet_erase_mul_le_of_subset_sdiff
    (H := H) hR₁_sub ht₀_R₁ ht₀_sub ψ
  exact le_trans (Nat.mul_le_mul_right _ h_base) h_step

/-- **Detached Two-Vertex Sprouted `candSet` Lower Bound on `relIndCopyFunSet`**:
If `R₁ ⊆ S_active.erase w₀`, `u₀, t₁, t₀ ∈ R₁` with `u₀ ≠ t₁`, `u₀ ≠ t₀`, `t₁ ≠ t₀`,
`G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₀}`, and
`G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₁}`, then
`#(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
  (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_candSet_sdiff_mul_le_card_relIndCopyFunSet_of_erase_two_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ t₁ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR₁ : R₁ ⊆ S_active.erase w₀) (hu₀_R₁ : u₀ ∈ R₁)
    (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁)
    (hne_ut₁ : u₀ ≠ t₁) (hne_ut₀ : u₀ ≠ t₀) (hne : t₁ ≠ t₀)
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₁})
    {d_min : ℕ}
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₁),
      d_min ≤ H.degree (g₁ t₀)) :
    #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
      (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR₁_sub : R₁ ⊆ S_active := Subset.trans hR₁ (erase_subset _ _)
  have h_base := card_candSet_sdiff_le_card_relIndCopyFunSet_of_mem hψ hu₀ hw₀
    (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) hR₁))
    (mem_erase.mpr ⟨hne_ut₀, mem_erase.mpr ⟨hne_ut₁, hu₀_R₁⟩⟩)
  have h_step := card_relIndCopyFunSet_erase_two_mul_le_of_subset_sdiff
    hR₁_sub ht₁_R₁ ht₀_R₁ hne ht₁_sub ht₀_sub hd_min₁
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_base)) h_step

/-- **Detached Three-Vertex Sprouted `candSet` Lower Bound on `relIndCopyFunSet`**:
If `R₁ ⊆ S_active.erase w₀`, `u₀, t₂, t₁, t₀ ∈ R₁` pairwise distinct, with
`G.neighborFinset t₂ ⊆ (S_active \ R₁) ∪ {t₁}`,
`G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₂, t₀}`, and
`G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₂, t₁}`, then
`#(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
  (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  #(relIndCopyFunSet G H S_active ψ R₁)`. -/
lemma card_candSet_sdiff_mul_le_card_relIndCopyFunSet_of_erase_three_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ w₀ t₂ t₁ t₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    (hR₁ : R₁ ⊆ S_active.erase w₀) (hu₀_R₁ : u₀ ∈ R₁)
    (ht₂_R₁ : t₂ ∈ R₁) (ht₁_R₁ : t₁ ∈ R₁) (ht₀_R₁ : t₀ ∈ R₁)
    (hne_ut₂ : u₀ ≠ t₂) (hne_ut₁ : u₀ ≠ t₁) (hne_ut₀ : u₀ ≠ t₀)
    (hne₂₁ : t₂ ≠ t₁) (hne₂₀ : t₂ ≠ t₀) (hne₁₀ : t₁ ≠ t₀)
    (ht₂_sub : G.neighborFinset t₂ ⊆ (S_active \ R₁) ∪ {t₁})
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R₁) ∪ {t₂, t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R₁) ∪ {t₂, t₁})
    {d_min : ℕ}
    (hd_min₁ : ∀ g₁ ∈ relIndCopyFunSet G H S_active ψ ((R₁.erase t₂).erase t₁),
      d_min ≤ H.degree (g₁ t₀))
    (hd_min₂ : ∀ g₂ ∈ relIndCopyFunSet G H S_active ψ (R₁.erase t₂),
      d_min ≤ H.degree (g₂ t₁)) :
    #(candSet G H w₀ u₀ ψ \ ((G.neighborFinset w₀).erase u₀).image ψ) *
      (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #(relIndCopyFunSet G H S_active ψ R₁) := by
  have hR₁_sub : R₁ ⊆ S_active := Subset.trans hR₁ (erase_subset _ _)
  have h_base := card_candSet_sdiff_le_card_relIndCopyFunSet_of_mem hψ hu₀ hw₀
    (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) hR₁)))
    (mem_erase.mpr ⟨hne_ut₀, mem_erase.mpr ⟨hne_ut₁, mem_erase.mpr ⟨hne_ut₂, hu₀_R₁⟩⟩⟩)
  have h_step := card_relIndCopyFunSet_erase_three_mul_le_of_subset_sdiff
    hR₁_sub ht₂_R₁ ht₁_R₁ ht₀_R₁ hne₂₁ hne₂₀ hne₁₀ ht₂_sub ht₁_sub ht₀_sub hd_min₁ hd_min₂
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_base))) h_step

/-- **Ample Fiber Cardinality Lower Bound (`k < #F₁`)**:
If `resMap R₁ φ₀ ∈ ampleSet I k R₁` and `(univ \ R₁).Nonempty`, then the `R₁`-fiber
`{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}` has cardinality strictly greater than `k`:
`k < #{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}`. -/
lemma lt_card_filter_resMap_of_mem_ampleSet
    {I : Finset (V → W)} {k : ℕ} {R₁ : Finset V} {φ₀ : V → W}
    (h_ample : resMap R₁ φ₀ ∈ ampleSet I k R₁)
    (h_nonempty : (univ \ R₁).Nonempty) :
    k < #{φ ∈ I | resMap R₁ φ = resMap R₁ φ₀} := by
  rcases h_nonempty with ⟨z₀, hz₀⟩
  have hz₀_not_R₁ : z₀ ∉ R₁ := (Finset.mem_sdiff.mp hz₀).2
  exact lt_of_lt_of_le (lt_card_image_eval_of_mem_ampleSet h_ample hz₀_not_R₁) card_image_le

/-- **Double-Counting Common-Neighborhood Sum Bound for `Y ⊆ relIndCandSet (S_active.erase w₀ ∩ R₁)`**:
If `R₁` is a maximal proper `k`-ample set for `I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`
and `Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀`, then
`∑ g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}, #{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ≤ #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) * (Fintype.card V * k + 1) ^ Fintype.card V)`. -/
lemma sum_card_filter_forall_adj_le_of_subset_relIndCandSet_inter
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {k : ℕ} (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    {g₀ : V → W} {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) :
    (∑ g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀},
      #{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}) ≤
      #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
        (Fintype.card V * k + 1) ^ Fintype.card V) := by
  apply sum_card_filter_forall_adj_le_of_maximal_proper_ampleSet_relIndCopyFunSet
    hH_free hψ hu₀ hw₀ hI h_max
  · intro x hx
    exact (mem_filter.mp (hY hx)).2.1
  · intro x hx
    exact (mem_filter.mp (hY hx)).2.2.1
  · intro x hx z hz
    have hz' : z ∈ G.neighborFinset w₀ ∩ (S_active.erase w₀ ∩ R₁) := by
      simpa only [inter_assoc] using hz
    exact (mem_filter.mp (hY hx)).2.2.2 z hz'

/-- **Pigeonhole Sparse-Closing Representative in a Maximal Proper Ample Fiber**:
Under the hypotheses of `sum_card_filter_forall_adj_le_of_subset_relIndCandSet_inter`, if
`resMap R₁ g₀ ∈ ampleSet I k R₁` and `(univ \ R₁).Nonempty`, then there exists
`g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}` such that
`#{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} * (k + 1) ≤
  #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) * (Fintype.card V * k + 1) ^ Fintype.card V)`. -/
lemma exists_mem_filter_resMap_card_filter_forall_adj_mul_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {k : ℕ} (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    {g₀ : V → W} (h_amp : resMap R₁ g₀ ∈ ampleSet I k R₁)
    (h_nonempty : (univ \ R₁).Nonempty)
    {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) :
    ∃ g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀},
      #{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} * (k + 1) ≤
        #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
          (Fintype.card V * k + 1) ^ Fintype.card V) := by
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}
  let B := #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
    (Fintype.card V * k + 1) ^ Fintype.card V)
  let f : (V → W) → ℕ := fun g =>
    #{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}
  have hF₁_card : k + 1 ≤ #F₁ := lt_card_filter_resMap_of_mem_ampleSet h_amp h_nonempty
  have hF₁_nonempty : F₁.Nonempty := card_pos.mp (Nat.zero_lt_of_lt hF₁_card)
  have h_sum_le : ∑ g ∈ F₁, f g ≤ B :=
    sum_card_filter_forall_adj_le_of_subset_relIndCandSet_inter
      hH_free hψ hu₀ hw₀ hI h_max hY
  by_contra h_none
  have h_all : ∀ g ∈ F₁, B + 1 ≤ f g * (k + 1) :=
    fun g hg => not_le.mp (fun hle => h_none ⟨g, hg, hle⟩)
  have h_sum_mul : #F₁ * (B + 1) ≤ (∑ g ∈ F₁, f g) * (k + 1) := by
    rw [sum_mul]
    calc #F₁ * (B + 1)
      _ = ∑ _g ∈ F₁, (B + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ g ∈ F₁, f g * (k + 1) := sum_le_sum h_all
  have h1 : (k + 1) * (B + 1) ≤ #F₁ * (B + 1) := Nat.mul_le_mul_right _ hF₁_card
  have h2 : (∑ g ∈ F₁, f g) * (k + 1) ≤ B * (k + 1) := Nat.mul_le_mul_right _ h_sum_le
  have h3 : (k + 1) * (B + 1) = B * (k + 1) + (k + 1) := by ring
  omega

/-- **Boundary Candidate Set Inclusion under Active-Set Restriction**:
If `R_inter ⊆ S_active` and `g₀ ∈ relIndCopyFunSet G H S_active ψ R_inter`, then for every `u : V`
and `R₁ : Finset V`,
`boundaryCandSet G H (S_active \ R₁) g₀ u ⊆ boundaryCandSet G H S_active ψ u`. -/
lemma boundaryCandSet_sdiff_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R_inter : Finset V} (hR_inter : R_inter ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R_inter)
    (R₁ : Finset V) (u : V) :
    boundaryCandSet G H (S_active \ R₁) g₀ u ⊆ boundaryCandSet G H S_active ψ u := by
  have hg₀_fix := (mem_relIndCopyFunSet_iff.mp hg₀).2.2.2
  intro x hx
  rw [boundaryCandSet, mem_filter] at hx ⊢
  rcases hx with ⟨_, hx_not_im, hx_adj⟩
  refine ⟨mem_univ x, ?_, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_sdiff, rfl⟩
    have hv_not_S : v ∉ S_active := (Finset.mem_sdiff.mp hv_sdiff).2
    have hv_not_inter : v ∉ R_inter := fun h => hv_not_S (hR_inter h)
    have hv_not_sdiff : v ∉ S_active \ R₁ := fun h => hv_not_S (Finset.mem_sdiff.mp h).1
    rw [← hg₀_fix v hv_not_inter] at hx_not_im
    exact hx_not_im (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨mem_univ v, hv_not_sdiff⟩, rfl⟩)
  · intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hz_N, hz_not_S⟩
    have hz_not_inter : z ∉ R_inter := fun h => hz_not_S (hR_inter h)
    have hz_not_sdiff : z ∉ S_active \ R₁ := fun h => hz_not_S (Finset.mem_sdiff.mp h).1
    rw [← hg₀_fix z hz_not_inter]
    exact hx_adj z (Finset.mem_sdiff.mpr ⟨hz_N, hz_not_sdiff⟩)

/-- **Ample Fiber Decomposition / Tower Law for `relIndCopyFunSet`**:
For any `R ⊆ S_active`, any `R₁ : Finset V`, and any `g₀ ∈ relIndCopyFunSet G H S_active ψ R`,
every relative extension `φ ∈ relIndCopyFunSet G H (S_active \ R₁) g₀ (R \ R₁)` belongs to the
`R₁`-fiber `{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}`. -/
lemma relIndCopyFunSet_sdiff_subset_filter_resMap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R) :
    relIndCopyFunSet G H (S_active \ R₁) g₀ (R \ R₁) ⊆
      {φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} := by
  rcases mem_relIndCopyFunSet_iff.mp hg₀ with ⟨hg₀_inj, hg₀_hom, hg₀_bndry, hg₀_fix⟩
  intro φ hφ
  rcases mem_relIndCopyFunSet_iff.mp hφ with ⟨hφ_inj, hφ_hom, hφ_bndry, hφ_fix⟩
  rw [mem_filter]
  refine ⟨?_, ?_⟩
  · rw [mem_relIndCopyFunSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      by_cases hu_R₁ : u ∈ R₁ <;> by_cases hv_R₁ : v ∈ R₁
      · have hu_not : u ∉ R \ R₁ := fun h => (Finset.mem_sdiff.mp h).2 hu_R₁
        have hv_not : v ∉ R \ R₁ := fun h => (Finset.mem_sdiff.mp h).2 hv_R₁
        rw [hφ_fix u hu_not, hφ_fix v hv_not] at huv
        exact hg₀_inj u hu v hv huv
      · exfalso
        have hv_sdiff : v ∈ R \ R₁ := Finset.mem_sdiff.mpr ⟨hv, hv_R₁⟩
        have hu_not : u ∉ R \ R₁ := fun h => (Finset.mem_sdiff.mp h).2 hu_R₁
        have hu_out : u ∈ univ \ (S_active \ R₁) :=
          Finset.mem_sdiff.mpr ⟨mem_univ u, fun h => (Finset.mem_sdiff.mp h).2 hu_R₁⟩
        have hb_v := (mem_filter.mp (hφ_bndry v hv_sdiff)).2.1
        rw [← huv, hφ_fix u hu_not] at hb_v
        exact hb_v (mem_image_of_mem g₀ hu_out)
      · exfalso
        have hu_sdiff : u ∈ R \ R₁ := Finset.mem_sdiff.mpr ⟨hu, hu_R₁⟩
        have hv_not : v ∉ R \ R₁ := fun h => (Finset.mem_sdiff.mp h).2 hv_R₁
        have hv_out : v ∈ univ \ (S_active \ R₁) :=
          Finset.mem_sdiff.mpr ⟨mem_univ v, fun h => (Finset.mem_sdiff.mp h).2 hv_R₁⟩
        have hb_u := (mem_filter.mp (hφ_bndry u hu_sdiff)).2.1
        rw [huv, hφ_fix v hv_not] at hb_u
        exact hb_u (mem_image_of_mem g₀ hv_out)
      · exact hφ_inj u (Finset.mem_sdiff.mpr ⟨hu, hu_R₁⟩) v (Finset.mem_sdiff.mpr ⟨hv, hv_R₁⟩) huv
    · intro u hu v hv huv
      by_cases hu_R₁ : u ∈ R₁ <;> by_cases hv_R₁ : v ∈ R₁
      · have hu_not : u ∉ R \ R₁ := fun h => (Finset.mem_sdiff.mp h).2 hu_R₁
        have hv_not : v ∉ R \ R₁ := fun h => (Finset.mem_sdiff.mp h).2 hv_R₁
        rw [hφ_fix u hu_not, hφ_fix v hv_not]
        exact hg₀_hom u hu v hv huv
      · have hv_sdiff : v ∈ R \ R₁ := Finset.mem_sdiff.mpr ⟨hv, hv_R₁⟩
        have hu_not : u ∉ R \ R₁ := fun h => (Finset.mem_sdiff.mp h).2 hu_R₁
        have hu_N : u ∈ G.neighborFinset v \ (S_active \ R₁) :=
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm,
            fun h => (Finset.mem_sdiff.mp h).2 hu_R₁⟩
        rw [hφ_fix u hu_not]
        exact ((mem_filter.mp (hφ_bndry v hv_sdiff)).2.2 u hu_N).symm
      · have hu_sdiff : u ∈ R \ R₁ := Finset.mem_sdiff.mpr ⟨hu, hu_R₁⟩
        have hv_not : v ∉ R \ R₁ := fun h => (Finset.mem_sdiff.mp h).2 hv_R₁
        have hv_N : v ∈ G.neighborFinset u \ (S_active \ R₁) :=
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u v).mpr huv,
            fun h => (Finset.mem_sdiff.mp h).2 hv_R₁⟩
        rw [hφ_fix v hv_not]
        exact (mem_filter.mp (hφ_bndry u hu_sdiff)).2.2 v hv_N
      · exact hφ_hom u (Finset.mem_sdiff.mpr ⟨hu, hu_R₁⟩) v (Finset.mem_sdiff.mpr ⟨hv, hv_R₁⟩) huv
    · intro u hu
      by_cases hu_R₁ : u ∈ R₁
      · have hu_not : u ∉ R \ R₁ := fun h => (Finset.mem_sdiff.mp h).2 hu_R₁
        rw [hφ_fix u hu_not]
        exact hg₀_bndry u hu
      · exact boundaryCandSet_sdiff_subset hR_sub hg₀ R₁ u
          (hφ_bndry u (Finset.mem_sdiff.mpr ⟨hu, hu_R₁⟩))
    · intro v hv
      have hv_not_sdiff : v ∉ R \ R₁ := fun h => hv (Finset.mem_sdiff.mp h).1
      rw [hφ_fix v hv_not_sdiff, hg₀_fix v hv]
  · rw [resMap_eq_iff]
    intro v hv_R₁
    exact hφ_fix v (fun h => (Finset.mem_sdiff.mp h).2 hv_R₁)

/-- **Ample Fiber Cardinality Lower Bound via Relative Tower Law**:
For any `R ⊆ S_active`, any `R₁ : Finset V`, and any `g₀ ∈ relIndCopyFunSet G H S_active ψ R`,
`#(relIndCopyFunSet G H (S_active \ R₁) g₀ (R \ R₁)) ≤
  #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}`. -/
lemma card_relIndCopyFunSet_sdiff_le_card_filter_resMap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R) :
    #(relIndCopyFunSet G H (S_active \ R₁) g₀ (R \ R₁)) ≤
      #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} :=
  card_le_card (relIndCopyFunSet_sdiff_subset_filter_resMap hR_sub hg₀)

/-- **Exact Ample Fiber Decomposition Identity for `relIndCopyFunSet`**:
For any `R ⊆ S_active`, any `R₁ : Finset V`, and any `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, the
`R₁`-fiber of `g₀` in `relIndCopyFunSet G H S_active ψ R` is equal to
`relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁)`. -/
lemma filter_resMap_eq_relIndCopyFunSet_sdiff_inter
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R) :
    {φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} =
      relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁) := by
  have h_sdiff_eq : R \ (R ∩ R₁) = R \ R₁ := by
    ext v
    simp only [Finset.mem_sdiff, mem_inter, not_and]
    exact ⟨fun ⟨hv, h⟩ => ⟨hv, h hv⟩, fun ⟨hv, h⟩ => ⟨hv, fun _ => h⟩⟩
  apply Subset.antisymm
  · rcases mem_relIndCopyFunSet_iff.mp hg₀ with ⟨_, _, _, hg₀_fix⟩
    intro φ hφ
    rcases mem_filter.mp hφ with ⟨hφ_mem, hφ_res⟩
    have h_agree : ∀ v ∈ R₁, φ v = g₀ v := resMap_eq_iff.mp hφ_res
    rcases mem_relIndCopyFunSet_iff.mp hφ_mem with ⟨hφ_inj, hφ_hom, hφ_bndry, hφ_fix⟩
    rw [mem_relIndCopyFunSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      exact hφ_inj u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv
    · intro u hu v hv huv
      exact hφ_hom u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv
    · intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨hu_R, hu_not_R₁⟩
      have hb_u := hφ_bndry u hu_R
      rw [boundaryCandSet, mem_filter] at hb_u ⊢
      rcases hb_u with ⟨_, hu_not_im, hu_adj⟩
      refine ⟨mem_univ (φ u), ?_, ?_⟩
      · intro h_im
        rcases mem_image.mp h_im with ⟨v, hv_out, hv_eq⟩
        have hv_not_sdiff : v ∉ S_active \ (R ∩ R₁) := (Finset.mem_sdiff.mp hv_out).2
        by_cases hv_S : v ∈ S_active
        · have hv_inter : v ∈ R ∩ R₁ := by
            by_contra hv_not_inter
            exact hv_not_sdiff (Finset.mem_sdiff.mpr ⟨hv_S, hv_not_inter⟩)
          rcases mem_inter.mp hv_inter with ⟨hv_R, hv_R₁⟩
          rw [← h_agree v hv_R₁] at hv_eq
          exact hu_not_R₁ (hφ_inj u hu_R v hv_R hv_eq.symm ▸ hv_R₁)
        · have hv_not_R : v ∉ R := fun h => hv_S (hR_sub h)
          rw [hg₀_fix v hv_not_R] at hv_eq
          exact hu_not_im (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨mem_univ v, hv_S⟩, hv_eq⟩)
      · intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hz_N, hz_not_sdiff⟩
        by_cases hz_S : z ∈ S_active
        · have hz_inter : z ∈ R ∩ R₁ := by
            by_contra hz_not_inter
            exact hz_not_sdiff (Finset.mem_sdiff.mpr ⟨hz_S, hz_not_inter⟩)
          rcases mem_inter.mp hz_inter with ⟨hz_R, hz_R₁⟩
          rw [← h_agree z hz_R₁]
          exact hφ_hom u hu_R z hz_R ((G.mem_neighborFinset u z).mp hz_N)
        · have hz_not_R : z ∉ R := fun h => hz_S (hR_sub h)
          rw [hg₀_fix z hz_not_R]
          exact hu_adj z (Finset.mem_sdiff.mpr ⟨hz_N, hz_S⟩)
    · intro v hv
      by_cases hv_R : v ∈ R
      · have hv_R₁ : v ∈ R₁ := by
          by_contra hv_not_R₁
          exact hv (Finset.mem_sdiff.mpr ⟨hv_R, hv_not_R₁⟩)
        exact h_agree v hv_R₁
      · rw [hφ_fix v hv_R, hg₀_fix v hv_R]
  · intro φ hφ
    rw [← h_sdiff_eq] at hφ
    have h_mem := relIndCopyFunSet_sdiff_subset_filter_resMap hR_sub hg₀ hφ
    rcases mem_filter.mp h_mem with ⟨hφ_R, hφ_res_inter⟩
    refine mem_filter.mpr ⟨hφ_R, ?_⟩
    rw [resMap_eq_iff]
    intro v hv_R₁
    by_cases hv_R : v ∈ R
    · exact resMap_eq_iff.mp hφ_res_inter v (mem_inter.mpr ⟨hv_R, hv_R₁⟩)
    · rw [(mem_relIndCopyFunSet_iff.mp hφ_R).2.2.2 v hv_R,
        (mem_relIndCopyFunSet_iff.mp hg₀).2.2.2 v hv_R]

/-- **Self-Membership of `g₀` in `relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ R'`**:
For any `R ⊆ S_active`, `R₁ : Finset V`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, and
`R' ⊆ R \ R₁`, we have `g₀ ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ R'`. -/
lemma mem_relIndCopyFunSet_sdiff_inter_self
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ R' : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    (hR' : R' ⊆ R \ R₁) :
    g₀ ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ R' := by
  have hg₀_full : g₀ ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁) := by
    rw [← filter_resMap_eq_relIndCopyFunSet_sdiff_inter hR_sub hg₀]
    exact mem_filter.mpr ⟨hg₀, rfl⟩
  rcases mem_relIndCopyFunSet_iff.mp hg₀_full with ⟨h_inj, h_hom, h_bndry, _⟩
  rw [mem_relIndCopyFunSet_iff]
  refine ⟨?_, ?_, ?_, fun _ _ => rfl⟩
  · intro u hu v hv huv
    exact h_inj u (hR' hu) v (hR' hv) huv
  · intro u hu v hv huv
    exact h_hom u (hR' hu) v (hR' hv) huv
  · intro u hu
    exact h_bndry u (hR' hu)

/-- **Maximal Proper Ample Fiber Two-Sided Pinching Bound**:
In `I = relIndCopyFunSet G H S_active ψ R` (`R ⊆ S_active`), if `R₁` is a maximal proper `k`-ample
set, `g₀ ∈ I`, and `z₀ ∈ R \ R₁` is adjacent in `G` to `r₀ ∈ R₁` with `r₀ ∈ R ∨ r₀ ∉ S_active`, then
`#(relIndCopyFunSet G H (S_active \ R₁) g₀ (R \ R₁)) ≤
  H.degree (g₀ r₀) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_relIndCopyFunSet_sdiff_le_degree_mul_of_maximal_proper_ampleSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {z₀ r₀ : V} {ψ g₀ : V → W} {S_active R R₁ : Finset V} {k : ℕ}
    (hR_sub : R ⊆ S_active)
    (hz₀_R : z₀ ∈ R) (hz₀_not_R₁ : z₀ ∉ R₁)
    (hr₀_adj : G.Adj z₀ r₀) (hr₀_R₁ : r₀ ∈ R₁)
    (hr₀_dom : r₀ ∈ R ∨ r₀ ∉ S_active)
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R') :
    #(relIndCopyFunSet G H (S_active \ R₁) g₀ (R \ R₁)) ≤
      H.degree (g₀ r₀) * (Fintype.card V * k + 1) ^ Fintype.card V :=
  le_trans (card_relIndCopyFunSet_sdiff_le_card_filter_resMap hR_sub hg₀)
    (card_filter_resMap_le_degree_mul_of_maximal_proper_ampleSet_relIndCopyFunSet
      Subset.rfl hz₀_R hz₀_not_R₁ hr₀_adj hr₀_R₁ hr₀_dom hg₀ h_max)

/-- Universal set difference identity `(S_active \ (R ∩ R₁)) \ (R \ R₁) = S_active \ R`. -/
lemma sdiff_inter_sdiff_sdiff_eq
    (S_active R R₁ : Finset V) :
    (S_active \ (R ∩ R₁)) \ (R \ R₁) = S_active \ R := by
  ext v
  simp only [Finset.mem_sdiff, mem_inter, not_and]
  constructor
  · rintro ⟨⟨hv_S, hv_not_inter⟩, hv_not_sdiff⟩
    refine ⟨hv_S, fun hv_R => ?_⟩
    exact hv_not_inter hv_R (not_not.mp (hv_not_sdiff hv_R))
  · rintro ⟨hv_S, hv_not_R⟩
    exact ⟨⟨hv_S, fun hv_R _ => hv_not_R hv_R⟩, fun hv_R _ => hv_not_R hv_R⟩

/-- Cardinality form of `filter_resMap_eq_relIndCopyFunSet_sdiff_inter`. -/
lemma card_filter_resMap_eq_card_relIndCopyFunSet_sdiff_inter
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R) :
    #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} =
      #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁)) :=
  congr_arg card (filter_resMap_eq_relIndCopyFunSet_sdiff_inter hR_sub hg₀)

/-- **Degree-0 Ample Fiber Lower Bound**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `t₀ ∈ R \ R₁`, and
`G.neighborFinset t₀ ⊆ S_active \ R`, then
`Fintype.card W - Fintype.card V ≤ #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}`. -/
lemma sub_card_le_card_filter_resMap_of_subset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₀ : V} (ht₀ : t₀ ∈ R \ R₁)
    (ht₀_sub : G.neighborFinset t₀ ⊆ S_active \ R) :
    Fintype.card W - Fintype.card V ≤
      #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} := by
  rw [card_filter_resMap_eq_card_relIndCopyFunSet_sdiff_inter hR_sub hg₀]
  have h_sub_S' : R \ R₁ ⊆ S_active \ (R ∩ R₁) := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_R, hv_not_R₁⟩
    exact Finset.mem_sdiff.mpr ⟨hR_sub hv_R, fun h => hv_not_R₁ (mem_inter.mp h).2⟩
  have ht₀_sub' : G.neighborFinset t₀ ⊆ (S_active \ (R ∩ R₁)) \ (R \ R₁) := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₀_sub
  have hg₀_er : g₀ ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₀) :=
    mem_relIndCopyFunSet_sdiff_inter_self hR_sub hg₀ (erase_subset _ _)
  have h_pos : 1 ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₀)) :=
    card_pos.mpr ⟨g₀, hg₀_er⟩
  have h_step := card_relIndCopyFunSet_erase_mul_le_of_subset_sdiff
    (H := H) h_sub_S' ht₀ ht₀_sub' g₀
  calc Fintype.card W - Fintype.card V
    _ = 1 * (Fintype.card W - Fintype.card V) := (Nat.one_mul _).symm
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₀)) *
          (Fintype.card W - Fintype.card V) := Nat.mul_le_mul_right _ h_pos
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁)) := h_step

/-- **Cross-Component Isolated-vs-Anchored Pinching Theorem in Maximal Proper Ample Fibers**:
If `R₁` is a maximal proper `k`-ample set for `relIndCopyFunSet G H S_active ψ R` (`R ⊆ S_active`),
`t₀ ∈ R \ R₁` satisfies `G.neighborFinset t₀ ⊆ S_active \ R` (relative degree 0), and `z₀ ∈ R \ R₁`
is adjacent in `G` to `r₀ ∈ R₁` (`r₀ ∈ R ∨ r₀ ∉ S_active`), then
`Fintype.card W - Fintype.card V ≤ H.degree (g₀ r₀) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma sub_card_le_degree_mul_of_maximal_proper_ampleSet_sdiff_and_adj
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₀ z₀ r₀ : V} (ht₀ : t₀ ∈ R \ R₁) (ht₀_sub : G.neighborFinset t₀ ⊆ S_active \ R)
    (hz₀ : z₀ ∈ R \ R₁) (hr₀_adj : G.Adj z₀ r₀) (hr₀_R₁ : r₀ ∈ R₁)
    (hr₀_dom : r₀ ∈ R ∨ r₀ ∉ S_active)
    {k : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R') :
    Fintype.card W - Fintype.card V ≤
      H.degree (g₀ r₀) * (Fintype.card V * k + 1) ^ Fintype.card V :=
  le_trans
    (sub_card_le_card_filter_resMap_of_subset_sdiff hR_sub hg₀ ht₀ ht₀_sub)
    (card_filter_resMap_le_degree_mul_of_maximal_proper_ampleSet_relIndCopyFunSet
      Subset.rfl (Finset.mem_sdiff.mp hz₀).1 (Finset.mem_sdiff.mp hz₀).2
      hr₀_adj hr₀_R₁ hr₀_dom hg₀ h_max)

/-- **Degree-1 Ample Fiber Lower Bound**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `t₀ ∈ R \ R₁`, and
`G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {s₀}`, then
`d_min - Fintype.card V ≤ #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}`. -/
lemma sub_card_le_card_filter_resMap_of_subset_union_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₀ s₀ : V} (ht₀ : t₀ ∈ R \ R₁)
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {s₀})
    {d_min : ℕ}
    (hd_min : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₀),
      d_min ≤ H.degree (g s₀)) :
    d_min - Fintype.card V ≤
      #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} := by
  rw [card_filter_resMap_eq_card_relIndCopyFunSet_sdiff_inter hR_sub hg₀]
  have h_sub_S' : R \ R₁ ⊆ S_active \ (R ∩ R₁) := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_R, hv_not_R₁⟩
    exact Finset.mem_sdiff.mpr ⟨hR_sub hv_R, fun h => hv_not_R₁ (mem_inter.mp h).2⟩
  have ht₀_sub' : G.neighborFinset t₀ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {s₀} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₀_sub
  have hg₀_er : g₀ ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₀) :=
    mem_relIndCopyFunSet_sdiff_inter_self hR_sub hg₀ (erase_subset _ _)
  have h_pos : 1 ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₀)) :=
    card_pos.mpr ⟨g₀, hg₀_er⟩
  have h_step := card_relIndCopyFunSet_erase_mul_le_of_subset_union_singleton
    h_sub_S' ht₀ ht₀_sub' hd_min
  calc d_min - Fintype.card V
    _ = 1 * (d_min - Fintype.card V) := (Nat.one_mul _).symm
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₀)) *
          (d_min - Fintype.card V) := Nat.mul_le_mul_right _ h_pos
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁)) := h_step

/-- **Two-Step Chain Ample Fiber Lower Bound**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `t₁, t₀ ∈ R \ R₁` (`t₁ ≠ t₀`),
`G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₀}`, and
`G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₁, s₀}`, then
`(d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}`. -/
lemma mul_sub_card_le_card_filter_resMap_of_two_subset_union_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₁ t₀ s₀ : V} (ht₁ : t₁ ∈ R \ R₁) (ht₀ : t₀ ∈ R \ R₁) (hne : t₁ ≠ t₀)
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₁, s₀})
    {d_min : ℕ}
    (hd_min₀ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₁).erase t₀),
      d_min ≤ H.degree (g s₀))
    (hd_min₁ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₁),
      d_min ≤ H.degree (g t₀)) :
    (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} := by
  rw [card_filter_resMap_eq_card_relIndCopyFunSet_sdiff_inter hR_sub hg₀]
  have h_sub_S' : R \ R₁ ⊆ S_active \ (R ∩ R₁) := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_R, hv_not_R₁⟩
    exact Finset.mem_sdiff.mpr ⟨hR_sub hv_R, fun h => hv_not_R₁ (mem_inter.mp h).2⟩
  have ht₁_sub' : G.neighborFinset t₁ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {t₀} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₁_sub
  have ht₀_sub' : G.neighborFinset t₀ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {t₁, s₀} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₀_sub
  have hg₀_er : g₀ ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₁).erase t₀) :=
    mem_relIndCopyFunSet_sdiff_inter_self hR_sub hg₀
      (Subset.trans (erase_subset _ _) (erase_subset _ _))
  have h_pos : 1 ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₁).erase t₀)) :=
    card_pos.mpr ⟨g₀, hg₀_er⟩
  have h_step := card_relIndCopyFunSet_erase_two_mul_le_of_subset_union_singleton
    h_sub_S' ht₁ ht₀ hne ht₁_sub' ht₀_sub' hd_min₀ hd_min₁
  calc (d_min - Fintype.card V) * (d_min - Fintype.card V)
    _ = 1 * (d_min - Fintype.card V) * (d_min - Fintype.card V) := by ring
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₁).erase t₀)) *
          (d_min - Fintype.card V) * (d_min - Fintype.card V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_pos)
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁)) := h_step

/-- **Maximal Proper Ample Two-Step Chain Pinching Theorem**:
Under the hypotheses of `mul_sub_card_le_card_filter_resMap_of_two_subset_union_singleton`, if `R₁`
is a maximal proper `k`-ample set for `relIndCopyFunSet G H S_active ψ R` and `t₀` is adjacent in `G`
to `s₀ ∈ R₁` (`s₀ ∈ R ∨ s₀ ∉ S_active`), then
`(d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  H.degree (g₀ s₀) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma mul_sub_card_le_degree_mul_of_maximal_proper_ampleSet_two_chain
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₁ t₀ s₀ : V} (ht₁ : t₁ ∈ R \ R₁) (ht₀ : t₀ ∈ R \ R₁) (hne : t₁ ≠ t₀)
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₁, s₀})
    (hadj_ts : G.Adj t₀ s₀) (hs₀_R₁ : s₀ ∈ R₁) (hs₀_dom : s₀ ∈ R ∨ s₀ ∉ S_active)
    {k d_min : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R')
    (hd_min₀ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₁).erase t₀),
      d_min ≤ H.degree (g s₀))
    (hd_min₁ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₁),
      d_min ≤ H.degree (g t₀)) :
    (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      H.degree (g₀ s₀) * (Fintype.card V * k + 1) ^ Fintype.card V :=
  le_trans
    (mul_sub_card_le_card_filter_resMap_of_two_subset_union_singleton
      hR_sub hg₀ ht₁ ht₀ hne ht₁_sub ht₀_sub hd_min₀ hd_min₁)
    (card_filter_resMap_le_degree_mul_of_maximal_proper_ampleSet_relIndCopyFunSet
      Subset.rfl (Finset.mem_sdiff.mp ht₀).1 (Finset.mem_sdiff.mp ht₀).2
      hadj_ts hs₀_R₁ hs₀_dom hg₀ h_max)

/-- **Detached Two-Vertex Component Ample Fiber Lower Bound**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `t₁, t₀ ∈ R \ R₁` (`t₁ ≠ t₀`),
`G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₀}`, and
`G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₁}`, then
`(Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) ≤
  #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}`. -/
lemma mul_sub_card_le_card_filter_resMap_of_two_subset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₁ t₀ : V} (ht₁ : t₁ ∈ R \ R₁) (ht₀ : t₀ ∈ R \ R₁) (hne : t₁ ≠ t₀)
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₁})
    {d_min : ℕ}
    (hd_min₁ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₁),
      d_min ≤ H.degree (g t₀)) :
    (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) ≤
      #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} := by
  rw [card_filter_resMap_eq_card_relIndCopyFunSet_sdiff_inter hR_sub hg₀]
  have h_sub_S' : R \ R₁ ⊆ S_active \ (R ∩ R₁) := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_R, hv_not_R₁⟩
    exact Finset.mem_sdiff.mpr ⟨hR_sub hv_R, fun h => hv_not_R₁ (mem_inter.mp h).2⟩
  have ht₁_sub' : G.neighborFinset t₁ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {t₀} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₁_sub
  have ht₀_sub' : G.neighborFinset t₀ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {t₁} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₀_sub
  have hg₀_er : g₀ ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₁).erase t₀) :=
    mem_relIndCopyFunSet_sdiff_inter_self hR_sub hg₀
      (Subset.trans (erase_subset _ _) (erase_subset _ _))
  have h_pos : 1 ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₁).erase t₀)) :=
    card_pos.mpr ⟨g₀, hg₀_er⟩
  have h_step := card_relIndCopyFunSet_erase_two_mul_le_of_subset_sdiff
    h_sub_S' ht₁ ht₀ hne ht₁_sub' ht₀_sub' hd_min₁
  calc (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V)
    _ = 1 * (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) := by ring
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₁).erase t₀)) *
          (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_pos)
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁)) := h_step

/-- **Maximal Proper Ample Detached Two-Vertex Component Pinching Theorem**:
Under the hypotheses of `mul_sub_card_le_card_filter_resMap_of_two_subset_sdiff`, if `R₁` is a
maximal proper `k`-ample set for `relIndCopyFunSet G H S_active ψ R`, then
`(Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) ≤
  Fintype.card W * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma mul_sub_card_le_card_mul_of_maximal_proper_ampleSet_two_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₁ t₀ : V} (ht₁ : t₁ ∈ R \ R₁) (ht₀ : t₀ ∈ R \ R₁) (hne : t₁ ≠ t₀)
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₁})
    {k d_min : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R')
    (hd_min₁ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₁),
      d_min ≤ H.degree (g t₀)) :
    (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) ≤
      Fintype.card W * (Fintype.card V * k + 1) ^ Fintype.card V := by
  have h_low := mul_sub_card_le_card_filter_resMap_of_two_subset_sdiff
    hR_sub hg₀ ht₁ ht₀ hne ht₁_sub ht₀_sub hd_min₁
  have h_up := card_filter_resMap_le_mul_card_image_eval_of_maximal_proper_ampleSet
    (Finset.mem_sdiff.mp ht₀).2 h_max g₀
  have h_im_le : #({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}.image
      (fun φ => φ t₀)) ≤ Fintype.card W := by
    calc #({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}.image
          (fun φ => φ t₀))
      _ ≤ #(univ : Finset W) := card_le_univ _
      _ = Fintype.card W := card_univ
  exact le_trans h_low (le_trans h_up (Nat.mul_le_mul_right _ h_im_le))

/-- **Three-Step Chain Ample Fiber Lower Bound**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `t₂, t₁, t₀ ∈ R \ R₁` pairwise
distinct, with `G.neighborFinset t₂ ⊆ (S_active \ R) ∪ {t₁}`,
`G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₂, t₀}`, and
`G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₂, t₁, s₀}`, then
`(d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}`. -/
lemma mul_sub_card_le_card_filter_resMap_of_three_subset_union_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₂ t₁ t₀ s₀ : V} (ht₂ : t₂ ∈ R \ R₁) (ht₁ : t₁ ∈ R \ R₁) (ht₀ : t₀ ∈ R \ R₁)
    (hne₂₁ : t₂ ≠ t₁) (hne₂₀ : t₂ ≠ t₀) (hne₁₀ : t₁ ≠ t₀)
    (ht₂_sub : G.neighborFinset t₂ ⊆ (S_active \ R) ∪ {t₁})
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₂, t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₂, t₁, s₀})
    {d_min : ℕ}
    (hd_min₀ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((((R \ R₁).erase t₂).erase t₁).erase t₀),
      d_min ≤ H.degree (g s₀))
    (hd_min₁ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₂).erase t₁),
      d_min ≤ H.degree (g t₀))
    (hd_min₂ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₂),
      d_min ≤ H.degree (g t₁)) :
    (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} := by
  rw [card_filter_resMap_eq_card_relIndCopyFunSet_sdiff_inter hR_sub hg₀]
  have h_sub_S' : R \ R₁ ⊆ S_active \ (R ∩ R₁) := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_R, hv_not_R₁⟩
    exact Finset.mem_sdiff.mpr ⟨hR_sub hv_R, fun h => hv_not_R₁ (mem_inter.mp h).2⟩
  have ht₂_sub' : G.neighborFinset t₂ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {t₁} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₂_sub
  have ht₁_sub' : G.neighborFinset t₁ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {t₂, t₀} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₁_sub
  have ht₀_sub' : G.neighborFinset t₀ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {t₂, t₁, s₀} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₀_sub
  have hg₀_er : g₀ ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((((R \ R₁).erase t₂).erase t₁).erase t₀) :=
    mem_relIndCopyFunSet_sdiff_inter_self hR_sub hg₀
      (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _)))
  have h_pos : 1 ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((((R \ R₁).erase t₂).erase t₁).erase t₀)) :=
    card_pos.mpr ⟨g₀, hg₀_er⟩
  have h_step := card_relIndCopyFunSet_erase_three_mul_le_of_subset_union_singleton
    h_sub_S' ht₂ ht₁ ht₀ hne₂₁ hne₂₀ hne₁₀ ht₂_sub' ht₁_sub' ht₀_sub' hd_min₀ hd_min₁ hd_min₂
  calc (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V)
    _ = 1 * (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) := by ring
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((((R \ R₁).erase t₂).erase t₁).erase t₀)) *
          (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_pos))
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁)) := h_step

/-- **Maximal Proper Ample Three-Step Chain Pinching Theorem**:
Under the hypotheses of `mul_sub_card_le_card_filter_resMap_of_three_subset_union_singleton`, if `R₁`
is a maximal proper `k`-ample set for `relIndCopyFunSet G H S_active ψ R` and `t₀` is adjacent in `G`
to `s₀ ∈ R₁` (`s₀ ∈ R ∨ s₀ ∉ S_active`), then
`(d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  H.degree (g₀ s₀) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma mul_sub_card_le_degree_mul_of_maximal_proper_ampleSet_three_chain
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₂ t₁ t₀ s₀ : V} (ht₂ : t₂ ∈ R \ R₁) (ht₁ : t₁ ∈ R \ R₁) (ht₀ : t₀ ∈ R \ R₁)
    (hne₂₁ : t₂ ≠ t₁) (hne₂₀ : t₂ ≠ t₀) (hne₁₀ : t₁ ≠ t₀)
    (ht₂_sub : G.neighborFinset t₂ ⊆ (S_active \ R) ∪ {t₁})
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₂, t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₂, t₁, s₀})
    (hadj_ts : G.Adj t₀ s₀) (hs₀_R₁ : s₀ ∈ R₁) (hs₀_dom : s₀ ∈ R ∨ s₀ ∉ S_active)
    {k d_min : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R')
    (hd_min₀ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((((R \ R₁).erase t₂).erase t₁).erase t₀),
      d_min ≤ H.degree (g s₀))
    (hd_min₁ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₂).erase t₁),
      d_min ≤ H.degree (g t₀))
    (hd_min₂ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₂),
      d_min ≤ H.degree (g t₁)) :
    (d_min - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      H.degree (g₀ s₀) * (Fintype.card V * k + 1) ^ Fintype.card V :=
  le_trans
    (mul_sub_card_le_card_filter_resMap_of_three_subset_union_singleton
      hR_sub hg₀ ht₂ ht₁ ht₀ hne₂₁ hne₂₀ hne₁₀ ht₂_sub ht₁_sub ht₀_sub hd_min₀ hd_min₁ hd_min₂)
    (card_filter_resMap_le_degree_mul_of_maximal_proper_ampleSet_relIndCopyFunSet
      Subset.rfl (Finset.mem_sdiff.mp ht₀).1 (Finset.mem_sdiff.mp ht₀).2
      hadj_ts hs₀_R₁ hs₀_dom hg₀ h_max)

/-- **Detached Three-Vertex Component Ample Fiber Lower Bound**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `t₂, t₁, t₀ ∈ R \ R₁` pairwise
distinct, with `G.neighborFinset t₂ ⊆ (S_active \ R) ∪ {t₁}`,
`G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₂, t₀}`, and
`G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₂, t₁}`, then
`(Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}`. -/
lemma mul_sub_card_le_card_filter_resMap_of_three_subset_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₂ t₁ t₀ : V} (ht₂ : t₂ ∈ R \ R₁) (ht₁ : t₁ ∈ R \ R₁) (ht₀ : t₀ ∈ R \ R₁)
    (hne₂₁ : t₂ ≠ t₁) (hne₂₀ : t₂ ≠ t₀) (hne₁₀ : t₁ ≠ t₀)
    (ht₂_sub : G.neighborFinset t₂ ⊆ (S_active \ R) ∪ {t₁})
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₂, t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₂, t₁})
    {d_min : ℕ}
    (hd_min₁ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₂).erase t₁),
      d_min ≤ H.degree (g t₀))
    (hd_min₂ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₂),
      d_min ≤ H.degree (g t₁)) :
    (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} := by
  rw [card_filter_resMap_eq_card_relIndCopyFunSet_sdiff_inter hR_sub hg₀]
  have h_sub_S' : R \ R₁ ⊆ S_active \ (R ∩ R₁) := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_R, hv_not_R₁⟩
    exact Finset.mem_sdiff.mpr ⟨hR_sub hv_R, fun h => hv_not_R₁ (mem_inter.mp h).2⟩
  have ht₂_sub' : G.neighborFinset t₂ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {t₁} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₂_sub
  have ht₁_sub' : G.neighborFinset t₁ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {t₂, t₀} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₁_sub
  have ht₀_sub' : G.neighborFinset t₀ ⊆ ((S_active \ (R ∩ R₁)) \ (R \ R₁)) ∪ {t₂, t₁} := by
    rw [sdiff_inter_sdiff_sdiff_eq]
    exact ht₀_sub
  have hg₀_er : g₀ ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((((R \ R₁).erase t₂).erase t₁).erase t₀) :=
    mem_relIndCopyFunSet_sdiff_inter_self hR_sub hg₀
      (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _)))
  have h_pos : 1 ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((((R \ R₁).erase t₂).erase t₁).erase t₀)) :=
    card_pos.mpr ⟨g₀, hg₀_er⟩
  have h_step := card_relIndCopyFunSet_erase_three_mul_le_of_subset_sdiff
    h_sub_S' ht₂ ht₁ ht₀ hne₂₁ hne₂₀ hne₁₀ ht₂_sub' ht₁_sub' ht₀_sub' hd_min₁ hd_min₂
  calc (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V)
    _ = 1 * (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) := by ring
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((((R \ R₁).erase t₂).erase t₁).erase t₀)) *
          (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_pos))
    _ ≤ #(relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁)) := h_step

/-- **Maximal Proper Ample Detached Three-Vertex Component Pinching Theorem**:
Under the hypotheses of `mul_sub_card_le_card_filter_resMap_of_three_subset_sdiff`, if `R₁` is a
maximal proper `k`-ample set for `relIndCopyFunSet G H S_active ψ R`, then
`(Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
  Fintype.card W * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma mul_sub_card_le_card_mul_of_maximal_proper_ampleSet_three_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {t₂ t₁ t₀ : V} (ht₂ : t₂ ∈ R \ R₁) (ht₁ : t₁ ∈ R \ R₁) (ht₀ : t₀ ∈ R \ R₁)
    (hne₂₁ : t₂ ≠ t₁) (hne₂₀ : t₂ ≠ t₀) (hne₁₀ : t₁ ≠ t₀)
    (ht₂_sub : G.neighborFinset t₂ ⊆ (S_active \ R) ∪ {t₁})
    (ht₁_sub : G.neighborFinset t₁ ⊆ (S_active \ R) ∪ {t₂, t₀})
    (ht₀_sub : G.neighborFinset t₀ ⊆ (S_active \ R) ∪ {t₂, t₁})
    {k d_min : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R')
    (hd_min₁ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (((R \ R₁).erase t₂).erase t₁),
      d_min ≤ H.degree (g t₀))
    (hd_min₂ : ∀ g ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase t₂),
      d_min ≤ H.degree (g t₁)) :
    (Fintype.card W - Fintype.card V) * (d_min - Fintype.card V) * (d_min - Fintype.card V) ≤
      Fintype.card W * (Fintype.card V * k + 1) ^ Fintype.card V := by
  have h_low := mul_sub_card_le_card_filter_resMap_of_three_subset_sdiff
    hR_sub hg₀ ht₂ ht₁ ht₀ hne₂₁ hne₂₀ hne₁₀ ht₂_sub ht₁_sub ht₀_sub hd_min₁ hd_min₂
  have h_up := card_filter_resMap_le_mul_card_image_eval_of_maximal_proper_ampleSet
    (Finset.mem_sdiff.mp ht₀).2 h_max g₀
  have h_im_le : #({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}.image
      (fun φ => φ t₀)) ≤ Fintype.card W := by
    calc #({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}.image
          (fun φ => φ t₀))
      _ ≤ #(univ : Finset W) := card_le_univ _
      _ = Fintype.card W := card_univ
  exact le_trans h_low (le_trans h_up (Nat.mul_le_mul_right _ h_im_le))

/-- **Relative Tower Law Sparse-Closing Representative in a Maximal Proper Ample Fiber**:
If `R₁` is a maximal proper `k`-ample set for `I := relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`,
`g₀ ∈ I`, and `Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀`, then there exists
`g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}` such that
`#{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} *
  #(relIndCopyFunSet G H (S_active \ (S_active.erase w₀ ∩ R₁)) g₀ (S_active.erase w₀ \ R₁)) ≤
  #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) * (Fintype.card V * k + 1) ^ Fintype.card V)`. -/
lemma exists_mem_filter_resMap_card_filter_forall_adj_mul_card_sdiff_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {k : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀),
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ (S_active.erase w₀)) k R')
    {g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) :
    ∃ g ∈ {φ ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀) | resMap R₁ φ = resMap R₁ g₀},
      #{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} *
        #(relIndCopyFunSet G H (S_active \ (S_active.erase w₀ ∩ R₁)) g₀ (S_active.erase w₀ \ R₁)) ≤
        #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
          (Fintype.card V * k + 1) ^ Fintype.card V) := by
  let I := relIndCopyFunSet G H S_active ψ (S_active.erase w₀)
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}
  let M := #(relIndCopyFunSet G H (S_active \ (S_active.erase w₀ ∩ R₁)) g₀ (S_active.erase w₀ \ R₁))
  let B := #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
    (Fintype.card V * k + 1) ^ Fintype.card V)
  let f : (V → W) → ℕ := fun g =>
    #{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}
  have hF₁_eq : #F₁ = M :=
    card_filter_resMap_eq_card_relIndCopyFunSet_sdiff_inter (erase_subset _ _) hg₀
  have hg₀_F₁ : g₀ ∈ F₁ := mem_filter.mpr ⟨hg₀, rfl⟩
  have hM_pos : 1 ≤ M := by
    rw [← hF₁_eq]
    exact card_pos.mpr ⟨g₀, hg₀_F₁⟩
  have h_sum_le : ∑ g ∈ F₁, f g ≤ B :=
    sum_card_filter_forall_adj_le_of_subset_relIndCandSet_inter
      hH_free hψ hu₀ hw₀ Subset.rfl h_max hY
  by_contra h_none
  have h_all : ∀ g ∈ F₁, B + 1 ≤ f g * M :=
    fun g hg => not_le.mp (fun hle => h_none ⟨g, hg, hle⟩)
  have h_sum_mul : #F₁ * (B + 1) ≤ (∑ g ∈ F₁, f g) * M := by
    rw [sum_mul]
    calc #F₁ * (B + 1)
      _ = ∑ _g ∈ F₁, (B + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ g ∈ F₁, f g * M := sum_le_sum h_all
  have h1 : M * (B + 1) = #F₁ * (B + 1) := by rw [hF₁_eq]
  have h2 : (∑ g ∈ F₁, f g) * M ≤ B * M := Nat.mul_le_mul_right _ h_sum_le
  have h3 : M * (B + 1) = B * M + M := by ring
  omega

/-- **Pointwise Fiber-Image Inclusion for Closing Candidates in `relIndCandSet`**:
Let `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀, w₀ ∈ S_active`, and
`I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`. For any `g₀, g ∈ I` with
`resMap R₁ g = resMap R₁ g₀` and any `Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀`,
`{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ⊆
  ((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀).image g`. -/
lemma filter_forall_adj_subset_image_sdiff_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {g₀ g : V → W} (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀)
    {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) :
    {x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ⊆
      ((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀).image g := by
  intro x hx
  rcases mem_filter.mp hx with ⟨hx_Y, hx_adj_rem⟩
  rcases mem_filter.mp (hY hx_Y) with ⟨_, hx_bndry, hx_not_im, hx_adj_inter⟩
  have hx_adj_R₁ : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀ ∩ R₁, H.Adj x (g₀ z) := by
    intro z hz
    have hz' : z ∈ G.neighborFinset w₀ ∩ (S_active.erase w₀ ∩ R₁) := by
      simpa only [inter_assoc] using hz
    exact hx_adj_inter z hz'
  exact mem_image_sdiff_sdiff_of_forall_adj_of_mem_relIndCopyFunSet
    hH_free hψ hu₀ hw₀ hI hg_I hg_res hx_bndry hx_not_im hx_adj_R₁ hx_adj_rem

/-- **Pointwise Codegree Bound for Closing Candidates in `relIndCandSet`**:
Under the hypotheses of `filter_forall_adj_subset_image_sdiff_sdiff`,
`#{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ≤
  #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma card_filter_forall_adj_le_card_sdiff_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {g₀ g : V → W} (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀)
    {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) :
    #{x ∈ Y | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ≤
      #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) :=
  le_trans
    (card_le_card (filter_forall_adj_subset_image_sdiff_sdiff
      hH_free hψ hu₀ hw₀ hI hg_I hg_res hY))
    card_image_le

/-- **Sharp Coordinate-Fiber Neighborhood Inclusion into Non-Neighbors of `w₀` Outside `R₁`**:
When `(G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ ⊆ R₁` and
`Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀`, for every `g ∈ I` with
`resMap R₁ g = resMap R₁ g₀`,
`H.neighborFinset (g z₀) ∩ Y ⊆ ((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀).image g`. -/
lemma inter_neighborFinset_subset_image_sdiff_sdiff_of_relIndCandSet_inter
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ ⊆ R₁)
    {g₀ g : V → W} (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀)
    {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) :
    H.neighborFinset (g z₀) ∩ Y ⊆
      ((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀).image g := by
  intro x hx
  rcases mem_inter.mp hx with ⟨hx_N, hx_Y⟩
  apply filter_forall_adj_subset_image_sdiff_sdiff hH_free hψ hu₀ hw₀ hI hg_I hg_res hY
  rw [mem_filter]
  refine ⟨hx_Y, ?_⟩
  intro z hz
  rcases Finset.mem_sdiff.mp hz with ⟨hz_in, hz_not_R₁⟩
  by_cases hz_eq : z = z₀
  · subst hz_eq
    exact ((H.mem_neighborFinset (g z) x).mp hx_N).symm
  · exact (hz_not_R₁ (hN_sub (mem_erase.mpr ⟨hz_eq, hz_in⟩))).elim

/-- **Sharp Coordinate-Fiber Degree Bound into `Y ⊆ relIndCandSet (S_active.erase w₀ ∩ R₁)`**:
Under the hypotheses of `inter_neighborFinset_subset_image_sdiff_sdiff_of_relIndCandSet_inter`, for
every `y ∈ ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)`,
`#(H.neighborFinset y ∩ Y) ≤ #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma card_inter_neighborFinset_le_card_sdiff_sdiff_of_mem_image_eval
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ ⊆ R₁)
    {g₀ : V → W} {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀)
    {y : W} (hy : y ∈ ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) :
    #(H.neighborFinset y ∩ Y) ≤
      #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
  rcases mem_image.mp hy with ⟨g, hg_filt, rfl⟩
  rcases mem_filter.mp hg_filt with ⟨hg_I, hg_res⟩
  exact le_trans
    (card_le_card (inter_neighborFinset_subset_image_sdiff_sdiff_of_relIndCandSet_inter
      hH_free hψ hu₀ hw₀ hI hN_sub hg_I hg_res hY))
    card_image_le

/-- **Dual Double-Counting Bound Over an Ample Fiber (`∑_{x ∈ Y} #F₁(x) ≤ #F₁ * #S_nonN`)**:
For any `I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)` and any
`Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀`,
`∑ x ∈ Y, #{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ≤ #{φ ∈ I | resMap R₁ φ = resMap R₁ g₀} * #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma sum_card_filter_forall_adj_le_card_filter_resMap_mul
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {g₀ : V → W} {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) :
    (∑ x ∈ Y,
      #{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} |
        ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}) ≤
      #{φ ∈ I | resMap R₁ φ = resMap R₁ g₀} *
        #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}
  let W_rem := (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁
  let P : (V → W) → W → Prop := fun g x => ∀ z ∈ W_rem, H.Adj x (g z)
  have h_comm : (∑ x ∈ Y, #{g ∈ F₁ | P g x}) = ∑ g ∈ F₁, #{x ∈ Y | P g x} := by
    simp_rw [card_filter]
    exact sum_comm
  rw [h_comm]
  calc (∑ g ∈ F₁, #{x ∈ Y | P g x})
    _ ≤ ∑ _g ∈ F₁, #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
      apply sum_le_sum
      intro g hg
      rcases mem_filter.mp hg with ⟨hg_I, hg_res⟩
      exact card_filter_forall_adj_le_card_sdiff_sdiff
        hH_free hψ hu₀ hw₀ hI hg_I hg_res hY
    _ = #F₁ * #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
      rw [sum_const, smul_eq_mul]

/-- **Pigeonhole Sparse-Extension Candidate in `Y ⊆ relIndCandSet (S_active.erase w₀ ∩ R₁)`**:
Under the hypotheses of `sum_card_filter_forall_adj_le_card_filter_resMap_mul`, if `Y.Nonempty`,
then there exists `x ∈ Y` such that
`#{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} * #Y ≤ #{φ ∈ I | resMap R₁ φ = resMap R₁ g₀} * #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma exists_mem_card_filter_forall_adj_mul_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {g₀ : V → W} {Y : Finset W} (hY_nonempty : Y.Nonempty)
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) :
    ∃ x ∈ Y,
      #{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} |
        ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} * #Y ≤
        #{φ ∈ I | resMap R₁ φ = resMap R₁ g₀} *
          #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}
  let B := #F₁ * #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)
  let f : W → ℕ := fun x =>
    #{g ∈ F₁ | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}
  have hY_pos : 1 ≤ #Y := card_pos.mpr hY_nonempty
  have h_sum_le : ∑ x ∈ Y, f x ≤ B :=
    sum_card_filter_forall_adj_le_card_filter_resMap_mul
      hH_free hψ hu₀ hw₀ hI hY
  by_contra h_none
  have h_all : ∀ x ∈ Y, B + 1 ≤ f x * #Y :=
    fun x hx => not_le.mp (fun hle => h_none ⟨x, hx, hle⟩)
  have h_sum_mul : #Y * (B + 1) ≤ (∑ x ∈ Y, f x) * #Y := by
    rw [sum_mul]
    calc #Y * (B + 1)
      _ = ∑ _x ∈ Y, (B + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ Y, f x * #Y := sum_le_sum h_all
  have h2 : (∑ x ∈ Y, f x) * #Y ≤ B * #Y := Nat.mul_le_mul_right _ h_sum_le
  have h3 : #Y * (B + 1) = B * #Y + #Y := by ring
  omega

/-- **Coordinate-Fiber Cross-Degree Sum Bound (`∑_{x ∈ Y} #(N_H(x) ∩ X₀) ≤ #X₀ * #S_nonN`)**:
Under the hypotheses of `card_inter_neighborFinset_le_card_sdiff_sdiff_of_mem_image_eval`,
`∑ x ∈ Y, #(H.neighborFinset x ∩ (({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀))) ≤
  #(({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) *
    #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma sum_inter_neighborFinset_image_eval_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ ⊆ R₁)
    {g₀ : V → W} {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) :
    (∑ x ∈ Y,
      #(H.neighborFinset x ∩ (({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)))) ≤
      #(({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) *
        #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
  let X₀ := ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)
  rw [← sum_inter_neighborFinset_comm H Y X₀]
  calc (∑ y ∈ X₀, #(H.neighborFinset y ∩ Y))
    _ ≤ ∑ _y ∈ X₀, #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
      apply sum_le_sum
      intro y hy
      exact card_inter_neighborFinset_le_card_sdiff_sdiff_of_mem_image_eval
        hH_free hψ hu₀ hw₀ hI hN_sub hY hy
    _ = #X₀ * #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
      rw [sum_const, smul_eq_mul]

/-- **Coordinate-Fiber Minimum Cross-Degree Bound (`#Y * d_X ≤ #X₀ * #S_nonN`)**:
Under the hypotheses of `sum_inter_neighborFinset_image_eval_le`, if every `x ∈ Y` satisfies
`d_X ≤ #(H.neighborFinset x ∩ (({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)))`, then
`#Y * d_X ≤ #(({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) *
  #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma mul_le_card_image_eval_mul_card_sdiff_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : (G.neighborFinset w₀ ∩ S_active.erase w₀).erase z₀ ⊆ R₁)
    {g₀ : V → W} {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀)
    {d_X : ℕ}
    (hd_X : ∀ x ∈ Y,
      d_X ≤ #(H.neighborFinset x ∩ (({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)))) :
    #Y * d_X ≤
      #(({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) *
        #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
  calc #Y * d_X
    _ = ∑ _x ∈ Y, d_X := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ Y,
          #(H.neighborFinset x ∩ (({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀))) :=
        sum_le_sum hd_X
    _ ≤ #(({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) *
          #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) :=
        sum_inter_neighborFinset_image_eval_le hH_free hψ hu₀ hw₀ hI hN_sub hY

/-- **Hitting-Set Cardinality Bound for Closing Candidates Over an Ample Fiber**:
Under the hypotheses of `sum_card_filter_forall_adj_le_card_filter_resMap_mul`, the number of
`x ∈ Y` that are adjacent to `g((G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁)` for at least `D`
maps `g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}` satisfies
`#{x ∈ Y | D ≤ #{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}} * D ≤ #{φ ∈ I | resMap R₁ φ = resMap R₁ g₀} * #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma card_filter_le_mul_le_card_filter_resMap_mul
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {g₀ : V → W} {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀)
    (D : ℕ) :
    #{x ∈ Y | D ≤ #{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} |
      ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}} * D ≤
      #{φ ∈ I | resMap R₁ φ = resMap R₁ g₀} *
        #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}
  let W_rem := (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁
  let f : W → ℕ := fun x => #{g ∈ F₁ | ∀ z ∈ W_rem, H.Adj x (g z)}
  let Y_D := {x ∈ Y | D ≤ f x}
  calc #Y_D * D
    _ = ∑ _x ∈ Y_D, D := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ Y_D, f x := by
      apply sum_le_sum
      intro x hx
      exact (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ Y, f x := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ #F₁ * #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) :=
      sum_card_filter_forall_adj_le_card_filter_resMap_mul hH_free hψ hu₀ hw₀ hI hY

/-- **Maximal Proper Ample Hitting-Set Bound via Boundary Degree**:
Under the hypotheses of `card_filter_le_mul_le_card_filter_resMap_mul`, if `R₁` is a maximal proper
`k`-ample set for `I`, `g₀ ∈ I`, and `z₀ ∈ S_active.erase w₀ \ R₁` is adjacent in `G` to `r₀ ∈ R₁`
(`r₀ ∈ S_active.erase w₀ ∨ r₀ ∉ S_active`), then
`#{x ∈ Y | D ≤ #{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}} * D ≤ H.degree (g₀ r₀) * (Fintype.card V * k + 1) ^ Fintype.card V * #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma card_filter_le_mul_le_degree_mul_of_maximal_proper_ampleSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ r₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hz₀_R : z₀ ∈ S_active.erase w₀) (hz₀_not_R₁ : z₀ ∉ R₁)
    (hr₀_adj : G.Adj z₀ r₀) (hr₀_R₁ : r₀ ∈ R₁)
    (hr₀_dom : r₀ ∈ S_active.erase w₀ ∨ r₀ ∉ S_active)
    {k : ℕ} (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    {g₀ : V → W} (hg₀ : g₀ ∈ I) {Y : Finset W}
    (hY : Y ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀)
    (D : ℕ) :
    #{x ∈ Y | D ≤ #{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} |
      ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}} * D ≤
      H.degree (g₀ r₀) * (Fintype.card V * k + 1) ^ Fintype.card V *
        #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) :=
  le_trans
    (card_filter_le_mul_le_card_filter_resMap_mul hH_free hψ hu₀ hw₀ hI hY D)
    (Nat.mul_le_mul_right _
      (card_filter_resMap_le_degree_mul_of_maximal_proper_ampleSet_relIndCopyFunSet
        hI hz₀_R hz₀_not_R₁ hr₀_adj hr₀_R₁ hr₀_dom hg₀ h_max))

/-- **Universal Complement Inclusion into `relIndCandSet (S_active.erase w₀ ∩ R₁)`**:
If `g₀ ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)` and
`G.neighborFinset w₀ ⊆ S_active.erase w₀ \ R₁`, then
`univ \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀`. -/
lemma univ_sdiff_image_subset_relIndCandSet_inter_of_neighborFinset_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {w₀ : V} {ψ g₀ : V → W} {S_active R₁ : Finset V}
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : G.neighborFinset w₀ ⊆ S_active.erase w₀ \ R₁) :
    univ \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀ := by
  have hg₀_fix := (mem_relIndCopyFunSet_iff.mp hg₀).2.2.2
  intro x hx
  rcases Finset.mem_sdiff.mp hx with ⟨_, hx_not_im⟩
  rw [relIndCandSet, mem_filter]
  refine ⟨mem_univ x, ?_, ?_, ?_⟩
  · rw [boundaryCandSet, mem_filter]
    refine ⟨mem_univ x, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_sdiff, rfl⟩
      have hv_not_S : v ∉ S_active := (Finset.mem_sdiff.mp hv_sdiff).2
      have hv_not_er : v ∉ S_active.erase w₀ := fun h => hv_not_S (erase_subset _ _ h)
      rw [← hg₀_fix v hv_not_er] at hx_not_im
      exact hx_not_im (mem_image_of_mem g₀ (mem_univ v))
    · intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hz_N, hz_not_S⟩
      exact (hz_not_S (erase_subset _ _ (Finset.mem_sdiff.mp (hN_sub hz_N)).1)).elim
  · intro h_im
    exact hx_not_im (image_subset_image (subset_univ _) h_im)
  · intro z hz
    rcases mem_inter.mp hz with ⟨hz_N, hz_inter⟩
    exact ((Finset.mem_sdiff.mp (hN_sub hz_N)).2 (mem_inter.mp hz_inter).2).elim

/-- **Common-Neighborhood Inclusion when `G.neighborFinset w₀ ⊆ S_active.erase w₀ \ R₁`**:
Let `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀, w₀ ∈ S_active`, and
`I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`. If
`G.neighborFinset w₀ ⊆ S_active.erase w₀ \ R₁`, then for any `g₀, g ∈ I` with
`resMap R₁ g = resMap R₁ g₀`,
`{x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ⊆
  ((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀).image g`. -/
lemma filter_forall_adj_univ_sdiff_subset_image_sdiff_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : G.neighborFinset w₀ ⊆ S_active.erase w₀ \ R₁)
    {g₀ g : V → W} (hg₀_I : g₀ ∈ I) (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀) :
    {x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ⊆
      ((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀).image g := by
  have hY := univ_sdiff_image_subset_relIndCandSet_inter_of_neighborFinset_subset
    (hI hg₀_I) hN_sub
  intro x hx
  rcases mem_filter.mp hx with ⟨hx_Y, hx_adj⟩
  apply filter_forall_adj_subset_image_sdiff_sdiff hH_free hψ hu₀ hw₀ hI hg_I hg_res hY
  rw [mem_filter]
  refine ⟨hx_Y, ?_⟩
  intro z hz
  exact hx_adj z (mem_inter.mp (Finset.mem_sdiff.mp hz).1).1

/-- **Common-Neighborhood Codegree Bound when `G.neighborFinset w₀ ⊆ S_active.erase w₀ \ R₁`**:
Under the hypotheses of `filter_forall_adj_univ_sdiff_subset_image_sdiff_sdiff`,
`#{x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ≤
  #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma card_filter_forall_adj_univ_sdiff_le_card_sdiff_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_sub : G.neighborFinset w₀ ⊆ S_active.erase w₀ \ R₁)
    {g₀ g : V → W} (hg₀_I : g₀ ∈ I) (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀) :
    #{x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ≤
      #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) :=
  le_trans
    (card_le_card (filter_forall_adj_univ_sdiff_subset_image_sdiff_sdiff
      hH_free hψ hu₀ hw₀ hI hN_sub hg₀_I hg_I hg_res))
    card_image_le

/-- **Uniform Fixed-Footprint Theorem when `S_active.erase w₀ \ R₁ ⊆ G.neighborFinset w₀` and
`G.neighborFinset w₀ ⊆ S_active.erase w₀ \ R₁`**:
If `S_active.erase w₀ \ R₁ = G.neighborFinset w₀`, then for every `g₀, g ∈ I` with
`resMap R₁ g = resMap R₁ g₀`, EVERY common neighbor `x : W` of `g(G.neighborFinset w₀)` in `H`
belongs to the fixed set `univ.image g₀` (independent of `g`). -/
lemma forall_adj_mem_image_of_sdiff_eq_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_eq : S_active.erase w₀ \ R₁ = G.neighborFinset w₀)
    {g₀ g : V → W} (hg₀_I : g₀ ∈ I) (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀)
    {x : W} (hx_adj : ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)) :
    x ∈ univ.image g₀ := by
  by_contra hx_not_im
  have hx_mem : x ∈ {x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} :=
    mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ x, hx_not_im⟩, hx_adj⟩
  have h_sub := filter_forall_adj_univ_sdiff_subset_image_sdiff_sdiff
    hH_free hψ hu₀ hw₀ hI (by rw [hN_eq]) hg₀_I hg_I hg_res hx_mem
  rw [hN_eq, Finset.sdiff_self, image_empty] at h_sub
  exact notMem_empty x h_sub

/-- **Unconditional Common-Neighborhood Inclusion for Any Ample Set `R₁`**:
Let `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀, w₀ ∈ S_active`, and
`I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`. For ANY `R₁ : Finset V` and any
`g₀, g ∈ I` with `resMap R₁ g = resMap R₁ g₀`,
`{x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ⊆
  ((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀).image g`. -/
lemma filter_forall_adj_univ_sdiff_subset_image_sdiff_sdiff_uncond
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {g₀ g : V → W} (hg₀_I : g₀ ∈ I) (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀) :
    {x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ⊆
      ((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀).image g := by
  have hg₀_fix := (mem_relIndCopyFunSet_iff.mp (hI hg₀_I)).2.2.2
  have hg_fix := (mem_relIndCopyFunSet_iff.mp (hI hg_I)).2.2.2
  have h_agree : ∀ v ∈ R₁, g v = g₀ v := resMap_eq_iff.mp hg_res
  intro x hx
  rcases mem_filter.mp hx with ⟨hx_sdiff, hx_adj⟩
  have hx_not_im : x ∉ univ.image g₀ := (Finset.mem_sdiff.mp hx_sdiff).2
  have hx_bndry : x ∈ boundaryCandSet G H S_active ψ w₀ := by
    rw [boundaryCandSet, mem_filter]
    refine ⟨mem_univ x, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_out, rfl⟩
      have hv_not_S : v ∉ S_active := (Finset.mem_sdiff.mp hv_out).2
      have hv_not_er : v ∉ S_active.erase w₀ := fun h => hv_not_S (erase_subset _ _ h)
      rw [← hg₀_fix v hv_not_er] at hx_not_im
      exact hx_not_im (mem_image_of_mem g₀ (mem_univ v))
    · intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hz_N, hz_not_S⟩
      have hz_not_er : z ∉ S_active.erase w₀ := fun h => hz_not_S (erase_subset _ _ h)
      rw [← hg_fix z hz_not_er]
      exact hx_adj z hz_N
  have hx_not_im_inter : x ∉ (S_active.erase w₀ ∩ R₁).image g₀ :=
    fun h => hx_not_im (image_subset_image (subset_univ _) h)
  have hx_adj_R₁ : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀ ∩ R₁, H.Adj x (g₀ z) := by
    intro z hz
    rcases mem_inter.mp hz with ⟨hz_left, hz_R₁⟩
    rw [← h_agree z hz_R₁]
    exact hx_adj z (mem_inter.mp hz_left).1
  have hx_adj_rem : ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z) := by
    intro z hz
    exact hx_adj z (mem_inter.mp (Finset.mem_sdiff.mp hz).1).1
  exact mem_image_sdiff_sdiff_of_forall_adj_of_mem_relIndCopyFunSet
    hH_free hψ hu₀ hw₀ hI hg_I hg_res hx_bndry hx_not_im_inter hx_adj_R₁ hx_adj_rem

/-- **Unconditional Common-Neighborhood Codegree Bound for Any Ample Set `R₁`**:
Under the hypotheses of `filter_forall_adj_univ_sdiff_subset_image_sdiff_sdiff_uncond`,
`#{x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ≤
  #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma card_filter_forall_adj_univ_sdiff_le_card_sdiff_sdiff_uncond
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {g₀ g : V → W} (hg₀_I : g₀ ∈ I) (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀) :
    #{x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ≤
      #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) :=
  le_trans
    (card_le_card (filter_forall_adj_univ_sdiff_subset_image_sdiff_sdiff_uncond
      hH_free hψ hu₀ hw₀ hI hg₀_I hg_I hg_res))
    card_image_le

/-- **Uniform Fixed-Footprint Theorem when `S_active.erase w₀ \ R₁ ⊆ G.neighborFinset w₀`**:
If `S_active.erase w₀ \ R₁ ⊆ G.neighborFinset w₀`, then for every `g₀, g ∈ I` with
`resMap R₁ g = resMap R₁ g₀`, EVERY common neighbor `x : W` of `g(G.neighborFinset w₀)` in `H`
belongs to the fixed set `univ.image g₀` (independent of `g`). -/
lemma forall_adj_mem_image_of_sdiff_subset_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (h_sub_N : S_active.erase w₀ \ R₁ ⊆ G.neighborFinset w₀)
    {g₀ g : V → W} (hg₀_I : g₀ ∈ I) (hg_I : g ∈ I) (hg_res : resMap R₁ g = resMap R₁ g₀)
    {x : W} (hx_adj : ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)) :
    x ∈ univ.image g₀ := by
  by_contra hx_not_im
  have hx_mem : x ∈ {x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} :=
    mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ x, hx_not_im⟩, hx_adj⟩
  have h_sub := filter_forall_adj_univ_sdiff_subset_image_sdiff_sdiff_uncond
    hH_free hψ hu₀ hw₀ hI hg₀_I hg_I hg_res hx_mem
  rw [Finset.sdiff_eq_empty_iff_subset.mpr h_sub_N, image_empty] at h_sub
  exact notMem_empty x h_sub

/-- **Unconditional Maximal Proper Ample Common-Neighborhood Multiplicity Bound**:
In `I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`, if `R₁` is a maximal proper `k`-ample
set for `I` and `g₀ ∈ I`, then for every `x : W` with `x ∉ univ.image g₀`, the number of `g ∈ I` in
the `R₁`-fiber of `g₀` such that `∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)` is at most
`#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_filter_forall_adj_neighborFinset_le_of_maximal_proper_ampleSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {k : ℕ} (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    {g₀ : V → W} (hg₀_I : g₀ ∈ I) {x : W} (hx_not_im : x ∉ univ.image g₀) :
    #{g ∈ I | resMap R₁ g = resMap R₁ g₀ ∧ ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ≤
      #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
        (Fintype.card V * k + 1) ^ Fintype.card V := by
  let S_nonN := (S_active.erase w₀ \ R₁) \ G.neighborFinset w₀
  let F_v : V → Finset (V → W) := fun v =>
    {φ ∈ I | resMap R₁ φ = resMap R₁ g₀ ∧ φ v = x}
  have h_sub : {g ∈ I | resMap R₁ g = resMap R₁ g₀ ∧
      ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ⊆ S_nonN.biUnion F_v := by
    intro g hg
    rcases mem_filter.mp hg with ⟨hg_I, hg_res, hg_adj⟩
    have hx_mem : x ∈ {x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} :=
      mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ x, hx_not_im⟩, hg_adj⟩
    have hx_im := filter_forall_adj_univ_sdiff_subset_image_sdiff_sdiff_uncond
      hH_free hψ hu₀ hw₀ hI hg₀_I hg_I hg_res hx_mem
    rcases mem_image.mp hx_im with ⟨v, hv_nonN, hv_eq⟩
    rw [mem_biUnion]
    exact ⟨v, hv_nonN, mem_filter.mpr ⟨hg_I, hg_res, hv_eq⟩⟩
  calc #{g ∈ I | resMap R₁ g = resMap R₁ g₀ ∧ ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)}
    _ ≤ #(S_nonN.biUnion F_v) := card_le_card h_sub
    _ ≤ ∑ v ∈ S_nonN, #(F_v v) := card_biUnion_le
    _ ≤ ∑ _v ∈ S_nonN, (Fintype.card V * k + 1) ^ Fintype.card V := by
      apply sum_le_sum
      intro v hv
      have hv_not_R₁ : v ∉ R₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
      exact card_filter_resMap_eval_le_of_maximal_proper_ampleSet hv_not_R₁ h_max g₀ x
    _ = #S_nonN * (Fintype.card V * k + 1) ^ Fintype.card V := by
      rw [sum_const, smul_eq_mul]

/-- **Unconditional Double-Counting Sum Bound Over a Maximal Proper Ample Fiber**:
Under the hypotheses of `card_filter_forall_adj_neighborFinset_le_of_maximal_proper_ampleSet`, for
any `Y ⊆ univ \ univ.image g₀`,
`∑ g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}, #{x ∈ Y | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ≤
  #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) * (Fintype.card V * k + 1) ^ Fintype.card V)`. -/
lemma sum_card_filter_forall_adj_neighborFinset_le_of_maximal_proper_ampleSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {k : ℕ} (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    {g₀ : V → W} (hg₀_I : g₀ ∈ I) {Y : Finset W} (hY : Y ⊆ univ \ univ.image g₀) :
    (∑ g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀},
      #{x ∈ Y | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)}) ≤
      #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
        (Fintype.card V * k + 1) ^ Fintype.card V) := by
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}
  let P : (V → W) → W → Prop := fun g x => ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)
  have h_comm : (∑ g ∈ F₁, #{x ∈ Y | P g x}) = ∑ x ∈ Y, #{g ∈ F₁ | P g x} := by
    simp_rw [card_filter]
    exact sum_comm
  rw [h_comm]
  calc (∑ x ∈ Y, #{g ∈ F₁ | P g x})
    _ ≤ ∑ _x ∈ Y, #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
          (Fintype.card V * k + 1) ^ Fintype.card V := by
      apply sum_le_sum
      intro x hx
      have h_eq : {g ∈ F₁ | P g x} =
          {g ∈ I | resMap R₁ g = resMap R₁ g₀ ∧ ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} := by
        ext g
        simp only [F₁, P, mem_filter, and_assoc]
      rw [h_eq]
      exact card_filter_forall_adj_neighborFinset_le_of_maximal_proper_ampleSet
        hH_free hψ hu₀ hw₀ hI h_max hg₀_I (Finset.mem_sdiff.mp (hY hx)).2
    _ = #Y * (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
          (Fintype.card V * k + 1) ^ Fintype.card V) := by
      rw [sum_const, smul_eq_mul]

/-- **Unconditional Dual Double-Counting Sum Bound Over an Ample Fiber**:
For any `I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`, `g₀ ∈ I`, and
`Y ⊆ univ \ univ.image g₀`,
`∑ x ∈ Y, #{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} ≤
  #{φ ∈ I | resMap R₁ φ = resMap R₁ g₀} * #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀)`. -/
lemma sum_card_filter_forall_adj_neighborFinset_le_card_filter_resMap_mul
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    {g₀ : V → W} (hg₀_I : g₀ ∈ I) {Y : Finset W} (hY : Y ⊆ univ \ univ.image g₀) :
    (∑ x ∈ Y,
      #{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} |
        ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)}) ≤
      #{φ ∈ I | resMap R₁ φ = resMap R₁ g₀} *
        #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}
  let P : (V → W) → W → Prop := fun g x => ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)
  have h_comm : (∑ x ∈ Y, #{g ∈ F₁ | P g x}) = ∑ g ∈ F₁, #{x ∈ Y | P g x} := by
    simp_rw [card_filter]
    exact sum_comm
  rw [h_comm]
  calc (∑ g ∈ F₁, #{x ∈ Y | P g x})
    _ ≤ ∑ _g ∈ F₁, #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
      apply sum_le_sum
      intro g hg
      rcases mem_filter.mp hg with ⟨hg_I, hg_res⟩
      have h_sub : {x ∈ Y | P g x} ⊆
          {x ∈ univ \ univ.image g₀ | ∀ z ∈ G.neighborFinset w₀, H.Adj x (g z)} :=
        filter_subset_filter _ hY
      exact le_trans (card_le_card h_sub)
        (card_filter_forall_adj_univ_sdiff_le_card_sdiff_sdiff_uncond
          hH_free hψ hu₀ hw₀ hI hg₀_I hg_I hg_res)
    _ = #F₁ * #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) := by
      rw [sum_const, smul_eq_mul]

/-- **Coordinate-Fiber Neighborhood Disjointness from `H.neighborFinset (g₀ r₀)`**:
If `G.neighborFinset w₀ ⊆ {z₀, r₀}` with `r₀ ∈ R₁ ∨ r₀ ∉ S_active.erase w₀` and
`S_active.erase w₀ \ R₁ ⊆ G.neighborFinset w₀`, then for every `g₀ ∈ I` and
`X₀ := ({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)`,
`(X₀.biUnion (fun y => H.neighborFinset y)) ∩ H.neighborFinset (g₀ r₀) ⊆ univ.image g₀`. -/
lemma biUnion_neighborFinset_inter_subset_image_of_sdiff_subset_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ r₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R₁ : Finset V} (hu₀ : u₀ ∈ S_active) (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (hN_pair : G.neighborFinset w₀ ⊆ {z₀, r₀})
    (hr₀_dom : r₀ ∈ R₁ ∨ r₀ ∉ S_active.erase w₀)
    (h_sub_N : S_active.erase w₀ \ R₁ ⊆ G.neighborFinset w₀)
    {g₀ : V → W} (hg₀_I : g₀ ∈ I) :
    ((({g ∈ I | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)).biUnion
      (fun y => H.neighborFinset y)) ∩ H.neighborFinset (g₀ r₀) ⊆ univ.image g₀ := by
  have hg₀_fix := (mem_relIndCopyFunSet_iff.mp (hI hg₀_I)).2.2.2
  intro x hx
  rcases mem_inter.mp hx with ⟨hx_bi, hx_Nr⟩
  rcases mem_biUnion.mp hx_bi with ⟨y, hy_X₀, hx_Ny⟩
  rcases mem_image.mp hy_X₀ with ⟨g, hg_filt, rfl⟩
  rcases mem_filter.mp hg_filt with ⟨hg_I, hg_res⟩
  have hg_fix := (mem_relIndCopyFunSet_iff.mp (hI hg_I)).2.2.2
  have h_agree : ∀ v ∈ R₁, g v = g₀ v := resMap_eq_iff.mp hg_res
  apply forall_adj_mem_image_of_sdiff_subset_neighborFinset
    hH_free hψ hu₀ hw₀ hI h_sub_N hg₀_I hg_I hg_res
  intro z hz
  rcases mem_insert.mp (hN_pair hz) with rfl | hz_r₀
  · exact ((H.mem_neighborFinset (g z) x).mp hx_Ny).symm
  · rw [mem_singleton.mp hz_r₀]
    have h_gr₀ : g r₀ = g₀ r₀ := by
      rcases hr₀_dom with hr₀_R₁ | hr₀_out
      · exact h_agree r₀ hr₀_R₁
      · rw [hg_fix r₀ hr₀_out, hg₀_fix r₀ hr₀_out]
    rw [h_gr₀]
    exact ((H.mem_neighborFinset (g₀ r₀) x).mp hx_Nr).symm

/-- **Unconditional Inclusion of Coordinate-Fiber Projections into `relIndCandSet (R ∩ R₁)`**:
For any `R ⊆ S_active`, `R₁ : Finset V`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, and `z₀ ∈ R \ R₁`,
`({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ z₀) ⊆
  relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀`. -/
lemma image_eval_filter_resMap_subset_relIndCandSet_inter
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} {ψ g₀ : V → W}
    {z₀ : V} (hz₀ : z₀ ∈ R \ R₁) :
    ({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ z₀) ⊆
      relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀ := by
  rcases Finset.mem_sdiff.mp hz₀ with ⟨hz₀_R, hz₀_not_R₁⟩
  intro y hy
  rcases mem_image.mp hy with ⟨φ, hφ_filt, rfl⟩
  rcases mem_filter.mp hφ_filt with ⟨hφ_mem, hφ_res⟩
  have h_agree : ∀ v ∈ R₁, φ v = g₀ v := resMap_eq_iff.mp hφ_res
  rcases mem_relIndCopyFunSet_iff.mp hφ_mem with ⟨hφ_inj, hφ_hom, hφ_bndry, _⟩
  rw [relIndCandSet, mem_filter]
  refine ⟨mem_univ (φ z₀), hφ_bndry z₀ hz₀_R, ?_, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨v, hv_inter, hv_eq⟩
    rcases mem_inter.mp hv_inter with ⟨hv_R, hv_R₁⟩
    rw [← h_agree v hv_R₁] at hv_eq
    exact hz₀_not_R₁ (hφ_inj z₀ hz₀_R v hv_R hv_eq.symm ▸ hv_R₁)
  · intro z hz
    rcases mem_inter.mp hz with ⟨hz_N, hz_inter⟩
    rcases mem_inter.mp hz_inter with ⟨hz_R, hz_R₁⟩
    rw [← h_agree z hz_R₁]
    exact hφ_hom z₀ hz₀_R z hz_R ((G.mem_neighborFinset z₀ z).mp hz_N)

/-- **Ample Lower Bound on `relIndCandSet (R ∩ R₁)`**:
If `resMap R₁ g₀ ∈ ampleSet I k R₁` where `I ⊆ relIndCopyFunSet G H S_active ψ R` and `z₀ ∈ R \ R₁`,
then `k < #(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀)`. -/
lemma lt_card_relIndCandSet_inter_of_mem_ampleSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} {ψ g₀ : V → W} {k : ℕ}
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ R)
    (h_amp : resMap R₁ g₀ ∈ ampleSet I k R₁)
    {z₀ : V} (hz₀ : z₀ ∈ R \ R₁) :
    k < #(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) := by
  have hz₀_not_R₁ : z₀ ∉ R₁ := (Finset.mem_sdiff.mp hz₀).2
  have h_lt := lt_card_image_eval_of_mem_ampleSet h_amp hz₀_not_R₁
  have h_sub_filt : {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} ⊆
      {φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} :=
    filter_subset_filter _ hI
  have h_sub_im := Subset.trans (image_subset_image h_sub_filt)
    (image_eval_filter_resMap_subset_relIndCandSet_inter hz₀)
  exact lt_of_lt_of_le h_lt (card_le_card h_sub_im)

/-- **Reverse Inclusion of `relIndCandSet (R ∩ R₁)` into Coordinate-Fiber Projection**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `z₀ ∈ R \ R₁`, and
`G.neighborFinset z₀ ∩ (R \ R₁) = ∅`, then
`relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀ \ ((R \ R₁).erase z₀).image g₀ ⊆
  ({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ z₀)`. -/
lemma relIndCandSet_inter_sdiff_subset_image_eval_filter_resMap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {z₀ : V} (hz₀ : z₀ ∈ R \ R₁)
    (hN_disj : G.neighborFinset z₀ ∩ (R \ R₁) = ∅) :
    relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀ \ ((R \ R₁).erase z₀).image g₀ ⊆
      ({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image
        (fun φ => φ z₀) := by
  have hg₀_fix := (mem_relIndCopyFunSet_iff.mp hg₀).2.2.2
  have hg₀_er : g₀ ∈ relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase z₀) :=
    mem_relIndCopyFunSet_sdiff_inter_self hR_sub hg₀ (erase_subset _ _)
  have hz₀_not_er : z₀ ∉ (R \ R₁).erase z₀ := notMem_erase z₀ _
  have h_ins_eq : insert z₀ ((R \ R₁).erase z₀) = R \ R₁ := insert_erase hz₀
  intro y hy
  rcases Finset.mem_sdiff.mp hy with ⟨hy_cand, hy_not_er⟩
  rw [relIndCandSet, mem_filter] at hy_cand
  rcases hy_cand with ⟨_, hy_bndry, hy_not_inter, hy_adj_inter⟩
  rw [boundaryCandSet, mem_filter] at hy_bndry
  rcases hy_bndry with ⟨_, hy_not_out, hy_adj_out⟩
  have hy_rel_er : y ∈ relIndCandSet G H (S_active \ (R ∩ R₁)) g₀ ((R \ R₁).erase z₀) z₀ g₀ := by
    rw [relIndCandSet, mem_filter]
    refine ⟨mem_univ y, ?_, hy_not_er, ?_⟩
    · rw [boundaryCandSet, mem_filter]
      refine ⟨mem_univ y, ?_, ?_⟩
      · intro h_im
        rcases mem_image.mp h_im with ⟨v, hv_sdiff, rfl⟩
        have hv_not : v ∉ S_active \ (R ∩ R₁) := (Finset.mem_sdiff.mp hv_sdiff).2
        by_cases hv_S : v ∈ S_active
        · have hv_in : v ∈ R ∩ R₁ := by
            by_contra h
            exact hv_not (Finset.mem_sdiff.mpr ⟨hv_S, h⟩)
          exact hy_not_inter (mem_image_of_mem g₀ hv_in)
        · have hv_not_R : v ∉ R := fun h => hv_S (hR_sub h)
          rw [hg₀_fix v hv_not_R] at hy_not_out
          exact hy_not_out (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨mem_univ v, hv_S⟩, rfl⟩)
      · intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hz_N, hz_not⟩
        by_cases hz_S : z ∈ S_active
        · have hz_in : z ∈ R ∩ R₁ := by
            by_contra h
            exact hz_not (Finset.mem_sdiff.mpr ⟨hz_S, h⟩)
          exact hy_adj_inter z (mem_inter.mpr ⟨hz_N, hz_in⟩)
        · have hz_not_R : z ∉ R := fun h => hz_S (hR_sub h)
          rw [hg₀_fix z hz_not_R]
          exact hy_adj_out z (Finset.mem_sdiff.mpr ⟨hz_N, hz_S⟩)
    · intro z hz
      rcases mem_inter.mp hz with ⟨hz_N, hz_er⟩
      have hz_mem : z ∈ G.neighborFinset z₀ ∩ (R \ R₁) :=
        mem_inter.mpr ⟨hz_N, erase_subset _ _ hz_er⟩
      rw [hN_disj] at hz_mem
      exact (notMem_empty z hz_mem).elim
  have h_upd_mem : Function.update g₀ z₀ y ∈
      relIndCopyFunSet G H (S_active \ (R ∩ R₁)) g₀ (R \ R₁) := by
    rw [← h_ins_eq]
    exact (update_mem_relIndCopyFunSet_insert_iff hz₀_not_er hg₀_er y).mpr hy_rel_er
  rw [← filter_resMap_eq_relIndCopyFunSet_sdiff_inter hR_sub hg₀] at h_upd_mem
  refine mem_image.mpr ⟨Function.update g₀ z₀ y, h_upd_mem, ?_⟩
  exact Function.update_self z₀ y g₀

/-- **Coordinate-Fiber Projection Cardinality Lower Bound via `relIndCandSet (R ∩ R₁)`**:
Under the hypotheses of `relIndCandSet_inter_sdiff_subset_image_eval_filter_resMap`,
`#(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) - #((R \ R₁).erase z₀) ≤
  #(({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ z₀))`. -/
lemma sub_card_le_card_image_eval_filter_resMap_of_inter_sdiff_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {z₀ : V} (hz₀ : z₀ ∈ R \ R₁)
    (hN_disj : G.neighborFinset z₀ ∩ (R \ R₁) = ∅) :
    #(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) - #((R \ R₁).erase z₀) ≤
      #(({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image
        (fun φ => φ z₀)) := by
  let C := relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀
  let E := ((R \ R₁).erase z₀).image g₀
  have hE : #E ≤ #((R \ R₁).erase z₀) := card_image_le
  have h_inc := relIndCandSet_inter_sdiff_subset_image_eval_filter_resMap
    hR_sub hg₀ hz₀ hN_disj
  have h_union : C ⊆ (C \ E) ∪ E := by
    intro y hy
    by_cases hyE : y ∈ E
    · exact mem_union_right _ hyE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyE⟩)
  have h1 := le_trans (card_le_card h_union) (card_union_le _ _)
  have h2 := card_le_card h_inc
  dsimp only [C, E] at h1 h2 hE
  omega

/-- **Ample Complement Inclusion (`univ \ R₁ ⊆ R`)**:
If `I ⊆ relIndCopyFunSet G H S_active ψ R`, `1 ≤ k`, and `resMap R₁ g₀ ∈ ampleSet I k R₁`,
then `univ \ R₁ ⊆ R` (every vertex outside `R` belongs to `R₁`). -/
lemma univ_sdiff_subset_of_mem_ampleSet_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} {ψ g₀ : V → W} {k : ℕ} (hk : 1 ≤ k)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ R)
    (h_amp : resMap R₁ g₀ ∈ ampleSet I k R₁) :
    univ \ R₁ ⊆ R := by
  intro v hv
  have hv_not_R₁ : v ∉ R₁ := (Finset.mem_sdiff.mp hv).2
  have h_lt := lt_card_image_eval_of_mem_ampleSet h_amp hv_not_R₁
  by_contra hv_not_R
  have h_sub : ({φ ∈ I | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ v) ⊆ {ψ v} := by
    intro y hy
    rcases mem_image.mp hy with ⟨φ, hφ_filt, rfl⟩
    have hφ_mem := hI (mem_filter.mp hφ_filt).1
    have hφ_fix := (mem_relIndCopyFunSet_iff.mp hφ_mem).2.2.2 v hv_not_R
    exact mem_singleton.mpr hφ_fix
  have h_le : #(({φ ∈ I | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ v)) ≤ 1 := by
    calc #(({φ ∈ I | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ v))
      _ ≤ #({ψ v} : Finset W) := card_le_card h_sub
      _ = 1 := card_singleton (ψ v)
  omega

/-- **Bipartite Neighborhood Independence (`G.neighborFinset z₀ ∩ S = ∅`)**:
If `G.IsBipartite`, `G.Adj w₀ z₀`, and `S ⊆ G.neighborFinset w₀`, then
`G.neighborFinset z₀ ∩ S = ∅`. -/
lemma inter_neighborFinset_eq_empty_of_isBipartite_of_subset_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {w₀ z₀ : V} (hw₀_z₀ : G.Adj w₀ z₀)
    {S : Finset V} (hS : S ⊆ G.neighborFinset w₀) :
    G.neighborFinset z₀ ∩ S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  rcases mem_inter.mp hz with ⟨hz_z₀, hz_S⟩
  have hz_w₀ : G.Adj w₀ z := (G.mem_neighborFinset w₀ z).mp (hS hz_S)
  have hz₀_z : G.Adj z₀ z := (G.mem_neighborFinset z₀ z).mp hz_z₀
  exact not_adj_of_isBipartite_of_adj_of_adj h_bip hw₀_z₀ hz₀_z hz_w₀

/-- **Bipartite Reverse Inclusion of `relIndCandSet (R ∩ R₁)` into Coordinate-Fiber Projection**:
If `G.IsBipartite`, `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`,
`R \ R₁ ⊆ G.neighborFinset w₀`, and `z₀ ∈ R \ R₁`, then
`relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀ \ ((R \ R₁).erase z₀).image g₀ ⊆
  ({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ z₀)`. -/
lemma relIndCandSet_inter_sdiff_subset_image_eval_filter_resMap_of_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {w₀ z₀ : V} (h_sub_N : R \ R₁ ⊆ G.neighborFinset w₀) (hz₀ : z₀ ∈ R \ R₁) :
    relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀ \ ((R \ R₁).erase z₀).image g₀ ⊆
      ({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image
        (fun φ => φ z₀) := by
  have hw₀_z₀ : G.Adj w₀ z₀ := (G.mem_neighborFinset w₀ z₀).mp (h_sub_N hz₀)
  have hN_disj := inter_neighborFinset_eq_empty_of_isBipartite_of_subset_neighborFinset
    h_bip hw₀_z₀ h_sub_N
  exact relIndCandSet_inter_sdiff_subset_image_eval_filter_resMap
    hR_sub hg₀ hz₀ hN_disj

/-- **Bipartite Coordinate-Fiber Projection Cardinality Lower Bound**:
Under the hypotheses of `relIndCandSet_inter_sdiff_subset_image_eval_filter_resMap_of_isBipartite`,
`#(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) - #((R \ R₁).erase z₀) ≤
  #(({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ z₀))`. -/
lemma sub_card_le_card_image_eval_filter_resMap_of_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {w₀ z₀ : V} (h_sub_N : R \ R₁ ⊆ G.neighborFinset w₀) (hz₀ : z₀ ∈ R \ R₁) :
    #(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) - #((R \ R₁).erase z₀) ≤
      #(({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image
        (fun φ => φ z₀)) := by
  have hw₀_z₀ : G.Adj w₀ z₀ := (G.mem_neighborFinset w₀ z₀).mp (h_sub_N hz₀)
  have hN_disj := inter_neighborFinset_eq_empty_of_isBipartite_of_subset_neighborFinset
    h_bip hw₀_z₀ h_sub_N
  exact sub_card_le_card_image_eval_filter_resMap_of_inter_sdiff_eq_empty
    hR_sub hg₀ hz₀ hN_disj

/-- **Non-Adjacent Base Expansion Stability for `relIndCandSet`**:
If `¬ G.Adj v z₁`, then
`relIndCandSet G H S_active ψ (R ∩ R₁) v g₀ \ {g₀ z₁} ⊆
  relIndCandSet G H S_active ψ (R ∩ insert z₁ R₁) v g₀`. -/
lemma relIndCandSet_inter_insert_sdiff_singleton_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} {ψ g₀ : V → W}
    {z₁ v : V} (h_not_adj : ¬ G.Adj v z₁) :
    relIndCandSet G H S_active ψ (R ∩ R₁) v g₀ \ {g₀ z₁} ⊆
      relIndCandSet G H S_active ψ (R ∩ insert z₁ R₁) v g₀ := by
  intro y hy
  rcases Finset.mem_sdiff.mp hy with ⟨hy_cand, hy_ne⟩
  have hy_ne' : y ≠ g₀ z₁ := notMem_singleton.mp hy_ne
  rw [relIndCandSet, mem_filter] at hy_cand ⊢
  rcases hy_cand with ⟨_, hy_bndry, hy_not_im, hy_adj⟩
  refine ⟨mem_univ y, hy_bndry, ?_, ?_⟩
  · intro h_im
    rcases mem_image.mp h_im with ⟨u, hu_inter, hu_eq⟩
    rcases mem_inter.mp hu_inter with ⟨hu_R, hu_ins⟩
    rcases mem_insert.mp hu_ins with rfl | hu_R₁
    · exact hy_ne' hu_eq.symm
    · exact hy_not_im (mem_image.mpr ⟨u, mem_inter.mpr ⟨hu_R, hu_R₁⟩, hu_eq⟩)
  · intro z hz
    rcases mem_inter.mp hz with ⟨hz_N, hz_inter⟩
    rcases mem_inter.mp hz_inter with ⟨hz_R, hz_ins⟩
    rcases mem_insert.mp hz_ins with h_eq | hz_R₁
    · rw [h_eq] at hz_N
      exact (h_not_adj ((G.mem_neighborFinset v z₁).mp hz_N)).elim
    · exact hy_adj z (mem_inter.mpr ⟨hz_N, mem_inter.mpr ⟨hz_R, hz_R₁⟩⟩)

/-- **Bipartite One-Point Base Extension Coordinate-Fiber Lower Bound**:
If `G.IsBipartite`, `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`,
`R \ R₁ ⊆ G.neighborFinset w₀`, `z₁ ∈ R \ R₁`, and `v ∈ (R \ R₁).erase z₁`, then
`#(relIndCandSet G H S_active ψ (R ∩ R₁) v g₀) - #((R \ R₁).erase v) ≤
  #(({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap (insert z₁ R₁) φ = resMap (insert z₁ R₁) g₀}).image (fun φ => φ v))`. -/
lemma sub_card_le_card_image_eval_filter_resMap_insert_of_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {w₀ z₁ v : V} (h_sub_N : R \ R₁ ⊆ G.neighborFinset w₀)
    (hz₁ : z₁ ∈ R \ R₁) (hv : v ∈ (R \ R₁).erase z₁) :
    #(relIndCandSet G H S_active ψ (R ∩ R₁) v g₀) - #((R \ R₁).erase v) ≤
      #(({φ ∈ relIndCopyFunSet G H S_active ψ R |
        resMap (insert z₁ R₁) φ = resMap (insert z₁ R₁) g₀}).image (fun φ => φ v)) := by
  have hv_ne_z₁ : v ≠ z₁ := (mem_erase.mp hv).1
  have hv_sdiff : v ∈ R \ R₁ := (mem_erase.mp hv).2
  have hv_R' : v ∈ R \ insert z₁ R₁ := by
    rcases Finset.mem_sdiff.mp hv_sdiff with ⟨hv_R, hv_not_R₁⟩
    exact Finset.mem_sdiff.mpr ⟨hv_R, fun h => by
      rcases mem_insert.mp h with rfl | hR₁
      · exact hv_ne_z₁ rfl
      · exact hv_not_R₁ hR₁⟩
  have h_sub_N' : R \ insert z₁ R₁ ⊆ G.neighborFinset w₀ := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨hu_R, hu_not_ins⟩
    exact h_sub_N (Finset.mem_sdiff.mpr ⟨hu_R, fun h => hu_not_ins (mem_insert_of_mem h)⟩)
  have h_step' := sub_card_le_card_image_eval_filter_resMap_of_isBipartite
    h_bip hR_sub hg₀ h_sub_N' hv_R'
  have hw₀_v : G.Adj w₀ v := (G.mem_neighborFinset w₀ v).mp (h_sub_N hv_sdiff)
  have hw₀_z₁ : G.Adj w₀ z₁ := (G.mem_neighborFinset w₀ z₁).mp (h_sub_N hz₁)
  have h_not_adj : ¬ G.Adj v z₁ :=
    fun hadj => not_adj_of_isBipartite_of_adj_of_adj h_bip hw₀_v hadj hw₀_z₁
  have h_cand_inc := relIndCandSet_inter_insert_sdiff_singleton_subset
    (G := G) (H := H) (S_active := S_active) (R := R) (R₁ := R₁) (ψ := ψ) (g₀ := g₀) h_not_adj
  let C := relIndCandSet G H S_active ψ (R ∩ R₁) v g₀
  let C' := relIndCandSet G H S_active ψ (R ∩ insert z₁ R₁) v g₀
  have h_cand_union : C ⊆ (C \ {g₀ z₁}) ∪ {g₀ z₁} := by
    intro y hy
    by_cases hyz : y ∈ ({g₀ z₁} : Finset W)
    · exact mem_union_right _ hyz
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyz⟩)
  have hC_le : #C ≤ #C' + 1 := by
    have h1 := le_trans (card_le_card h_cand_union) (card_union_le _ _)
    have h2 := card_le_card h_cand_inc
    have h3 : #({g₀ z₁} : Finset W) = 1 := card_singleton (g₀ z₁)
    dsimp only [C, C'] at h1 h2 ⊢
    omega
  have h_er_eq : (R \ insert z₁ R₁).erase v = ((R \ R₁).erase v).erase z₁ := by
    ext u
    simp only [mem_erase, Finset.mem_sdiff, mem_insert]
    tauto
  have hz₁_mem_er : z₁ ∈ (R \ R₁).erase v := mem_erase.mpr ⟨hv_ne_z₁.symm, hz₁⟩
  have h_card_er : #((R \ insert z₁ R₁).erase v) + 1 = #((R \ R₁).erase v) := by
    rw [h_er_eq, card_erase_add_one hz₁_mem_er]
  dsimp only [C, C'] at hC_le
  omega

/-- **Exact Coordinate-Fiber Identity for Singleton `R \ R₁ = {z₀}`**:
For any `R ⊆ S_active` and `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, if `R \ R₁ = {z₀}`, then
`({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ z₀) =
  relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀` and
`#{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} =
  #(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀)`. -/
lemma image_eval_filter_resMap_eq_relIndCandSet_of_sdiff_eq_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {z₀ : V} (h_sdiff : R \ R₁ = {z₀}) :
    ({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ z₀) =
      relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀ ∧
    #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} =
      #(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) := by
  have hz₀ : z₀ ∈ R \ R₁ := h_sdiff ▸ mem_singleton_self z₀
  have hN_disj : G.neighborFinset z₀ ∩ (R \ R₁) = ∅ := by
    rw [h_sdiff, eq_empty_iff_forall_notMem]
    intro z hz
    rcases mem_inter.mp hz with ⟨hz_N, hz_eq⟩
    rw [mem_singleton.mp hz_eq] at hz_N
    exact G.ne_of_adj ((G.mem_neighborFinset z₀ z₀).mp hz_N) rfl
  have h_sub1 := image_eval_filter_resMap_subset_relIndCandSet_inter
    (G := G) (H := H) (S_active := S_active) (ψ := ψ) (g₀ := g₀) hz₀
  have h_sub2 := relIndCandSet_inter_sdiff_subset_image_eval_filter_resMap
    hR_sub hg₀ hz₀ hN_disj
  have h_er_empty : ((R \ R₁).erase z₀).image g₀ = ∅ := by
    rw [h_sdiff, erase_singleton, image_empty]
  rw [h_er_empty, sdiff_empty] at h_sub2
  have h_im_eq : ({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}).image
      (fun φ => φ z₀) = relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀ :=
    Subset.antisymm h_sub1 h_sub2
  have h_inj : Set.InjOn (fun φ : V → W => φ z₀)
      ↑({φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀}) := by
    intro φ₁ hφ₁ φ₂ hφ₂ h_eq_z₀
    rcases mem_filter.mp (mem_coe.mp hφ₁) with ⟨hφ₁_mem, hφ₁_res⟩
    rcases mem_filter.mp (mem_coe.mp hφ₂) with ⟨hφ₂_mem, hφ₂_res⟩
    have h₁_fix := (mem_relIndCopyFunSet_iff.mp hφ₁_mem).2.2.2
    have h₂_fix := (mem_relIndCopyFunSet_iff.mp hφ₂_mem).2.2.2
    have h₁_agree := resMap_eq_iff.mp hφ₁_res
    have h₂_agree := resMap_eq_iff.mp hφ₂_res
    funext v
    by_cases hv_R₁ : v ∈ R₁
    · rw [h₁_agree v hv_R₁, h₂_agree v hv_R₁]
    · by_cases hv_R : v ∈ R
      · have hv_sdiff : v ∈ R \ R₁ := Finset.mem_sdiff.mpr ⟨hv_R, hv_R₁⟩
        rw [h_sdiff] at hv_sdiff
        rw [mem_singleton.mp hv_sdiff]
        exact h_eq_z₀
      · rw [h₁_fix v hv_R, h₂_fix v hv_R]
  have h_card_eq : #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} =
      #(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) := by
    rw [← h_im_eq, card_image_of_injOn h_inj]
  exact ⟨h_im_eq, h_card_eq⟩

/-- **Maximal Proper Ample Pinching for Any Detached Vertex (`G.neighborFinset z₀ ∩ (R \ R₁) = ∅`)**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `R₁` is maximal proper `k`-ample for
`relIndCopyFunSet G H S_active ψ R`, `z₁, z₀ ∈ R \ R₁` (`z₁ ≠ z₀`), and
`G.neighborFinset z₀ ∩ (R \ R₁) = ∅`, then
`#(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) ≤ k + #((R \ R₁).erase z₀)` and
`#{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} ≤
  (k + #((R \ R₁).erase z₀)) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_relIndCandSet_le_of_maximal_proper_ampleSet_of_inter_sdiff_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {k : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R')
    {z₁ z₀ : V} (hz₁ : z₁ ∈ R \ R₁) (hz₀ : z₀ ∈ R \ R₁) (hne : z₁ ≠ z₀)
    (hN_disj : G.neighborFinset z₀ ∩ (R \ R₁) = ∅) :
    #(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) ≤ k + #((R \ R₁).erase z₀) ∧
    #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} ≤
      (k + #((R \ R₁).erase z₀)) * (Fintype.card V * k + 1) ^ Fintype.card V := by
  let I := relIndCopyFunSet G H S_active ψ R
  let R' := (univ : Finset V).erase z₀
  rcases Finset.mem_sdiff.mp hz₀ with ⟨hz₀_R, hz₀_not_R₁⟩
  rcases Finset.mem_sdiff.mp hz₁ with ⟨hz₁_R, hz₁_not_R₁⟩
  have hR₁_sub_R' : R₁ ⊆ R' := by
    intro u hu
    exact mem_erase.mpr ⟨fun h_eq => hz₀_not_R₁ (h_eq ▸ hu), mem_univ u⟩
  have hz₁_R' : z₁ ∈ R' := mem_erase.mpr ⟨hne, mem_univ z₁⟩
  have hR₁_ssub : R₁ ⊂ R' := Finset.ssubset_iff_subset_ne.mpr
    ⟨hR₁_sub_R', fun h_eq => hz₁_not_R₁ (h_eq.symm ▸ hz₁_R')⟩
  have hR'_ssub : R' ⊂ univ := erase_ssubset (mem_univ z₀)
  have h_not_amp : resMap R' g₀ ∉ ampleSet I k R' := h_max R' hR₁_ssub hR'_ssub g₀ hg₀
  have h_im_le_k : #(({φ ∈ I | resMap R' φ = resMap R' g₀}).image (fun φ => φ z₀)) ≤ k := by
    by_contra h_gt
    have h_lt : k < #(({φ ∈ I | resMap R' φ = resMap R' g₀}).image (fun φ => φ z₀)) :=
      not_le.mp h_gt
    apply h_not_amp
    rw [mem_ampleSet_iff]
    refine ⟨mem_image_of_mem _ hg₀, fun Z hZ => ?_⟩
    have h_nonempty : ((({φ ∈ I | resMap R' φ = resMap R' g₀}).image (fun φ => φ z₀)) \ Z).Nonempty := by
      rw [← card_pos]
      have h_sdiff := le_card_sdiff Z (({φ ∈ I | resMap R' φ = resMap R' g₀}).image (fun φ => φ z₀))
      omega
    rcases h_nonempty with ⟨y, hy⟩
    rcases Finset.mem_sdiff.mp hy with ⟨hy_im, hy_not_Z⟩
    rcases mem_image.mp hy_im with ⟨φ, hφ_filt, rfl⟩
    rcases mem_filter.mp hφ_filt with ⟨hφ_I, hφ_res⟩
    refine ⟨φ, hφ_I, hφ_res, fun v hv_not_R' => ?_⟩
    have hv_eq : v = z₀ := by
      by_contra h_ne
      exact hv_not_R' (mem_erase.mpr ⟨h_ne, mem_univ v⟩)
    rw [hv_eq]
    exact hy_not_Z
  have h_low := sub_card_le_card_image_eval_filter_resMap_of_inter_sdiff_eq_empty
    hR_sub hg₀ (R₁ := R')
    (Finset.mem_sdiff.mpr ⟨hz₀_R, notMem_erase z₀ univ⟩)
    (by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      rcases mem_inter.mp hz with ⟨hz_N, hz_sdiff⟩
      rcases Finset.mem_sdiff.mp hz_sdiff with ⟨_, hz_not_er⟩
      have hz_eq : z = z₀ := by
        by_contra h_ne
        exact hz_not_er (mem_erase.mpr ⟨h_ne, mem_univ z⟩)
      rw [hz_eq] at hz_N
      exact G.ne_of_adj ((G.mem_neighborFinset z₀ z₀).mp hz_N) rfl)
  have h_er_empty : #((R \ R').erase z₀) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro u hu
    rcases mem_erase.mp hu with ⟨hu_ne, hu_sdiff⟩
    exact (Finset.mem_sdiff.mp hu_sdiff).2 (mem_erase.mpr ⟨hu_ne, mem_univ u⟩)
  rw [h_er_empty, Nat.sub_zero] at h_low
  have h_cand_R'_le : #(relIndCandSet G H S_active ψ (R ∩ R') z₀ g₀) ≤ k :=
    le_trans h_low h_im_le_k
  have h_cand_inc : relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀ \ ((R \ R₁).erase z₀).image g₀ ⊆
      relIndCandSet G H S_active ψ (R ∩ R') z₀ g₀ := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy_cand, hy_not_er⟩
    rw [relIndCandSet, mem_filter] at hy_cand ⊢
    rcases hy_cand with ⟨_, hy_bndry, hy_not_inter, hy_adj_inter⟩
    refine ⟨mem_univ y, hy_bndry, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨u, hu_inter, hu_eq⟩
      rcases mem_inter.mp hu_inter with ⟨hu_R, hu_er⟩
      have hu_ne : u ≠ z₀ := (mem_erase.mp hu_er).1
      by_cases hu_R₁ : u ∈ R₁
      · exact hy_not_inter (mem_image.mpr ⟨u, mem_inter.mpr ⟨hu_R, hu_R₁⟩, hu_eq⟩)
      · exact hy_not_er (mem_image.mpr ⟨u,
          mem_erase.mpr ⟨hu_ne, Finset.mem_sdiff.mpr ⟨hu_R, hu_R₁⟩⟩, hu_eq⟩)
    · intro z hz
      rcases mem_inter.mp hz with ⟨hz_N, hz_inter⟩
      have hz_R : z ∈ R := (mem_inter.mp hz_inter).1
      have hz_R₁ : z ∈ R₁ := by
        by_contra hz_not_R₁
        have hz_mem : z ∈ G.neighborFinset z₀ ∩ (R \ R₁) :=
          mem_inter.mpr ⟨hz_N, Finset.mem_sdiff.mpr ⟨hz_R, hz_not_R₁⟩⟩
        rw [hN_disj] at hz_mem
        exact notMem_empty z hz_mem
      exact hy_adj_inter z (mem_inter.mpr ⟨hz_N, mem_inter.mpr ⟨hz_R, hz_R₁⟩⟩)
  let C := relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀
  let E := ((R \ R₁).erase z₀).image g₀
  have h_union : C ⊆ (C \ E) ∪ E := by
    intro y hy
    by_cases hyE : y ∈ E
    · exact mem_union_right _ hyE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyE⟩)
  have h1 := le_trans (card_le_card h_union) (card_union_le _ _)
  have h2 := le_trans (card_le_card h_cand_inc) h_cand_R'_le
  have hE : #E ≤ #((R \ R₁).erase z₀) := card_image_le
  have hC_le : #C ≤ k + #((R \ R₁).erase z₀) := by
    dsimp only [C, E] at h1 h2 hE ⊢
    omega
  have h_im_sub := image_eval_filter_resMap_subset_relIndCandSet_inter
    (G := G) (H := H) (S_active := S_active) (ψ := ψ) (g₀ := g₀) hz₀
  have h_im_le : #(({φ ∈ I | resMap R₁ φ = resMap R₁ g₀}).image (fun φ => φ z₀)) ≤
      k + #((R \ R₁).erase z₀) :=
    le_trans (card_le_card h_im_sub) hC_le
  have h_fib_le := le_trans
    (card_filter_resMap_le_mul_card_image_eval_of_maximal_proper_ampleSet hz₀_not_R₁ h_max g₀)
    (Nat.mul_le_mul_right _ h_im_le)
  exact ⟨hC_le, h_fib_le⟩

/-- **Maximal Proper Ample Pinching in the Bipartite Fixed-Footprint Regime (`#(R \ R₁) ≥ 2`)**:
If `G.IsBipartite`, `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `R₁` is maximal
proper `k`-ample for `relIndCopyFunSet G H S_active ψ R`, `R \ R₁ ⊆ G.neighborFinset w₀`, and
`z₁, z₀ ∈ R \ R₁` (`z₁ ≠ z₀`), then FOR EVERY such `z₀`:
`#(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) ≤ k + #((R \ R₁).erase z₀)` and
`#{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} ≤
  (k + #((R \ R₁).erase z₀)) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_relIndCandSet_le_of_maximal_proper_ampleSet_of_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {k : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R')
    {w₀ z₁ z₀ : V} (h_sub_N : R \ R₁ ⊆ G.neighborFinset w₀)
    (hz₁ : z₁ ∈ R \ R₁) (hz₀ : z₀ ∈ R \ R₁) (hne : z₁ ≠ z₀) :
    #(relIndCandSet G H S_active ψ (R ∩ R₁) z₀ g₀) ≤ k + #((R \ R₁).erase z₀) ∧
    #{φ ∈ relIndCopyFunSet G H S_active ψ R | resMap R₁ φ = resMap R₁ g₀} ≤
      (k + #((R \ R₁).erase z₀)) * (Fintype.card V * k + 1) ^ Fintype.card V := by
  have hw₀_z₀ : G.Adj w₀ z₀ := (G.mem_neighborFinset w₀ z₀).mp (h_sub_N hz₀)
  have hN_disj := inter_neighborFinset_eq_empty_of_isBipartite_of_subset_neighborFinset
    h_bip hw₀_z₀ h_sub_N
  exact card_relIndCandSet_le_of_maximal_proper_ampleSet_of_inter_sdiff_eq_empty
    hR_sub hg₀ h_max hz₁ hz₀ hne hN_disj

/-- **Universal Degree-1 Inclusion into `relIndCandSet` for Arbitrary `R_base`**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `G.neighborFinset z₀ \ S_active ⊆ {r₀}`,
and `G.neighborFinset z₀ ∩ R_base ⊆ {r₀}`, then
`H.neighborFinset (g₀ r₀) \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ R_base z₀ g₀`. -/
lemma neighborFinset_sdiff_subset_relIndCandSet_of_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {z₀ r₀ : V}
    (h_bndry : G.neighborFinset z₀ \ S_active ⊆ {r₀})
    (h_int : G.neighborFinset z₀ ∩ R_base ⊆ {r₀}) :
    H.neighborFinset (g₀ r₀) \ univ.image g₀ ⊆
      relIndCandSet G H S_active ψ R_base z₀ g₀ := by
  have hg₀_fix := (mem_relIndCopyFunSet_iff.mp hg₀).2.2.2
  intro y hy
  rcases Finset.mem_sdiff.mp hy with ⟨hy_N, hy_not_im⟩
  have hadj_y : H.Adj y (g₀ r₀) := ((H.mem_neighborFinset (g₀ r₀) y).mp hy_N).symm
  rw [relIndCandSet, mem_filter]
  refine ⟨mem_univ y, ?_, ?_, ?_⟩
  · rw [boundaryCandSet, mem_filter]
    refine ⟨mem_univ y, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
      have hv_not_R : v ∉ R := fun hv_R => (Finset.mem_sdiff.mp hv_sdiff).2 (hR_sub hv_R)
      rw [← hg₀_fix v hv_not_R] at hv_eq
      exact hy_not_im (hv_eq ▸ mem_image_of_mem g₀ (mem_univ v))
    · intro b hb
      have hb_not_R : b ∉ R := fun hb_R => (Finset.mem_sdiff.mp hb).2 (hR_sub hb_R)
      have hb_eq : b = r₀ := mem_singleton.mp (h_bndry hb)
      rw [← hg₀_fix b hb_not_R, hb_eq]
      exact hadj_y
  · intro h_im
    exact hy_not_im (image_subset_image (subset_univ R_base) h_im)
  · intro z hz
    have hz_eq : z = r₀ := mem_singleton.mp (h_int hz)
    rw [hz_eq]
    exact hadj_y

/-- **Universal Degree-1 Cardinality Lower Bound for `relIndCandSet` for Arbitrary `R_base`**:
Under the hypotheses of `neighborFinset_sdiff_subset_relIndCandSet_of_subset`,
`H.degree (g₀ r₀) - Fintype.card V ≤ #(relIndCandSet G H S_active ψ R_base z₀ g₀)`. -/
lemma sub_card_le_card_relIndCandSet_of_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {z₀ r₀ : V}
    (h_bndry : G.neighborFinset z₀ \ S_active ⊆ {r₀})
    (h_int : G.neighborFinset z₀ ∩ R_base ⊆ {r₀}) :
    H.degree (g₀ r₀) - Fintype.card V ≤
      #(relIndCandSet G H S_active ψ R_base z₀ g₀) := by
  let E := univ.image g₀
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ : Finset V) := card_image_le
      _ = Fintype.card V := card_univ
  have h_inc := neighborFinset_sdiff_subset_relIndCandSet_of_subset hR_sub hg₀ h_bndry h_int
  have h_sub_union : H.neighborFinset (g₀ r₀) ⊆ (H.neighborFinset (g₀ r₀) \ E) ∪ E := by
    intro y hy
    by_cases hyE : y ∈ E
    · exact mem_union_right _ hyE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyE⟩)
  have h1 := le_trans (card_le_card h_sub_union) (card_union_le _ _)
  have h2 := card_le_card h_inc
  rw [card_neighborFinset_eq_degree] at h1
  dsimp only [E] at h1 h2 hE
  omega

/-- **Universal Degree-0 Inclusion into `relIndCandSet` for Arbitrary `R_base`**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, and
`G.neighborFinset z₀ ⊆ S_active \ R_base`, then
`univ \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ R_base z₀ g₀`. -/
lemma univ_sdiff_subset_relIndCandSet_of_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {z₀ : V} (hz₀_sub : G.neighborFinset z₀ ⊆ S_active \ R_base) :
    univ \ univ.image g₀ ⊆ relIndCandSet G H S_active ψ R_base z₀ g₀ := by
  have hg₀_fix := (mem_relIndCopyFunSet_iff.mp hg₀).2.2.2
  intro y hy
  rcases Finset.mem_sdiff.mp hy with ⟨_, hy_not_im⟩
  rw [relIndCandSet, mem_filter]
  refine ⟨mem_univ y, ?_, ?_, ?_⟩
  · rw [boundaryCandSet, mem_filter]
    refine ⟨mem_univ y, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
      have hv_not_R : v ∉ R := fun hv_R => (Finset.mem_sdiff.mp hv_sdiff).2 (hR_sub hv_R)
      rw [← hg₀_fix v hv_not_R] at hv_eq
      exact hy_not_im (hv_eq ▸ mem_image_of_mem g₀ (mem_univ v))
    · intro b hb
      rcases Finset.mem_sdiff.mp hb with ⟨hb_N, hb_not_S⟩
      exact (hb_not_S (Finset.mem_sdiff.mp (hz₀_sub hb_N)).1).elim
  · intro h_im
    exact hy_not_im (image_subset_image (subset_univ R_base) h_im)
  · intro z hz
    rcases mem_inter.mp hz with ⟨hz_N, hz_Rb⟩
    exact ((Finset.mem_sdiff.mp (hz₀_sub hz_N)).2 hz_Rb).elim

/-- **Universal Degree-0 Cardinality Lower Bound for `relIndCandSet` for Arbitrary `R_base`**:
Under the hypotheses of `univ_sdiff_subset_relIndCandSet_of_subset`,
`Fintype.card W - Fintype.card V ≤ #(relIndCandSet G H S_active ψ R_base z₀ g₀)`. -/
lemma sub_card_le_card_relIndCandSet_of_subset_sdiff_of_subset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {z₀ : V} (hz₀_sub : G.neighborFinset z₀ ⊆ S_active \ R_base) :
    Fintype.card W - Fintype.card V ≤
      #(relIndCandSet G H S_active ψ R_base z₀ g₀) := by
  let E := univ.image g₀
  have hE : #E ≤ Fintype.card V := by
    calc #E ≤ #(univ : Finset V) := card_image_le
      _ = Fintype.card V := card_univ
  have h_inc := univ_sdiff_subset_relIndCandSet_of_subset hR_sub hg₀ hz₀_sub
  have h_sub_union : (univ : Finset W) ⊆ (univ \ E) ∪ E := by
    intro y hy
    by_cases hyE : y ∈ E
    · exact mem_union_right _ hyE
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyE⟩)
  have h1 := le_trans (card_le_card h_sub_union) (card_union_le _ _)
  have h2 := card_le_card h_inc
  rw [card_univ] at h1
  dsimp only [E] at h1 h2 hE
  omega

/-- **Maximal Proper Ample Degree Collapse for Detached Degree-1 Vertices**:
If `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `R₁` is maximal proper `k`-ample for
`relIndCopyFunSet G H S_active ψ R`, `z₁, z₀ ∈ R \ R₁` (`z₁ ≠ z₀`),
`G.neighborFinset z₀ ∩ (R \ R₁) = ∅`, `G.neighborFinset z₀ \ S_active ⊆ {r₀}`, and
`G.neighborFinset z₀ ∩ (R ∩ R₁) ⊆ {r₀}`, then
`H.degree (g₀ r₀) ≤ k + Fintype.card V + #((R \ R₁).erase z₀)`. -/
lemma degree_le_add_of_maximal_proper_ampleSet_of_inter_sdiff_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {k : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R')
    {z₁ z₀ r₀ : V} (hz₁ : z₁ ∈ R \ R₁) (hz₀ : z₀ ∈ R \ R₁) (hne : z₁ ≠ z₀)
    (hN_disj : G.neighborFinset z₀ ∩ (R \ R₁) = ∅)
    (h_bndry : G.neighborFinset z₀ \ S_active ⊆ {r₀})
    (h_int : G.neighborFinset z₀ ∩ (R ∩ R₁) ⊆ {r₀}) :
    H.degree (g₀ r₀) ≤ k + Fintype.card V + #((R \ R₁).erase z₀) := by
  have h_low := sub_card_le_card_relIndCandSet_of_subset hR_sub hg₀ h_bndry h_int
  have h_up := (card_relIndCandSet_le_of_maximal_proper_ampleSet_of_inter_sdiff_eq_empty
    hR_sub hg₀ h_max hz₁ hz₀ hne hN_disj).1
  omega

/-- **Bipartite Maximal Proper Ample Degree Collapse (`#(R \ R₁) ≥ 2`, `N_G(z₀) ⊆ (S_active \ R) ∪ {r₀}`)**:
If `G.IsBipartite`, `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `R₁` is maximal
proper `k`-ample for `relIndCopyFunSet G H S_active ψ R`, `R \ R₁ ⊆ G.neighborFinset w₀`,
`z₁, z₀ ∈ R \ R₁` (`z₁ ≠ z₀`), and `G.neighborFinset z₀ ⊆ (S_active \ R) ∪ {r₀}`, then
`H.degree (g₀ r₀) ≤ k + Fintype.card V + #((R \ R₁).erase z₀)`. -/
lemma degree_le_add_of_maximal_proper_ampleSet_of_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {k : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R')
    {w₀ z₁ z₀ r₀ : V} (h_sub_N : R \ R₁ ⊆ G.neighborFinset w₀)
    (hz₁ : z₁ ∈ R \ R₁) (hz₀ : z₀ ∈ R \ R₁) (hne : z₁ ≠ z₀)
    (hz₀_sub : G.neighborFinset z₀ ⊆ (S_active \ R) ∪ {r₀}) :
    H.degree (g₀ r₀) ≤ k + Fintype.card V + #((R \ R₁).erase z₀) := by
  have hw₀_z₀ : G.Adj w₀ z₀ := (G.mem_neighborFinset w₀ z₀).mp (h_sub_N hz₀)
  have hN_disj := inter_neighborFinset_eq_empty_of_isBipartite_of_subset_neighborFinset
    h_bip hw₀_z₀ h_sub_N
  have h_bndry : G.neighborFinset z₀ \ S_active ⊆ {r₀} := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨hu_N, hu_not_S⟩
    rcases mem_union.mp (hz₀_sub hu_N) with hu_sdiff | hu_r₀
    · exact (hu_not_S (Finset.mem_sdiff.mp hu_sdiff).1).elim
    · exact hu_r₀
  have h_int : G.neighborFinset z₀ ∩ (R ∩ R₁) ⊆ {r₀} := by
    intro u hu
    rcases mem_inter.mp hu with ⟨hu_N, hu_inter⟩
    have hu_R : u ∈ R := (mem_inter.mp hu_inter).1
    rcases mem_union.mp (hz₀_sub hu_N) with hu_sdiff | hu_r₀
    · exact ((Finset.mem_sdiff.mp hu_sdiff).2 hu_R).elim
    · exact hu_r₀
  exact degree_le_add_of_maximal_proper_ampleSet_of_inter_sdiff_eq_empty
    hR_sub hg₀ h_max hz₁ hz₀ hne hN_disj h_bndry h_int

/-- **Bipartite Maximal Proper Ample Global Vertex Collapse (`#(R \ R₁) ≥ 2`, `N_G(z₀) ⊆ S_active \ R`)**:
If `G.IsBipartite`, `R ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `R₁` is maximal
proper `k`-ample for `relIndCopyFunSet G H S_active ψ R`, `R \ R₁ ⊆ G.neighborFinset w₀`,
`z₁, z₀ ∈ R \ R₁` (`z₁ ≠ z₀`), and `G.neighborFinset z₀ ⊆ S_active \ R`, then
`Fintype.card W ≤ k + Fintype.card V + #((R \ R₁).erase z₀)`. -/
lemma card_le_add_of_maximal_proper_ampleSet_of_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (h_bip : G.IsBipartite)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    {k : ℕ}
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ →
      ∀ φ ∈ relIndCopyFunSet G H S_active ψ R,
        resMap R' φ ∉ ampleSet (relIndCopyFunSet G H S_active ψ R) k R')
    {w₀ z₁ z₀ : V} (h_sub_N : R \ R₁ ⊆ G.neighborFinset w₀)
    (hz₁ : z₁ ∈ R \ R₁) (hz₀ : z₀ ∈ R \ R₁) (hne : z₁ ≠ z₀)
    (hz₀_sub : G.neighborFinset z₀ ⊆ S_active \ R) :
    Fintype.card W ≤ k + Fintype.card V + #((R \ R₁).erase z₀) := by
  have hz₀_sub' : G.neighborFinset z₀ ⊆ S_active \ (R ∩ R₁) := by
    intro u hu
    rcases Finset.mem_sdiff.mp (hz₀_sub hu) with ⟨hu_S, hu_not_R⟩
    exact Finset.mem_sdiff.mpr ⟨hu_S, fun h => hu_not_R (mem_inter.mp h).1⟩
  have h_low := sub_card_le_card_relIndCandSet_of_subset_sdiff_of_subset hR_sub hg₀ hz₀_sub'
  have h_up := (card_relIndCandSet_le_of_maximal_proper_ampleSet_of_isBipartite
    h_bip hR_sub hg₀ h_max h_sub_N hz₁ hz₀ hne).1
  omega

/-- Restriction of a relative map `φ : V → W` from `R` to a sub-domain `R_base ⊆ R`,
keeping values fixed to `ψ` outside `R_base`. -/
def restrictRelMap (R_base : Finset V) (ψ φ : V → W) (v : V) : W :=
  if v ∈ R_base then φ v else ψ v

@[simp]
lemma restrictRelMap_apply_of_mem {R_base : Finset V} {ψ φ : V → W} {v : V} (hv : v ∈ R_base) :
    restrictRelMap R_base ψ φ v = φ v := by
   simp [restrictRelMap, hv]

@[simp]
lemma restrictRelMap_apply_of_notMem {R_base : Finset V} {ψ φ : V → W} {v : V} (hv : v ∉ R_base) :
    restrictRelMap R_base ψ φ v = ψ v := by
  simp [restrictRelMap, hv]

/-- **Sub-Domain Restriction Closure for `relIndCopyFunSet`**:
If `R_base ⊆ R` and `φ ∈ relIndCopyFunSet G H S_active ψ R`, then
`restrictRelMap R_base ψ φ ∈ relIndCopyFunSet G H S_active ψ R_base`. -/
lemma restrictRelMap_mem_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_base : R_base ⊆ R)
    {ψ φ : V → W} (hφ : φ ∈ relIndCopyFunSet G H S_active ψ R) :
    restrictRelMap R_base ψ φ ∈ relIndCopyFunSet G H S_active ψ R_base := by
  rcases mem_relIndCopyFunSet_iff.mp hφ with ⟨hφ_inj, hφ_hom, hφ_bndry, _⟩
  rw [mem_relIndCopyFunSet_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv h_eq
    rw [restrictRelMap_apply_of_mem hu, restrictRelMap_apply_of_mem hv] at h_eq
    exact hφ_inj u (hR_base hu) v (hR_base hv) h_eq
  · intro u hu v hv hadj
    rw [restrictRelMap_apply_of_mem hu, restrictRelMap_apply_of_mem hv]
    exact hφ_hom u (hR_base hu) v (hR_base hv) hadj
  · intro u hu
    rw [restrictRelMap_apply_of_mem hu]
    exact hφ_bndry u (hR_base hu)
  · intro v hv
    exact restrictRelMap_apply_of_notMem hv

/-- **Exact Fiber Identity for `restrictRelMap`**:
For any `R_base ⊆ R ⊆ S_active` and `g₀ ∈ relIndCopyFunSet G H S_active ψ R_base`,
`{φ ∈ relIndCopyFunSet G H S_active ψ R | restrictRelMap R_base ψ φ = g₀} =
  relIndCopyFunSet G H (S_active \ R_base) g₀ (R \ R_base)`. -/
lemma filter_restrictRelMap_eq_relIndCopyFunSet_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R_base) :
    {φ ∈ relIndCopyFunSet G H S_active ψ R | restrictRelMap R_base ψ φ = g₀} =
      relIndCopyFunSet G H (S_active \ R_base) g₀ (R \ R_base) := by
  rcases mem_relIndCopyFunSet_iff.mp hg₀ with ⟨hg₀_inj, hg₀_hom, hg₀_bndry, hg₀_fix⟩
  apply Subset.antisymm
  · intro φ hφ_filt
    rcases mem_filter.mp hφ_filt with ⟨hφ_mem, hφ_rest⟩
    rcases mem_relIndCopyFunSet_iff.mp hφ_mem with ⟨hφ_inj, hφ_hom, hφ_bndry, hφ_fix⟩
    have h_agree_Rb : ∀ v ∈ R_base, φ v = g₀ v := by
      intro v hv
      have h := congr_fun hφ_rest v
      rwa [restrictRelMap_apply_of_mem hv] at h
    rw [mem_relIndCopyFunSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu v hv h_eq
      exact hφ_inj u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 h_eq
    · intro u hu v hv hadj
      exact hφ_hom u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 hadj
    · intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨hu_R, hu_not_Rb⟩
      have hu_b := hφ_bndry u hu_R
      rw [boundaryCandSet, mem_filter] at hu_b ⊢
      rcases hu_b with ⟨_, hu_not_im, hu_adj⟩
      refine ⟨mem_univ (φ u), ?_, ?_⟩
      · intro h_im
        rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
        have hv_not : v ∉ S_active \ R_base := (Finset.mem_sdiff.mp hv_sdiff).2
        by_cases hv_Rb : v ∈ R_base
        · rw [← h_agree_Rb v hv_Rb] at hv_eq
          have h_eq : v = u := hφ_inj v (hR_base hv_Rb) u hu_R hv_eq
          exact hu_not_Rb (h_eq ▸ hv_Rb)
        · have hv_not_S : v ∉ S_active := fun hv_S => hv_not (Finset.mem_sdiff.mpr ⟨hv_S, hv_Rb⟩)
          rw [hg₀_fix v hv_Rb] at hv_eq
          exact hu_not_im (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨mem_univ v, hv_not_S⟩, hv_eq⟩)
      · intro b hb
        rcases Finset.mem_sdiff.mp hb with ⟨hb_N, hb_not⟩
        by_cases hb_Rb : b ∈ R_base
        · rw [← h_agree_Rb b hb_Rb]
          exact hφ_hom u hu_R b (hR_base hb_Rb) ((G.mem_neighborFinset u b).mp hb_N)
        · have hb_not_S : b ∉ S_active := fun hb_S => hb_not (Finset.mem_sdiff.mpr ⟨hb_S, hb_Rb⟩)
          rw [hg₀_fix b hb_Rb]
          exact hu_adj b (Finset.mem_sdiff.mpr ⟨hb_N, hb_not_S⟩)
    · intro v hv
      by_cases hv_Rb : v ∈ R_base
      · exact h_agree_Rb v hv_Rb
      · have hv_not_R : v ∉ R := fun hv_R => hv (Finset.mem_sdiff.mpr ⟨hv_R, hv_Rb⟩)
        rw [hφ_fix v hv_not_R, hg₀_fix v hv_Rb]
  · intro φ hφ_mem
    rcases mem_relIndCopyFunSet_iff.mp hφ_mem with ⟨hφ_inj, hφ_hom, hφ_bndry, hφ_fix⟩
    have h_agree_Rb : ∀ v ∈ R_base, φ v = g₀ v := by
      intro v hv
      exact hφ_fix v (fun h => (Finset.mem_sdiff.mp h).2 hv)
    rw [mem_filter]
    refine ⟨?_, ?_⟩
    · rw [mem_relIndCopyFunSet_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u hu_R v hv_R h_eq
        by_cases hu_Rb : u ∈ R_base
        · by_cases hv_Rb : v ∈ R_base
          · rw [h_agree_Rb u hu_Rb, h_agree_Rb v hv_Rb] at h_eq
            exact hg₀_inj u hu_Rb v hv_Rb h_eq
          · have hv_sdiff : v ∈ R \ R_base := Finset.mem_sdiff.mpr ⟨hv_R, hv_Rb⟩
            have hv_b := hφ_bndry v hv_sdiff
            rw [boundaryCandSet, mem_filter] at hv_b
            exfalso
            apply hv_b.2.1
            rw [← h_eq, h_agree_Rb u hu_Rb]
            exact mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨mem_univ u,
              fun h => (Finset.mem_sdiff.mp h).2 hu_Rb⟩, rfl⟩
        · by_cases hv_Rb : v ∈ R_base
          · have hu_sdiff : u ∈ R \ R_base := Finset.mem_sdiff.mpr ⟨hu_R, hu_Rb⟩
            have hu_b := hφ_bndry u hu_sdiff
            rw [boundaryCandSet, mem_filter] at hu_b
            exfalso
            apply hu_b.2.1
            rw [h_eq, h_agree_Rb v hv_Rb]
            exact mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨mem_univ v,
              fun h => (Finset.mem_sdiff.mp h).2 hv_Rb⟩, rfl⟩
          · exact hφ_inj u (Finset.mem_sdiff.mpr ⟨hu_R, hu_Rb⟩)
              v (Finset.mem_sdiff.mpr ⟨hv_R, hv_Rb⟩) h_eq
      · intro u hu v hv hadj
        by_cases hu_Rb : u ∈ R_base
        · by_cases hv_Rb : v ∈ R_base
          · rw [h_agree_Rb u hu_Rb, h_agree_Rb v hv_Rb]
            exact hg₀_hom u hu_Rb v hv_Rb hadj
          · have hv_sdiff : v ∈ R \ R_base := Finset.mem_sdiff.mpr ⟨hv, hv_Rb⟩
            have hv_b := hφ_bndry v hv_sdiff
            rw [boundaryCandSet, mem_filter] at hv_b
            rw [h_agree_Rb u hu_Rb]
            exact (hv_b.2.2 u (Finset.mem_sdiff.mpr
              ⟨(G.mem_neighborFinset v u).mpr hadj.symm,
                fun h => (Finset.mem_sdiff.mp h).2 hu_Rb⟩)).symm
        · by_cases hv_Rb : v ∈ R_base
          · have hu_sdiff : u ∈ R \ R_base := Finset.mem_sdiff.mpr ⟨hu, hu_Rb⟩
            have hu_b := hφ_bndry u hu_sdiff
            rw [boundaryCandSet, mem_filter] at hu_b
            rw [h_agree_Rb v hv_Rb]
            exact hu_b.2.2 v (Finset.mem_sdiff.mpr
              ⟨(G.mem_neighborFinset u v).mpr hadj,
                fun h => (Finset.mem_sdiff.mp h).2 hv_Rb⟩)
          · exact hφ_hom u (Finset.mem_sdiff.mpr ⟨hu, hu_Rb⟩)
              v (Finset.mem_sdiff.mpr ⟨hv, hv_Rb⟩) hadj
      · intro u hu
        by_cases hu_Rb : u ∈ R_base
        · rw [h_agree_Rb u hu_Rb]
          exact hg₀_bndry u hu_Rb
        · have hu_sdiff : u ∈ R \ R_base := Finset.mem_sdiff.mpr ⟨hu, hu_Rb⟩
          have hu_b := hφ_bndry u hu_sdiff
          rw [boundaryCandSet, mem_filter] at hu_b ⊢
          rcases hu_b with ⟨_, hu_not_im, hu_adj⟩
          refine ⟨mem_univ (φ u), ?_, ?_⟩
          · intro h_im
            rcases mem_image.mp h_im with ⟨v, hv_sdiff, hv_eq⟩
            have hv_not_S : v ∉ S_active := (Finset.mem_sdiff.mp hv_sdiff).2
            have hv_not_Rb : v ∉ R_base := fun h => hv_not_S (hR_sub (hR_base h))
            rw [← hg₀_fix v hv_not_Rb] at hv_eq
            exact hu_not_im (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨mem_univ v,
              fun h => hv_not_S (Finset.mem_sdiff.mp h).1⟩, hv_eq⟩)
          · intro b hb
            rcases Finset.mem_sdiff.mp hb with ⟨hb_N, hb_not_S⟩
            have hb_not_Rb : b ∉ R_base := fun h => hb_not_S (hR_sub (hR_base h))
            rw [← hg₀_fix b hb_not_Rb]
            exact hu_adj b (Finset.mem_sdiff.mpr ⟨hb_N,
              fun h => hb_not_S (Finset.mem_sdiff.mp h).1⟩)
      · intro v hv
        have hv_not_Rb : v ∉ R_base := fun h => hv (hR_base h)
        have hv_not_sdiff : v ∉ R \ R_base := fun h => hv (Finset.mem_sdiff.mp h).1
        rw [hφ_fix v hv_not_sdiff, hg₀_fix v hv_not_Rb]
    · funext v
      by_cases hv_Rb : v ∈ R_base
      · rw [restrictRelMap_apply_of_mem hv_Rb, h_agree_Rb v hv_Rb]
      · rw [restrictRelMap_apply_of_notMem hv_Rb, hg₀_fix v hv_Rb]

/-- **Exact Tower Decomposition Formula for `relIndCopyFunSet`**:
For any `R_base ⊆ R ⊆ S_active`,
`#(relIndCopyFunSet G H S_active ψ R) =
  ∑ g₀ ∈ relIndCopyFunSet G H S_active ψ R_base,
    #(relIndCopyFunSet G H (S_active \ R_base) g₀ (R \ R_base))`. -/
lemma card_relIndCopyFunSet_eq_sum_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    (ψ : V → W) :
    #(relIndCopyFunSet G H S_active ψ R) =
      ∑ g₀ ∈ relIndCopyFunSet G H S_active ψ R_base,
        #(relIndCopyFunSet G H (S_active \ R_base) g₀ (R \ R_base)) := by
  let I := relIndCopyFunSet G H S_active ψ R
  let B := relIndCopyFunSet G H S_active ψ R_base
  have h_maps : ∀ φ ∈ I, restrictRelMap R_base ψ φ ∈ B :=
    fun φ hφ => restrictRelMap_mem_relIndCopyFunSet hR_base hφ
  rw [card_eq_sum_card_fiberwise h_maps]
  apply sum_congr rfl
  intro g₀ hg₀
  rw [filter_restrictRelMap_eq_relIndCopyFunSet_sdiff hR_base hR_sub hg₀]

/-- **Tower Upper Bound for `relIndCopyFunSet`**:
If `R_base ⊆ R ⊆ S_active` and every fiber `relIndCopyFunSet G H (S_active \ R_base) g₀ (R \ R_base)`
has cardinality at most `M`, then
`#(relIndCopyFunSet G H S_active ψ R) ≤ #(relIndCopyFunSet G H S_active ψ R_base) * M`. -/
lemma card_relIndCopyFunSet_le_mul_of_forall_sdiff_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    {ψ : V → W} {M : ℕ}
    (hM : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ R_base,
      #(relIndCopyFunSet G H (S_active \ R_base) g₀ (R \ R_base)) ≤ M) :
    #(relIndCopyFunSet G H S_active ψ R) ≤
      #(relIndCopyFunSet G H S_active ψ R_base) * M := by
  rw [card_relIndCopyFunSet_eq_sum_sdiff hR_base hR_sub ψ]
  calc ∑ g₀ ∈ relIndCopyFunSet G H S_active ψ R_base,
        #(relIndCopyFunSet G H (S_active \ R_base) g₀ (R \ R_base))
    _ ≤ ∑ _g₀ ∈ relIndCopyFunSet G H S_active ψ R_base, M := sum_le_sum hM
    _ = #(relIndCopyFunSet G H S_active ψ R_base) * M := by rw [sum_const, smul_eq_mul]

/-- **Tower Lower Bound for `relIndCopyFunSet`**:
If `R_base ⊆ R ⊆ S_active` and every fiber `relIndCopyFunSet G H (S_active \ R_base) g₀ (R \ R_base)`
has cardinality at least `L`, then
`#(relIndCopyFunSet G H S_active ψ R_base) * L ≤ #(relIndCopyFunSet G H S_active ψ R)`. -/
lemma mul_le_card_relIndCopyFunSet_of_forall_le_sdiff
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    {ψ : V → W} {L : ℕ}
    (hL : ∀ g₀ ∈ relIndCopyFunSet G H S_active ψ R_base,
      L ≤ #(relIndCopyFunSet G H (S_active \ R_base) g₀ (R \ R_base))) :
    #(relIndCopyFunSet G H S_active ψ R_base) * L ≤
      #(relIndCopyFunSet G H S_active ψ R) := by
  rw [card_relIndCopyFunSet_eq_sum_sdiff hR_base hR_sub ψ]
  calc #(relIndCopyFunSet G H S_active ψ R_base) * L
    _ = ∑ _g₀ ∈ relIndCopyFunSet G H S_active ψ R_base, L := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ g₀ ∈ relIndCopyFunSet G H S_active ψ R_base,
          #(relIndCopyFunSet G H (S_active \ R_base) g₀ (R \ R_base)) := sum_le_sum hL

/-- **Restriction Image Bound (`#(I.image (resMap R₁)) ≤ #(relIndCopyFunSet ... (R ∩ R₁))`)**:
For any `I ⊆ relIndCopyFunSet G H S_active ψ R` and any `R₁ : Finset V`,
`#(I.image (resMap R₁)) ≤ #(relIndCopyFunSet G H S_active ψ (R ∩ R₁))`. -/
lemma card_image_resMap_le_card_relIndCopyFunSet_inter
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₁ : Finset V}
    {ψ : V → W} {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ R) :
    #(I.image (resMap R₁)) ≤ #(relIndCopyFunSet G H S_active ψ (R ∩ R₁)) := by
  have h_eq_card : #(I.image (resMap R₁)) = #(I.image (restrictRelMap (R ∩ R₁) ψ)) := by
    apply card_nbij'
      (fun σ => fun v => if v ∈ R ∩ R₁ then (σ v).getD (ψ v) else ψ v)
      (fun g => resMap R₁ g)
    · intro σ hσ
      rcases mem_image.mp hσ with ⟨φ, hφ_I, rfl⟩
      have h_eq : (fun v => if v ∈ R ∩ R₁ then (resMap R₁ φ v).getD (ψ v) else ψ v) =
          restrictRelMap (R ∩ R₁) ψ φ := by
        funext v
        by_cases hv : v ∈ R ∩ R₁
        · have hv_R₁ : v ∈ R₁ := (mem_inter.mp hv).2
          simp [resMap, restrictRelMap, hv, hv_R₁]
        · simp [restrictRelMap, hv]
      rw [mem_coe]
      dsimp only
      rw [h_eq]
      exact mem_image_of_mem _ hφ_I
    · intro g hg
      rcases mem_image.mp hg with ⟨φ, hφ_I, rfl⟩
      have hφ_fix := (mem_relIndCopyFunSet_iff.mp (hI hφ_I)).2.2.2
      have h_eq : resMap R₁ (restrictRelMap (R ∩ R₁) ψ φ) = resMap R₁ φ := by
        rw [resMap_eq_iff]
        intro v hv_R₁
        by_cases hv_R : v ∈ R
        · exact restrictRelMap_apply_of_mem (mem_inter.mpr ⟨hv_R, hv_R₁⟩)
        · rw [restrictRelMap_apply_of_notMem (fun h => hv_R (mem_inter.mp h).1), hφ_fix v hv_R]
      rw [mem_coe]
      dsimp only
      rw [h_eq]
      exact mem_image_of_mem _ hφ_I
    · intro σ hσ
      rcases mem_image.mp hσ with ⟨φ, hφ_I, rfl⟩
      have hφ_fix := (mem_relIndCopyFunSet_iff.mp (hI hφ_I)).2.2.2
      funext v
      by_cases hv_R₁ : v ∈ R₁
      · by_cases hv_R : v ∈ R
        · have hv : v ∈ R ∩ R₁ := mem_inter.mpr ⟨hv_R, hv_R₁⟩
          simp [resMap, hv_R₁, hv]
        · have hv : v ∉ R ∩ R₁ := fun h => hv_R (mem_inter.mp h).1
          simp [resMap, hv_R₁, hv, hφ_fix v hv_R]
      · simp [resMap, hv_R₁]
    · intro g hg
      rcases mem_image.mp hg with ⟨φ, hφ_I, rfl⟩
      funext v
      by_cases hv : v ∈ R ∩ R₁
      · have hv_R₁ : v ∈ R₁ := (mem_inter.mp hv).2
        simp [resMap, restrictRelMap, hv, hv_R₁]
      · simp [restrictRelMap, hv]
  rw [h_eq_card]
  apply card_le_card
  intro g hg
  rcases mem_image.mp hg with ⟨φ, hφ_I, rfl⟩
  exact restrictRelMap_mem_relIndCopyFunSet inter_subset_left (hI hφ_I)

/-- **Relative Maximal Proper Ample Kernel Theorem over Any Base `R₀`**:
If `I ⊆ relIndCopyFunSet G H S_active ψ R` and
`#(relIndCopyFunSet G H S_active ψ (R ∩ R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V < #I`,
then there exists `R₁ : Finset V` with `R₀ ⊆ R₁`, `univ \ R ⊆ R₁`, and `R₁ ⊂ univ` such that `R₁`
is a maximal proper `k`-ample set for `I`. -/
lemma exists_maximal_proper_ampleSet_of_card_relIndCopyFunSet_inter_mul_lt
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R₀ : Finset V} {ψ : V → W}
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ R)
    (k : ℕ)
    (h_gt : #(relIndCopyFunSet G H S_active ψ (R ∩ R₀)) *
      (Fintype.card V * k + 1) ^ Fintype.card V < #I) :
    ∃ R₁ : Finset V, R₀ ⊆ R₁ ∧ univ \ R ⊆ R₁ ∧ R₁ ⊂ univ ∧
      (∃ φ₀ ∈ I, resMap R₁ φ₀ ∈ ampleSet I k R₁) ∧
      (∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R') := by
  let R₀' := R₀ ∪ (univ \ R)
  have h_inter_eq : R ∩ R₀' = R ∩ R₀ := by
    ext v
    simp only [R₀', mem_inter, mem_union, Finset.mem_sdiff, mem_univ, true_and]
    tauto
  have h_im_le : #(I.image (resMap R₀')) ≤ #(relIndCopyFunSet G H S_active ψ (R ∩ R₀)) := by
    rw [← h_inter_eq]
    exact card_image_resMap_le_card_relIndCopyFunSet_inter hI
  have h_gt' : #(I.image (resMap R₀')) * (Fintype.card V * k + 1) ^ Fintype.card V < #I :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ h_im_le) h_gt
  rcases exists_maximal_proper_ampleSet_of_card_gt k R₀' h_gt' with
    ⟨R₁, hR₀'_R₁, hR₁_ssub, h_amp, h_max⟩
  exact ⟨R₁, Subset.trans subset_union_left hR₀'_R₁,
    Subset.trans subset_union_right hR₀'_R₁, hR₁_ssub, h_amp, h_max⟩

/-- **Relative Maximal Proper Ample Kernel Theorem over a Sub-Domain `R_base ⊆ R`**:
If `R_base ⊆ R`, `I ⊆ relIndCopyFunSet G H S_active ψ R`, and
`#(relIndCopyFunSet G H S_active ψ R_base) * (Fintype.card V * k + 1) ^ Fintype.card V < #I`,
then there exists `R₁ : Finset V` with `R_base ⊆ R₁`, `univ \ R ⊆ R₁`, and `R₁ ⊂ univ` such that
`R₁` is a maximal proper `k`-ample set for `I`. -/
lemma exists_maximal_proper_ampleSet_of_card_relIndCopyFunSet_mul_lt
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_base : R_base ⊆ R) {ψ : V → W}
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ R)
    (k : ℕ)
    (h_gt : #(relIndCopyFunSet G H S_active ψ R_base) *
      (Fintype.card V * k + 1) ^ Fintype.card V < #I) :
    ∃ R₁ : Finset V, R_base ⊆ R₁ ∧ univ \ R ⊆ R₁ ∧ R₁ ⊂ univ ∧
      (∃ φ₀ ∈ I, resMap R₁ φ₀ ∈ ampleSet I k R₁) ∧
      (∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R') := by
  rw [← inter_eq_right.mpr hR_base] at h_gt
  exact exists_maximal_proper_ampleSet_of_card_relIndCopyFunSet_inter_mul_lt hI k h_gt

/-- **Exact Identity Between Shifted `boundaryCandSet` and `relIndCandSet`**:
For any `R ⊆ S_active`, `R_base ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, and `u : V`,
`boundaryCandSet G H (S_active \ R_base) g₀ u = relIndCandSet G H S_active ψ R_base u g₀`. -/
lemma boundaryCandSet_sdiff_eq_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R) (u : V) :
    boundaryCandSet G H (S_active \ R_base) g₀ u =
      relIndCandSet G H S_active ψ R_base u g₀ := by
  have hg₀_fix := (mem_relIndCopyFunSet_iff.mp hg₀).2.2.2
  ext x
  simp only [relIndCandSet, boundaryCandSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hx_not_im, hx_adj⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_sdiff, rfl⟩
      have hv_not_S : v ∉ S_active := (Finset.mem_sdiff.mp hv_sdiff).2
      have hv_not_R : v ∉ R := fun h => hv_not_S (hR_sub h)
      rw [← hg₀_fix v hv_not_R] at hx_not_im
      exact hx_not_im (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨mem_univ v,
        fun h => hv_not_S (Finset.mem_sdiff.mp h).1⟩, rfl⟩)
    · intro b hb
      rcases Finset.mem_sdiff.mp hb with ⟨hb_N, hb_not_S⟩
      have hb_not_R : b ∉ R := fun h => hb_not_S (hR_sub h)
      rw [← hg₀_fix b hb_not_R]
      exact hx_adj b (Finset.mem_sdiff.mpr ⟨hb_N, fun h => hb_not_S (Finset.mem_sdiff.mp h).1⟩)
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_Rb, rfl⟩
      exact hx_not_im (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨mem_univ v,
        fun h => (Finset.mem_sdiff.mp h).2 hv_Rb⟩, rfl⟩)
    · intro z hz
      rcases mem_inter.mp hz with ⟨hz_N, hz_Rb⟩
      exact hx_adj z (Finset.mem_sdiff.mpr ⟨hz_N, fun h => (Finset.mem_sdiff.mp h).2 hz_Rb⟩)
  · rintro ⟨⟨hx_not_out, hx_adj_out⟩, hx_not_Rb, hx_adj_Rb⟩
    refine ⟨?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_sdiff, rfl⟩
      have hv_not : v ∉ S_active \ R_base := (Finset.mem_sdiff.mp hv_sdiff).2
      by_cases hv_S : v ∈ S_active
      · have hv_Rb : v ∈ R_base := by
          by_contra h
          exact hv_not (Finset.mem_sdiff.mpr ⟨hv_S, h⟩)
        exact hx_not_Rb (mem_image_of_mem g₀ hv_Rb)
      · have hv_not_R : v ∉ R := fun h => hv_S (hR_sub h)
        rw [hg₀_fix v hv_not_R] at hx_not_out
        exact hx_not_out (mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨mem_univ v, hv_S⟩, rfl⟩)
    · intro b hb
      rcases Finset.mem_sdiff.mp hb with ⟨hb_N, hb_not⟩
      by_cases hb_S : b ∈ S_active
      · have hb_Rb : b ∈ R_base := by
          by_contra h
          exact hb_not (Finset.mem_sdiff.mpr ⟨hb_S, h⟩)
        exact hx_adj_Rb b (mem_inter.mpr ⟨hb_N, hb_Rb⟩)
      · have hb_not_R : b ∉ R := fun h => hb_S (hR_sub h)
        rw [hg₀_fix b hb_not_R]
        exact hx_adj_out b (Finset.mem_sdiff.mpr ⟨hb_N, hb_S⟩)

/-- **Exact Identity Between Shifted `relIndCandSet` and Union `relIndCandSet`**:
If `R ⊆ S_active`, `R_base ⊆ S_active`, `g₀ ∈ relIndCopyFunSet G H S_active ψ R`, and `φ : V → W`
agrees with `g₀` on `R_base` (`∀ v ∈ R_base, φ v = g₀ v`), then for every `R' : Finset V` and `u : V`,
`relIndCandSet G H (S_active \ R_base) g₀ R' u φ =
  relIndCandSet G H S_active ψ (R_base ∪ R') u φ`. -/
lemma relIndCandSet_sdiff_eq_relIndCandSet_union
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} (hR_sub : R ⊆ S_active)
    {ψ g₀ φ : V → W} (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    (h_agree : ∀ v ∈ R_base, φ v = g₀ v) (R' : Finset V) (u : V) :
    relIndCandSet G H (S_active \ R_base) g₀ R' u φ =
      relIndCandSet G H S_active ψ (R_base ∪ R') u φ := by
  ext x
  simp only [relIndCandSet, mem_filter, mem_univ, true_and,
    boundaryCandSet_sdiff_eq_relIndCandSet hR_sub hg₀ u]
  constructor
  · rintro ⟨⟨hx_bndry, hx_not_Rb, hx_adj_Rb⟩, hx_not_R', hx_adj_R'⟩
    refine ⟨hx_bndry, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_un, rfl⟩
      rcases mem_union.mp hv_un with hv_Rb | hv_R'
      · rw [h_agree v hv_Rb] at hx_not_Rb
        exact hx_not_Rb (mem_image_of_mem g₀ hv_Rb)
      · exact hx_not_R' (mem_image_of_mem φ hv_R')
    · intro z hz
      rcases mem_inter.mp hz with ⟨hz_N, hz_un⟩
      rcases mem_union.mp hz_un with hz_Rb | hz_R'
      · rw [h_agree z hz_Rb]
        exact hx_adj_Rb z (mem_inter.mpr ⟨hz_N, hz_Rb⟩)
      · exact hx_adj_R' z (mem_inter.mpr ⟨hz_N, hz_R'⟩)
  · rintro ⟨hx_bndry, hx_not_un, hx_adj_un⟩
    refine ⟨⟨hx_bndry, ?_, ?_⟩, ?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_Rb, rfl⟩
      rw [← h_agree v hv_Rb] at hx_not_un
      exact hx_not_un (mem_image_of_mem φ (mem_union_left _ hv_Rb))
    · intro z hz
      rcases mem_inter.mp hz with ⟨hz_N, hz_Rb⟩
      rw [← h_agree z hz_Rb]
      exact hx_adj_un z (mem_inter.mpr ⟨hz_N, mem_union_left _ hz_Rb⟩)
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, hv_R', rfl⟩
      exact hx_not_un (mem_image_of_mem φ (mem_union_right _ hv_R'))
    · intro z hz
      rcases mem_inter.mp hz with ⟨hz_N, hz_R'⟩
      exact hx_adj_un z (mem_inter.mpr ⟨hz_N, mem_union_right _ hz_R'⟩)

/-- **Universal Full-Complement Obstruction (`relIndCopyFunSet (S_active \ R_base) (S_active \ R_base) = ∅`)**:
If `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀ ∈ S_active`, `R_base ⊆ R`, `R ⊆ S_active`, and
`g₀ ∈ relIndCopyFunSet G H S_active ψ R`, then
`relIndCopyFunSet G H (S_active \ R_base) g₀ (S_active \ R_base) = ∅` (even if `u₀ ∈ R_base`). -/
lemma relIndCopyFunSet_sdiff_self_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ g₀ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R R_base : Finset V} (hu₀ : u₀ ∈ S_active)
    (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R) :
    relIndCopyFunSet G H (S_active \ R_base) g₀ (S_active \ R_base) = ∅ := by
  have hg₀_Rb : restrictRelMap R_base ψ g₀ ∈ relIndCopyFunSet G H S_active ψ R_base :=
    restrictRelMap_mem_relIndCopyFunSet hR_base hg₀
  have hg₀_fix := (mem_relIndCopyFunSet_iff.mp hg₀).2.2.2
  have h_eq_set : relIndCopyFunSet G H (S_active \ R_base) g₀ (S_active \ R_base) =
      relIndCopyFunSet G H (S_active \ R_base) (restrictRelMap R_base ψ g₀) (S_active \ R_base) := by
    ext φ
    simp only [mem_relIndCopyFunSet_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
    · refine forall₂_congr fun u _ => ?_
      rw [boundaryCandSet_sdiff_eq_relIndCandSet hR_sub hg₀ u,
        boundaryCandSet_sdiff_eq_relIndCandSet (Subset.trans hR_base hR_sub) hg₀_Rb u]
      have h_im_eq : R_base.image g₀ = R_base.image (restrictRelMap R_base ψ g₀) :=
        image_congr fun v hv => (restrictRelMap_apply_of_mem hv).symm
      simp only [relIndCandSet, mem_filter, h_im_eq]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun z hz => ?_
      rw [restrictRelMap_apply_of_mem (mem_inter.mp hz).2]
    · refine forall_congr' fun v => imp_congr_right fun hv_not => ?_
      by_cases hv_Rb : v ∈ R_base
      · rw [restrictRelMap_apply_of_mem hv_Rb]
      · have hv_not_S : v ∉ S_active := fun hv_S => hv_not (Finset.mem_sdiff.mpr ⟨hv_S, hv_Rb⟩)
        have hv_not_R : v ∉ R := fun hv_R => hv_not_S (hR_sub hv_R)
        rw [restrictRelMap_apply_of_notMem hv_Rb, hg₀_fix v hv_not_R]
  rw [h_eq_set, ← filter_restrictRelMap_eq_relIndCopyFunSet_sdiff
    (Subset.trans hR_base hR_sub) Subset.rfl hg₀_Rb]
  have h_self_empty : relIndCopyFunSet G H S_active ψ S_active = ∅ :=
    card_eq_zero.mp (card_relIndCopyFunSet_self_eq_zero hH_free hψ hu₀)
  rw [h_self_empty, filter_empty]

/-- **Universal Gluing Obstruction for `relIndCandSet` over Any `R_base ⊆ R ⊆ S_active`**:
If `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀ ∈ S_active`, `R_base ⊆ R`, `R ⊆ S_active`, and
`g₀ ∈ relIndCopyFunSet G H S_active ψ R`, then no map `g : V → W` can simultaneously be injective
on `S_active \ R_base`, map every `a ∈ S_active \ R_base` into `relIndCandSet G H S_active ψ R_base a g₀`,
and preserve adjacency on `G[S_active \ R_base]`. -/
lemma not_exists_hom_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ g₀ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R R_base : Finset V} (hu₀ : u₀ ∈ S_active)
    (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    (g : V → W)
    (hg_inj : ∀ a ∈ S_active \ R_base, ∀ b ∈ S_active \ R_base, g a = g b → a = b)
    (hg_cand : ∀ a ∈ S_active \ R_base, g a ∈ relIndCandSet G H S_active ψ R_base a g₀)
    (hg_hom : ∀ a ∈ S_active \ R_base, ∀ b ∈ S_active \ R_base, G.Adj a b → H.Adj (g a) (g b)) :
    False := by
  let φ : V → W := fun v => if v ∈ S_active \ R_base then g v else g₀ v
  have hφ_mem : φ ∈ relIndCopyFunSet G H (S_active \ R_base) g₀ (S_active \ R_base) := by
    rw [mem_relIndCopyFunSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb h_eq
      dsimp only [φ] at h_eq
      rw [if_pos ha, if_pos hb] at h_eq
      exact hg_inj a ha b hb h_eq
    · intro a ha b hb hadj
      dsimp only [φ]
      rw [if_pos ha, if_pos hb]
      exact hg_hom a ha b hb hadj
    · intro a ha
      dsimp only [φ]
      rw [if_pos ha, boundaryCandSet_sdiff_eq_relIndCandSet hR_sub hg₀ a]
      exact hg_cand a ha
    · intro v hv
      dsimp only [φ]
      exact if_neg hv
  rw [relIndCopyFunSet_sdiff_self_eq_empty hH_free hψ hu₀ hR_base hR_sub hg₀] at hφ_mem
  exact notMem_empty φ hφ_mem

/-- **Universal Empty Bipartite Graph Between Closing Candidate Sets (`S_active \ R_base = {w₀, z₀}`)**:
Under the hypotheses of `not_exists_hom_relIndCandSet`, if `S_active \ R_base = {w₀, z₀}` and
`G.Adj w₀ z₀`, then for every `x ∈ relIndCandSet G H S_active ψ R_base w₀ g₀` and every
`y ∈ relIndCandSet G H S_active ψ R_base z₀ g₀`, `¬ H.Adj x y`. -/
lemma not_adj_relIndCandSet_of_sdiff_eq_pair
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₀ z₀ : V} {ψ g₀ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R R_base : Finset V} (hu₀ : u₀ ∈ S_active)
    (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    (h_pair : S_active \ R_base = {w₀, z₀}) (hadj_wz : G.Adj w₀ z₀)
    {x y : W}
    (hx : x ∈ relIndCandSet G H S_active ψ R_base w₀ g₀)
    (hy : y ∈ relIndCandSet G H S_active ψ R_base z₀ g₀) :
    ¬ H.Adj x y := by
  intro hadj_xy
  have hne_wz : w₀ ≠ z₀ := G.ne_of_adj hadj_wz
  have hne_xy : x ≠ y := H.ne_of_adj hadj_xy
  let g : V → W := fun v => if v = w₀ then x else y
  apply not_exists_hom_relIndCandSet hH_free hψ hu₀ hR_base hR_sub hg₀ g
  · intro a ha b hb h_eq
    rw [h_pair] at ha hb
    rcases mem_insert.mp ha with rfl | ha_z₀ <;> rcases mem_insert.mp hb with rfl | hb_z₀
    · rfl
    · rw [mem_singleton.mp hb_z₀] at h_eq ⊢
      dsimp only [g] at h_eq
      rw [if_pos rfl, if_neg hne_wz.symm] at h_eq
      exact (hne_xy h_eq).elim
    · rw [mem_singleton.mp ha_z₀] at h_eq ⊢
      dsimp only [g] at h_eq
      rw [if_neg hne_wz.symm, if_pos rfl] at h_eq
      exact (hne_xy h_eq.symm).elim
    · rw [mem_singleton.mp ha_z₀, mem_singleton.mp hb_z₀]
  · intro a ha
    rw [h_pair] at ha
    rcases mem_insert.mp ha with rfl | ha_z₀
    · dsimp only [g]
      rw [if_pos rfl]
      exact hx
    · rw [mem_singleton.mp ha_z₀]
      dsimp only [g]
      rw [if_neg hne_wz.symm]
      exact hy
  · intro a ha b hb hadj_ab
    rw [h_pair] at ha hb
    rcases mem_insert.mp ha with rfl | ha_z₀ <;> rcases mem_insert.mp hb with rfl | hb_z₀
    · exact (G.ne_of_adj hadj_ab rfl).elim
    · rw [mem_singleton.mp hb_z₀]
      dsimp only [g]
      rw [if_pos rfl, if_neg hne_wz.symm]
      exact hadj_xy
    · rw [mem_singleton.mp ha_z₀]
      dsimp only [g]
      rw [if_neg hne_wz.symm, if_pos rfl]
      exact hadj_xy.symm
    · rw [mem_singleton.mp ha_z₀, mem_singleton.mp hb_z₀] at hadj_ab
      exact (G.ne_of_adj hadj_ab rfl).elim

/-- **Rooted Embedding Full-Space Obstruction (`relIndCopyFunSet (univ.erase u₀) (fun _ => x₁) (univ.erase u₀) = ∅`)**:
In any `G`-free graph `H`, for every `u₀ : V` and every `x₁ : W`,
`relIndCopyFunSet G H (univ.erase u₀) (fun _ => x₁) (univ.erase u₀) = ∅`. -/
lemma relIndCopyFunSet_erase_const_self_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    (u₀ : V) (x₁ : W) :
    relIndCopyFunSet G H (univ.erase u₀) (fun _ => x₁) (univ.erase u₀) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro φ hφ
  rcases mem_relIndCopyFunSet_iff.mp hφ with ⟨hφ_inj, hφ_hom, hφ_bndry, hφ_fix⟩
  have hφ_u₀ : φ u₀ = x₁ := hφ_fix u₀ (notMem_erase u₀ univ)
  have hφ_ne_x₁ : ∀ u ∈ univ.erase u₀, φ u ≠ x₁ := by
    intro u hu h_eq
    have hb := (mem_filter.mp (hφ_bndry u hu)).2.1
    apply hb
    rw [h_eq]
    exact mem_image.mpr ⟨u₀, Finset.mem_sdiff.mpr ⟨mem_univ u₀, notMem_erase u₀ univ⟩, rfl⟩
  have h_inj_all : Function.Injective φ := by
    intro a b hab
    by_cases ha : a = u₀ <;> by_cases hb : b = u₀
    · rw [ha, hb]
    · subst ha
      exact (hφ_ne_x₁ b (mem_erase.mpr ⟨hb, mem_univ b⟩) (hab.symm.trans hφ_u₀)).elim
    · subst hb
      exact (hφ_ne_x₁ a (mem_erase.mpr ⟨ha, mem_univ a⟩) (hab.trans hφ_u₀)).elim
    · exact hφ_inj a (mem_erase.mpr ⟨ha, mem_univ a⟩) b (mem_erase.mpr ⟨hb, mem_univ b⟩) hab
  have h_hom_all : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab
    by_cases ha : a = u₀ <;> by_cases hb : b = u₀
    · subst ha hb
      exact (G.ne_of_adj hab rfl).elim
    · subst ha
      have hb_er : b ∈ univ.erase a := mem_erase.mpr ⟨hb, mem_univ b⟩
      have hb_bndry := (mem_filter.mp (hφ_bndry b hb_er)).2.2
      rw [hφ_u₀]
      exact (hb_bndry a (Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset b a).mpr hab.symm, notMem_erase a univ⟩)).symm
    · subst hb
      have ha_er : a ∈ univ.erase b := mem_erase.mpr ⟨ha, mem_univ a⟩
      have ha_bndry := (mem_filter.mp (hφ_bndry a ha_er)).2.2
      rw [hφ_u₀]
      exact ha_bndry b (Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset a b).mpr hab, notMem_erase b univ⟩)
    · exact hφ_hom a (mem_erase.mpr ⟨ha, mem_univ a⟩) b (mem_erase.mpr ⟨hb, mem_univ b⟩) hab
  exact hH_free ⟨⟨⟨φ, @h_hom_all⟩, h_inj_all⟩⟩

/-- **Rooted Boundary Candidate Set for Neighbors of `u₀`**:
If `G.Adj u₀ u`, then `boundaryCandSet G H (univ.erase u₀) (fun _ => x₁) u = H.neighborFinset x₁`. -/
lemma boundaryCandSet_erase_const_of_adj
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ u : V} (hadj : G.Adj u₀ u) (x₁ : W) :
    boundaryCandSet G H (univ.erase u₀) (fun _ => x₁) u = H.neighborFinset x₁ := by
  ext y
  simp only [boundaryCandSet, mem_filter, mem_univ, true_and, H.mem_neighborFinset]
  constructor
  · rintro ⟨_, h_adj⟩
    exact (h_adj u₀ (Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset u u₀).mpr hadj.symm, notMem_erase u₀ univ⟩)).symm
  · intro hy
    refine ⟨?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, _, rfl⟩
      exact H.ne_of_adj hy rfl
    · intro b _
      exact hy.symm

/-- **Rooted Boundary Candidate Set for Non-Neighbors of `u₀`**:
If `¬ G.Adj u₀ u`, then `boundaryCandSet G H (univ.erase u₀) (fun _ => x₁) u = univ \ {x₁}`. -/
lemma boundaryCandSet_erase_const_of_not_adj
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ u : V} (hnadj : ¬ G.Adj u₀ u) (x₁ : W) :
    boundaryCandSet G H (univ.erase u₀) (fun _ => x₁) u = univ \ {x₁} := by
  ext y
  simp only [boundaryCandSet, mem_filter, Finset.mem_sdiff, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h_not_im, _⟩ rfl
    exact h_not_im (mem_image.mpr ⟨u₀, Finset.mem_sdiff.mpr ⟨mem_univ u₀, notMem_erase u₀ univ⟩, rfl⟩)
  · intro hy_ne
    refine ⟨?_, ?_⟩
    · intro h_im
      rcases mem_image.mp h_im with ⟨v, _, rfl⟩
      exact hy_ne rfl
    · intro b hb
      rcases hb with ⟨hb_N, hb_not_er⟩
      have hb_eq : b = u₀ := by
        by_contra h_ne
        exact hb_not_er (mem_erase.mpr ⟨h_ne, mem_univ b⟩)
      rw [hb_eq] at hb_N
      exact (hnadj ((G.mem_neighborFinset u u₀).mp hb_N).symm).elim

/-- **Universal Shifted Empty Closing-Candidate Theorem**:
If `G.Free H`, `ψ ∈ copyFunSet G u₀ H`, `u₀ ∈ S_active`, `R_base ⊆ R`, `R ⊆ S_active`,
`g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `w₁ ∈ S_active \ R_base`, and
`φ ∈ relIndCopyFunSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁)`, then
`relIndCandSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁) w₁ φ = ∅`. -/
lemma relIndCandSet_sdiff_erase_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₁ : V} {ψ g₀ φ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R R_base : Finset V} (hu₀ : u₀ ∈ S_active)
    (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    (hw₁ : w₁ ∈ S_active \ R_base)
    (hφ : φ ∈ relIndCopyFunSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁)) :
    relIndCandSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁) w₁ φ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hw₁_not_er : w₁ ∉ (S_active \ R_base).erase w₁ := notMem_erase w₁ _
  have h_upd := (update_mem_relIndCopyFunSet_insert_iff hw₁_not_er hφ x).mpr hx
  rw [insert_erase hw₁,
    relIndCopyFunSet_sdiff_self_eq_empty hH_free hψ hu₀ hR_base hR_sub hg₀] at h_upd
  exact notMem_empty _ h_upd

/-- **Universal Shifted Non-Neighbor Footprint Inclusion Theorem**:
Under the hypotheses of `relIndCandSet_sdiff_erase_eq_empty`, every
`x ∈ relIndCandSet G H S_active ψ R_base w₁ g₀` that is adjacent in `H` to `φ z` for all
`z ∈ G.neighborFinset w₁ ∩ ((S_active \ R_base).erase w₁)` belongs to
`(((S_active \ R_base).erase w₁) \ G.neighborFinset w₁).image φ`. -/
lemma mem_image_sdiff_of_mem_relIndCandSet_of_mem_relIndCopyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ w₁ : V} {ψ g₀ φ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H)
    {S_active R R_base : Finset V} (hu₀ : u₀ ∈ S_active)
    (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    (hw₁ : w₁ ∈ S_active \ R_base)
    (hφ : φ ∈ relIndCopyFunSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁))
    {x : W} (hx : x ∈ relIndCandSet G H S_active ψ R_base w₁ g₀)
    (hx_adj : ∀ z ∈ G.neighborFinset w₁ ∩ ((S_active \ R_base).erase w₁), H.Adj x (φ z)) :
    x ∈ (((S_active \ R_base).erase w₁) \ G.neighborFinset w₁).image φ := by
  have hx_bndry : x ∈ boundaryCandSet G H (S_active \ R_base) g₀ w₁ := by
    rw [boundaryCandSet_sdiff_eq_relIndCandSet hR_sub hg₀ w₁]
    exact hx
  have hx_im : x ∈ ((S_active \ R_base).erase w₁).image φ := by
    by_contra hx_not_im
    have hx_cand : x ∈ relIndCandSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁) w₁ φ := by
      rw [relIndCandSet, mem_filter]
      exact ⟨mem_univ x, hx_bndry, hx_not_im, hx_adj⟩
    rw [relIndCandSet_sdiff_erase_eq_empty hH_free hψ hu₀ hR_base hR_sub hg₀ hw₁ hφ] at hx_cand
    exact notMem_empty x hx_cand
  rcases mem_image.mp hx_im with ⟨v, hv_er, rfl⟩
  have hv_not_N : v ∉ G.neighborFinset w₁ := by
    intro hv_N
    exact H.ne_of_adj (hx_adj v (mem_inter.mpr ⟨hv_N, hv_er⟩)) rfl
  exact mem_image_of_mem φ (Finset.mem_sdiff.mpr ⟨hv_er, hv_not_N⟩)

/-- **Global Embedding Space Obstruction (`relIndCopyFunSet G H univ ψ univ = ∅`)**:
In any `G`-free graph `H`, for every `ψ : V → W`, `relIndCopyFunSet G H univ ψ univ = ∅`. -/
lemma relIndCopyFunSet_univ_self_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    (ψ : V → W) :
    relIndCopyFunSet G H univ ψ univ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro φ hφ
  rcases mem_relIndCopyFunSet_iff.mp hφ with ⟨hφ_inj, hφ_hom, _, _⟩
  have h_inj : Function.Injective φ :=
    fun a b hab => hφ_inj a (mem_univ a) b (mem_univ b) hab
  have h_hom : ∀ {a b : V}, G.Adj a b → H.Adj (φ a) (φ b) :=
    fun {a b} hab => hφ_hom a (mem_univ a) b (mem_univ b) hab
  exact hH_free ⟨⟨⟨φ, @h_hom⟩, h_inj⟩⟩

/-- **Tower-Hereditary Empty Full-Space Theorem (`relIndCopyFunSet S_active ψ S_active = ∅ → relIndCopyFunSet (S_active \ R_base) g₀ (S_active \ R_base) = ∅`)**:
If `relIndCopyFunSet G H S_active ψ S_active = ∅`, `R_base ⊆ R`, `R ⊆ S_active`, and
`g₀ ∈ relIndCopyFunSet G H S_active ψ R`, then
`relIndCopyFunSet G H (S_active \ R_base) g₀ (S_active \ R_base) = ∅`. -/
lemma relIndCopyFunSet_sdiff_self_eq_empty_of_self_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} {ψ g₀ : V → W}
    (h_empty : relIndCopyFunSet G H S_active ψ S_active = ∅)
    (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R) :
    relIndCopyFunSet G H (S_active \ R_base) g₀ (S_active \ R_base) = ∅ := by
  have hg₀_Rb : restrictRelMap R_base ψ g₀ ∈ relIndCopyFunSet G H S_active ψ R_base :=
    restrictRelMap_mem_relIndCopyFunSet hR_base hg₀
  have hg₀_fix := (mem_relIndCopyFunSet_iff.mp hg₀).2.2.2
  have h_eq_set : relIndCopyFunSet G H (S_active \ R_base) g₀ (S_active \ R_base) =
      relIndCopyFunSet G H (S_active \ R_base) (restrictRelMap R_base ψ g₀) (S_active \ R_base) := by
    ext φ
    simp only [mem_relIndCopyFunSet_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
    · refine forall₂_congr fun u _ => ?_
      rw [boundaryCandSet_sdiff_eq_relIndCandSet hR_sub hg₀ u,
        boundaryCandSet_sdiff_eq_relIndCandSet (Subset.trans hR_base hR_sub) hg₀_Rb u]
      have h_im_eq : R_base.image g₀ = R_base.image (restrictRelMap R_base ψ g₀) :=
        image_congr fun v hv => (restrictRelMap_apply_of_mem hv).symm
      simp only [relIndCandSet, mem_filter, h_im_eq]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun z hz => ?_
      rw [restrictRelMap_apply_of_mem (mem_inter.mp hz).2]
    · refine forall_congr' fun v => imp_congr_right fun hv_not => ?_
      by_cases hv_Rb : v ∈ R_base
      · rw [restrictRelMap_apply_of_mem hv_Rb]
      · have hv_not_S : v ∉ S_active := fun hv_S => hv_not (Finset.mem_sdiff.mpr ⟨hv_S, hv_Rb⟩)
        have hv_not_R : v ∉ R := fun hv_R => hv_not_S (hR_sub hv_R)
        rw [restrictRelMap_apply_of_notMem hv_Rb, hg₀_fix v hv_not_R]
  rw [h_eq_set, ← filter_restrictRelMap_eq_relIndCopyFunSet_sdiff
    (Subset.trans hR_base hR_sub) Subset.rfl hg₀_Rb, h_empty, filter_empty]

/-- **Tower-Hereditary Empty Closing-Candidate Theorem**:
If `relIndCopyFunSet G H S_active ψ S_active = ∅`, `R_base ⊆ R`, `R ⊆ S_active`,
`g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `w₁ ∈ S_active \ R_base`, and
`φ ∈ relIndCopyFunSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁)`, then
`relIndCandSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁) w₁ φ = ∅`. -/
lemma relIndCandSet_sdiff_erase_eq_empty_of_self_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} {w₁ : V} {ψ g₀ φ : V → W}
    (h_empty : relIndCopyFunSet G H S_active ψ S_active = ∅)
    (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    (hw₁ : w₁ ∈ S_active \ R_base)
    (hφ : φ ∈ relIndCopyFunSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁)) :
    relIndCandSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁) w₁ φ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hw₁_not_er : w₁ ∉ (S_active \ R_base).erase w₁ := notMem_erase w₁ _
  have h_upd := (update_mem_relIndCopyFunSet_insert_iff hw₁_not_er hφ x).mpr hx
  rw [insert_erase hw₁,
    relIndCopyFunSet_sdiff_self_eq_empty_of_self_eq_empty h_empty hR_base hR_sub hg₀] at h_upd
  exact notMem_empty _ h_upd

/-- **Tower-Hereditary Non-Neighbor Footprint Inclusion Theorem**:
Under the hypotheses of `relIndCandSet_sdiff_erase_eq_empty_of_self_eq_empty`, every
`x ∈ relIndCandSet G H S_active ψ R_base w₁ g₀` that is adjacent in `H` to `φ z` for all
`z ∈ G.neighborFinset w₁ ∩ ((S_active \ R_base).erase w₁)` belongs to
`(((S_active \ R_base).erase w₁) \ G.neighborFinset w₁).image φ`. -/
lemma mem_image_sdiff_of_mem_relIndCandSet_of_self_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base : Finset V} {w₁ : V} {ψ g₀ φ : V → W}
    (h_empty : relIndCopyFunSet G H S_active ψ S_active = ∅)
    (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    (hw₁ : w₁ ∈ S_active \ R_base)
    (hφ : φ ∈ relIndCopyFunSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁))
    {x : W} (hx : x ∈ relIndCandSet G H S_active ψ R_base w₁ g₀)
    (hx_adj : ∀ z ∈ G.neighborFinset w₁ ∩ ((S_active \ R_base).erase w₁), H.Adj x (φ z)) :
    x ∈ (((S_active \ R_base).erase w₁) \ G.neighborFinset w₁).image φ := by
  have hx_bndry : x ∈ boundaryCandSet G H (S_active \ R_base) g₀ w₁ := by
    rw [boundaryCandSet_sdiff_eq_relIndCandSet hR_sub hg₀ w₁]
    exact hx
  have hx_im : x ∈ ((S_active \ R_base).erase w₁).image φ := by
    by_contra hx_not_im
    have hx_cand : x ∈ relIndCandSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁) w₁ φ := by
      rw [relIndCandSet, mem_filter]
      exact ⟨mem_univ x, hx_bndry, hx_not_im, hx_adj⟩
    rw [relIndCandSet_sdiff_erase_eq_empty_of_self_eq_empty h_empty hR_base hR_sub hg₀ hw₁ hφ] at hx_cand
    exact notMem_empty x hx_cand
  rcases mem_image.mp hx_im with ⟨v, hv_er, rfl⟩
  have hv_not_N : v ∉ G.neighborFinset w₁ := by
    intro hv_N
    exact H.ne_of_adj (hx_adj v (mem_inter.mpr ⟨hv_N, hv_er⟩)) rfl
  exact mem_image_of_mem φ (Finset.mem_sdiff.mpr ⟨hv_er, hv_not_N⟩)

/-- **Tower-Hereditary Ample Empty Closing-Candidate Theorem**:
If `relIndCopyFunSet G H S_active ψ S_active = ∅`, `R_base ⊆ R`, `R ⊆ S_active`,
`g₀ ∈ relIndCopyFunSet G H S_active ψ R`, `w₁ ∈ S_active \ R_base`,
`I' ⊆ relIndCopyFunSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁)`, `1 ≤ k`,
`resMap R₂ φ₀ ∈ ampleSet I' k R₂` (`φ₀ ∈ I'`), and
`G.neighborFinset w₁ ∩ ((S_active \ R_base).erase w₁) ⊆ R₂`, then
`relIndCandSet G H S_active ψ (R_base ∪ (((S_active \ R_base).erase w₁) ∩ R₂)) w₁ φ₀ = ∅`. -/
lemma relIndCandSet_union_inter_eq_empty_of_mem_ampleSet_of_self_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R R_base R₂ : Finset V} {w₁ : V} {ψ g₀ φ₀ : V → W} {k : ℕ} (hk : 1 ≤ k)
    (h_empty : relIndCopyFunSet G H S_active ψ S_active = ∅)
    (hR_base : R_base ⊆ R) (hR_sub : R ⊆ S_active)
    (hg₀ : g₀ ∈ relIndCopyFunSet G H S_active ψ R)
    (hw₁ : w₁ ∈ S_active \ R_base)
    {I' : Finset (V → W)}
    (hI' : I' ⊆ relIndCopyFunSet G H (S_active \ R_base) g₀ ((S_active \ R_base).erase w₁))
    (hφ₀ : φ₀ ∈ I') (h_amp : resMap R₂ φ₀ ∈ ampleSet I' k R₂)
    (hN_sub : G.neighborFinset w₁ ∩ ((S_active \ R_base).erase w₁) ⊆ R₂) :
    relIndCandSet G H S_active ψ (R_base ∪ (((S_active \ R_base).erase w₁) ∩ R₂)) w₁ φ₀ = ∅ := by
  have hφ₀_mem := hI' hφ₀
  have hφ₀_fix := (mem_relIndCopyFunSet_iff.mp hφ₀_mem).2.2.2
  have h_agree_Rb : ∀ v ∈ R_base, φ₀ v = g₀ v :=
    fun v hv => hφ₀_fix v (fun h => (Finset.mem_sdiff.mp (mem_erase.mp h).2).2 hv)
  rw [← relIndCandSet_sdiff_eq_relIndCandSet_union hR_sub hg₀ h_agree_Rb
    (((S_active \ R_base).erase w₁) ∩ R₂) w₁]
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rw [relIndCandSet, mem_filter] at hx
  rcases hx with ⟨_, hx_bndry, hx_not_inter, hx_adj_inter⟩
  rw [boundaryCandSet_sdiff_eq_relIndCandSet hR_sub hg₀ w₁] at hx_bndry
  have h_card_Z : #({x} : Finset W) ≤ k := by
    rw [card_singleton]
    exact hk
  rcases (mem_ampleSet_iff.mp h_amp).2 {x} h_card_Z with ⟨φ, hφ_I', hφ_res, hφ_avoid⟩
  have h_agree_R₂ : ∀ v ∈ R₂, φ v = φ₀ v := resMap_eq_iff.mp hφ_res
  have hx_adj_φ : ∀ z ∈ G.neighborFinset w₁ ∩ ((S_active \ R_base).erase w₁), H.Adj x (φ z) := by
    intro z hz
    have hz_R₂ : z ∈ R₂ := hN_sub hz
    rw [h_agree_R₂ z hz_R₂]
    exact hx_adj_inter z (mem_inter.mpr ⟨(mem_inter.mp hz).1,
      mem_inter.mpr ⟨(mem_inter.mp hz).2, hz_R₂⟩⟩)
  have hx_im := mem_image_sdiff_of_mem_relIndCandSet_of_self_eq_empty
    h_empty hR_base hR_sub hg₀ hw₁ (hI' hφ_I') hx_bndry hx_adj_φ
  rcases mem_image.mp hx_im with ⟨v, hv_sdiff, rfl⟩
  have hv_er : v ∈ (S_active \ R_base).erase w₁ := (Finset.mem_sdiff.mp hv_sdiff).1
  have hv_R₂ : v ∈ R₂ := by
    by_contra hv_not_R₂
    exact hφ_avoid v hv_not_R₂ (mem_singleton_self (φ v))
  rw [h_agree_R₂ v hv_R₂] at hx_not_inter
  exact hx_not_inter (mem_image_of_mem φ₀ (mem_inter.mpr ⟨hv_er, hv_R₂⟩))

/-- **Tower-Hereditary Maximal Proper Ample Common-Neighborhood Multiplicity Bound**:
If `relIndCopyFunSet G H S_active ψ S_active = ∅`, `w₀ ∈ S_active`,
`I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`, `R₁` is maximal proper `k`-ample for `I`,
`g₀ : V → W`, and `x ∈ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀`, then
`#{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ≤
  #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma card_filter_forall_adj_le_of_maximal_proper_ampleSet_of_self_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R₁ : Finset V} {w₀ : V} {ψ g₀ : V → W} {k : ℕ}
    (h_empty : relIndCopyFunSet G H S_active ψ S_active = ∅)
    (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R')
    {x : W} (hx : x ∈ relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) :
    #{g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀} |
      ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)} ≤
      #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
        (Fintype.card V * k + 1) ^ Fintype.card V := by
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}
  let S_nonN := (S_active.erase w₀ \ R₁) \ G.neighborFinset w₀
  let F_x := {g ∈ F₁ | ∀ z ∈ (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁, H.Adj x (g z)}
  have h_sub_union : F_x ⊆ S_nonN.biUnion (fun v => {φ ∈ I | resMap R₁ φ = resMap R₁ g₀ ∧ φ v = x}) := by
    intro g hg
    rcases mem_filter.mp hg with ⟨hg_F₁, hg_adj_rem⟩
    rcases mem_filter.mp hg_F₁ with ⟨hg_I, hg_res⟩
    have h_agree : ∀ v ∈ R₁, g v = g₀ v := resMap_eq_iff.mp hg_res
    have hg_mem : g ∈ relIndCopyFunSet G H S_active ψ (S_active.erase w₀) := hI hg_I
    rw [relIndCandSet, mem_filter] at hx
    rcases hx with ⟨_, hx_bndry, hx_not_inter, hx_adj_inter⟩
    have hx_adj_all : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀, H.Adj x (g z) := by
      intro z hz
      by_cases hz_R₁ : z ∈ R₁
      · rw [h_agree z hz_R₁]
        exact hx_adj_inter z (mem_inter.mpr ⟨(mem_inter.mp hz).1,
          mem_inter.mpr ⟨(mem_inter.mp hz).2, hz_R₁⟩⟩)
      · exact hg_adj_rem z (Finset.mem_sdiff.mpr ⟨hz, hz_R₁⟩)
    have hx_im : x ∈ (S_active.erase w₀).image g := by
      by_contra hx_not_im
      have hx_cand : x ∈ relIndCandSet G H S_active ψ (S_active.erase w₀) w₀ g := by
        rw [relIndCandSet, mem_filter]
        exact ⟨mem_univ x, hx_bndry, hx_not_im, hx_adj_all⟩
      have h_upd :=
        (update_mem_relIndCopyFunSet_insert_iff (notMem_erase w₀ S_active) hg_mem x).mpr hx_cand
      rw [insert_erase hw₀, h_empty] at h_upd
      exact notMem_empty _ h_upd
    rcases mem_image.mp hx_im with ⟨v, hv_er, rfl⟩
    have hv_not_N : v ∉ G.neighborFinset w₀ := by
      intro hv_N
      exact H.ne_of_adj (hx_adj_all v (mem_inter.mpr ⟨hv_N, hv_er⟩)) rfl
    have hv_not_R₁ : v ∉ R₁ := by
      intro hv_R₁
      rw [h_agree v hv_R₁] at hx_not_inter
      exact hx_not_inter (mem_image_of_mem g₀ (mem_inter.mpr ⟨hv_er, hv_R₁⟩))
    have hv_S_nonN : v ∈ S_nonN :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv_er, hv_not_R₁⟩, hv_not_N⟩
    exact mem_biUnion.mpr ⟨v, hv_S_nonN, mem_filter.mpr ⟨hg_I, hg_res, rfl⟩⟩
  calc #F_x
    _ ≤ #(S_nonN.biUnion (fun v => {φ ∈ I | resMap R₁ φ = resMap R₁ g₀ ∧ φ v = x})) :=
      card_le_card h_sub_union
    _ ≤ ∑ v ∈ S_nonN, #{φ ∈ I | resMap R₁ φ = resMap R₁ g₀ ∧ φ v = x} :=
      card_biUnion_le
    _ ≤ ∑ _v ∈ S_nonN, (Fintype.card V * k + 1) ^ Fintype.card V := by
      apply sum_le_sum
      intro v hv
      have hv_not_R₁ : v ∉ R₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
      exact card_filter_resMap_eval_le_of_maximal_proper_ampleSet hv_not_R₁ h_max g₀ x
    _ = #S_nonN * (Fintype.card V * k + 1) ^ Fintype.card V := by
      rw [sum_const, smul_eq_mul]

/-- **Unshifted Ample Empty Closing-Candidate Theorem**:
If `relIndCopyFunSet G H S_active ψ S_active = ∅`, `w₀ ∈ S_active`,
`I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀)`, `1 ≤ k`,
`resMap R₁ g₀ ∈ ampleSet I k R₁`, and `G.neighborFinset w₀ ∩ S_active.erase w₀ ⊆ R₁`, then
`relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀ = ∅`. -/
lemma relIndCandSet_inter_eq_empty_of_mem_ampleSet_of_self_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R₁ : Finset V} {w₀ : V} {ψ g₀ : V → W} {k : ℕ} (hk : 1 ≤ k)
    (h_empty : relIndCopyFunSet G H S_active ψ S_active = ∅)
    (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (h_amp : resMap R₁ g₀ ∈ ampleSet I k R₁)
    (hN_sub : G.neighborFinset w₀ ∩ S_active.erase w₀ ⊆ R₁) :
    relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rw [relIndCandSet, mem_filter] at hx
  rcases hx with ⟨_, hx_bndry, hx_not_inter, hx_adj_inter⟩
  have h_card_Z : #({x} : Finset W) ≤ k := by
    rw [card_singleton]
    exact hk
  rcases (mem_ampleSet_iff.mp h_amp).2 {x} h_card_Z with ⟨φ, hφ_I, hφ_res, hφ_avoid⟩
  have h_agree : ∀ v ∈ R₁, φ v = g₀ v := resMap_eq_iff.mp hφ_res
  have hx_not_im : x ∉ (S_active.erase w₀).image φ := by
    intro hx_im
    rcases mem_image.mp hx_im with ⟨v, hv_er, rfl⟩
    by_cases hv_R₁ : v ∈ R₁
    · rw [h_agree v hv_R₁] at hx_not_inter
      exact hx_not_inter (mem_image_of_mem g₀ (mem_inter.mpr ⟨hv_er, hv_R₁⟩))
    · exact hφ_avoid v hv_R₁ (mem_singleton_self (φ v))
  have hx_adj_all : ∀ z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀, H.Adj x (φ z) := by
    intro z hz
    have hz_R₁ : z ∈ R₁ := hN_sub hz
    rw [h_agree z hz_R₁]
    exact hx_adj_inter z (mem_inter.mpr ⟨(mem_inter.mp hz).1,
      mem_inter.mpr ⟨(mem_inter.mp hz).2, hz_R₁⟩⟩)
  have hx_cand : x ∈ relIndCandSet G H S_active ψ (S_active.erase w₀) w₀ φ := by
    rw [relIndCandSet, mem_filter]
    exact ⟨mem_univ x, hx_bndry, hx_not_im, hx_adj_all⟩
  have h_upd :=
    (update_mem_relIndCopyFunSet_insert_iff (notMem_erase w₀ S_active) (hI hφ_I) x).mpr hx_cand
  rw [insert_erase hw₀, h_empty] at h_upd
  exact notMem_empty _ h_upd

/-- **Double-Counting Sum Bound for Closing-Candidate Multiplicity on Maximal Proper Ample Fibers**:
Under the hypotheses of `card_filter_forall_adj_le_of_maximal_proper_ampleSet_of_self_eq_empty`,
summing `#(relIndCandSet G H S_active ψ (G.neighborFinset w₀ ∩ S_active.erase w₀) w₀ g) - #(S_active.erase w₀ ∩ R₁)`
over all `g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}` is bounded above by
`#(relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) *
  (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) * (Fintype.card V * k + 1) ^ Fintype.card V)`. -/
lemma sum_sub_card_relIndCandSet_le_of_maximal_proper_ampleSet_of_self_eq_empty
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {S_active R₁ : Finset V} {w₀ : V} {ψ g₀ : V → W} {k : ℕ}
    (h_empty : relIndCopyFunSet G H S_active ψ S_active = ∅)
    (hw₀ : w₀ ∈ S_active)
    {I : Finset (V → W)} (hI : I ⊆ relIndCopyFunSet G H S_active ψ (S_active.erase w₀))
    (h_max : ∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ φ ∈ I, resMap R' φ ∉ ampleSet I k R') :
    ∑ g ∈ {φ ∈ I | resMap R₁ φ = resMap R₁ g₀},
      (#(relIndCandSet G H S_active ψ (G.neighborFinset w₀ ∩ S_active.erase w₀) w₀ g) -
        #(S_active.erase w₀ ∩ R₁)) ≤
      #(relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀) *
        (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
          (Fintype.card V * k + 1) ^ Fintype.card V) := by
  let F₁ := {φ ∈ I | resMap R₁ φ = resMap R₁ g₀}
  let C₀ := relIndCandSet G H S_active ψ (S_active.erase w₀ ∩ R₁) w₀ g₀
  let N_rem := (G.neighborFinset w₀ ∩ S_active.erase w₀) \ R₁
  have h_term_le : ∀ g ∈ F₁,
      #(relIndCandSet G H S_active ψ (G.neighborFinset w₀ ∩ S_active.erase w₀) w₀ g) -
        #(S_active.erase w₀ ∩ R₁) ≤
        #{x ∈ C₀ | ∀ z ∈ N_rem, H.Adj x (g z)} := by
    intro g hg
    have h_agree : ∀ v ∈ R₁, g v = g₀ v := resMap_eq_iff.mp (mem_filter.mp hg).2
    have h_sdiff_sub :
        relIndCandSet G H S_active ψ (G.neighborFinset w₀ ∩ S_active.erase w₀) w₀ g \
          (S_active.erase w₀ ∩ R₁).image g₀ ⊆
          {x ∈ C₀ | ∀ z ∈ N_rem, H.Adj x (g z)} := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx_cand, hx_not_im⟩
      rw [relIndCandSet, mem_filter] at hx_cand
      rcases hx_cand with ⟨_, hx_bndry, _, hx_adj_N⟩
      rw [mem_filter]
      refine ⟨?_, ?_⟩
      · dsimp only [C₀]
        rw [relIndCandSet, mem_filter]
        refine ⟨mem_univ x, hx_bndry, hx_not_im, ?_⟩
        intro z hz
        rcases mem_inter.mp hz with ⟨hz_N, hz_inter⟩
        rcases mem_inter.mp hz_inter with ⟨hz_er, hz_R₁⟩
        rw [← h_agree z hz_R₁]
        exact hx_adj_N z (mem_inter.mpr ⟨hz_N, mem_inter.mpr ⟨hz_N, hz_er⟩⟩)
      · intro z hz
        have hz_N_er : z ∈ G.neighborFinset w₀ ∩ S_active.erase w₀ := (Finset.mem_sdiff.mp hz).1
        exact hx_adj_N z (mem_inter.mpr ⟨(mem_inter.mp hz_N_er).1, hz_N_er⟩)
    calc #(relIndCandSet G H S_active ψ (G.neighborFinset w₀ ∩ S_active.erase w₀) w₀ g) -
          #(S_active.erase w₀ ∩ R₁)
      _ ≤ #(relIndCandSet G H S_active ψ (G.neighborFinset w₀ ∩ S_active.erase w₀) w₀ g) -
          #((S_active.erase w₀ ∩ R₁).image g₀) :=
         Nat.sub_le_sub_left card_image_le _
      _ ≤ #(relIndCandSet G H S_active ψ (G.neighborFinset w₀ ∩ S_active.erase w₀) w₀ g \
          (S_active.erase w₀ ∩ R₁).image g₀) :=
        le_card_sdiff _ _
      _ ≤ #{x ∈ C₀ | ∀ z ∈ N_rem, H.Adj x (g z)} :=
        card_le_card h_sdiff_sub
  have h_swap :
      (∑ g ∈ F₁, #{x ∈ C₀ | ∀ z ∈ N_rem, H.Adj x (g z)}) =
        ∑ x ∈ C₀, #{g ∈ F₁ | ∀ z ∈ N_rem, H.Adj x (g z)} := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  calc ∑ g ∈ F₁,
        (#(relIndCandSet G H S_active ψ (G.neighborFinset w₀ ∩ S_active.erase w₀) w₀ g) -
          #(S_active.erase w₀ ∩ R₁))
    _ ≤ ∑ g ∈ F₁, #{x ∈ C₀ | ∀ z ∈ N_rem, H.Adj x (g z)} :=
      sum_le_sum h_term_le
    _ = ∑ x ∈ C₀, #{g ∈ F₁ | ∀ z ∈ N_rem, H.Adj x (g z)} := h_swap
    _ ≤ ∑ _x ∈ C₀,
        #((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
          (Fintype.card V * k + 1) ^ Fintype.card V := by
      apply sum_le_sum
      intro x hx
      exact card_filter_forall_adj_le_of_maximal_proper_ampleSet_of_self_eq_empty
        h_empty hw₀ hI h_max hx
    _ = #C₀ *
        (#((S_active.erase w₀ \ R₁) \ G.neighborFinset w₀) *
          (Fintype.card V * k + 1) ^ Fintype.card V) := by
      rw [sum_const, smul_eq_mul]

/-- **Universal Pairwise-Disjoint Block Partition Existence Lemma**:
For any finite type `W`, any `S₀ : Finset ℕ`, and any `b : ℕ` with `#S₀ * b ≤ Fintype.card W`,
there exists a family `K : ℕ → Finset W` of pairwise disjoint subsets on `S₀` such that
`∀ i ∈ S₀, #(K i) = b`. -/
lemma exists_pairwiseDisjoint_blocks_of_mul_le
    (S₀ : Finset ℕ) (b : ℕ) (h_le : #S₀ * b ≤ Fintype.card W) :
    ∃ K : ℕ → Finset W,
      (∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Disjoint (K i) (K j)) ∧
      (∀ i ∈ S₀, #(K i) = b) := by
  induction S₀ using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
  | @insert a S' ha_notMem ih =>
    rw [card_insert_of_notMem ha_notMem, Nat.add_one_mul] at h_le
    rcases ih (by omega) with ⟨K', hK'_disj, hK'_card⟩
    let U' := S'.biUnion K'
    have hU'_le : #U' ≤ #S' * b := by
      calc #U' ≤ ∑ i ∈ S', #(K' i) := card_biUnion_le
        _ = ∑ _i ∈ S', b := sum_congr rfl hK'_card
        _ = #S' * b := by rw [sum_const, smul_eq_mul]
    have h_sdiff_ge : b ≤ #(univ \ U') := by
      have h1 := le_card_sdiff U' (univ : Finset W)
      rw [card_univ] at h1
      omega
    rcases exists_subset_card_eq h_sdiff_ge with ⟨B₀, hB₀_sub, hB₀_card⟩
    let K := Function.update K' a B₀
    refine ⟨K, ?_, ?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | hi_S'
      · rcases mem_insert.mp hj with rfl | hj_S'
        · exact (hij rfl).elim
        · dsimp [K]
          rw [Function.update_self, Function.update_of_ne hij.symm]
          rw [Finset.disjoint_left]
          intro x hx_B₀ hx_Kj
          exact (Finset.mem_sdiff.mp (hB₀_sub hx_B₀)).2 (mem_biUnion.mpr ⟨j, hj_S', hx_Kj⟩)
      · rcases mem_insert.mp hj with rfl | hj_S'
        · dsimp [K]
          rw [Function.update_self, Function.update_of_ne hij]
          rw [Finset.disjoint_right]
          intro x hx_B₀ hx_Ki
          exact (Finset.mem_sdiff.mp (hB₀_sub hx_B₀)).2 (mem_biUnion.mpr ⟨i, hi_S', hx_Ki⟩)
        · have hi_ne : i ≠ a := fun h => ha_notMem (h ▸ hi_S')
          have hj_ne : j ≠ a := fun h => ha_notMem (h ▸ hj_S')
          dsimp [K]
          rw [Function.update_of_ne hi_ne, Function.update_of_ne hj_ne]
          exact hK'_disj i hi_S' j hj_S' hij
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi_S'
      · dsimp [K]
        rw [Function.update_self]
        exact hB₀_card
      · have hi_ne : i ≠ a := fun h => ha_notMem (h ▸ hi_S')
        dsimp [K]
        rw [Function.update_of_ne hi_ne]
        exact hK'_card i hi_S'

/-- **Embedding `copyFunSet G u₀ H` into `relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)`**:
For any `ψ ∈ copyFunSet G u₀ H` and any `ψ₀ : V → W`,
`Function.update ψ u₀ (ψ₀ u₀) ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)` and
`(G.neighborFinset u₀).image (Function.update ψ u₀ (ψ₀ u₀)) = (G.neighborFinset u₀).image ψ`. -/
lemma update_mem_relIndCopyFunSet_univ_erase_of_mem_copyFunSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ : V} {ψ : V → W} (hψ : ψ ∈ copyFunSet G u₀ H) (ψ₀ : V → W) :
    Function.update ψ u₀ (ψ₀ u₀) ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀) ∧
    (G.neighborFinset u₀).image (Function.update ψ u₀ (ψ₀ u₀)) =
      (G.neighborFinset u₀).image ψ := by
  rcases mem_copyFunSet_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  refine ⟨?_, ?_⟩
  · rw [mem_relIndCopyFunSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb h_eq
      have ha_ne : a ≠ u₀ := (mem_erase.mp ha).1
      have hb_ne : b ≠ u₀ := (mem_erase.mp hb).1
      rw [Function.update_of_ne ha_ne, Function.update_of_ne hb_ne] at h_eq
      exact hψ_inj h_eq
    · intro a ha b hb hadj
      have ha_ne : a ≠ u₀ := (mem_erase.mp ha).1
      have hb_ne : b ≠ u₀ := (mem_erase.mp hb).1
      rw [Function.update_of_ne ha_ne, Function.update_of_ne hb_ne]
      exact hψ_hom a b (deleteIncidenceSet_adj.mpr ⟨hadj, ha_ne, hb_ne⟩)
    · intro u _
      rw [boundaryCandSet, mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · simp
      · intro b hb
        exact ((Finset.mem_sdiff.mp hb).2 (mem_univ b)).elim
    · intro v hv
      have hv_eq : v = u₀ := by
        by_contra h_ne
        exact hv (mem_erase.mpr ⟨h_ne, mem_univ v⟩)
      subst hv_eq
      exact Function.update_self v (ψ₀ v) ψ
  · apply image_congr
    intro v hv
    have hv_ne : v ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ v).mp (mem_coe.mp hv))).symm
    exact Function.update_of_ne hv_ne (ψ₀ u₀) ψ

/-- **Neighborhood-Image Cardinality Bound via `relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)`**:
For any `u₀ : V` and `ψ₀ : V → W`,
`#((copyFunSet G u₀ H).image (fun ψ => (G.neighborFinset u₀).image ψ)) ≤
  #((relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image (resMap (G.neighborFinset u₀)))`. -/
lemma card_image_neighborFinset_copyFunSet_le_card_image_resMap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (u₀ : V) (ψ₀ : V → W) :
    #((copyFunSet G u₀ H).image (fun ψ => (G.neighborFinset u₀).image ψ)) ≤
      #((relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image (resMap (G.neighborFinset u₀))) := by
  let I₀ := relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)
  let R₀ := G.neighborFinset u₀
  have h_sub : (copyFunSet G u₀ H).image (fun ψ => R₀.image ψ) ⊆
      (I₀.image (resMap R₀)).image (fun σ => R₀.image (fun v => (σ v).getD (ψ₀ v))) := by
    intro A hA
    rcases mem_image.mp hA with ⟨ψ, hψ, rfl⟩
    rcases update_mem_relIndCopyFunSet_univ_erase_of_mem_copyFunSet hψ ψ₀ with ⟨hφ_mem, hφ_im⟩
    let φ := Function.update ψ u₀ (ψ₀ u₀)
    rw [mem_image]
    refine ⟨resMap R₀ φ, mem_image_of_mem _ hφ_mem, ?_⟩
    rw [← hφ_im]
    apply image_congr
    intro v hv
    have hv' : v ∈ R₀ := mem_coe.mp hv
    simp [resMap, hv', φ]
  exact le_trans (card_le_card h_sub) card_image_le

/-- **Global Scale-Quotient Lower Bound on `resMap (G.neighborFinset u₀)` and `relIndCopyFunSet`**:
If `G.Free H` on `Fin m` (`Fintype.card V ≤ m`), `1 ≤ s`, `Fintype.card V ≤ s`, `s ≤ m`, and
`extremalNumber (m + 1) G < #H.edgeFinset + s`, then there exists `u₀ : V` with `G.degree u₀ ≠ 0`
such that for every `ψ₀ : V → Fin m`:
`(m / s) ^ (G.degree u₀) ≤
  Fintype.card V * #((relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image (resMap (G.neighborFinset u₀)))`
and
`(m / s) ^ (G.degree u₀) ≤
  Fintype.card V * #(relIndCopyFunSet G H univ ψ₀ (univ.erase u₀))`. -/
lemma exists_vertex_pow_div_le_card_image_resMap_of_lt_add_card
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m s : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    (hs_pos : 1 ≤ s) (hs_card : Fintype.card V ≤ s) (hs_le_m : s ≤ m)
    (hs_lt : extremalNumber (m + 1) G < #H.edgeFinset + s) (ψ₀ : V → Fin m) :
    ∃ u₀ : V, G.degree u₀ ≠ 0 ∧
      (m / s) ^ (G.degree u₀) ≤
        Fintype.card V *
          #((relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image (resMap (G.neighborFinset u₀))) ∧
      (m / s) ^ (G.degree u₀) ≤
        Fintype.card V * #(relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)) := by
  let S₀ := Finset.range s
  have hS₀_card : #S₀ = s := card_range s
  let b := m / s
  have hb_pos : 1 ≤ b := Nat.div_pos hs_le_m hs_pos
  have h_mul_le : #S₀ * b ≤ Fintype.card (Fin m) := by
    rw [hS₀_card, Fintype.card_fin, mul_comm]
    exact Nat.div_mul_le_self m s
  rcases exists_pairwiseDisjoint_blocks_of_mul_le S₀ b h_mul_le with ⟨K, hK_disj, hK_card⟩
  rcases exists_cross_block_copyFunSet_of_lt_add_card hm hH_free hK_disj hb_pos hK_card
    (hS₀_card ▸ hs_card) (hS₀_card ▸ hs_lt) with ⟨u₀, hu₀_deg, h_pow_le⟩
  have h_filt_le :
      #{A ∈ (copyFunSet G u₀ H).image (fun ψ => (G.neighborFinset u₀).image ψ) |
        A ⊆ S₀.biUnion K ∧ ∀ i ∈ S₀, #(A ∩ K i) ≤ 1} ≤
      #((copyFunSet G u₀ H).image (fun ψ => (G.neighborFinset u₀).image ψ)) :=
    card_filter_le _ _
  have h_res_le := card_image_neighborFinset_copyFunSet_le_card_image_resMap (G := G) (H := H) u₀ ψ₀
  have h_pow_res : (m / s) ^ (G.degree u₀) ≤
      Fintype.card V *
        #((relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image (resMap (G.neighborFinset u₀))) :=
    le_trans h_pow_le (Nat.mul_le_mul_left _ (le_trans h_filt_le h_res_le))
  have h_im_le :
      #((relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image (resMap (G.neighborFinset u₀))) ≤
        #(relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)) :=
    card_image_le
  exact ⟨u₀, hu₀_deg, h_pow_res, le_trans h_pow_res (Nat.mul_le_mul_left _ h_im_le)⟩

/-- **Common-Neighborhood Inclusion for `relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)`**:
If `G.Free H` and `φ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)`, then every common neighbor
`x : W` of `φ(G.neighborFinset u₀)` in `H` belongs to `((univ.erase u₀) \ G.neighborFinset u₀).image φ`,
and hence `#{x : W | ∀ z ∈ G.neighborFinset u₀, H.Adj x (φ z)} ≤ Fintype.card V`. -/
lemma filter_forall_adj_neighborFinset_subset_image_of_mem_relIndCopyFunSet_univ_erase
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {ψ₀ φ : V → W}
    (hφ : φ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)) :
    ({x : W | ∀ z ∈ G.neighborFinset u₀, H.Adj x (φ z)} : Finset W) ⊆
      ((univ.erase u₀) \ G.neighborFinset u₀).image φ ∧
    #{x : W | ∀ z ∈ G.neighborFinset u₀, H.Adj x (φ z)} ≤ Fintype.card V := by
  have h_empty := relIndCopyFunSet_univ_self_eq_empty hH_free ψ₀
  have h_sub : ({x : W | ∀ z ∈ G.neighborFinset u₀, H.Adj x (φ z)} : Finset W) ⊆
      ((univ.erase u₀) \ G.neighborFinset u₀).image φ := by
    intro x hx
    have hx_adj : ∀ z ∈ G.neighborFinset u₀, H.Adj x (φ z) := (mem_filter.mp hx).2
    have hx_im : x ∈ (univ.erase u₀).image φ := by
      by_contra hx_not_im
      have hx_bndry : x ∈ boundaryCandSet G H univ ψ₀ u₀ := by
        rw [boundaryCandSet, mem_filter]
        refine ⟨mem_univ x, by simp, fun b hb => ((Finset.mem_sdiff.mp hb).2 (mem_univ b)).elim⟩
      have hx_cand : x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀) u₀ φ := by
        rw [relIndCandSet, mem_filter]
        refine ⟨mem_univ x, hx_bndry, hx_not_im, ?_⟩
        intro z hz
        exact hx_adj z (mem_inter.mp hz).1
      have h_upd :=
        (update_mem_relIndCopyFunSet_insert_iff (notMem_erase u₀ univ) hφ x).mpr hx_cand
      rw [insert_erase (mem_univ u₀), h_empty] at h_upd
      exact notMem_empty _ h_upd
    rcases mem_image.mp hx_im with ⟨v, hv_er, rfl⟩
    have hv_not_N : v ∉ G.neighborFinset u₀ := by
      intro hv_N
      exact H.ne_of_adj (hx_adj v hv_N) rfl
    exact mem_image_of_mem φ (Finset.mem_sdiff.mpr ⟨hv_er, hv_not_N⟩)
  refine ⟨h_sub, ?_⟩
  calc #{x : W | ∀ z ∈ G.neighborFinset u₀, H.Adj x (φ z)}
    _ ≤ #(((univ.erase u₀) \ G.neighborFinset u₀).image φ) := card_le_card h_sub
    _ ≤ #((univ.erase u₀) \ G.neighborFinset u₀) := card_image_le
    _ ≤ #(univ : Finset V) := card_le_univ _
    _ = Fintype.card V := card_univ

/-- **Scale-Quotient Lower Bound on Restricted Neighborhood Embeddings `restrictRelMap (G.neighborFinset u₀)`**:
Under the hypotheses of `exists_vertex_pow_div_le_card_image_resMap_of_lt_add_card`, there exists
`u₀ : V` with `G.degree u₀ ≠ 0` such that for
`J := (relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image (restrictRelMap (G.neighborFinset u₀) ψ₀)`:
1. `J ⊆ relIndCopyFunSet G H univ ψ₀ (G.neighborFinset u₀)`,
2. `(m / s) ^ (G.degree u₀) ≤ Fintype.card V * #J`, and
3. for every `g ∈ J`, `#{x : Fin m | ∀ z ∈ G.neighborFinset u₀, H.Adj x (g z)} ≤ Fintype.card V`. -/
lemma exists_vertex_pow_div_le_card_image_restrictRelMap_of_lt_add_card
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m s : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    (hs_pos : 1 ≤ s) (hs_card : Fintype.card V ≤ s) (hs_le_m : s ≤ m)
    (hs_lt : extremalNumber (m + 1) G < #H.edgeFinset + s) (ψ₀ : V → Fin m) :
    ∃ u₀ : V, G.degree u₀ ≠ 0 ∧
      (relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image
        (restrictRelMap (G.neighborFinset u₀) ψ₀) ⊆
        relIndCopyFunSet G H univ ψ₀ (G.neighborFinset u₀) ∧
      (m / s) ^ (G.degree u₀) ≤
        Fintype.card V *
          #((relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image
            (restrictRelMap (G.neighborFinset u₀) ψ₀)) ∧
      ∀ g ∈ (relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image
          (restrictRelMap (G.neighborFinset u₀) ψ₀),
        #{x : Fin m | ∀ z ∈ G.neighborFinset u₀, H.Adj x (g z)} ≤ Fintype.card V := by
  rcases exists_vertex_pow_div_le_card_image_resMap_of_lt_add_card
    hm hH_free hs_pos hs_card hs_le_m hs_lt ψ₀ with ⟨u₀, hu₀_deg, h_pow_res, _⟩
  let I₀ := relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)
  let R₀ := G.neighborFinset u₀
  let J := I₀.image (restrictRelMap R₀ ψ₀)
  have hR₀_sub_er : R₀ ⊆ univ.erase u₀ := by
    intro v hv
    have hv_ne : v ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ v).mp hv)).symm
    exact mem_erase.mpr ⟨hv_ne, mem_univ v⟩
  have hJ_sub : J ⊆ relIndCopyFunSet G H univ ψ₀ R₀ := by
    intro g hg
    rcases mem_image.mp hg with ⟨φ, hφ, rfl⟩
    exact restrictRelMap_mem_relIndCopyFunSet hR₀_sub_er hφ
  have h_res_sub : I₀.image (resMap R₀) ⊆ J.image (resMap R₀) := by
    intro σ hσ
    rcases mem_image.mp hσ with ⟨φ, hφ, rfl⟩
    rw [mem_image]
    refine ⟨restrictRelMap R₀ ψ₀ φ, mem_image_of_mem _ hφ, ?_⟩
    rw [resMap_eq_iff]
    intro v hv
    exact restrictRelMap_apply_of_mem hv
  have h_res_le_J : #(I₀.image (resMap R₀)) ≤ #J :=
    le_trans (card_le_card h_res_sub) card_image_le
  refine ⟨u₀, hu₀_deg, hJ_sub,
    le_trans h_pow_res (Nat.mul_le_mul_left _ h_res_le_J), ?_⟩
  intro g hg
  rcases mem_image.mp hg with ⟨φ, hφ, rfl⟩
  have h_sub_f :
      {x ∈ (univ : Finset (Fin m)) |
        ∀ z ∈ G.neighborFinset u₀, H.Adj x (restrictRelMap (G.neighborFinset u₀) ψ₀ φ z)} ⊆
      {x ∈ (univ : Finset (Fin m)) | ∀ z ∈ G.neighborFinset u₀, H.Adj x (φ z)} := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, fun z hz => ?_⟩
    have h := hx.2 z hz
    rwa [restrictRelMap_apply_of_mem hz] at h
  exact le_trans (card_le_card h_sub_f)
    (filter_forall_adj_neighborFinset_subset_image_of_mem_relIndCopyFunSet_univ_erase
      hH_free hφ).2

/-- **Maximal Proper Ample Decomposition of Restricted Neighborhood Embeddings `J`**:
Under the hypotheses of `exists_vertex_pow_div_le_card_image_restrictRelMap_of_lt_add_card`, if `k : ℕ`
satisfies
`Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V < (m / s) ^ (G.degree u₀)` for the witness
`u₀ : V` of `exists_vertex_pow_div_le_card_image_restrictRelMap_of_lt_add_card`, then for
`J := (relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image (restrictRelMap (G.neighborFinset u₀) ψ₀)`
there exist `R₁ : Finset V`, `g₀ ∈ J`, and `z₀ ∈ G.neighborFinset u₀ \ R₁` such that:
1. `univ \ G.neighborFinset u₀ ⊆ R₁` and `R₁ ⊂ univ`,
2. `resMap R₁ g₀ ∈ ampleSet J k R₁` and `R₁` is maximal proper `k`-ample for `J`,
3. `k < #(({g ∈ J | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀))`,
4. `#{g ∈ J | resMap R₁ g = resMap R₁ g₀} ≤
     #(({g ∈ J | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) *
       (Fintype.card V * k + 1) ^ Fintype.card V`, and
5. for every `g ∈ {g ∈ J | resMap R₁ g = resMap R₁ g₀}`,
   `#{x : Fin m | (∀ z ∈ G.neighborFinset u₀ ∩ R₁, H.Adj x (g₀ z)) ∧
     (∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x (g z))} ≤ Fintype.card V`. -/
lemma exists_maximal_proper_ampleSet_restrictRelMap_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} (ψ₀ : V → Fin m) (k : ℕ)
    (h_gt : (Fintype.card V * k + 1) ^ Fintype.card V <
      #((relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image
        (restrictRelMap (G.neighborFinset u₀) ψ₀))) :
    let J := (relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image
      (restrictRelMap (G.neighborFinset u₀) ψ₀)
    ∃ R₁ : Finset V, ∃ g₀ ∈ J, ∃ z₀ ∈ G.neighborFinset u₀ \ R₁,
      univ \ G.neighborFinset u₀ ⊆ R₁ ∧
      R₁ ⊂ univ ∧
      resMap R₁ g₀ ∈ ampleSet J k R₁ ∧
      (∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ g ∈ J, resMap R' g ∉ ampleSet J k R') ∧
      k < #(({g ∈ J | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) ∧
      #{g ∈ J | resMap R₁ g = resMap R₁ g₀} ≤
        #(({g ∈ J | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) *
          (Fintype.card V * k + 1) ^ Fintype.card V ∧
      (∀ g ∈ {g ∈ J | resMap R₁ g = resMap R₁ g₀},
        #{x : Fin m | (∀ z ∈ G.neighborFinset u₀ ∩ R₁, H.Adj x (g₀ z)) ∧
          (∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x (g z))} ≤ Fintype.card V) := by
  intro J
  let R₀ := G.neighborFinset u₀
  have hR₀_sub_er : R₀ ⊆ univ.erase u₀ := by
    intro v hv
    have hv_ne : v ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ v).mp hv)).symm
    exact mem_erase.mpr ⟨hv_ne, mem_univ v⟩
  have hJ_sub : J ⊆ relIndCopyFunSet G H univ ψ₀ R₀ := by
    intro g hg
    rcases mem_image.mp hg with ⟨φ, hφ, rfl⟩
    exact restrictRelMap_mem_relIndCopyFunSet hR₀_sub_er hφ
  have h_empty_card : #(relIndCopyFunSet G H univ ψ₀ ∅) = 1 :=
    card_relIndCopyFunSet_empty G H univ ψ₀
  have h_gt_empty :
      #(relIndCopyFunSet G H univ ψ₀ ∅) * (Fintype.card V * k + 1) ^ Fintype.card V < #J := by
    rw [h_empty_card, one_mul]
    exact h_gt
  rcases exists_maximal_proper_ampleSet_of_card_relIndCopyFunSet_mul_lt
    (empty_subset R₀) hJ_sub k h_gt_empty with
    ⟨R₁, _, h_compl_sub, hR₁_ssub, ⟨g₀, hg₀_J, h_amp⟩, h_max⟩
  have h_sdiff_nonempty : (R₀ \ R₁).Nonempty := by
    rcases exists_of_ssubset hR₁_ssub with ⟨z₀, hz₀_univ, hz₀_not_R₁⟩
    have hz₀_R₀ : z₀ ∈ R₀ := by
      by_contra hz₀_not_R₀
      exact hz₀_not_R₁ (h_compl_sub (Finset.mem_sdiff.mpr ⟨hz₀_univ, hz₀_not_R₀⟩))
    exact ⟨z₀, Finset.mem_sdiff.mpr ⟨hz₀_R₀, hz₀_not_R₁⟩⟩
  rcases h_sdiff_nonempty with ⟨z₀, hz₀_sdiff⟩
  have hz₀_not_R₁ : z₀ ∉ R₁ := (Finset.mem_sdiff.mp hz₀_sdiff).2
  have h_k_lt : k < #(({g ∈ J | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) :=
    lt_card_image_eval_of_mem_ampleSet h_amp hz₀_not_R₁
  have h_fib_le :=
    card_filter_resMap_le_mul_card_image_eval_of_maximal_proper_ampleSet hz₀_not_R₁ h_max g₀
  refine ⟨R₁, g₀, hg₀_J, z₀, hz₀_sdiff, h_compl_sub, hR₁_ssub, h_amp, h_max, h_k_lt, h_fib_le, ?_⟩
  intro g hg_filt
  rcases mem_filter.mp hg_filt with ⟨hg_J, hg_res⟩
  have h_agree : ∀ v ∈ R₁, g v = g₀ v := resMap_eq_iff.mp hg_res
  rcases mem_image.mp hg_J with ⟨φ, hφ, rfl⟩
  have h_sub_f :
      {x ∈ (univ : Finset (Fin m)) |
        (∀ z ∈ R₀ ∩ R₁, H.Adj x (g₀ z)) ∧
        (∀ z ∈ R₀ \ R₁, H.Adj x (restrictRelMap R₀ ψ₀ φ z))} ⊆
      {x ∈ (univ : Finset (Fin m)) | ∀ z ∈ R₀, H.Adj x (φ z)} := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hx_univ, hx_R₁, hx_sdiff⟩
    rw [mem_filter]
    refine ⟨hx_univ, fun z hz => ?_⟩
    by_cases hz_R₁ : z ∈ R₁
    · have h1 := hx_R₁ z (mem_inter.mpr ⟨hz, hz_R₁⟩)
      have h2 := h_agree z hz_R₁
      rw [restrictRelMap_apply_of_mem hz] at h2
      rwa [h2]
    · have h1 := hx_sdiff z (Finset.mem_sdiff.mpr ⟨hz, hz_R₁⟩)
      rwa [restrictRelMap_apply_of_mem hz] at h1
  exact le_trans (card_le_card h_sub_f)
    (filter_forall_adj_neighborFinset_subset_image_of_mem_relIndCopyFunSet_univ_erase
      hH_free hφ).2

/-- **Non-Trivial Splitting of `G.neighborFinset u₀` by Maximal Proper Ample Sets when `m * (q k + 1)^q < #J`**:
Under the hypotheses of `exists_maximal_proper_ampleSet_restrictRelMap_neighborFinset`, if
`m * (Fintype.card V * k + 1) ^ Fintype.card V < #J` (`1 ≤ m`), then the maximal proper `k`-ample set
`R₁` of `J` satisfies `(G.neighborFinset u₀ ∩ R₁).Nonempty` as well as `(G.neighborFinset u₀ \ R₁).Nonempty`,
and `#{g ∈ J | resMap R₁ g = resMap R₁ g₀} ≤ m * (Fintype.card V * k + 1) ^ Fintype.card V`. -/
lemma nonempty_inter_of_maximal_proper_ampleSet_restrictRelMap_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hm_pos : 1 ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} (ψ₀ : V → Fin m) (k : ℕ)
    (h_gt_m : m * (Fintype.card V * k + 1) ^ Fintype.card V <
      #((relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image
        (restrictRelMap (G.neighborFinset u₀) ψ₀))) :
    let J := (relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)).image
      (restrictRelMap (G.neighborFinset u₀) ψ₀)
    ∃ R₁ : Finset V, ∃ g₀ ∈ J, ∃ z₀ ∈ G.neighborFinset u₀ \ R₁, ∃ z₁ ∈ G.neighborFinset u₀ ∩ R₁,
      univ \ G.neighborFinset u₀ ⊆ R₁ ∧
      R₁ ⊂ univ ∧
      resMap R₁ g₀ ∈ ampleSet J k R₁ ∧
      (∀ R' : Finset V, R₁ ⊂ R' → R' ⊂ univ → ∀ g ∈ J, resMap R' g ∉ ampleSet J k R') ∧
      k < #(({g ∈ J | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) ∧
      #{g ∈ J | resMap R₁ g = resMap R₁ g₀} ≤
        m * (Fintype.card V * k + 1) ^ Fintype.card V ∧
      (∀ g ∈ {g ∈ J | resMap R₁ g = resMap R₁ g₀},
        #{x : Fin m | (∀ z ∈ G.neighborFinset u₀ ∩ R₁, H.Adj x (g₀ z)) ∧
          (∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x (g z))} ≤ Fintype.card V) := by
  intro J
  have h_gt : (Fintype.card V * k + 1) ^ Fintype.card V < #J := by
    calc (Fintype.card V * k + 1) ^ Fintype.card V
      _ = 1 * (Fintype.card V * k + 1) ^ Fintype.card V := (one_mul _).symm
      _ ≤ m * (Fintype.card V * k + 1) ^ Fintype.card V :=
        Nat.mul_le_mul_right _ hm_pos
      _ < #J := h_gt_m
  rcases exists_maximal_proper_ampleSet_restrictRelMap_neighborFinset hH_free ψ₀ k h_gt with
    ⟨R₁, g₀, hg₀_J, z₀, hz₀_sdiff, h_compl_sub, hR₁_ssub, h_amp, h_max, h_k_lt, h_fib_le, h_cn⟩
  have h_im_le_m : #(({g ∈ J | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀)) ≤ m := by
    calc #(({g ∈ J | resMap R₁ g = resMap R₁ g₀}).image (fun g => g z₀))
      _ ≤ #(univ : Finset (Fin m)) := card_le_univ _
      _ = m := by rw [card_univ, Fintype.card_fin]
  have h_fib_le_m :
      #{g ∈ J | resMap R₁ g = resMap R₁ g₀} ≤ m * (Fintype.card V * k + 1) ^ Fintype.card V :=
    le_trans h_fib_le (Nat.mul_le_mul_right _ h_im_le_m)
  have h_inter_nonempty : (G.neighborFinset u₀ ∩ R₁).Nonempty := by
    by_contra h_not_nonempty
    rw [not_nonempty_iff_eq_empty] at h_not_nonempty
    have h_all_eq : {g ∈ J | resMap R₁ g = resMap R₁ g₀} = J := by
      apply Subset.antisymm (filter_subset _ _)
      intro g hg
      rw [mem_filter]
      refine ⟨hg, ?_⟩
      rw [resMap_eq_iff]
      intro v hv_R₁
      have hv_not_N : v ∉ G.neighborFinset u₀ := by
        intro hv_N
        have hv_inter : v ∈ G.neighborFinset u₀ ∩ R₁ := mem_inter.mpr ⟨hv_N, hv_R₁⟩
        rw [h_not_nonempty] at hv_inter
        exact notMem_empty v hv_inter
      rcases mem_image.mp hg with ⟨φ, _, rfl⟩
      rcases mem_image.mp hg₀_J with ⟨φ₀, _, rfl⟩
      rw [restrictRelMap_apply_of_notMem hv_not_N, restrictRelMap_apply_of_notMem hv_not_N]
    rw [h_all_eq] at h_fib_le_m
    exact (not_le_of_gt h_gt_m) h_fib_le_m
  rcases h_inter_nonempty with ⟨z₁, hz₁_inter⟩
  exact ⟨R₁, g₀, hg₀_J, z₀, hz₀_sdiff, z₁, hz₁_inter,
    h_compl_sub, hR₁_ssub, h_amp, h_max, h_k_lt, h_fib_le_m, h_cn⟩

/-- **Minimal Ample Fiber Pigeonhole Theorem (`#(I.image (resMap R₀)) ≤ 1`)**:
If `I : Finset (V → W)` is nonempty with `#(I.image (resMap R₀)) ≤ 1`, then for any `k : ℕ` and
any projection `π : (V → W) → α`, there exist `R₁ : Finset V` (`R₀ ⊆ R₁`) and `φ₀ ∈ I` such that:
1. `resMap R₁ φ₀ ∈ minimalAmpleSet I k R₀ R₁`,
2. `resMap R₁ φ₀ ∈ ampleSet {φ ∈ I | resMap R₁ φ = resMap R₁ φ₀} k R₁`, and
3. `#(I.image π) ≤ 2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V *
     #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image π)`. -/
lemma exists_minimalAmpleSet_fiber_of_card_image_resMap_le_one
    {α : Type*} [DecidableEq α]
    {I : Finset (V → W)} (hI_ne : I.Nonempty)
    (k : ℕ) {R₀ : Finset V} (hR₀_card : #(I.image (resMap R₀)) ≤ 1)
    (π : (V → W) → α) :
    ∃ R₁ : Finset V, ∃ φ₀ ∈ I,
      R₀ ⊆ R₁ ∧
      resMap R₁ φ₀ ∈ minimalAmpleSet I k R₀ R₁ ∧
      resMap R₁ φ₀ ∈ ampleSet {φ ∈ I | resMap R₁ φ = resMap R₁ φ₀} k R₁ ∧
      #(I.image π) ≤
        2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V *
          #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image π) := by
  let S_R := (univ : Finset (Finset V)).filter (fun R₁ => R₀ ⊆ R₁)
  have hS_R_ne : S_R.Nonempty := ⟨R₀, mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩
  let I_min : Finset V → Finset (V → W) := fun R₁ =>
    {φ ∈ I | resMap R₁ φ ∈ minimalAmpleSet I k R₀ R₁}
  have hI_sub : I.image π ⊆ S_R.biUnion (fun R₁ => (I_min R₁).image π) := by
    intro y hy
    rcases mem_image.mp hy with ⟨φ, hφ_I, rfl⟩
    rcases exists_minimal_ample_superset k R₀ hφ_I with ⟨R₁, hR₀_R₁, h_amp, h_min⟩
    have h_mem_min : resMap R₁ φ ∈ minimalAmpleSet I k R₀ R₁ :=
      resMap_mem_minimalAmpleSet_of_minimal h_amp h_min
    rw [mem_biUnion]
    refine ⟨R₁, mem_filter.mpr ⟨mem_univ _, hR₀_R₁⟩, ?_⟩
    exact mem_image_of_mem π (mem_filter.mpr ⟨hφ_I, h_mem_min⟩)
  rcases S_R.exists_max_image (fun R₁ => #((I_min R₁).image π)) hS_R_ne with
    ⟨R₁, hR₁_mem, hR₁_max⟩
  have hR₀_R₁ : R₀ ⊆ R₁ := (mem_filter.mp hR₁_mem).2
  have h_card_S_R : #S_R ≤ 2 ^ Fintype.card V := by
    calc #S_R ≤ #(univ : Finset (Finset V)) := card_filter_le _ _
      _ = 2 ^ Fintype.card V := by rw [card_univ, Fintype.card_finset]
  have h_step1 : #(I.image π) ≤ 2 ^ Fintype.card V * #((I_min R₁).image π) := by
    calc #(I.image π)
      _ ≤ #(S_R.biUnion (fun R' => (I_min R').image π)) := card_le_card hI_sub
      _ ≤ ∑ R' ∈ S_R, #((I_min R').image π) := card_biUnion_le
      _ ≤ ∑ _ ∈ S_R, #((I_min R₁).image π) := sum_le_sum (fun R' hR' => hR₁_max R' hR')
      _ = #S_R * #((I_min R₁).image π) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 ^ Fintype.card V * #((I_min R₁).image π) := Nat.mul_le_mul_right _ h_card_S_R
  have hI_min_ne : (I_min R₁).Nonempty := by
    have h_pos : 0 < #(I.image π) := card_pos.mpr (hI_ne.image π)
    have h_pos2 : 0 < #((I_min R₁).image π) := by
      by_contra h_zero
      rw [Nat.not_lt, Nat.le_zero] at h_zero
      rw [h_zero, mul_zero] at h_step1
      omega
    exact nonempty_of_ne_empty (fun h_emp => by simp [h_emp] at h_pos2)
  let M₁ := (I_min R₁).image (resMap R₁)
  have hM₁_ne : M₁.Nonempty := hI_min_ne.image (resMap R₁)
  have hM₁_sub : M₁ ⊆ minimalAmpleSet I k R₀ R₁ := by
    intro σ₁ hσ₁
    rcases mem_image.mp hσ₁ with ⟨φ, hφ_min, rfl⟩
    exact (mem_filter.mp hφ_min).2
  have hM₁_proj_sub : M₁.image (projMap R₀) ⊆ I.image (resMap R₀) := by
    intro τ₀ hτ₀
    rcases mem_image.mp hτ₀ with ⟨σ₁, hσ₁, rfl⟩
    rcases mem_image.mp hσ₁ with ⟨φ, hφ_min, rfl⟩
    rw [projMap_resMap hR₀_R₁]
    exact mem_image_of_mem (resMap R₀) (mem_filter.mp hφ_min).1
  have hM₁_card : #M₁ ≤ (Fintype.card V * k + 1) ^ Fintype.card V := by
    have h1 := card_le_mul_card_image_projMap hR₀_R₁ hM₁_sub
    have h2 : #(M₁.image (projMap R₀)) ≤ 1 :=
      le_trans (card_le_card hM₁_proj_sub) hR₀_card
    calc #M₁
      _ ≤ #(M₁.image (projMap R₀)) * (Fintype.card V * k + 1) ^ Fintype.card V := h1
      _ ≤ 1 * (Fintype.card V * k + 1) ^ Fintype.card V := Nat.mul_le_mul_right _ h2
      _ = (Fintype.card V * k + 1) ^ Fintype.card V := one_mul _
  have hI_min_sub : (I_min R₁).image π ⊆
      M₁.biUnion (fun σ₁ => ({φ ∈ I | resMap R₁ φ = σ₁}).image π) := by
    intro y hy
    rcases mem_image.mp hy with ⟨φ, hφ_min, rfl⟩
    rw [mem_biUnion]
    refine ⟨resMap R₁ φ, mem_image_of_mem (resMap R₁) hφ_min, ?_⟩
    exact mem_image_of_mem π (mem_filter.mpr ⟨(mem_filter.mp hφ_min).1, rfl⟩)
  rcases M₁.exists_max_image (fun σ₁ => #(({φ ∈ I | resMap R₁ φ = σ₁}).image π)) hM₁_ne with
    ⟨σ₁, hσ₁_M₁, hσ₁_max⟩
  rcases mem_image.mp hσ₁_M₁ with ⟨φ₀, hφ₀_min, rfl⟩
  rcases mem_filter.mp hφ₀_min with ⟨hφ₀_I, hφ₀_mem_min⟩
  have hφ₀_amp : resMap R₁ φ₀ ∈ ampleSet I k R₁ := (mem_filter.mp hφ₀_mem_min).1
  have h_step2 : #((I_min R₁).image π) ≤
      (Fintype.card V * k + 1) ^ Fintype.card V *
        #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image π) := by
    calc #((I_min R₁).image π)
      _ ≤ #(M₁.biUnion (fun σ => ({φ ∈ I | resMap R₁ φ = σ}).image π)) :=
        card_le_card hI_min_sub
      _ ≤ ∑ σ ∈ M₁, #(({φ ∈ I | resMap R₁ φ = σ}).image π) := card_biUnion_le
      _ ≤ ∑ _ ∈ M₁, #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image π) :=
        sum_le_sum (fun σ hσ => hσ₁_max σ hσ)
      _ = #M₁ * #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image π) := by
        rw [sum_const, smul_eq_mul]
      _ ≤ (Fintype.card V * k + 1) ^ Fintype.card V *
            #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image π) :=
        Nat.mul_le_mul_right _ hM₁_card
  refine ⟨R₁, φ₀, hφ₀_I, hR₀_R₁, hφ₀_mem_min, mem_ampleSet_filter_resMap hφ₀_amp, ?_⟩
  calc #(I.image π)
    _ ≤ 2 ^ Fintype.card V * #((I_min R₁).image π) := h_step1
    _ ≤ 2 ^ Fintype.card V *
          ((Fintype.card V * k + 1) ^ Fintype.card V *
            #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image π)) :=
      Nat.mul_le_mul_left _ h_step2
    _ = 2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V *
          #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image π) := by
      rw [mul_assoc]

/-- **Scale-Quotient Lower Bound on a Single Minimal Ample Fiber of `relIndCopyFunSet`**:
Under the hypotheses of `exists_vertex_pow_div_le_card_image_resMap_of_lt_add_card`, for any `k : ℕ`
and `ψ₀ : V → Fin m`, there exist `u₀ : V` (`G.degree u₀ ≠ 0`), `R₁ : Finset V` (`{u₀} ⊆ R₁`), and
`φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)` such that for
`F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)`:
1. `{φ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀) | resMap R₁ φ = resMap R₁ φ₀} = F₁`,
2. `resMap R₁ φ₀ ∈ minimalAmpleSet (relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)) k {u₀} R₁`,
3. `resMap R₁ φ₀ ∈ ampleSet F₁ k R₁`, and
4. `(m / s) ^ (G.degree u₀) ≤
     Fintype.card V * (2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V *
       #(F₁.image (resMap (G.neighborFinset u₀))))`. -/
lemma exists_minimalAmpleSet_relIndCopyFunSet_fiber_of_lt_add_card
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m s : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    (hs_pos : 1 ≤ s) (hs_card : Fintype.card V ≤ s) (hs_le_m : s ≤ m)
    (hs_lt : extremalNumber (m + 1) G < #H.edgeFinset + s) (ψ₀ : V → Fin m) (k : ℕ) :
    ∃ u₀ : V, G.degree u₀ ≠ 0 ∧
      ∃ R₁ : Finset V, ∃ φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀),
        {u₀} ⊆ R₁ ∧
        {φ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀) | resMap R₁ φ = resMap R₁ φ₀} =
          relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁) ∧
        resMap R₁ φ₀ ∈ minimalAmpleSet (relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)) k {u₀} R₁ ∧
        resMap R₁ φ₀ ∈
          ampleSet (relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)) k R₁ ∧
        (m / s) ^ (G.degree u₀) ≤
          Fintype.card V *
            (2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V *
              #((relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)).image
                (resMap (G.neighborFinset u₀)))) := by
  rcases exists_vertex_pow_div_le_card_image_resMap_of_lt_add_card
    hm hH_free hs_pos hs_card hs_le_m hs_lt ψ₀ with ⟨u₀, hu₀_deg, h_pow_res, h_pow_I₀⟩
  let I₀ := relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)
  have hI₀_ne : I₀.Nonempty := by
    rw [← card_pos]
    have h_pos_lhs : 1 ≤ (m / s) ^ (G.degree u₀) :=
      Nat.one_le_pow _ _ (Nat.div_pos hs_le_m hs_pos)
    by_contra h_zero
    rw [Nat.not_lt, Nat.le_zero] at h_zero
    change #I₀ = 0 at h_zero
    change (m / s) ^ (G.degree u₀) ≤ Fintype.card V * #I₀ at h_pow_I₀
    rw [h_zero, mul_zero] at h_pow_I₀
    omega
  have h_u₀_card : #(I₀.image (resMap {u₀})) ≤ 1 := by
    have h_sub : I₀.image (resMap {u₀}) ⊆ {resMap {u₀} ψ₀} := by
      intro σ hσ
      rcases mem_image.mp hσ with ⟨φ, hφ_I₀, rfl⟩
      rw [mem_singleton, resMap_eq_iff]
      intro v hv
      rw [mem_singleton.mp hv]
      exact (mem_relIndCopyFunSet_iff.mp hφ_I₀).2.2.2 u₀ (notMem_erase u₀ univ)
    exact le_trans (card_le_card h_sub) (by rw [card_singleton])
  rcases exists_minimalAmpleSet_fiber_of_card_image_resMap_le_one
    hI₀_ne k h_u₀_card (resMap (G.neighborFinset u₀)) with
    ⟨R₁, φ₀, hφ₀_I₀, hu₀_R₁, h_min, h_amp, h_im_le⟩
  have h_fib_eq :
      {φ ∈ I₀ | resMap R₁ φ = resMap R₁ φ₀} =
        relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁) :=
    filter_resMap_eq_relIndCopyFunSet_sdiff_inter (subset_univ _) hφ₀_I₀
  rw [h_fib_eq] at h_amp h_im_le
  refine ⟨u₀, hu₀_deg, R₁, φ₀, hφ₀_I₀, hu₀_R₁, h_fib_eq, h_min, h_amp, ?_⟩
  exact le_trans h_pow_res (Nat.mul_le_mul_left _ h_im_le)

/-- **Nonempty Unpinned Neighborhood Complement for Large Minimal Ample Fibers**:
If `1 < #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image (resMap S))`, then `(S \ R₁).Nonempty`. -/
lemma nonempty_sdiff_of_one_lt_card_image_resMap_filter
    {I : Finset (V → W)} {R₁ S : Finset V} {φ₀ : V → W}
    (h_gt : 1 < #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image (resMap S))) :
    (S \ R₁).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h_empty
  have h_sub : ({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image (resMap S) ⊆ {resMap S φ₀} := by
    intro σ hσ
    rcases mem_image.mp hσ with ⟨φ, hφ_filt, rfl⟩
    have h_agree : ∀ v ∈ R₁, φ v = φ₀ v := resMap_eq_iff.mp (mem_filter.mp hφ_filt).2
    rw [mem_singleton, resMap_eq_iff]
    intro v hv_S
    exact h_agree v (h_empty hv_S)
  have h_le : #(({φ ∈ I | resMap R₁ φ = resMap R₁ φ₀}).image (resMap S)) ≤ 1 :=
    le_trans (card_le_card h_sub) (by rw [card_singleton])
  omega

/-- **Unpinned Neighbor Existence and Coordinate Spread in Minimal Ample Fibers**:
Under the hypotheses of `exists_minimalAmpleSet_relIndCopyFunSet_fiber_of_lt_add_card`, if
`Fintype.card V * (2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V) < m / s`,
then the minimal ample fiber `F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)`
satisfies `(G.neighborFinset u₀ \ R₁).Nonempty`, and for every `z₀ ∈ G.neighborFinset u₀ \ R₁`,
`k < #(F₁.image (fun φ => φ z₀))` and
`k < #(relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) z₀ φ₀)`. -/
lemma exists_minimalAmpleSet_fiber_sdiff_neighborFinset_of_lt_add_card
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m s : ℕ} (hm : Fintype.card V ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hH_free : G.Free H)
    (hs_pos : 1 ≤ s) (hs_card : Fintype.card V ≤ s) (hs_le_m : s ≤ m)
    (hs_lt : extremalNumber (m + 1) G < #H.edgeFinset + s) (ψ₀ : V → Fin m) (k : ℕ)
    (h_div_gt : Fintype.card V *
      (2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V) < m / s) :
    ∃ u₀ : V, G.degree u₀ ≠ 0 ∧
      ∃ R₁ : Finset V, ∃ φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀),
        let F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)
        {u₀} ⊆ R₁ ∧
        {φ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀) | resMap R₁ φ = resMap R₁ φ₀} = F₁ ∧
        resMap R₁ φ₀ ∈ minimalAmpleSet (relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)) k {u₀} R₁ ∧
        resMap R₁ φ₀ ∈ ampleSet F₁ k R₁ ∧
        (G.neighborFinset u₀ \ R₁).Nonempty ∧
        (∀ z₀ ∈ G.neighborFinset u₀ \ R₁,
          k < #(F₁.image (fun φ => φ z₀)) ∧
          k < #(relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) z₀ φ₀)) ∧
        (m / s) ^ (G.degree u₀) ≤
          Fintype.card V *
            (2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V *
              #(F₁.image (resMap (G.neighborFinset u₀)))) := by
  rcases exists_minimalAmpleSet_relIndCopyFunSet_fiber_of_lt_add_card
    hm hH_free hs_pos hs_card hs_le_m hs_lt ψ₀ k with
    ⟨u₀, hu₀_deg, R₁, φ₀, hφ₀_I₀, hu₀_R₁, h_fib_eq, h_min, h_amp, h_pow_le⟩
  let I₀ := relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)
  let F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)
  have hu₀_pos : 1 ≤ G.degree u₀ := Nat.pos_of_ne_zero hu₀_deg
  have h_pow_ge : m / s ≤ (m / s) ^ (G.degree u₀) := by
    calc m / s = (m / s) ^ 1 := (pow_one _).symm
      _ ≤ (m / s) ^ (G.degree u₀) := Nat.pow_le_pow_right (Nat.div_pos hs_le_m hs_pos) hu₀_pos
  have h_one_lt : 1 < #(F₁.image (resMap (G.neighborFinset u₀))) := by
    by_contra h_le_one
    rw [Nat.not_lt] at h_le_one
    have h_rhs_le :
        Fintype.card V *
          (2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V *
            #(F₁.image (resMap (G.neighborFinset u₀)))) ≤
        Fintype.card V *
          (2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V) := by
      have h1 := Nat.mul_le_mul_left
        (2 ^ Fintype.card V * (Fintype.card V * k + 1) ^ Fintype.card V) h_le_one
      rw [mul_one] at h1
      exact Nat.mul_le_mul_left (Fintype.card V) h1
    have h_comb := le_trans h_pow_ge (le_trans h_pow_le h_rhs_le)
    omega
  have h_one_lt' : 1 < #(({φ ∈ I₀ | resMap R₁ φ = resMap R₁ φ₀}).image (resMap (G.neighborFinset u₀))) := by
    rwa [h_fib_eq]
  have h_nonempty : (G.neighborFinset u₀ \ R₁).Nonempty :=
    nonempty_sdiff_of_one_lt_card_image_resMap_filter h_one_lt'
  have hF₁_sub : F₁ ⊆ I₀ := by
    change relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁) ⊆ I₀
    rw [← h_fib_eq]
    exact filter_subset _ _
  refine ⟨u₀, hu₀_deg, R₁, φ₀, hφ₀_I₀, hu₀_R₁, h_fib_eq, h_min, h_amp, h_nonempty, ?_, h_pow_le⟩
  intro z₀ hz₀
  have hz₀_not_R₁ : z₀ ∉ R₁ := (Finset.mem_sdiff.mp hz₀).2
  have hz₀_er : z₀ ∈ univ.erase u₀ \ R₁ := by
    have hz₀_N : z₀ ∈ G.neighborFinset u₀ := (Finset.mem_sdiff.mp hz₀).1
    have hz₀_ne : z₀ ≠ u₀ := (G.ne_of_adj ((G.mem_neighborFinset u₀ z₀).mp hz₀_N)).symm
    exact Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hz₀_ne, mem_univ z₀⟩, hz₀_not_R₁⟩
  have h_lt1 := lt_card_image_eval_of_mem_ampleSet h_amp hz₀_not_R₁
  have h_filt_idem : {φ ∈ F₁ | resMap R₁ φ = resMap R₁ φ₀} = F₁ := by
    change {φ ∈ relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁) |
      resMap R₁ φ = resMap R₁ φ₀} =
      relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)
    rw [← h_fib_eq, filter_filter]
    apply filter_congr
    intro φ _
    exact and_self_iff
  change k < #(({φ ∈ F₁ | resMap R₁ φ = resMap R₁ φ₀}).image (fun φ => φ z₀)) at h_lt1
  rw [h_filt_idem] at h_lt1
  have h_lt2 := lt_card_relIndCandSet_inter_of_mem_ampleSet hF₁_sub h_amp hz₀_er
  exact ⟨h_lt1, h_lt2⟩

/-- **Pointwise Common-Neighborhood Footprint Bound inside `relIndCandSet (univ.erase u₀ ∩ R₁)`**:
If `G.Free H`, `φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)`, and
`φ ∈ relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)`, then
`{x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀ | ∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x (φ z)} ⊆
  ((univ.erase u₀ \ R₁) \ G.neighborFinset u₀).image φ` and has cardinality at most
`#((univ.erase u₀ \ R₁) \ G.neighborFinset u₀)`. -/
lemma card_filter_relIndCandSet_forall_adj_le_of_mem_fiber
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {R₁ : Finset V} {ψ₀ φ₀ φ : V → W}
    (hφ₀ : φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀))
    (hφ : φ ∈ relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)) :
    {x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀ |
      ∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x (φ z)} ⊆
      ((univ.erase u₀ \ R₁) \ G.neighborFinset u₀).image φ ∧
    #{x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀ |
      ∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x (φ z)} ≤
      #((univ.erase u₀ \ R₁) \ G.neighborFinset u₀) := by
  have h_empty := relIndCopyFunSet_univ_self_eq_empty hH_free ψ₀
  have hu₀_mem : u₀ ∈ univ \ (univ.erase u₀ ∩ R₁) :=
    Finset.mem_sdiff.mpr ⟨mem_univ u₀, fun h => (mem_erase.mp (mem_inter.mp h).1).1 rfl⟩
  have h_er_eq : (univ \ (univ.erase u₀ ∩ R₁)).erase u₀ = univ.erase u₀ \ R₁ := by
    ext v
    simp only [mem_erase, Finset.mem_sdiff, mem_univ, mem_inter, true_and]
    tauto
  have hφ' : φ ∈ relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀
      ((univ \ (univ.erase u₀ ∩ R₁)).erase u₀) := by
    rwa [h_er_eq]
  have h_sub :
      {x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀ |
        ∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x (φ z)} ⊆
        ((univ.erase u₀ \ R₁) \ G.neighborFinset u₀).image φ := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hx_cand, hx_adj⟩
    have hx_im := mem_image_sdiff_of_mem_relIndCandSet_of_self_eq_empty
      h_empty inter_subset_left (subset_univ _) hφ₀ hu₀_mem hφ' hx_cand (by
        rw [h_er_eq]
        intro z hz
        rcases mem_inter.mp hz with ⟨hz_N, hz_sdiff⟩
        exact hx_adj z (Finset.mem_sdiff.mpr ⟨hz_N, (Finset.mem_sdiff.mp hz_sdiff).2⟩))
    rwa [h_er_eq] at hx_im
  exact ⟨h_sub, le_trans (card_le_card h_sub) card_image_le⟩

/-- **Zero Common-Neighborhood Obstruction when `univ.erase u₀ \ R₁ ⊆ G.neighborFinset u₀`**:
Under the hypotheses of `card_filter_relIndCandSet_forall_adj_le_of_mem_fiber`, if
`univ.erase u₀ \ R₁ ⊆ G.neighborFinset u₀`, then no `x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀`
is adjacent in `H` to `φ z` for all `z ∈ G.neighborFinset u₀ \ R₁`. -/
lemma filter_relIndCandSet_forall_adj_eq_empty_of_sdiff_subset_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {R₁ : Finset V} {ψ₀ φ₀ φ : V → W}
    (hφ₀ : φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀))
    (hφ : φ ∈ relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁))
    (h_sub_N : univ.erase u₀ \ R₁ ⊆ G.neighborFinset u₀) :
    {x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀ |
      ∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x (φ z)} = ∅ := by
  have h_le := (card_filter_relIndCandSet_forall_adj_le_of_mem_fiber hH_free hφ₀ hφ).2
  have h_sdiff_eq : (univ.erase u₀ \ R₁) \ G.neighborFinset u₀ = ∅ :=
    sdiff_eq_empty_iff_subset.mpr h_sub_N
  rw [h_sdiff_eq, card_empty, Nat.le_zero, card_eq_zero] at h_le
  exact h_le

/-- **Bounded Degree from `F₁.image (fun φ => φ z₀)` into `relIndCandSet (univ.erase u₀ ∩ R₁)` when `G.neighborFinset u₀ \ R₁ = {z₀}`**:
If `G.Free H`, `φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)`,
`G.neighborFinset u₀ \ R₁ = {z₀}`, and
`y ∈ (relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)).image (fun φ => φ z₀)`,
then
`#(H.neighborFinset y ∩ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀) ≤
  #((univ.erase u₀ \ R₁) \ G.neighborFinset u₀)`. -/
lemma card_inter_neighborFinset_relIndCandSet_le_of_sdiff_eq_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ : V} {R₁ : Finset V} {ψ₀ φ₀ : V → W}
    (hφ₀ : φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀))
    (h_sdiff : G.neighborFinset u₀ \ R₁ = {z₀})
    {y : W}
    (hy : y ∈ (relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)).image
      (fun φ => φ z₀)) :
    #(H.neighborFinset y ∩ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀) ≤
      #((univ.erase u₀ \ R₁) \ G.neighborFinset u₀) := by
  rcases mem_image.mp hy with ⟨φ, hφ, rfl⟩
  have h_sub : H.neighborFinset (φ z₀) ∩ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀ ⊆
      {x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀ |
        ∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x (φ z)} := by
    intro x hx
    rcases mem_inter.mp hx with ⟨hx_N, hx_cand⟩
    rw [mem_filter]
    refine ⟨hx_cand, fun z hz => ?_⟩
    rw [h_sdiff, mem_singleton] at hz
    subst hz
    exact ((H.mem_neighborFinset (φ z) x).mp hx_N).symm
  exact le_trans (card_le_card h_sub)
    (card_filter_relIndCandSet_forall_adj_le_of_mem_fiber hH_free hφ₀ hφ).2

/-- **Double-Counting Edge Bound Between `relIndCandSet (univ.erase u₀ ∩ R₁)` and `F₁.image (fun φ => φ z₀)`**:
Under the hypotheses of `card_inter_neighborFinset_relIndCandSet_le_of_sdiff_eq_singleton`,
for `F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)`:
`∑ x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀, #(H.neighborFinset x ∩ F₁.image (fun φ => φ z₀)) ≤
  #(F₁.image (fun φ => φ z₀)) * #((univ.erase u₀ \ R₁) \ G.neighborFinset u₀)`. -/
lemma sum_inter_neighborFinset_relIndCandSet_le_of_sdiff_eq_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ : V} {R₁ : Finset V} {ψ₀ φ₀ : V → W}
    (hφ₀ : φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀))
    (h_sdiff : G.neighborFinset u₀ \ R₁ = {z₀}) :
    let F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)
    ∑ x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀,
      #(H.neighborFinset x ∩ F₁.image (fun φ => φ z₀)) ≤
      #(F₁.image (fun φ => φ z₀)) * #((univ.erase u₀ \ R₁) \ G.neighborFinset u₀) := by
  intro F₁
  let C₀ := relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀
  let X₀ := F₁.image (fun φ => φ z₀)
  change ∑ x ∈ C₀, #(H.neighborFinset x ∩ X₀) ≤
    #X₀ * #((univ.erase u₀ \ R₁) \ G.neighborFinset u₀)
  rw [sum_inter_neighborFinset_comm H]
  calc ∑ y ∈ X₀, #(H.neighborFinset y ∩ C₀)
    _ ≤ ∑ _y ∈ X₀, #((univ.erase u₀ \ R₁) \ G.neighborFinset u₀) := by
      apply sum_le_sum
      intro y hy
      exact card_inter_neighborFinset_relIndCandSet_le_of_sdiff_eq_singleton hH_free hφ₀ h_sdiff hy
    _ = #X₀ * #((univ.erase u₀ \ R₁) \ G.neighborFinset u₀) := by
      rw [sum_const, smul_eq_mul]

/-- **Ample Non-Neighbor Lower Bound in `F₁.image (fun φ => φ z₀)` when `G.neighborFinset u₀ \ R₁ = {z₀}`**:
If `G.Free H`, `φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)`,
`G.neighborFinset u₀ \ R₁ = {z₀}`, `F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)`,
`resMap R₁ φ₀ ∈ ampleSet F₁ k R₁`, and
`x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀`, then
`k ≤ #(F₁.image (fun φ => φ z₀) \ H.neighborFinset x)`. -/
lemma le_card_sdiff_neighborFinset_of_mem_relIndCandSet_of_sdiff_eq_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ z₀ : V} {R₁ : Finset V} {ψ₀ φ₀ : V → W} {k : ℕ}
    (hφ₀ : φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀))
    (h_sdiff : G.neighborFinset u₀ \ R₁ = {z₀})
    (h_amp : resMap R₁ φ₀ ∈
      ampleSet (relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)) k R₁)
    {x : W}
    (hx : x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀) :
    let F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)
    k ≤ #(F₁.image (fun φ => φ z₀) \ H.neighborFinset x) := by
  intro F₁
  let Y₀ := F₁.image (fun φ => φ z₀) \ H.neighborFinset x
  change k ≤ #Y₀
  by_contra h_not_le
  have h_lt : #Y₀ < k := Nat.lt_of_not_ge h_not_le
  have h_card_Z : #(insert x Y₀) ≤ k :=
    le_trans (card_insert_le x Y₀) (Nat.succ_le_of_lt h_lt)
  rcases (mem_ampleSet_iff.mp h_amp).2 (insert x Y₀) h_card_Z with ⟨φ, hφ, _, hφ_avoid⟩
  have hz₀_sdiff : z₀ ∈ G.neighborFinset u₀ \ R₁ := by
    rw [h_sdiff]
    exact mem_singleton_self z₀
  have hz₀_not_R₁ : z₀ ∉ R₁ := (Finset.mem_sdiff.mp hz₀_sdiff).2
  have hφz₀_not_Z : φ z₀ ∉ insert x Y₀ := hφ_avoid z₀ hz₀_not_R₁
  have hφz₀_not_Y₀ : φ z₀ ∉ Y₀ := fun h => hφz₀_not_Z (mem_insert_of_mem h)
  have hφz₀_im : φ z₀ ∈ F₁.image (fun ψ => ψ z₀) := mem_image_of_mem (fun ψ => ψ z₀) hφ
  have hφz₀_N : φ z₀ ∈ H.neighborFinset x := by
    by_contra h_not_N
    exact hφz₀_not_Y₀ (Finset.mem_sdiff.mpr ⟨hφz₀_im, h_not_N⟩)
  have hx_filt : x ∈ {x' ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀ |
      ∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x' (φ z)} := by
    rw [mem_filter]
    refine ⟨hx, fun z hz => ?_⟩
    rw [h_sdiff, mem_singleton] at hz
    subst hz
    exact (H.mem_neighborFinset x (φ z)).mp hφz₀_N
  have hx_im := (card_filter_relIndCandSet_forall_adj_le_of_mem_fiber hH_free hφ₀ hφ).1 hx_filt
  rcases mem_image.mp hx_im with ⟨v, hv_sdiff, hφv⟩
  have hv_not_R₁ : v ∉ R₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv_sdiff).1).2
  exact hφ_avoid v hv_not_R₁ (hφv.symm ▸ mem_insert_self x Y₀)

/-- **Universal Ample Non-Neighbor Sum Lower Bound Across `G.neighborFinset u₀ \ R₁`**:
If `G.Free H`, `φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)`,
`F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)`,
`resMap R₁ φ₀ ∈ ampleSet F₁ k R₁`, and
`x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀`, then
`k ≤ ∑ z ∈ G.neighborFinset u₀ \ R₁, #(F₁.image (fun φ => φ z) \ H.neighborFinset x)`. -/
lemma le_sum_card_sdiff_neighborFinset_of_mem_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH_free : G.Free H)
    {u₀ : V} {R₁ : Finset V} {ψ₀ φ₀ : V → W} {k : ℕ}
    (hφ₀ : φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀))
    (h_amp : resMap R₁ φ₀ ∈
      ampleSet (relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)) k R₁)
    {x : W}
    (hx : x ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀) :
    let F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)
    k ≤ ∑ z ∈ G.neighborFinset u₀ \ R₁, #(F₁.image (fun φ => φ z) \ H.neighborFinset x) := by
  intro F₁
  let Y := (G.neighborFinset u₀ \ R₁).biUnion (fun z => F₁.image (fun φ => φ z) \ H.neighborFinset x)
  have hY_le : #Y ≤ ∑ z ∈ G.neighborFinset u₀ \ R₁, #(F₁.image (fun φ => φ z) \ H.neighborFinset x) :=
    card_biUnion_le
  suffices h_k_le : k ≤ #Y from le_trans h_k_le hY_le
  by_contra h_not_le
  have h_lt : #Y < k := Nat.lt_of_not_ge h_not_le
  have h_card_Z : #(insert x Y) ≤ k :=
    le_trans (card_insert_le x Y) (Nat.succ_le_of_lt h_lt)
  rcases (mem_ampleSet_iff.mp h_amp).2 (insert x Y) h_card_Z with ⟨φ, hφ, _, hφ_avoid⟩
  have hx_filt : x ∈ {x' ∈ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) u₀ φ₀ |
      ∀ z ∈ G.neighborFinset u₀ \ R₁, H.Adj x' (φ z)} := by
    rw [mem_filter]
    refine ⟨hx, fun z hz => ?_⟩
    have hz_not_R₁ : z ∉ R₁ := (Finset.mem_sdiff.mp hz).2
    have hφz_not_Z : φ z ∉ insert x Y := hφ_avoid z hz_not_R₁
    have hφz_not_Y : φ z ∉ Y := fun h => hφz_not_Z (mem_insert_of_mem h)
    have hφz_im : φ z ∈ F₁.image (fun ψ => ψ z) := mem_image_of_mem (fun ψ => ψ z) hφ
    have hφz_N : φ z ∈ H.neighborFinset x := by
      by_contra h_not_N
      exact hφz_not_Y (mem_biUnion.mpr ⟨z, hz, Finset.mem_sdiff.mpr ⟨hφz_im, h_not_N⟩⟩)
    exact (H.mem_neighborFinset x (φ z)).mp hφz_N
  have hx_im := (card_filter_relIndCandSet_forall_adj_le_of_mem_fiber hH_free hφ₀ hφ).1 hx_filt
  rcases mem_image.mp hx_im with ⟨v, hv_sdiff, hφv⟩
  have hv_not_R₁ : v ∉ R₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv_sdiff).1).2
  exact hφ_avoid v hv_not_R₁ (hφv.symm ▸ mem_insert_self x Y)

/-- **Fiber Coordinate-Evaluation Inclusion in `relIndCandSet (univ.erase u₀ ∩ R₁)`**:
If `φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀)` and `z ∈ univ.erase u₀ \ R₁`, then
`(relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)).image (fun φ => φ z) ⊆
  relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) z φ₀`
and if `resMap R₁ φ₀ ∈ ampleSet (relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)) k R₁`,
then `k < #(relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) z φ₀)`. -/
lemma image_eval_fiber_subset_relIndCandSet
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {u₀ z : V} {R₁ : Finset V} {ψ₀ φ₀ : V → W} {k : ℕ}
    (hφ₀ : φ₀ ∈ relIndCopyFunSet G H univ ψ₀ (univ.erase u₀))
    (hz : z ∈ univ.erase u₀ \ R₁) :
    let F₁ := relIndCopyFunSet G H (univ \ (univ.erase u₀ ∩ R₁)) φ₀ (univ.erase u₀ \ R₁)
    F₁.image (fun φ => φ z) ⊆ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) z φ₀ ∧
      (resMap R₁ φ₀ ∈ ampleSet F₁ k R₁ →
        k < #(relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) z φ₀)) := by
  intro F₁
  have h_sub : F₁.image (fun φ => φ z) ⊆ relIndCandSet G H univ ψ₀ (univ.erase u₀ ∩ R₁) z φ₀ := by
    rw [← boundaryCandSet_sdiff_eq_relIndCandSet (subset_univ (univ.erase u₀)) hφ₀ z]
    intro y hy
    rcases mem_image.mp hy with ⟨φ, hφ, rfl⟩
    exact (mem_relIndCopyFunSet_iff.mp hφ).2.2.1 z hz
  refine ⟨h_sub, fun h_amp => ?_⟩
  have hz_not_R₁ : z ∉ R₁ := (Finset.mem_sdiff.mp hz).2
  have h_lt : k < #(F₁.image (fun φ => φ z)) := by
    have h_lt_f := lt_card_image_eval_of_mem_ampleSet h_amp hz_not_R₁
    have h_eq : {φ ∈ F₁ | resMap R₁ φ = resMap R₁ φ₀} = F₁ := by
      rw [filter_eq_self]
      intro φ hφ
      have h_fix := (mem_relIndCopyFunSet_iff.mp hφ).2.2.2
      rw [resMap_eq_iff]
      intro v hv
      by_cases hv_u₀ : v = u₀
      · subst hv_u₀
        exact h_fix v (fun h => (mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl)
      · exact h_fix v (fun h => (Finset.mem_sdiff.mp h).2 hv)
    rwa [h_eq] at h_lt_f
  exact lt_of_lt_of_le h_lt (card_le_card h_sub)

end Erdos713
