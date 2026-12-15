import FormalConjecturesUtil

/-!
# Product Capacity $\kappa(U) = \alpha(U)\omega(U)$ and Semi-Pure Superadditivity

This file formalizes the induced independence number `alphaSet G U`, induced clique number
`omegaSet G U`, product capacity `kappaSet G U := alphaSet G U * omegaSet G U`, monotonicity,
and the 3-line semi-pure monotone superadditivity inequality
`kappaSet G (A ∪ B) ≥ kappaSet G A' + kappaSet G B'`.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open Classical
open Finset
open SimpleGraph

namespace Erdos61

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The independence number of the subgraph of `G` induced on `U : Finset V`. -/
noncomputable def alphaSet (G : SimpleGraph V) (U : Finset V) : ℕ :=
  (U.powerset.filter (fun S : Finset V => G.IsIndepSet (S : Set V))).sup Finset.card

/-- The clique number of the subgraph of `G` induced on `U : Finset V`. -/
noncomputable def omegaSet (G : SimpleGraph V) (U : Finset V) : ℕ :=
  (U.powerset.filter (fun S : Finset V => G.IsClique (S : Set V))).sup Finset.card

/-- The product capacity $\kappa(U) = \alpha(U)\omega(U)$ of `U : Finset V` in `G`. -/
noncomputable def kappaSet (G : SimpleGraph V) (U : Finset V) : ℕ :=
  alphaSet G U * omegaSet G U

lemma empty_mem_indep_filter (G : SimpleGraph V) (U : Finset V) :
    ∅ ∈ U.powerset.filter (fun S : Finset V => G.IsIndepSet (S : Set V)) := by
  simp [Finset.mem_filter, Finset.mem_powerset]

lemma empty_mem_clique_filter (G : SimpleGraph V) (U : Finset V) :
    ∅ ∈ U.powerset.filter (fun S : Finset V => G.IsClique (S : Set V)) := by
  simp [Finset.mem_filter, Finset.mem_powerset]

lemma card_le_alphaSet {G : SimpleGraph V} {U S : Finset V}
    (hSU : S ⊆ U) (hS : G.IsIndepSet (S : Set V)) :
    S.card ≤ alphaSet G U :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, hS⟩)

lemma card_le_omegaSet {G : SimpleGraph V} {U S : Finset V}
    (hSU : S ⊆ U) (hS : G.IsClique (S : Set V)) :
    S.card ≤ omegaSet G U :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, hS⟩)

lemma exists_indepSet_card_eq_alphaSet (G : SimpleGraph V) (U : Finset V) :
    ∃ S ⊆ U, G.IsIndepSet (S : Set V) ∧ S.card = alphaSet G U := by
  unfold alphaSet
  obtain ⟨S, hSF, hScard⟩ :=
    Finset.exists_mem_eq_sup _ ⟨∅, empty_mem_indep_filter G U⟩ Finset.card
  obtain ⟨hSU, hSind⟩ := Finset.mem_filter.mp hSF
  exact ⟨S, Finset.mem_powerset.mp hSU, hSind, hScard.symm⟩

lemma exists_clique_card_eq_omegaSet (G : SimpleGraph V) (U : Finset V) :
    ∃ S ⊆ U, G.IsClique (S : Set V) ∧ S.card = omegaSet G U := by
  unfold omegaSet
  obtain ⟨S, hSF, hScard⟩ :=
    Finset.exists_mem_eq_sup _ ⟨∅, empty_mem_clique_filter G U⟩ Finset.card
  obtain ⟨hSU, hSclq⟩ := Finset.mem_filter.mp hSF
  exact ⟨S, Finset.mem_powerset.mp hSU, hSclq, hScard.symm⟩

lemma alphaSet_mono {G : SimpleGraph V} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    alphaSet G U₁ ≤ alphaSet G U₂ := by
  obtain ⟨S, hSU₁, hSind, hScard⟩ := exists_indepSet_card_eq_alphaSet G U₁
  rw [← hScard]
  exact card_le_alphaSet (hSU₁.trans h) hSind

lemma omegaSet_mono {G : SimpleGraph V} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    omegaSet G U₁ ≤ omegaSet G U₂ := by
  obtain ⟨S, hSU₁, hSclq, hScard⟩ := exists_clique_card_eq_omegaSet G U₁
  rw [← hScard]
  exact card_le_omegaSet (hSU₁.trans h) hSclq

lemma kappaSet_mono {G : SimpleGraph V} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    kappaSet G U₁ ≤ kappaSet G U₂ :=
  Nat.mul_le_mul (alphaSet_mono h) (omegaSet_mono h)

lemma alphaSet_pos {G : SimpleGraph V} {U : Finset V} (hU : U.Nonempty) :
    1 ≤ alphaSet G U := by
  obtain ⟨v, hv⟩ := hU
  have hsub : ({v} : Finset V) ⊆ U := Finset.singleton_subset_iff.mpr hv
  have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by
    simp [SimpleGraph.isIndepSet_iff]
  simpa using card_le_alphaSet hsub hind

lemma omegaSet_pos {G : SimpleGraph V} {U : Finset V} (hU : U.Nonempty) :
    1 ≤ omegaSet G U := by
  obtain ⟨v, hv⟩ := hU
  have hsub : ({v} : Finset V) ⊆ U := Finset.singleton_subset_iff.mpr hv
  have hclq : G.IsClique (({v} : Finset V) : Set V) := by
    simp [SimpleGraph.isClique_iff]
  simpa using card_le_omegaSet hsub hclq

/-- A pair `(A, B)` of disjoint vertex sets is `0`-semi-pure if there is an independent set
`I ⊆ A` of size `alphaSet G A` with no edges in `G` to `B`. -/
def IsSemiPure0 (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = alphaSet G A ∧
    ∀ u ∈ I, ∀ v ∈ B, ¬G.Adj u v

/-- A pair `(A, B)` of disjoint vertex sets is `1`-semi-pure if there is a clique
`I ⊆ A` of size `omegaSet G A` that is complete in `G` to `B`. -/
def IsSemiPure1 (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∃ I ⊆ A, G.IsClique (I : Set V) ∧ I.card = omegaSet G A ∧
    ∀ u ∈ I, ∀ v ∈ B, G.Adj u v

/-- A pair `(A, B)` is semi-pure if it is `0`-semi-pure or `1`-semi-pure. -/
def IsSemiPure (G : SimpleGraph V) (A B : Finset V) : Prop :=
  IsSemiPure0 G A B ∨ IsSemiPure1 G A B

lemma IsSemiPure0.subset_right {G : SimpleGraph V} {A B B' : Finset V}
    (h : IsSemiPure0 G A B) (hB : B' ⊆ B) : IsSemiPure0 G A B' := by
  rcases h with ⟨hdisj, I, hIA, hIind, hIcard, hanti⟩
  exact ⟨hdisj.mono_right hB, I, hIA, hIind, hIcard, fun u hu v hv => hanti u hu v (hB hv)⟩

lemma IsSemiPure1.subset_right {G : SimpleGraph V} {A B B' : Finset V}
    (h : IsSemiPure1 G A B) (hB : B' ⊆ B) : IsSemiPure1 G A B' := by
  rcases h with ⟨hdisj, I, hIA, hIclq, hIcard, hcomp⟩
  exact ⟨hdisj.mono_right hB, I, hIA, hIclq, hIcard, fun u hu v hv => hcomp u hu v (hB hv)⟩

lemma IsSemiPure.subset_right {G : SimpleGraph V} {A B B' : Finset V}
    (h : IsSemiPure G A B) (hB : B' ⊆ B) : IsSemiPure G A B' :=
  h.elim (fun h0 => Or.inl (h0.subset_right hB)) (fun h1 => Or.inr (h1.subset_right hB))

lemma alphaSet_add_le_of_isSemiPure0 {G : SimpleGraph V} {A B : Finset V}
    (h : IsSemiPure0 G A B) :
    alphaSet G A + alphaSet G B ≤ alphaSet G (A ∪ B) := by
  rcases h with ⟨hdisj, I, hIA, hIind, hIcard, hanti⟩
  obtain ⟨J, hJB, hJind, hJcard⟩ := exists_indepSet_card_eq_alphaSet G B
  have hIJ_sub : I ∪ J ⊆ A ∪ B := Finset.union_subset_union hIA hJB
  have hIJ_disj : Disjoint I J := hdisj.mono hIA hJB
  have hIJ_ind : G.IsIndepSet ((I ∪ J : Finset V) : Set V) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_union] at hu hv
    rcases hu with huI | huJ <;> rcases hv with hvI | hvJ
    · exact hIind huI hvI huv
    · exact hanti u huI v (hJB hvJ)
    · exact fun hadj => hanti v hvI u (hJB huJ) hadj.symm
    · exact hJind huJ hvJ huv
  have hle := card_le_alphaSet hIJ_sub hIJ_ind
  rw [Finset.card_union_of_disjoint hIJ_disj, hIcard, hJcard] at hle
  exact hle

lemma omegaSet_add_le_of_isSemiPure1 {G : SimpleGraph V} {A B : Finset V}
    (h : IsSemiPure1 G A B) :
    omegaSet G A + omegaSet G B ≤ omegaSet G (A ∪ B) := by
  rcases h with ⟨hdisj, I, hIA, hIclq, hIcard, hcomp⟩
  obtain ⟨J, hJB, hJclq, hJcard⟩ := exists_clique_card_eq_omegaSet G B
  have hIJ_sub : I ∪ J ⊆ A ∪ B := Finset.union_subset_union hIA hJB
  have hIJ_disj : Disjoint I J := hdisj.mono hIA hJB
  have hIJ_clq : G.IsClique ((I ∪ J : Finset V) : Set V) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_union] at hu hv
    rcases hu with huI | huJ <;> rcases hv with hvI | hvJ
    · exact hIclq huI hvI huv
    · exact hcomp u huI v (hJB hvJ)
    · exact (hcomp v hvI u (hJB huJ)).symm
    · exact hJclq huJ hvJ huv
  have hle := card_le_omegaSet hIJ_sub hIJ_clq
  rw [Finset.card_union_of_disjoint hIJ_disj, hIcard, hJcard] at hle
  exact hle

/-- Superadditivity of $\kappa = \alpha \cdot \omega$ on any semi-pure pair `(A, B)`. -/
theorem kappaSet_add_le_of_isSemiPure {G : SimpleGraph V} {A B : Finset V}
    (h : IsSemiPure G A B) :
    kappaSet G A + kappaSet G B ≤ kappaSet G (A ∪ B) := by
  unfold kappaSet
  rcases h with h0 | h1
  · calc
      alphaSet G A * omegaSet G A + alphaSet G B * omegaSet G B
        ≤ alphaSet G A * omegaSet G (A ∪ B) + alphaSet G B * omegaSet G (A ∪ B) :=
          Nat.add_le_add
            (Nat.mul_le_mul_left _ (omegaSet_mono Finset.subset_union_left))
            (Nat.mul_le_mul_left _ (omegaSet_mono Finset.subset_union_right))
      _ = (alphaSet G A + alphaSet G B) * omegaSet G (A ∪ B) := by ring
      _ ≤ alphaSet G (A ∪ B) * omegaSet G (A ∪ B) :=
          Nat.mul_le_mul_right _ (alphaSet_add_le_of_isSemiPure0 h0)
  · calc
      alphaSet G A * omegaSet G A + alphaSet G B * omegaSet G B
        ≤ alphaSet G (A ∪ B) * omegaSet G A + alphaSet G (A ∪ B) * omegaSet G B :=
          Nat.add_le_add
            (Nat.mul_le_mul_right _ (alphaSet_mono Finset.subset_union_left))
            (Nat.mul_le_mul_right _ (alphaSet_mono Finset.subset_union_right))
      _ = alphaSet G (A ∪ B) * (omegaSet G A + omegaSet G B) := by ring
      _ ≤ alphaSet G (A ∪ B) * omegaSet G (A ∪ B) :=
          Nat.mul_le_mul_left _ (omegaSet_add_le_of_isSemiPure1 h1)

/-- The 3-line semi-pure monotone superadditivity inequality:
if `(A, B)` is semi-pure and `A' ⊆ A`, `B' ⊆ B`, then
`kappaSet G A' + kappaSet G B' ≤ kappaSet G (A ∪ B)`. -/
theorem kappaSet_add_le_of_isSemiPure_subsets {G : SimpleGraph V} {A B A' B' : Finset V}
    (h : IsSemiPure G A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    kappaSet G A' + kappaSet G B' ≤ kappaSet G (A ∪ B) := by
  calc
    kappaSet G A' + kappaSet G B'
      ≤ kappaSet G A + kappaSet G B' := Nat.add_le_add_right (kappaSet_mono hA) _
    _ ≤ kappaSet G (A ∪ B') := kappaSet_add_le_of_isSemiPure (h.subset_right hB)
    _ ≤ kappaSet G (A ∪ B) := kappaSet_mono (Finset.union_subset_union_right hB)

lemma alphaSet_le_indepNum (G : SimpleGraph V) (U : Finset V) :
    alphaSet G U ≤ G.indepNum := by
  obtain ⟨S, _, hSind, hScard⟩ := exists_indepSet_card_eq_alphaSet G U
  rw [← hScard]
  exact hSind.card_le_indepNum

lemma omegaSet_le_cliqueNum (G : SimpleGraph V) (U : Finset V) :
    omegaSet G U ≤ G.cliqueNum := by
  obtain ⟨S, _, hSclq, hScard⟩ := exists_clique_card_eq_omegaSet G U
  rw [← hScard]
  exact hSclq.card_le_cliqueNum

/-- Scale-free tautology (`SEMI-PURE-OR-COVER`) for sign `0`:
Given disjoint `A, B`, there exists a maximum independent set `I ⊆ A` such that
`B' := B.filter (fun v => ∀ u ∈ I, ¬G.Adj u v)` forms a `0`-semi-pure pair `(A, B')`. -/
lemma exists_isSemiPure0_filter {G : SimpleGraph V} {A B : Finset V} (hAB : Disjoint A B) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = alphaSet G A ∧
      IsSemiPure0 G A (B.filter (fun v => ∀ u ∈ I, ¬G.Adj u v)) := by
  obtain ⟨I, hIA, hIind, hIcard⟩ := exists_indepSet_card_eq_alphaSet G A
  refine ⟨I, hIA, hIind, hIcard, ?_⟩
  refine ⟨hAB.mono_right (Finset.filter_subset _ _), I, hIA, hIind, hIcard, ?_⟩
  intro u hu v hv
  exact (Finset.mem_filter.mp hv).2 u hu

/-- Scale-free tautology (`SEMI-PURE-OR-COVER`) for sign `1`:
Given disjoint `A, B`, there exists a maximum clique `I ⊆ A` such that
`B' := B.filter (fun v => ∀ u ∈ I, G.Adj u v)` forms a `1`-semi-pure pair `(A, B')`. -/
lemma exists_isSemiPure1_filter {G : SimpleGraph V} {A B : Finset V} (hAB : Disjoint A B) :
    ∃ I ⊆ A, G.IsClique (I : Set V) ∧ I.card = omegaSet G A ∧
      IsSemiPure1 G A (B.filter (fun v => ∀ u ∈ I, G.Adj u v)) := by
  obtain ⟨I, hIA, hIclq, hIcard⟩ := exists_clique_card_eq_omegaSet G A
  refine ⟨I, hIA, hIclq, hIcard, ?_⟩
  refine ⟨hAB.mono_right (Finset.filter_subset _ _), I, hIA, hIclq, hIcard, ?_⟩
  intro u hu v hv
  exact (Finset.mem_filter.mp hv).2 u hu

/-- A subset `Ustar : Finset V` is `τ`-critical in `G` if `Ustar` is nonempty,
`kappaSet G Ustar < Ustar.card ^ τ`, and every nonempty proper subset `W ⊂ Ustar`
satisfies `W.card ^ τ ≤ kappaSet G W`. -/
def IsTauCriticalSet (G : SimpleGraph V) (τ : ℝ) (Ustar : Finset V) : Prop :=
  Ustar.Nonempty ∧
  (kappaSet G Ustar : ℝ) < (Ustar.card : ℝ) ^ τ ∧
  ∀ W : Finset V, W.Nonempty → W ⊂ Ustar → (W.card : ℝ) ^ τ ≤ (kappaSet G W : ℝ)

/-- Every nonempty vertex set `U₀` with `kappaSet G U₀ < U₀.card ^ τ` contains a
`τ`-critical subset `Ustar ⊆ U₀`. -/
lemma exists_isTauCriticalSet {G : SimpleGraph V} {τ : ℝ} {U₀ : Finset V}
    (hU₀ : U₀.Nonempty) (hlt : (kappaSet G U₀ : ℝ) < (U₀.card : ℝ) ^ τ) :
    ∃ Ustar ⊆ U₀, IsTauCriticalSet G τ Ustar := by
  classical
  revert hU₀ hlt
  refine Finset.strongInductionOn U₀ (fun U ih hU hlt => ?_)
  by_cases hcrit : ∀ W : Finset V, W.Nonempty → W ⊂ U → (W.card : ℝ) ^ τ ≤ (kappaSet G W : ℝ)
  · exact ⟨U, Finset.Subset.rfl, hU, hlt, hcrit⟩
  · push Not at hcrit
    obtain ⟨W, hWne, hWU, hWlt⟩ := hcrit
    obtain ⟨Ustar, hUstarW, hUstarCrit⟩ := ih W hWU hWne hWlt
    exact ⟨Ustar, hUstarW.trans hWU.subset, hUstarCrit⟩

lemma kappaSet_singleton (G : SimpleGraph V) (v : V) :
    kappaSet G {v} = 1 := by
  have h1 : alphaSet G {v} ≤ 1 := by
    obtain ⟨S, hSv, _, hScard⟩ := exists_indepSet_card_eq_alphaSet G {v}
    rw [← hScard]
    exact (Finset.card_le_card hSv).trans (by simp)
  have h2 : 1 ≤ alphaSet G {v} := alphaSet_pos (Finset.singleton_nonempty v)
  have h3 : omegaSet G {v} ≤ 1 := by
    obtain ⟨S, hSv, _, hScard⟩ := exists_clique_card_eq_omegaSet G {v}
    rw [← hScard]
    exact (Finset.card_le_card hSv).trans (by simp)
  have h4 : 1 ≤ omegaSet G {v} := omegaSet_pos (Finset.singleton_nonempty v)
  have hA : alphaSet G {v} = 1 := le_antisymm h1 h2
  have hO : omegaSet G {v} = 1 := le_antisymm h3 h4
  simp [kappaSet, hA, hO]

lemma two_le_card_of_isTauCriticalSet {G : SimpleGraph V} {τ : ℝ} {Ustar : Finset V}
    (h : IsTauCriticalSet G τ Ustar) :
    2 ≤ Ustar.card := by
  have hpos : 1 ≤ Ustar.card := Finset.Nonempty.card_pos h.1
  by_contra hlt2
  have heq1 : Ustar.card = 1 := by omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp heq1
  have hlt := h.2.1
  rw [hv, kappaSet_singleton, Finset.card_singleton] at hlt
  simp at hlt

lemma alphaSet_lt_of_isTauCriticalSet {G : SimpleGraph V} {τ : ℝ} {Ustar : Finset V}
    (h : IsTauCriticalSet G τ Ustar) :
    (alphaSet G Ustar : ℝ) < (Ustar.card : ℝ) ^ τ := by
  have hpos : 1 ≤ omegaSet G Ustar := omegaSet_pos h.1
  have hle : alphaSet G Ustar ≤ kappaSet G Ustar := by
    unfold kappaSet
    exact Nat.le_mul_of_pos_right _ hpos
  exact lt_of_le_of_lt (Nat.cast_le.mpr hle) h.2.1

lemma omegaSet_lt_of_isTauCriticalSet {G : SimpleGraph V} {τ : ℝ} {Ustar : Finset V}
    (h : IsTauCriticalSet G τ Ustar) :
    (omegaSet G Ustar : ℝ) < (Ustar.card : ℝ) ^ τ := by
  have hpos : 1 ≤ alphaSet G Ustar := alphaSet_pos h.1
  have hle : omegaSet G Ustar ≤ kappaSet G Ustar := by
    unfold kappaSet
    exact Nat.le_mul_of_pos_left _ hpos
  exact lt_of_le_of_lt (Nat.cast_le.mpr hle) h.2.1

lemma rpow_le_kappaSet_of_ssubset {G : SimpleGraph V} {τ : ℝ} {Ustar W : Finset V}
    (h : IsTauCriticalSet G τ Ustar) (hWne : W.Nonempty) (hW : W ⊂ Ustar) :
    (W.card : ℝ) ^ τ ≤ (kappaSet G W : ℝ) :=
  h.2.2 W hWne hW

lemma ssubset_of_disjoint_nonempty {Ustar A B : Finset V}
    (hA : A ⊆ Ustar) (hB : B ⊆ Ustar) (hAB : Disjoint A B) (hBne : B.Nonempty) :
    A ⊂ Ustar := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hA, ?_⟩
  intro hEq
  subst hEq
  obtain ⟨b, hb⟩ := hBne
  exact Finset.disjoint_left.mp hAB (hB hb) hb

/-- In a `τ`-critical set `Ustar`, any semi-pure pair `(A, B)` of nonempty subsets of `Ustar`
satisfies `A.card ^ τ + B.card ^ τ < Ustar.card ^ τ`. -/
theorem rpow_add_rpow_lt_of_isSemiPure {G : SimpleGraph V} {τ : ℝ} {Ustar A B : Finset V}
    (hcrit : IsTauCriticalSet G τ Ustar)
    (hsp : IsSemiPure G A B)
    (hAU : A ⊆ Ustar) (hBU : B ⊆ Ustar)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (A.card : ℝ) ^ τ + (B.card : ℝ) ^ τ < (Ustar.card : ℝ) ^ τ := by
  have hAB : Disjoint A B := by
    rcases hsp with h0 | h1
    · exact h0.1
    · exact h1.1
  have hAss : A ⊂ Ustar := ssubset_of_disjoint_nonempty hAU hBU hAB hBne
  have hBss : B ⊂ Ustar := ssubset_of_disjoint_nonempty hBU hAU hAB.symm hAne
  have hAk : (A.card : ℝ) ^ τ ≤ (kappaSet G A : ℝ) := hcrit.2.2 A hAne hAss
  have hBk : (B.card : ℝ) ^ τ ≤ (kappaSet G B : ℝ) := hcrit.2.2 B hBne hBss
  have hsum : kappaSet G A + kappaSet G B ≤ kappaSet G Ustar :=
    (kappaSet_add_le_of_isSemiPure hsp).trans (kappaSet_mono (Finset.union_subset hAU hBU))
  have hsumR : (kappaSet G A : ℝ) + (kappaSet G B : ℝ) ≤ (kappaSet G Ustar : ℝ) := by
    exact_mod_cast hsum
  linarith [hcrit.2.1]

/-- For a subset `I ⊆ U` and `u ∈ I`, `privateNeigh G U I u` is the set of vertices in `U \ I`
that have no neighbors in `I \ {u}`. -/
noncomputable def privateNeigh (G : SimpleGraph V) (U I : Finset V) (u : V) : Finset V :=
  (U \ I).filter (fun x => ∀ v ∈ I.erase u, ¬G.Adj x v)

lemma privateNeigh_subset (G : SimpleGraph V) (U I : Finset V) (u : V) :
    privateNeigh G U I u ⊆ U :=
  (Finset.filter_subset _ _).trans Finset.sdiff_subset

/-- Private Neighbour Clique Lemma (`isClique_privateNeigh`):
In any graph `G` and any subset `U ⊆ V`, if `I ⊆ U` is a maximum independent set of `U`
(`I.card = alphaSet G U`), then for every `u ∈ I`, `privateNeigh G U I u` is a clique in `G`. -/
theorem isClique_privateNeigh {G : SimpleGraph V} {U I : Finset V} {u : V}
    (hIU : I ⊆ U) (hIind : G.IsIndepSet (I : Set V)) (hIcard : I.card = alphaSet G U)
    (hu : u ∈ I) :
    G.IsClique ((privateNeigh G U I u) : Set V) := by
  intro x hx y hy hxy
  simp only [privateNeigh, Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hx hy
  by_contra hnadj
  let I' : Finset V := insert x (insert y (I.erase u))
  have hI'U : I' ⊆ U := by
    intro z hz
    simp only [I', Finset.mem_insert, Finset.mem_erase] at hz
    rcases hz with rfl | rfl | ⟨_, hzI⟩
    · exact hx.1.1
    · exact hy.1.1
    · exact hIU hzI
  have hI'ind : G.IsIndepSet (I' : Set V) := by
    intro a ha b hb hab
    simp only [I', Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at ha hb
    rcases ha with rfl | rfl | ⟨hau, haI⟩ <;> rcases hb with rfl | rfl | ⟨hbu, hbI⟩
    · exact absurd rfl hab
    · exact hnadj
    · exact hx.2 b (Finset.mem_erase.mpr ⟨hbu, hbI⟩)
    · exact fun h => hnadj h.symm
    · exact absurd rfl hab
    · exact hy.2 b (Finset.mem_erase.mpr ⟨hbu, hbI⟩)
    · exact fun h => hx.2 a (Finset.mem_erase.mpr ⟨hau, haI⟩) h.symm
    · exact fun h => hy.2 a (Finset.mem_erase.mpr ⟨hau, haI⟩) h.symm
    · exact hIind haI hbI hab
  have hy_not_mem : y ∉ I.erase u := fun h => hy.1.2 (Finset.mem_of_mem_erase h)
  have hx_not_mem : x ∉ insert y (I.erase u) := by
    simp only [Finset.mem_insert]
    rintro (rfl | h)
    · exact hxy rfl
    · exact hx.1.2 (Finset.mem_of_mem_erase h)
  have hcard1 : (insert y (I.erase u)).card = I.card := by
    rw [Finset.card_insert_of_notMem hy_not_mem, Finset.card_erase_add_one hu]
  have hcard2 : I'.card = alphaSet G U + 1 := by
    dsimp [I']
    rw [Finset.card_insert_of_notMem hx_not_mem, hcard1, hIcard]
  have hle := card_le_alphaSet hI'U hI'ind
  omega

/-- For any maximum independent set `I ⊆ U` (`I.card = alphaSet G U`) and any `u ∈ I`,
`(privateNeigh G U I u).card ≤ omegaSet G U`. -/
theorem card_privateNeigh_le_omegaSet {G : SimpleGraph V} {U I : Finset V} {u : V}
    (hIU : I ⊆ U) (hIind : G.IsIndepSet (I : Set V)) (hIcard : I.card = alphaSet G U)
    (hu : u ∈ I) :
    (privateNeigh G U I u).card ≤ omegaSet G U :=
  card_le_omegaSet (privateNeigh_subset G U I u) (isClique_privateNeigh hIU hIind hIcard hu)

/-- The common neighborhood in `U` of two vertices `u, v : V`. -/
noncomputable def commonNeigh (G : SimpleGraph V) (U : Finset V) (u v : V) : Finset V :=
  U.filter (fun x => G.Adj x u ∧ G.Adj x v)

/-- Every vertex `x ∈ U \ I` outside a maximum independent set `I ⊆ U` has at least one
neighbor in `I`. -/
lemma exists_adj_of_notMem_max_indepSet {G : SimpleGraph V} {U I : Finset V} {x : V}
    (hIU : I ⊆ U) (hIind : G.IsIndepSet (I : Set V)) (hIcard : I.card = alphaSet G U)
    (hxU : x ∈ U) (hxI : x ∉ I) :
    ∃ u ∈ I, G.Adj x u := by
  by_contra! hnone
  let I' : Finset V := insert x I
  have hI'U : I' ⊆ U := Finset.insert_subset hxU hIU
  have hI'ind : G.IsIndepSet (I' : Set V) := by
    intro a ha b hb hab
    simp only [I', Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | haI <;> rcases hb with rfl | hbI
    · exact absurd rfl hab
    · exact hnone b hbI
    · exact fun h => hnone a haI h.symm
    · exact hIind haI hbI hab
  have hcard : I'.card = alphaSet G U + 1 := by
    dsimp [I']
    rw [Finset.card_insert_of_notMem hxI, hIcard]
  have hle := card_le_alphaSet hI'U hI'ind
  omega

/-- Universal Maximum Independent Set Decomposition (`subset_union_privateNeigh_commonNeigh`):
For any maximum independent set `I ⊆ U`, every vertex in `U` belongs either to `I`, to
`privateNeigh G U I u` for some `u ∈ I`, or to `commonNeigh G U u v` for some `(u, v) ∈ I.offDiag`. -/
theorem subset_union_privateNeigh_commonNeigh {G : SimpleGraph V} {U I : Finset V}
    (hIU : I ⊆ U) (hIind : G.IsIndepSet (I : Set V)) (hIcard : I.card = alphaSet G U) :
    U ⊆ I ∪ I.biUnion (privateNeigh G U I) ∪
      I.offDiag.biUnion (fun p => commonNeigh G U p.1 p.2) := by
  intro x hxU
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_offDiag, Prod.exists]
  by_cases hxI : x ∈ I
  · exact Or.inl (Or.inl hxI)
  · obtain ⟨u, huI, hxu⟩ := exists_adj_of_notMem_max_indepSet hIU hIind hIcard hxU hxI
    by_cases hpriv : ∀ v ∈ I.erase u, ¬G.Adj x v
    · refine Or.inl (Or.inr ⟨u, huI, ?_⟩)
      simp only [privateNeigh, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨⟨hxU, hxI⟩, hpriv⟩
    · push Not at hpriv
      obtain ⟨v, hv, hxv⟩ := hpriv
      obtain ⟨hvu, hvI⟩ := Finset.mem_erase.mp hv
      refine Or.inr ⟨u, v, ⟨huI, hvI, hvu.symm⟩, ?_⟩
      simp only [commonNeigh, Finset.mem_filter]
      exact ⟨hxU, hxu, hxv⟩

/-- Universal Common-Neighborhood Capacity Bound (`card_le_add_mul_of_commonNeigh_le`):
If every pair of distinct vertices `u ≠ v` in a maximum independent set `I ⊆ U` has at most `D`
common neighbors in `U`, then `U.card ≤ alphaSet G U + kappaSet G U + (alphaSet G U) ^ 2 * D`. -/
theorem card_le_add_mul_of_commonNeigh_le {G : SimpleGraph V} {U I : Finset V} {D : ℕ}
    (hIU : I ⊆ U) (hIind : G.IsIndepSet (I : Set V)) (hIcard : I.card = alphaSet G U)
    (hcomm : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → (commonNeigh G U u v).card ≤ D) :
    U.card ≤ alphaSet G U + kappaSet G U + (alphaSet G U) ^ 2 * D := by
  have hsub := subset_union_privateNeigh_commonNeigh hIU hIind hIcard
  have hcard_union : U.card ≤
      I.card + (I.biUnion (privateNeigh G U I)).card +
      (I.offDiag.biUnion (fun p => commonNeigh G U p.1 p.2)).card := by
    calc
      U.card ≤ (I ∪ I.biUnion (privateNeigh G U I) ∪
          I.offDiag.biUnion (fun p => commonNeigh G U p.1 p.2)).card :=
        Finset.card_le_card hsub
      _ ≤ (I ∪ I.biUnion (privateNeigh G U I)).card +
          (I.offDiag.biUnion (fun p => commonNeigh G U p.1 p.2)).card :=
        Finset.card_union_le _ _
      _ ≤ I.card + (I.biUnion (privateNeigh G U I)).card +
          (I.offDiag.biUnion (fun p => commonNeigh G U p.1 p.2)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hpriv_le : (I.biUnion (privateNeigh G U I)).card ≤ kappaSet G U := by
    calc
      (I.biUnion (privateNeigh G U I)).card
        ≤ ∑ u ∈ I, (privateNeigh G U I u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ I, omegaSet G U :=
        Finset.sum_le_sum (fun u hu => card_privateNeigh_le_omegaSet hIU hIind hIcard hu)
      _ = I.card * omegaSet G U := by simp
      _ = kappaSet G U := by rw [hIcard, kappaSet]
  have hcomm_le : (I.offDiag.biUnion (fun p => commonNeigh G U p.1 p.2)).card ≤
      (alphaSet G U) ^ 2 * D := by
    calc
      (I.offDiag.biUnion (fun p => commonNeigh G U p.1 p.2)).card
        ≤ ∑ p ∈ I.offDiag, (commonNeigh G U p.1 p.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ I.offDiag, D := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
        exact hcomm p.1 hp1 p.2 hp2 hne
      _ = I.offDiag.card * D := by simp
      _ ≤ (I.card * I.card) * D := by
        refine Nat.mul_le_mul_right D ?_
        rw [Finset.offDiag_card]
        exact Nat.sub_le _ _
      _ = (alphaSet G U) ^ 2 * D := by rw [hIcard, sq]
  omega

end Erdos61
