import Mathlib
import Submission.CollisionTriangle
import Submission.ShortInterval
import Submission.HarmonicBounds
import Submission.PowerAbsorption
import Submission.DiagonalFree

/-! Finite probabilistic alteration, phrased with finite counting. -/
namespace Erdos773Alteration

open scoped BigOperators

/-- Remove at most one vertex per bad edge to leave an independent set. -/
theorem remove_one_per_edge {α : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α))
    (hE : ∀ e ∈ E, e.Nonempty) :
    ∃ I : Finset α, I ⊆ V ∧ (∀ e ∈ E, ¬ e ⊆ I) ∧
      V.card ≤ I.card + (E.filter fun e => e ⊆ V).card := by
  classical
  let E' := E.filter fun e => e ⊆ V
  have hpick : ∀ e : {e // e ∈ E'}, e.val.Nonempty := by
    intro e
    exact hE e.val (Finset.mem_filter.mp e.property).1
  let pick : {e // e ∈ E'} → α := fun e => Classical.choose (hpick e)
  have hmem (e : {e // e ∈ E'}) : pick e ∈ e.val := Classical.choose_spec (hpick e)
  let D : Finset α := E'.attach.image pick
  let I := V \ D
  have hD : D.card ≤ E'.card := by
    dsimp [D]
    simpa using (Finset.card_image_le (s := E'.attach) (f := pick))
  have hI : I.card + (V ∩ D).card = V.card := by
    exact Finset.card_sdiff_add_card_inter V D
  have hDI : (V ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
  refine ⟨I, Finset.sdiff_subset, ?_, ?_⟩
  · intro e he hesub
    have he' : e ∈ E' := Finset.mem_filter.mpr ⟨he, hesub.trans Finset.sdiff_subset⟩
    let ee : {e // e ∈ E'} := ⟨e, he'⟩
    have hpD : pick ee ∈ D := by
      apply Finset.mem_image.mpr
      exact ⟨ee, Finset.mem_attach E' ee, rfl⟩
    have hpI : pick ee ∈ I := hesub (hmem ee)
    exact (Finset.mem_sdiff.mp hpI).2 hpD
  · change V.card ≤ I.card + E'.card
    omega

section Sampling

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A uniformly sampled digit function retains precisely the vertices labelled `z`. -/
def sample {D : ℕ} (z : Fin D) (f : α → Fin D) : Finset α :=
  Finset.univ.filter fun v => f v = z

omit [DecidableEq α] in
@[simp] theorem mem_sample {D : ℕ} (z : Fin D) (f : α → Fin D) (v : α) :
    v ∈ sample z f ↔ f v = z := by simp [sample]

/-- Number of digit functions for which all vertices of `e` are selected. -/
theorem count_sample_supersets (D : ℕ) (z : Fin D) (e : Finset α) :
    ((Finset.univ : Finset (α → Fin D)).filter fun f => e ⊆ sample z f).card =
      D ^ (Fintype.card α - e.card) := by
  classical
  have heq : (Finset.univ : Finset (α → Fin D)).filter (fun f => e ⊆ sample z f) =
      Fintype.piFinset (fun v : α => if v ∈ e then {z} else Finset.univ) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ e
      · simp only [hv, ↓reduceIte, Finset.mem_singleton]
        exact (mem_sample z f v).mp (h hv)
      · simp [hv]
    · intro h v hv
      apply (mem_sample z f v).mpr
      simpa [hv] using h v
  rw [heq, Fintype.card_piFinset]
  have hprod : (∏ v : α, (if v ∈ e then ({z} : Finset (Fin D)) else Finset.univ).card) =
      ∏ v : α, (if v ∈ ((Finset.univ : Finset α) \ e) then D else 1) := by
    apply Finset.prod_congr rfl
    intro v hv
    by_cases hve : v ∈ e <;> simp [hve]
  rw [hprod, Finset.prod_ite_mem]
  simp only [Finset.univ_inter, Finset.prod_const, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ]

/-- Exact rational probability of retaining every vertex of an edge. -/
theorem average_edge (D : ℕ) (hD : 0 < D) (z : Fin D) (e : Finset α) :
    (∑ f : α → Fin D, (if e ⊆ sample z f then (1 : ℚ) else 0)) /
        (D : ℚ) ^ Fintype.card α = (1 / (D : ℚ)) ^ e.card := by
  classical
  have hm : e.card ≤ Fintype.card α := by
    simpa using (Finset.card_le_card (Finset.subset_univ e))
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hDne : (D : ℚ) ≠ 0 := ne_of_gt hDq
  rw [Finset.sum_boole, count_sample_supersets]
  push_cast
  have hpow : (D : ℚ) ^ Fintype.card α =
      (D : ℚ) ^ (Fintype.card α - e.card) * (D : ℚ) ^ e.card := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hpow, one_div, inv_pow]
  field_simp

/-- Expected cardinality of the retained vertex set. -/
theorem average_sample_card (D : ℕ) (hD : 0 < D) (z : Fin D) :
    (∑ f : α → Fin D, ((sample z f).card : ℚ)) /
        (D : ℚ) ^ Fintype.card α = (Fintype.card α : ℚ) / D := by
  classical
  have hsum : (∑ f : α → Fin D, ((sample z f).card : ℚ)) =
      ∑ v : α, ∑ f : α → Fin D,
        (if ({v} : Finset α) ⊆ sample z f then (1 : ℚ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    simp only [Finset.singleton_subset_iff, mem_sample]
    symm
    simpa only [sample] using (Finset.sum_boole (fun v : α => f v = z) Finset.univ (R := ℚ))
  have heach (v : α) :
      (∑ f : α → Fin D, (if ({v} : Finset α) ⊆ sample z f then (1 : ℚ) else 0)) /
        (D : ℚ) ^ Fintype.card α = 1 / D := by
    simpa using average_edge D hD z ({v} : Finset α)
  rw [hsum, Finset.sum_div]
  simp_rw [heach]
  simp [nsmul_eq_mul, div_eq_mul_inv]

/-- The hyperedges lying entirely in a particular sample. -/
def survivingEdges {D : ℕ} (z : Fin D) (f : α → Fin D)
    (E : Finset (Finset α)) : Finset (Finset α) :=
  E.filter fun e => e ⊆ sample z f

/-- Exact expected count of surviving `r`-uniform edges. -/
theorem average_surviving_edges (D : ℕ) (hD : 0 < D) (z : Fin D)
    (E : Finset (Finset α)) (r : ℕ) (hE : ∀ e ∈ E, e.card = r) :
    (∑ f : α → Fin D, ((survivingEdges z f E).card : ℚ)) /
        (D : ℚ) ^ Fintype.card α = (E.card : ℚ) * (1 / (D : ℚ)) ^ r := by
  classical
  have hsum : (∑ f : α → Fin D, ((survivingEdges z f E).card : ℚ)) =
      ∑ e ∈ E, ∑ f : α → Fin D,
        (if e ⊆ sample z f then (1 : ℚ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    symm
    simpa only [survivingEdges] using
      (Finset.sum_boole (fun e : Finset α => e ⊆ sample z f) E (R := ℚ))
  rw [hsum, Finset.sum_div]
  calc
    (∑ e ∈ E, (∑ f : α → Fin D,
      (if e ⊆ sample z f then (1 : ℚ) else 0)) / (D : ℚ) ^ Fintype.card α) =
        ∑ e ∈ E, (1 / (D : ℚ)) ^ r := by
      apply Finset.sum_congr rfl
      intro e he
      simpa only [hE e he] using average_edge D hD z e
    _ = (E.card : ℚ) * (1 / (D : ℚ)) ^ r := by
      simp [nsmul_eq_mul]

/-- The classical random-deletion lemma for a mixed 3/4-uniform hypergraph,
    proved by finite averaging rather than measure theory. -/
theorem alteration_three_four (D : ℕ) (hD : 0 < D)
    (E3 E4 : Finset (Finset α)) (h3 : ∀ e ∈ E3, e.card = 3)
    (h4 : ∀ e ∈ E4, e.card = 4) :
    ∃ I : Finset α, (∀ e ∈ E3, ¬ e ⊆ I) ∧ (∀ e ∈ E4, ¬ e ⊆ I) ∧
      (Fintype.card α : ℚ) / D - (E3.card : ℚ) * (1 / (D : ℚ)) ^ 3 -
        (E4.card : ℚ) * (1 / (D : ℚ)) ^ 4 ≤ I.card := by
  classical
  let z : Fin D := ⟨0, hD⟩
  let score : (α → Fin D) → ℚ := fun f =>
    (sample z f).card - (survivingEdges z f E3).card - (survivingEdges z f E4).card
  let target : ℚ := (Fintype.card α : ℚ) / D - (E3.card : ℚ) * (1 / (D : ℚ)) ^ 3 -
    (E4.card : ℚ) * (1 / (D : ℚ)) ^ 4
  have hmean : (∑ f : α → Fin D, score f) / (D : ℚ) ^ Fintype.card α = target := by
    dsimp [score, target]
    simp only [Finset.sum_sub_distrib, sub_div]
    rw [average_sample_card D hD z, average_surviving_edges D hD z E3 3 h3,
      average_surviving_edges D hD z E4 4 h4]
  have hdenpos : 0 < (D : ℚ) ^ Fintype.card α := by
    exact pow_pos (by exact_mod_cast hD) _
  have hsum := (div_eq_iff (ne_of_gt hdenpos)).mp hmean
  have hle : (∑ _f : α → Fin D, target) ≤ ∑ f : α → Fin D, score f := by
    apply le_of_eq
    calc
      (∑ _f : α → Fin D, target) = (D : ℚ) ^ Fintype.card α * target := by
        simp [nsmul_eq_mul]
      _ = ∑ f : α → Fin D, score f := by linarith
  have hspace : (Finset.univ : Finset (α → Fin D)).Nonempty :=
    ⟨fun _ => z, Finset.mem_univ _⟩
  obtain ⟨f, hf, hscore⟩ := Finset.exists_le_of_sum_le hspace hle
  have hnon : ∀ e ∈ E3 ∪ E4, e.Nonempty := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · apply Finset.card_pos.mp
      rw [h3 e he]
      decide
    · apply Finset.card_pos.mp
      rw [h4 e he]
      decide
  obtain ⟨I, hIsub, hIind, hIcard⟩ := remove_one_per_edge (sample z f) (E3 ∪ E4) hnon
  have hbad : ((E3 ∪ E4).filter fun e => e ⊆ sample z f).card ≤
      (survivingEdges z f E3).card + (survivingEdges z f E4).card := by
    change ((E3 ∪ E4).filter fun e => e ⊆ sample z f).card ≤
      (E3.filter fun e => e ⊆ sample z f).card + (E4.filter fun e => e ⊆ sample z f).card
    rw [Finset.filter_union]
    exact Finset.card_union_le _ _
  have hnum : (sample z f).card ≤ I.card +
      (survivingEdges z f E3).card + (survivingEdges z f E4).card := by omega
  have hnumq : ((sample z f).card : ℚ) ≤ I.card +
      (survivingEdges z f E3).card + (survivingEdges z f E4).card := by exact_mod_cast hnum
  refine ⟨I, ?_, ?_, ?_⟩
  · intro e he
    exact hIind e (Finset.mem_union_left E4 he)
  · intro e he
    exact hIind e (Finset.mem_union_right E3 he)
  · change target ≤ I.card
    dsimp [score] at hscore
    linarith

end Sampling





/-- The exact integer bound obtained from the two finite collision estimates. -/
theorem alteration_exact_bound (N L q : ℕ)
    (hL : L ≤ N) (hq : 0 < q) (hc : N * L ≤ q ^ 3)
    (E3 E4 : Finset (Finset (Fin N)))
    (h3 : ∀ e ∈ E3, e.card = 3) (h4 : ∀ e ∈ E4, e.card = 4)
    (hE3 : E3.card ≤ N * L) (hE4 : E4.card ≤ 4 * N ^ 2 * L) :
    ∃ I : Finset (Fin N), (∀ e ∈ E3, ¬ e ⊆ I) ∧
      (∀ e ∈ E4, ¬ e ⊆ I) ∧ 7 * N ≤ 32 * q * I.card := by
  have hD : 0 < 4 * q := by omega
  obtain ⟨I, hI3, hI4, hscore⟩ := alteration_three_four (4 * q) hD E3 E4 h3 h4
  refine ⟨I, hI3, hI4, ?_⟩
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  have hqne : (q : ℚ) ≠ 0 := ne_of_gt hq0
  have h3' : (E3.card : ℚ) ≤ (N : ℚ) * L := by exact_mod_cast hE3
  have h4' : (E4.card : ℚ) ≤ 4 * (N : ℚ) ^ 2 * L := by exact_mod_cast hE4
  have hterm3 : (E3.card : ℚ) * (1 / (4 * (q : ℚ))) ^ 3 ≤
      ((N : ℚ) * L) / (4 * (q : ℚ)) ^ 3 := by
    calc
      _ ≤ ((N : ℚ) * L) * (1 / (4 * (q : ℚ))) ^ 3 :=
        mul_le_mul_of_nonneg_right h3' (by positivity)
      _ = _ := by field_simp
  have hterm4 : (E4.card : ℚ) * (1 / (4 * (q : ℚ))) ^ 4 ≤
      (4 * (N : ℚ) ^ 2 * L) / (4 * (q : ℚ)) ^ 4 := by
    calc
      _ ≤ (4 * (N : ℚ) ^ 2 * L) * (1 / (4 * (q : ℚ))) ^ 4 :=
        mul_le_mul_of_nonneg_right h4' (by positivity)
      _ = _ := by field_simp
  have hscore' : (N : ℚ) / (4 * q) - (E3.card : ℚ) * (1 / (4 * (q : ℚ))) ^ 3 -
      (E4.card : ℚ) * (1 / (4 * (q : ℚ))) ^ 4 ≤ I.card := by
    simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using hscore
  have harith := Erdos773Triangles.alteration_arithmetic N L q hL hq hc
  have hrat : 7 * (N : ℚ) / (32 * q) ≤ I.card := by linarith
  have hnum : 7 * (N : ℚ) ≤ 32 * q * I.card :=
    by simpa only [mul_comm] using
      (div_le_iff₀ (show 0 < 32 * (q : ℚ) by positivity)).mp hrat
  exact_mod_cast hnum


section CollisionHypergraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The 3-root collision supports (one repeated summand). -/
noncomputable def collision3 (v : α → ℕ) : Finset (Finset α) := by
  classical
  exact ((Finset.univ : Finset α).powersetCard 3).filter fun e =>
    ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      v a + v a = v b + v c

/-- The 4-root collision supports (four distinct summands). Unlike all
    non-Sidon 4-sets, this does not add arbitrary supersets of 3-collisions. -/
noncomputable def collision4 (v : α → ℕ) : Finset (Finset α) := by
  classical
  exact ((Finset.univ : Finset α).powersetCard 4).filter fun e =>
    ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, ∃ d ∈ e,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ v a + v b = v c + v d

theorem collision3_uniform (v : α → ℕ) : ∀ e ∈ collision3 v, e.card = 3 := by
  classical
  intro e he
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

theorem collision4_uniform (v : α → ℕ) : ∀ e ∈ collision4 v, e.card = 4 := by
  classical
  intro e he
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Avoiding all 3- and 4-point collision supports is exactly enough. -/
theorem avoiding_collisions_sidon (v : α → ℕ) (I : Finset α)
    (h3 : ∀ e ∈ collision3 v, ¬ e ⊆ I)
    (h4 : ∀ e ∈ collision4 v, ¬ e ⊆ I) :
    IsSidon ((I.image v : Finset ℕ) : Set ℕ) := by
  classical
  rw [Erdos773Research.isSidon_iff_no_three_four]
  constructor
  · intro a ha b hb c hc hab hac hbc heq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc
    have hab' : a ≠ b := fun h => hab (congrArg v h)
    have hac' : a ≠ c := fun h => hac (congrArg v h)
    have hbc' : b ≠ c := fun h => hbc (congrArg v h)
    let e : Finset α := {a, b, c}
    have hecard : e.card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab', hac', hbc', rfl⟩
    have hesub : e ⊆ I := by
      intro x hx
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have he : e ∈ collision3 v := by
      unfold collision3
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hecard, a, by simp [e], b, by simp [e], c, by simp [e], hab', hac', hbc', heq⟩
    exact h3 e he hesub
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd heq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd
    have hab' : a ≠ b := fun h => hab (congrArg v h)
    have hac' : a ≠ c := fun h => hac (congrArg v h)
    have had' : a ≠ d := fun h => had (congrArg v h)
    have hbc' : b ≠ c := fun h => hbc (congrArg v h)
    have hbd' : b ≠ d := fun h => hbd (congrArg v h)
    have hcd' : c ≠ d := fun h => hcd (congrArg v h)
    let e : Finset α := {a, b, c, d}
    have hecard : e.card = 4 := Finset.card_eq_four.mpr
      ⟨a, b, c, d, hab', hac', had', hbc', hbd', hcd', rfl⟩
    have hesub : e ⊆ I := by
      intro x hx
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have he : e ∈ collision4 v := by
      unfold collision4
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hecard, a, by simp [e], b, by simp [e], c, by simp [e], d, by simp [e],
        hab', hac', had', hbc', hbd', hcd', heq⟩
    exact h4 e he hesub

/-- Avoiding four-root edges is equivalent to weak Sidonicity on an injective
    image, and this forward implication does not require injectivity. -/
theorem avoiding_collision4_fourDistinctFree (v : α → ℕ) (I : Finset α)
    (h4 : ∀ e ∈ collision4 v, ¬ e ⊆ I) :
    Erdos773Diagonal.FourDistinctFree ((I.image v : Finset ℕ) : Set ℕ) := by
  classical
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd heq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd
  have hab' : a ≠ b := fun h => hab (congrArg v h)
  have hac' : a ≠ c := fun h => hac (congrArg v h)
  have had' : a ≠ d := fun h => had (congrArg v h)
  have hbc' : b ≠ c := fun h => hbc (congrArg v h)
  have hbd' : b ≠ d := fun h => hbd (congrArg v h)
  have hcd' : c ≠ d := fun h => hcd (congrArg v h)
  let e : Finset α := {a, b, c, d}
  have hecard : e.card = 4 := Finset.card_eq_four.mpr
    ⟨a, b, c, d, hab', hac', had', hbc', hbd', hcd', rfl⟩
  have hesub : e ⊆ I := by
    intro x hx
    simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have he : e ∈ collision4 v := by
    unfold collision4
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨hecard, a, by simp [e], b, by simp [e], c, by simp [e], d, by simp [e],
      hab', hac', had', hbc', hbd', hcd', heq⟩
  exact h4 e he hesub


/-- For an injective value map, the collision hypergraph characterization is exact. -/
theorem sidon_avoids_collisions (v : α → ℕ) (hv : Function.Injective v) (I : Finset α)
    (hs : IsSidon ((I.image v : Finset ℕ) : Set ℕ)) :
    (∀ e ∈ collision3 v, ¬ e ⊆ I) ∧ (∀ e ∈ collision4 v, ¬ e ⊆ I) := by
  classical
  constructor
  · intro e he hesub
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, heq⟩ := (Finset.mem_filter.mp he).2
    have hva : v a ∈ I.image v := Finset.mem_image.mpr ⟨a, hesub ha, rfl⟩
    have hvb : v b ∈ I.image v := Finset.mem_image.mpr ⟨b, hesub hb, rfl⟩
    have hvc : v c ∈ I.image v := Finset.mem_image.mpr ⟨c, hesub hc, rfl⟩
    rcases hs (v a) hva (v b) hvb (v a) hva (v c) hvc heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hab (hv h)
    · exact hac (hv h)
  · intro e he hesub
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, heq⟩ :=
      (Finset.mem_filter.mp he).2
    have hva : v a ∈ I.image v := Finset.mem_image.mpr ⟨a, hesub ha, rfl⟩
    have hvb : v b ∈ I.image v := Finset.mem_image.mpr ⟨b, hesub hb, rfl⟩
    have hvc : v c ∈ I.image v := Finset.mem_image.mpr ⟨c, hesub hc, rfl⟩
    have hvd : v d ∈ I.image v := Finset.mem_image.mpr ⟨d, hesub hd, rfl⟩
    rcases hs (v a) hva (v c) hvc (v b) hvb (v d) hvd heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hac (hv h)
    · exact had (hv h)

theorem sidon_iff_avoiding_collisions (v : α → ℕ) (hv : Function.Injective v) (I : Finset α) :
    IsSidon ((I.image v : Finset ℕ) : Set ℕ) ↔
      (∀ e ∈ collision3 v, ¬ e ⊆ I) ∧ (∀ e ∈ collision4 v, ¬ e ⊆ I) :=
  ⟨sidon_avoids_collisions v hv I, fun h => avoiding_collisions_sidon v I h.1 h.2⟩

end CollisionHypergraph

/-- The `i`th positive square with indices in `Fin N`. -/
def squareVal (N : ℕ) (i : Fin N) : ℕ := (i.val + 1) ^ 2

theorem squareVal_injective (N : ℕ) : Function.Injective (squareVal N) := by
  intro i j hij
  have h := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hij
  apply Fin.ext
  omega

theorem squareVal_mem (N : ℕ) (i : Fin N) :
    squareVal N i ∈ Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N) := by
  apply Finset.mem_image.mpr
  refine ⟨i.val + 1, ?_, rfl⟩
  exact Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩

/-- Finite collision estimates imply the exact quantitative Sidon bound. -/
theorem square_exact_of_counts (N : ℕ) (hN : 0 < N)
    (hE3 : (collision3 (squareVal N)).card ≤ N * (1 + Nat.log 2 N))
    (hE4 : (collision4 (squareVal N)).card ≤ 4 * N ^ 2 * (1 + Nat.log 2 N)) :
    ∃ q : ℕ, q ≤ Nat.nthRoot 3 (N * (1 + Nat.log 2 N)) + 1 ∧
      7 * N ≤ 32 * q * Finset.maxSidonSubsetCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
  let L := 1 + Nat.log 2 N
  let q := Erdos773Triangles.ceilCube (N * L)
  have hL : L ≤ N := Erdos773Harmonic.bitlength_le_self N hN
  have hNL : 0 < N * L := by dsimp [L]; positivity
  have hq : 0 < q := Erdos773Triangles.ceilCube_pos (N * L) hNL
  have hc : N * L ≤ q ^ 3 := Erdos773Triangles.le_ceilCube_cubed (N * L)
  obtain ⟨I, hI3, hI4, hsize⟩ := alteration_exact_bound N L q hL hq hc
    (collision3 (squareVal N)) (collision4 (squareVal N))
    (collision3_uniform _) (collision4_uniform _) hE3 hE4
  let U := I.image (squareVal N)
  have hsid : IsSidon (U : Set ℕ) := avoiding_collisions_sidon (squareVal N) I hI3 hI4
  have hsub : U ⊆ Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N) := by
    apply Finset.image_subset_iff.mpr
    intro i hi
    exact squareVal_mem N i
  have hcard : U.card = I.card := Finset.card_image_of_injective I (squareVal_injective N)
  have hmax : U.card ≤ Finset.maxSidonSubsetCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hsid⟩
  refine ⟨q, Erdos773Triangles.ceilCube_le (N * L), ?_⟩
  have hmax' : I.card ≤ Finset.maxSidonSubsetCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by omega
  exact hsize.trans (Nat.mul_le_mul_left (32 * q) hmax')


/-- Four-collision counting alone gives the exact bound for the weak maximum.
    Three-collisions may then be removed using the Behrend transfer. -/
theorem square_weak_exact_of_four_count (N : ℕ) (hN : 0 < N)
    (hE4 : (collision4 (squareVal N)).card ≤ 4 * N ^ 2 * (1 + Nat.log 2 N)) :
    ∃ q : ℕ, q ≤ Nat.nthRoot 3 (N * (1 + Nat.log 2 N)) + 1 ∧
      7 * N ≤ 32 * q * Erdos773Diagonal.maxFourDistinctFreeCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
  classical
  let L := 1 + Nat.log 2 N
  let q := Erdos773Triangles.ceilCube (N * L)
  have hL : L ≤ N := Erdos773Harmonic.bitlength_le_self N hN
  have hNL : 0 < N * L := by dsimp [L]; positivity
  have hq : 0 < q := Erdos773Triangles.ceilCube_pos (N * L) hNL
  have hc : N * L ≤ q ^ 3 := Erdos773Triangles.le_ceilCube_cubed (N * L)
  obtain ⟨I, _, hI4, hsize⟩ := alteration_exact_bound N L q hL hq hc
    ∅ (collision4 (squareVal N)) (by simp) (collision4_uniform _) (by simp) hE4
  let U := I.image (squareVal N)
  have hweak : Erdos773Diagonal.FourDistinctFree (U : Set ℕ) :=
    avoiding_collision4_fourDistinctFree (squareVal N) I hI4
  have hsub : U ⊆ Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N) := by
    apply Finset.image_subset_iff.mpr
    intro i hi
    exact squareVal_mem N i
  have hcard : U.card = I.card := Finset.card_image_of_injective I (squareVal_injective N)
  have hmax : U.card ≤ Erdos773Diagonal.maxFourDistinctFreeCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
    unfold Erdos773Diagonal.maxFourDistinctFreeCard
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hweak⟩
  refine ⟨q, Erdos773Triangles.ceilCube_le (N * L), ?_⟩
  have hmax' : I.card ≤ Erdos773Diagonal.maxFourDistinctFreeCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by omega
  exact hsize.trans (Nat.mul_le_mul_left (32 * q) hmax')

/-- Only the four-distinct-root collision count is needed for a Lean proof of
    the target at every `epsilon > 1/3`. -/
theorem erdos_773_gt_one_third_of_four_count
    (hcount : ∀ N : ℕ, 0 < N →
      (collision4 (squareVal N)).card ≤ 4 * N ^ 2 * (1 + Nat.log 2 N)) :
    ∀ ε : ℝ, (1 / 3 : ℝ) < ε → ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  have hfinite : ∀ᶠ N : ℕ in Filter.atTop, ∃ q : ℕ,
      q ≤ Nat.nthRoot 3 (N * (1 + Nat.log 2 N)) + 1 ∧
      7 * N ≤ 32 * q * Erdos773Diagonal.maxFourDistinctFreeCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : 0 < N := by omega
    exact square_weak_exact_of_four_count N hNpos (hcount N hNpos)
  have hpowlog := Erdos773Asymptotics.exact_quantitative_to_power_log
    (fun N => Erdos773Diagonal.maxFourDistinctFreeCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N))) hfinite
  have hweak : ∀ δ : ℝ, (1 / 3 : ℝ) < δ → ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (1 - δ) ≤
        (Erdos773Diagonal.maxFourDistinctFreeCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
    intro δ hδ
    apply Erdos773Asymptotics.power_log_absorption _ (2 / 3) (1 / 3) (7 / 128) (by norm_num)
      hpowlog δ
    linarith
  intro ε hε
  let δ : ℝ := (ε + 1 / 3) / 2
  have hδ : (1 / 3 : ℝ) < δ := by dsimp [δ]; linarith
  have hδε : δ < ε := by dsimp [δ]; linarith
  exact Erdos773Diagonal.fourDistinct_power_to_sidon δ ε hδε (hweak δ hδ)

/-- The two explicit finite collision counts are the only remaining inputs
    for a Lean proof of the target at every `epsilon > 1/3`. -/
theorem erdos_773_gt_one_third_of_counts
    (hcounts : ∀ N : ℕ, 0 < N →
      (collision3 (squareVal N)).card ≤ N * (1 + Nat.log 2 N) ∧
      (collision4 (squareVal N)).card ≤ 4 * N ^ 2 * (1 + Nat.log 2 N)) :
    ∀ ε : ℝ, (1 / 3 : ℝ) < ε → ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  apply Erdos773Asymptotics.erdos_773_of_exact_quantitative
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  have hNpos : 0 < N := by omega
  exact square_exact_of_counts N hNpos (hcounts N hNpos).1 (hcounts N hNpos).2


end Erdos773Alteration
