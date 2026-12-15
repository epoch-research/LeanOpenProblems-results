import FormalConjecturesUtil

/-!
# Tripartite Genuine Triangle Extraction and Anchor-Fixing Lemmas

This module proves quantitative genuine-triangle extraction and pigeonhole anchor-fixing
lemmas for `SimpleGraph.TripartiteFromTriangles` using Mathlib's `triangleRemovalBound`
and `FarFromTriangleFree.le_card_cliqueFinset`.
-/

namespace Erdos101

open Finset Function Sum3 SimpleGraph SimpleGraph.TripartiteFromTriangles

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The set of all triangle triples `(a, b, c) ∈ α × β × γ` whose three pairs are covered by `t`. -/
def allTriangles (t : Finset (α × β × γ)) : Finset (α × β × γ) :=
  univ.filter fun x ↦
    (∃ c', (x.1, x.2.1, c') ∈ t) ∧ (∃ b', (x.1, b', x.2.2) ∈ t) ∧ (∃ a', (a', x.2.1, x.2.2) ∈ t)

/-- The set of genuine (accidental / non-degenerate) triangles `(a, b, c) ∉ t` in `allTriangles t`. -/
def genuineTriangles (t : Finset (α × β × γ)) : Finset (α × β × γ) :=
  allTriangles t \ t

lemma mem_allTriangles_iff {t : Finset (α × β × γ)} {x : α × β × γ} :
    x ∈ allTriangles t ↔
      (∃ c', (x.1, x.2.1, c') ∈ t) ∧ (∃ b', (x.1, b', x.2.2) ∈ t) ∧
        (∃ a', (a', x.2.1, x.2.2) ∈ t) := by
  simp [allTriangles]

lemma mem_genuineTriangles_iff {t : Finset (α × β × γ)} {x : α × β × γ} :
    x ∈ genuineTriangles t ↔
      x ∉ t ∧ (∃ c', (x.1, x.2.1, c') ∈ t) ∧ (∃ b', (x.1, b', x.2.2) ∈ t) ∧
        (∃ a', (a', x.2.1, x.2.2) ∈ t) := by
  rw [genuineTriangles, mem_sdiff, mem_allTriangles_iff, and_comm]

lemma subset_allTriangles (t : Finset (α × β × γ)) : t ⊆ allTriangles t := by
  intro ⟨a, b, c⟩ h
  rw [mem_allTriangles_iff]
  exact ⟨⟨c, h⟩, ⟨b, h⟩, ⟨a, h⟩⟩

lemma toTriangle_is3Clique_iff {t : Finset (α × β × γ)} {x : α × β × γ} :
    (graph t).IsNClique 3 (toTriangle x) ↔ x ∈ allTriangles t := by
  simp only [toTriangle_apply, is3Clique_triple_iff, Graph.in₀₁_iff, Graph.in₀₂_iff,
    Graph.in₁₂_iff, mem_allTriangles_iff]

lemma map_toTriangle_allTriangles (t : Finset (α × β × γ)) :
    (allTriangles t).map toTriangle = (graph t).cliqueFinset 3 := by
  ext s
  simp only [mem_map, mem_cliqueFinset_iff, ← toTriangle_is3Clique_iff]
  refine ⟨?_, fun hs ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · have hs' := hs
    rw [is3Clique_iff] at hs'
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hs'
    obtain ⟨a, b, c, habc, -, -, -⟩ := graph_triple hxy hxz hyz
    refine ⟨(a, b, c), ?_, habc⟩
    rwa [toTriangle_apply, habc]

lemma card_allTriangles (t : Finset (α × β × γ)) :
    #(allTriangles t) = #((graph t).cliqueFinset 3) := by
  rw [← map_toTriangle_allTriangles, card_map]

lemma card_genuineTriangles_add_card (t : Finset (α × β × γ)) :
    #(genuineTriangles t) + #t = #((graph t).cliqueFinset 3) := by
  rw [genuineTriangles, card_sdiff_add_card_eq_card (subset_allTriangles t), card_allTriangles]

/-- Quantitative lower bound on the number of genuine triangles `(a, b, c) ∉ t` when `t` is
`ExplicitDisjoint`. -/
theorem le_card_genuineTriangles (t : Finset (α × β × γ)) [ExplicitDisjoint t] {ε : ℝ}
    (ht : ε * ((Fintype.card α + Fintype.card β + Fintype.card γ) ^ 2 : ℕ) ≤ #t) :
    triangleRemovalBound ε * (Fintype.card α + Fintype.card β + Fintype.card γ) ^ 3 - #t ≤
      #(genuineTriangles t) := by
  have h1 := (farFromTriangleFree t ht).le_card_cliqueFinset
  rw [Fintype.card_sum, Fintype.card_sum, ← add_assoc] at h1
  push_cast at h1
  have h2 : (#(genuineTriangles t) : ℝ) + (#t : ℝ) = (#((graph t).cliqueFinset 3) : ℝ) := by
    exact_mod_cast card_genuineTriangles_add_card t
  linarith

/-- General pigeonhole lemma for fibers of a map `f : S → δ` on Finsets. -/
lemma exists_le_card_fiber {S : Type*} {δ : Type*} [DecidableEq δ]
    (s : Finset S) (d_set : Finset δ) (hd : d_set.Nonempty) (f : S → δ)
    (hf : ∀ x ∈ s, f x ∈ d_set) :
    ∃ d ∈ d_set, (#s : ℝ) / #d_set ≤ #(s.filter fun x ↦ f x = d) := by
  have h_sum : ∑ d ∈ d_set, (#(s.filter fun x ↦ f x = d) : ℝ) = #s := by
    exact_mod_cast (card_eq_sum_card_fiberwise hf).symm
  by_contra! h_lt
  have h_pos : (0 : ℝ) < #d_set := Nat.cast_pos.2 (card_pos.2 hd)
  have h_sum_lt : ∑ d ∈ d_set, (#(s.filter fun x ↦ f x = d) : ℝ) < ∑ _d ∈ d_set, (#s : ℝ) / #d_set :=
    sum_lt_sum_of_nonempty hd h_lt
  rw [h_sum, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ h_pos.ne'] at h_sum_lt
  exact h_sum_lt.false

/-- Fixing the 2-line vertex `c* ∈ γ` in `genuineTriangles t` yields a subset of `α × β` of size
at least `#(genuineTriangles t) / card γ`. -/
theorem exists_anchor_two_line (t : Finset (α × β × γ)) [Nonempty γ] :
    ∃ cstar : γ,
      let E := ((genuineTriangles t).filter fun x ↦ x.2.2 = cstar).image fun x ↦ (x.1, x.2.1)
      (#(genuineTriangles t) : ℝ) / Fintype.card γ ≤ #E ∧
      ∀ p ∈ E, (p.1, p.2, cstar) ∈ genuineTriangles t := by
  obtain ⟨cstar, _, hc⟩ := exists_le_card_fiber (genuineTriangles t) univ univ_nonempty
    (fun x ↦ x.2.2) (fun _ _ ↦ mem_univ _)
  refine ⟨cstar, ?_, ?_⟩
  · rw [card_univ] at hc
    refine hc.trans (le_of_eq ?_)
    norm_cast
    refine (card_image_of_injOn ?_).symm
    intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ h_eq
    simp only [mem_coe, mem_filter] at h₁ h₂
    injection h_eq with ha hb
    subst ha hb
    rw [h₁.2, h₂.2]
  · intro p hp
    rcases mem_image.1 hp with ⟨⟨a, b, c⟩, hx, rfl⟩
    simp only [mem_filter] at hx
    simpa [← hx.2] using hx.1

/-- In a genuine triangle `(a, b, c) ∈ genuineTriangles t` under `[ExplicitDisjoint t]`,
all three witnessing coordinates `c', b', a'` are strictly distinct from `c, b, a`. -/
lemma genuineTriangles_ne_of_mem {t : Finset (α × β × γ)} [ExplicitDisjoint t]
    {a a' : α} {b b' : β} {c c' : γ}
    (hg : (a, b, c) ∈ genuineTriangles t)
    (hc' : (a, b, c') ∈ t) (hb' : (a, b', c) ∈ t) (ha' : (a', b, c) ∈ t) :
    a' ≠ a ∧ b' ≠ b ∧ c' ≠ c ∧ (a, b, c') ≠ (a, b', c) ∧
      (a, b, c') ≠ (a', b, c) ∧ (a, b', c) ≠ (a', b, c) := by
  rw [mem_genuineTriangles_iff] at hg
  have ha : a' ≠ a := by rintro rfl; exact hg.1 ha'
  have hb : b' ≠ b := by rintro rfl; exact hg.1 hb'
  have hc : c' ≠ c := by rintro rfl; exact hg.1 hc'
  refine ⟨ha, hb, hc, ?_, ?_, ?_⟩
  · intro h; injection h with _ h2; injection h2 with h2 _; exact hb h2.symm
  · intro h; injection h with h1 _; exact ha h1.symm
  · intro h; injection h with h1 _; exact ha h1.symm

/-- For `t : Finset (Fin n × Fin n × Fin n)` with `[ExplicitDisjoint t]`, `#t ≥ ε * n^2`, and
`#t ≤ n^2`, if `(2 / (27 * triangleRemovalBound (ε / 9)) : ℝ) ≤ n`, then `#(genuineTriangles t)`
is at least `(27 / 2) * triangleRemovalBound (ε / 9) * n^3`. -/
theorem le_card_genuineTriangles_fin {n : ℕ} (t : Finset (Fin n × Fin n × Fin n))
    [ExplicitDisjoint t] {ε : ℝ} (hε : 0 < ε)
    (ht : ε * (n : ℝ) ^ 2 ≤ #t) (ht_le : (#t : ℝ) ≤ (n : ℝ) ^ 2)
    (hn : 2 / (27 * triangleRemovalBound (ε / 9)) ≤ (n : ℝ)) :
    (27 / 2) * triangleRemovalBound (ε / 9) * (n : ℝ) ^ 3 ≤ #(genuineTriangles t) := by
  have ht9 : (ε / 9) * ((Fintype.card (Fin n) + Fintype.card (Fin n) + Fintype.card (Fin n)) ^ 2 : ℕ) ≤ #t := by
    simp only [Fintype.card_fin]
    push_cast
    linarith
  have h_gen := le_card_genuineTriangles t ht9
  simp only [Fintype.card_fin] at h_gen
  have h_pos : 0 < triangleRemovalBound (ε / 9) := triangleRemovalBound_pos (by linarith)
  have hn_pos : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h_mul : 2 ≤ 27 * triangleRemovalBound (ε / 9) * (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  have h_n2 : (n : ℝ) ^ 2 ≤ (27 / 2) * triangleRemovalBound (ε / 9) * (n : ℝ) ^ 3 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have h_cube : (n + n + n : ℝ) ^ 3 = 27 * (n : ℝ) ^ 3 := by ring
  linarith

/-- Fixing the 2-line vertex `c* : Fin n` on `Fin n × Fin n × Fin n` produces a dense graph
`E ⊆ Fin n × Fin n` of size `≥ (27 / 2) * triangleRemovalBound (ε / 9) * n^2`. -/
theorem exists_anchor_two_line_fin {n : ℕ} [NeZero n] (t : Finset (Fin n × Fin n × Fin n))
    [ExplicitDisjoint t] {ε : ℝ} (hε : 0 < ε)
    (ht : ε * (n : ℝ) ^ 2 ≤ #t) (ht_le : (#t : ℝ) ≤ (n : ℝ) ^ 2)
    (hn : 2 / (27 * triangleRemovalBound (ε / 9)) ≤ (n : ℝ)) :
    ∃ cstar : Fin n,
      let E := ((genuineTriangles t).filter fun x ↦ x.2.2 = cstar).image fun x ↦ (x.1, x.2.1)
      (27 / 2) * triangleRemovalBound (ε / 9) * (n : ℝ) ^ 2 ≤ #E ∧
      ∀ p ∈ E, (p.1, p.2, cstar) ∈ genuineTriangles t := by
  obtain ⟨cstar, hE_card, hE_mem⟩ := exists_anchor_two_line t
  refine ⟨cstar, ?_, hE_mem⟩
  have h_gen := le_card_genuineTriangles_fin t hε ht ht_le hn
  simp only [Fintype.card_fin] at hE_card
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h_div : (27 / 2) * triangleRemovalBound (ε / 9) * (n : ℝ) ^ 2 ≤
      (#(genuineTriangles t) : ℝ) / n := by
    rw [le_div_iff₀ hn_pos]
    linarith
  exact h_div.trans hE_card

/-- Fixing the 1-line vertex `d* : Fin n` (a function `d_of (a, b)` of the `(a, b)`-edge where `a`
and `d*` uniquely determine `b = b_of d* a`) produces a dense graph `E₁ ⊆ Fin n × Fin n` of size
`≥ (27 / 2) * triangleRemovalBound (ε / 9) * n^2`. -/
theorem exists_anchor_one_line_fin {n : ℕ} [NeZero n] (t : Finset (Fin n × Fin n × Fin n))
    [ExplicitDisjoint t] {ε : ℝ} (hε : 0 < ε)
    (ht : ε * (n : ℝ) ^ 2 ≤ #t) (ht_le : (#t : ℝ) ≤ (n : ℝ) ^ 2)
    (hn : 2 / (27 * triangleRemovalBound (ε / 9)) ≤ (n : ℝ))
    (d_of : Fin n × Fin n → Fin n) (b_of : Fin n → Fin n → Fin n)
    (hb : ∀ a b c, (a, b, c) ∈ genuineTriangles t → b = b_of (d_of (a, b)) a) :
    ∃ dstar : Fin n,
      let E₁ := ((genuineTriangles t).filter fun x ↦ d_of (x.1, x.2.1) = dstar).image
        fun x ↦ (x.1, x.2.2)
      (27 / 2) * triangleRemovalBound (ε / 9) * (n : ℝ) ^ 2 ≤ #E₁ ∧
      ∀ p ∈ E₁, (p.1, b_of dstar p.1, p.2) ∈ genuineTriangles t ∧
        d_of (p.1, b_of dstar p.1) = dstar := by
  obtain ⟨dstar, _, hd⟩ := exists_le_card_fiber (genuineTriangles t) univ univ_nonempty
    (fun x ↦ d_of (x.1, x.2.1)) (fun _ _ ↦ mem_univ _)
  rw [card_univ, Fintype.card_fin] at hd
  refine ⟨dstar, ?_, ?_⟩
  · have h_gen := le_card_genuineTriangles_fin t hε ht ht_le hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have h_div : (27 / 2) * triangleRemovalBound (ε / 9) * (n : ℝ) ^ 2 ≤
        (#(genuineTriangles t) : ℝ) / n := by
      rw [le_div_iff₀ hn_pos]
      linarith
    refine (h_div.trans hd).trans (le_of_eq ?_)
    norm_cast
    refine (card_image_of_injOn ?_).symm
    intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ h_eq
    simp only [mem_coe, mem_filter] at h₁ h₂
    injection h_eq with ha hc
    subst ha hc
    have hb₁ := hb a₁ b₁ c₁ h₁.1
    have hb₂ := hb a₁ b₂ c₁ h₂.1
    rw [h₁.2] at hb₁
    rw [h₂.2] at hb₂
    rw [hb₁, hb₂]
  · intro p hp
    rcases mem_image.1 hp with ⟨⟨a, b, c⟩, hx, rfl⟩
    simp only [mem_filter] at hx
    have hb_eq := hb a b c hx.1
    rw [hx.2] at hb_eq
    subst hb_eq
    exact hx

end Erdos101
