import Submission.Regularize

/-!
# Reducing extremal upper bounds to a degree window

In a nonempty graph with at least `d * n` edges one can delete vertices of degree less
than `d` until the minimum degree is at least `d`. Each deletion preserves the density
inequality and produces a nonempty induced subgraph. We use `d = ⌊e/n⌋` in the
near-regular reduction, where a maximum degree of `K * e/n` becomes at most
`⌈2*K⌉ * d` as soon as `d ≥ 1`.
-/

open Filter SimpleGraph

namespace Erdos571

/-- Peel vertices in `B`, retaining its induced embedding into the original graph `G`. -/
private theorem peelDegreeCore {V W : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype W] [Nonempty W] (B : SimpleGraph W) [DecidableRel B.Adj]
    (f : B ↪g G) (d : ℕ) (he : d * Fintype.card W ≤ B.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ w : S, d ≤ (G.induce (S : Set V)).degree w := by
  classical
  by_cases hmin : ∀ w, d ≤ B.degree w
  · -- The range of this embedding is the desired vertex subset of the original graph.
    let S := (Set.range f).toFinset
    refine ⟨S, Set.toFinset_nonempty.mpr (Set.range_nonempty f), ?_⟩
    have hS : (S : Set V) = Set.range f := Set.coe_toFinset _
    let e : B ≃g G.induce (S : Set V) := hS.symm ▸ f.isoInduceRange
    intro w
    obtain ⟨u, rfl⟩ := e.surjective w
    exact (hmin u).trans_eq (e.degree_eq u).symm
  push Not at hmin
  obtain ⟨v, hv⟩ := hmin
  let T : Set W := {v}ᶜ
  let B' := B.induce T
  have hsize : Fintype.card T = Fintype.card W - 1 := by
    change Fintype.card ({v}ᶜ : Set W) = _
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set W)]
  have hcount : B'.edgeFinset.card = B.edgeFinset.card - B.degree v :=
    (B.card_edgeFinset_induce_compl_singleton v).trans (B.card_edgeFinset_deleteIncidenceSet v)
  have hstill : d * Fintype.card T < B'.edgeFinset.card := by
    rw [hsize, Nat.mul_sub, Nat.mul_one, hcount]
    have := Nat.le_mul_of_pos_right d (Fintype.card_pos (α := W))
    omega
  have : Nonempty T := by
    by_contra! hempty
    have : B'.edgeFinset.card = 0 := by simp [edgeFinset, Set.toFinset_card]
    omega
  exact peelDegreeCore G B' (f.comp (.induce T)) d hstill.le
termination_by Fintype.card W
decreasing_by
  rw [hsize]
  exact Nat.sub_lt Fintype.card_pos Nat.zero_lt_one

/-- In any nonempty finite graph with at least `d * |V|` edges, some nonempty
vertex subset induces a graph all of whose degrees are at least `d`. -/
theorem exists_induced_minDegree_core {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (he : d * Fintype.card V ≤ G.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ w : S, d ≤ (G.induce (S : Set V)).degree w :=
  peelDegreeCore G G .refl d he

/-- An extremal upper bound follows from a bound on the degree scale `d` for nonempty
`H`-free hosts with all degrees in `[d, K*d]`. Both the threshold and the constant may
depend on the natural number `K`, but not on the host. Only `0 < ε` is needed. -/
theorem extremalNumber_isBigO_of_degreeBounds {W : Type*} (H : SimpleGraph W)
    {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ K : ℕ, 1 ≤ K → ∃ (D₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), D₀ ≤ d → H.Free G → (∀ v, d ≤ G.degree v) →
        (∀ v, G.degree v ≤ K * d) → (d : ℝ) ≤ C * (Fintype.card V : ℝ) ^ ε) :
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  apply extremalNumber_isBigO_of_nearRegular H hε
  intro K hK
  let k := ⌈2 * K⌉₊
  have hk : 2 * K ≤ (k : ℝ) := Nat.le_ceil _
  have hk₁ : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  obtain ⟨D₀, C, hC, hb⟩ := hbound k hk₁
  refine ⟨C + D₀ + 1, by positivity, ?_⟩
  intro n G _ hfree hnear
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have he : G.edgeFinset.card = 0 := by simp [edgeFinset, Set.toFinset_card]
    rw [he, Nat.cast_zero]
    positivity
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnε : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  let d := G.edgeFinset.card / n
  have he : (G.edgeFinset.card : ℝ) ≤ ((d : ℝ) + 1) * n := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self d)).le
  -- Use the bound on a core if `d` meets the threshold, and a constant otherwise.
  have hd : (d : ℝ) ≤ (C + D₀) * (n : ℝ) ^ ε := by
    by_cases hlarge : 1 ≤ d ∧ D₀ ≤ d
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      obtain ⟨S, hS, hlo⟩ := exists_induced_minDegree_core G d
        (by simpa only [Fintype.card_fin] using Nat.div_mul_le_self G.edgeFinset.card n)
      let B := G.induce (S : Set (Fin n))
      have : Nonempty S := hS.to_subtype
      have hG (v : Fin n) : G.degree v ≤ k * d := by
        have hK₀ : 0 ≤ K := by linarith
        have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hlarge.1
        have h : (G.degree v : ℝ) ≤ (k : ℝ) * d := calc
          _ ≤ K * ((G.edgeFinset.card : ℝ) / n) := by simpa only [mul_div_assoc] using hnear v
          _ ≤ K * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hnr).2 he) hK₀
          _ ≤ K * (2 * (d : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hK₀
          _ = (2 * K) * d := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg d)
        exact_mod_cast h
      have hhi (w : S) : B.degree w ≤ k * d := ((Copy.induce G _).degree_le w).trans (hG w)
      have hfreeB : H.Free B := fun h => hfree (h.trans ⟨Copy.induce G _⟩)
      have hsize : Fintype.card S ≤ n := by simpa using S.card_le_univ
      calc
        _ ≤ C * (Fintype.card S : ℝ) ^ ε := hb B d hlarge.2 hfreeB hlo hhi
        _ ≤ C * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsize) hε.le) hC.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg D₀))
          (by positivity)
    · calc
        (d : ℝ) ≤ D₀ := by exact_mod_cast (show d ≤ D₀ by omega)
        _ ≤ C + D₀ := le_add_of_nonneg_left hC.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hnε
  calc
    _ ≤ ((d : ℝ) + 1) * n := he
    _ ≤ ((C + D₀) * (n : ℝ) ^ ε + (n : ℝ) ^ ε) * n :=
      mul_le_mul_of_nonneg_right (add_le_add hd hnε) hnr.le
    _ = (C + D₀ + 1) * (n : ℝ) ^ (1 + ε) := by rw [Real.rpow_add hnr, Real.rpow_one]; ring

end Erdos571
