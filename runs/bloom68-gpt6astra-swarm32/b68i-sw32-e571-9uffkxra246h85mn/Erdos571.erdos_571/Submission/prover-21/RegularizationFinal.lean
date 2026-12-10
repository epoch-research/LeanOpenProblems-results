import Submission.Regularize
import Submission.MaxCut

/-! # Reduction to almost-regular bipartite graphs -/

open SimpleGraph Filter Asymptotics
namespace Erdos571.Regularization
variable {V W : Type*}

open scoped Classical in
theorem exists_bipartite_regular_copy [Fintype V] (G : SimpleGraph V)
    (r : ℝ) (hr : 1 < r) (p : ℕ) (hp : 2 ≤ p)
    (hpower : (p : ℝ) * (4 / (p : ℝ)) ^ r ≤ 1 / 4)
    (hlarge : ((p : ℝ) ^ 2 + 8) * (Fintype.card V : ℝ) ^ r <
      (G.edgeFinset.card : ℝ)) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m),
      H ⊑ G ∧ 0 < m ∧ H.IsBipartite ∧ H.IsBalanced (64 * (p : ℝ)) ∧
      (G.edgeFinset.card : ℝ) * (m : ℝ) ^ r ≤
        4 * (H.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ r ∧
      ∃ d : ℕ, 0 < d ∧ ∀ v, d ≤ H.degree v ∧ H.degree v ≤ 64 * p * d := by
  obtain ⟨m, H₀, hdec, hH₀G, hm, hedge, d₀, hd₀, hdegrees⟩ :=
    exists_regular_copy G r hr p hp hpower hlarge
  have hdec_eq : hdec = Classical.decRel H₀.Adj := Subsingleton.elim _ _
  cases hdec_eq
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨vmax, hvmax⟩ := H₀.exists_maximal_degree_vertex
  obtain ⟨vmin, hvmin⟩ := H₀.exists_minimal_degree_vertex
  have hmin : d₀ ≤ H₀.minDegree := by rw [hvmin]; exact (hdegrees vmin).1
  have hmax : H₀.maxDegree ≤ 32 * p * H₀.minDegree := by
    rw [hvmax]
    exact (hdegrees vmax).2.trans (Nat.mul_le_mul_left _ hmin)
  have hbalanced : H₀.IsBalanced (32 * (p : ℝ)) := by
    change (H₀.maxDegree : ℝ) ≤ (32 * (p : ℝ)) * H₀.minDegree
    exact_mod_cast hmax
  obtain ⟨H, hHH₀, hbip, hdeg, hcard, hmin', hmax'⟩ := exists_bipartite_subgraph_bounds H₀
  have hbalanced' : H.IsBalanced (64 * (p : ℝ)) := by
    have h := isBalanced_of_degree_le_twice hHH₀ hdeg
      (by positivity : (0 : ℝ) ≤ 32 * (p : ℝ)) hbalanced
    simpa only [show 2 * (32 * (p : ℝ)) = 64 * (p : ℝ) by ring] using h
  have hminpos : 0 < H.minDegree := by omega
  have hmaxH : H.maxDegree ≤ 64 * p * H.minDegree := by
    change (H.maxDegree : ℝ) ≤ (64 * (p : ℝ)) * H.minDegree at hbalanced'
    exact_mod_cast hbalanced'
  refine ⟨m, H, (SimpleGraph.IsContained.of_le hHH₀).trans hH₀G,
    hm, hbip, hbalanced', ?_, H.minDegree, hminpos, ?_⟩
  · have hcardR : (H₀.edgeFinset.card : ℝ) ≤ 2 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast hcard
    have hsecond : 2 * (H₀.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ r ≤
        4 * (H.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ r := by
      nlinarith [mul_le_mul_of_nonneg_right hcardR
        (Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card V)) r)]
    simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hedge hsecond ⊢
    exact hedge.trans hsecond
  · intro v
    exact ⟨H.minDegree_le_degree v, (H.degree_le_maxDegree v).trans hmaxH⟩

open scoped Classical in
theorem edge_card_le_of_bipartite_regular_bound [Fintype V]
    (F : SimpleGraph W) (r : ℝ) (hr : 1 < r) (p : ℕ) (hp : 2 ≤ p)
    (hpower : (p : ℝ) * (4 / (p : ℝ)) ^ r ≤ 1 / 4)
    (C : ℝ) (_hC : 0 ≤ C)
    (hregular : ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      H.IsBipartite → H.IsBalanced (64 * (p : ℝ)) → F.Free H →
      (H.edgeFinset.card : ℝ) ≤ C * (m : ℝ) ^ r)
    (G : SimpleGraph V) (hfree : F.Free G) :
    (G.edgeFinset.card : ℝ) ≤
      max ((p : ℝ) ^ 2 + 8) (4 * C) * (Fintype.card V : ℝ) ^ r := by
  by_cases hlarge : ((p : ℝ) ^ 2 + 8) * (Fintype.card V : ℝ) ^ r <
      (G.edgeFinset.card : ℝ)
  · obtain ⟨m, H, ⟨f⟩, hm, hbip, hbal, hedge, _⟩ :=
      exists_bipartite_regular_copy G r hr p hp hpower hlarge
    have hfreeH : F.Free H := fun ⟨g⟩ => hfree ⟨f.comp g⟩
    have hH := hregular m H hbip hbal hfreeH
    have hmpow : (0 : ℝ) < (m : ℝ) ^ r :=
      Real.rpow_pos_of_pos (by exact_mod_cast hm) _
    have hNpow : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ r :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hE : (G.edgeFinset.card : ℝ) ≤ 4 * C * (Fintype.card V : ℝ) ^ r := by
      apply (mul_le_mul_iff_left₀ hmpow).mp
      calc
        (G.edgeFinset.card : ℝ) * (m : ℝ) ^ r ≤
            4 * (H.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ r := hedge
        _ ≤ 4 * (C * (m : ℝ) ^ r) * (Fintype.card V : ℝ) ^ r := by
          gcongr
        _ = (4 * C * (Fintype.card V : ℝ) ^ r) * (m : ℝ) ^ r := by ring
    exact hE.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hNpow)
  · exact (not_lt.mp hlarge).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))

open scoped Classical in
theorem isBigO_extremalNumber_of_bipartite_regular_bound
    (F : SimpleGraph W) (r : ℝ) (hr : 1 < r)
    (hregular : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
        H.IsBipartite → H.IsBalanced K → F.Free H →
        (H.edgeFinset.card : ℝ) ≤ C * (m : ℝ) ^ r) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ r) := by
  obtain ⟨p, hp, hpower⟩ := exists_regularization_scale r hr
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨C, hC, hbound⟩ := hregular (64 * (p : ℝ)) (by positivity)
  let D : ℝ := max ((p : ℝ) ^ 2 + 8) (4 * C)
  have hD : 0 ≤ D := le_trans (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2 + 8)
    (le_max_left _ _)
  apply Asymptotics.IsBigO.of_bound D
  apply Filter.Eventually.of_forall
  intro n
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [← Fintype.card_fin n]
  apply (SimpleGraph.extremalNumber_le_iff_of_nonneg F (by positivity)).mpr
  intro G _ hG
  simpa only [D, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using
    edge_card_le_of_bipartite_regular_bound F r hr p hp hpower C hC hbound G hG

end Erdos571.Regularization
