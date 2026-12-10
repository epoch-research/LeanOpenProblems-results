import Submission.Regularization
import Submission.Prune

/-! # Extremal upper bounds via almost-regular bipartite hosts -/

open Filter Finset SimpleGraph Asymptotics

namespace Erdos571

/-- To prove an upper power bound for a forbidden graph it is enough to work in
nonempty almost-regular bipartite hosts with large minimum degree. The degree
ratio `K` is independent of the host and of its order. -/
theorem extremal_upper_of_bipartite_almost_regular {W : Type*} (H : SimpleGraph W)
    (β : ℝ) (hβ : 0 < β) (hembed : ∀ K : ℕ, 0 < K → ∃ c : ℝ,
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsBipartite → G.maxDegree ≤ K * G.minDegree →
          c * (Fintype.card V : ℝ)^β < (G.minDegree : ℝ) → H ⊑ G) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + β)) := by
  classical
  obtain ⟨K,hK,hreg⟩ := Regularization.exists_induce_almost_regular.{0} β hβ
  obtain ⟨c,hc⟩ := hembed K hK
  let C : ℝ := max K (8*c)
  have hK' : (K:ℝ) ≤ C := le_max_left _ _
  have hc' : 8*c ≤ C := le_max_right _ _
  have hC : 0 < C := (show (0:ℝ)<K by exact_mod_cast hK).trans_le hK'
  refine isBigO_iff.mpr ⟨2*C, Eventually.of_forall ?_⟩
  intro n
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  by_contra! h
  have hn : 0 ≤ 2*C*(n:ℝ)^(1+β) := by positivity
  obtain ⟨G,_,hfree,hed⟩ := (lt_extremalNumber_iff_of_nonneg H (V := Fin n) hn).mp (by simpa using h)
  obtain ⟨B,hle,hbi,hB⟩ := exists_dense_bipartite G
  have hcut : (#G.edgeFinset : ℝ) ≤ 2 * #B.edgeFinset := by
    convert! (Nat.cast_le (α := ℝ)).mpr hB using 1 <;> push_cast <;> congr
    apply Subsingleton.elim
  have he : C*(Fintype.card (Fin n):ℝ)^(1+β) < #B.edgeFinset := by simp only [Fintype.card_fin]; linarith
  obtain ⟨s,hs,d,hd,hdeg⟩ := hreg B hK' he
  let T := B.induce (s : Set (Fin n))
  have : Nonempty s := hs.to_subtype
  have hT : T.IsBipartite := Colorable.of_hom (SimpleGraph.Copy.induce B _).toHom hbi
  obtain ⟨u,hum⟩ := T.exists_minimal_degree_vertex
  obtain ⟨v,hvm⟩ := T.exists_maximal_degree_vertex
  have hm : d ≤ T.minDegree := by rw [hum]; convert! (hdeg u).1
  have hM : (T.maxDegree:ℝ) ≤ K*d := by rw [hvm]; convert! (hdeg v).2
  have hratio : T.maxDegree ≤ K * T.minDegree := by
    exact_mod_cast hM.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
  have hmin : c * (Fintype.card s:ℝ)^β < T.minDegree := by
    rw [Fintype.card_coe]
    refine lt_of_le_of_lt ?_ (hd.trans_le hm)
    nlinarith [mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg (#s).cast_nonneg β)]
  have := hc T hT hratio hmin
  exact hfree ((this.trans (SimpleGraph.Copy.induce B (↑s : Set (Fin n))).isContained).mono_right hle)

end Erdos571
