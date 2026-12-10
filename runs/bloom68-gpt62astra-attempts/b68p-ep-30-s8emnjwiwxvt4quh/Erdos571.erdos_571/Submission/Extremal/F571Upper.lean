import Submission.Extremal.F571Pigeonhole
import Submission.Extremal.F571Peeling
import Submission.Extremal.F571Cut
import Submission.Extremal.F571UpperScale

/-! # The unconditional finite-family upper count -/
namespace Family571
open BC SimpleGraph Finset Fintype Filter Asymptotics
noncomputable section
open Classical

/-- Finite count at integer extension scale `k`. A family-free host on `n`
vertices has at most `2 n (k+b)` edges as soon as `k^b ≥ t n^(r-1)`.
Only bipartite union obstructions need be forbidden. No balance is used. -/
theorem family_upper_count {r a b t k : ℕ} {V : Type} [Fintype V]
    (T : SimpleGraph (Vertex r a)) (tree : T.IsTree) (he : T.edgeFinset.card = b)
    (hr : 0 < r) (ht : 0 < t) (G : SimpleGraph V) (hf : FamilyFree (bipFamily T t) G)
    (hk : Fintype.card V ^ (r-1) * t ≤ k^b) :
    G.edgeFinset.card ≤ 2 * (Fintype.card V * (k+b)) := by
  obtain ⟨B,hBG,hbi,hcut⟩ := exists_dense_cut G
  apply hcut.trans (Nat.mul_le_mul_left 2 (edges_le_of_low_vertex B (k+b) ?_))
  intro W _ _ K hKB
  obtain ⟨f⟩ := hKB
  by_contra! hd
  have hW := Fintype.card_le_of_embedding f.toEmbedding
  have hK : Fintype.card W ^ r * t ≤ K.labelledCopyCount T := calc
    _ = Fintype.card W * (Fintype.card W ^ (r-1) * t) := by
      conv_lhs => rw [show r = (r-1)+1 by omega,pow_succ]
      ac_rfl
    _ ≤ Fintype.card W * (Fintype.card V ^ (r-1) * t) := by gcongr
    _ ≤ Fintype.card W * k^b := Nat.mul_le_mul_left _ hk
    _ ≤ _ := by
      rw [← he]; apply tree_count T tree
      intro v; rw [he]; exact (hd v).le
  obtain ⟨P⟩ := pages_of_count T K hK
  obtain ⟨H,hH,⟨h⟩⟩ := P.realize ht
  have hHbi := Colorable.of_hom (f.comp h).toHom hbi
  exact hf H (mem_bipFamily.mpr ⟨hH,hHbi⟩) ⟨(Copy.ofLE B G hBG).comp (f.comp h)⟩

/-- The analytic upper half uses exactly the BC exponent `2 - a/b`.
It holds for every positive multiplicity, not just large ones. -/
theorem bipFamily_upper {r a b t : ℕ} (T : SimpleGraph (Vertex r a)) (tree : T.IsTree)
    (he : T.edgeFinset.card = b) (hr : 0 < r) (hb : 0 < b) (ht : 0 < t) :
    (fun n : ℕ ↦ (extremalNumberForFamily n (bipFamily T t) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n:ℝ)^(2 - (a:ℝ)/b)) := by
  apply IsBigO.of_bound (2 * (t+b+1) : ℝ)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Real.norm_natCast,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hc : b+1 = r+a := by simpa [he,Vertex] using tree.card_edgeFinset
  obtain ⟨k,hk,hscale⟩ := upper_scale hn hb ht hr hc
  apply (extremal_cast_le_iff (by positivity)).mpr
  intro G hf
  have h := family_upper_count T tree he hr ht G hf (k := k) (by simpa using hk)
  exact (Nat.cast_le.mpr (by simpa using h)).trans hscale

/-- Forbidding all unions is at least as restrictive as forbidding just the bipartite unions. -/
lemma extremal_power_le_bip (r a t n : ℕ) (T : SimpleGraph (Vertex r a)) :
    extremalNumberForFamily n (powerFamily T t) ≤ extremalNumberForFamily n (bipFamily T t) := by
  apply extremal_le_iff.mpr; intro G hf
  exact edges_le_extremal (fun H hH ↦ hf H (mem_bipFamily.mp hH).1)

theorem powerFamily_upper {r a b t : ℕ} (T : SimpleGraph (Vertex r a)) (tree : T.IsTree)
    (he : T.edgeFinset.card = b) (hr : 0 < r) (hb : 0 < b) (ht : 0 < t) :
    (fun n : ℕ ↦ (extremalNumberForFamily n (powerFamily T t) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n:ℝ)^(2 - (a:ℝ)/b)) := by
  refine IsBigO.trans ?_ (bipFamily_upper T tree he hr hb ht)
  apply IsBigO.of_bound 1
  apply Filter.Eventually.of_forall; intro n
  simpa using extremal_power_le_bip r a t n T

end
end Family571
