import Submission.PathHits
import Submission.PathSparse

/-! Counting paths after removing the robust (and hence negligible) short slices, in
increasing order of their length. -/

namespace Erdos571.PathCount
open Finset Function SimpleGraph

/-- In lengths zero and one, the endpoint pair determines the whole tuple. -/
private theorem light_one {V : Type} {w : ℕ} (P : Finset (Tuple V w)) : Light P 1 1 := by
  classical
  intro s l h hl e
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have E : endpoints p = endpoints q := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  have h0 := congrArg Prod.fst E
  have h1 := congrArg Prod.snd E
  funext i
  have hit : i = 0 ∨ i = Fin.last l := by
    have hv := i.isLt
    by_cases h : i.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change i.val = l; omega))
  rcases hit with rfl | rfl
  · exact h0
  · exact h1

private theorem pullback_le {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w j D : ℕ} (s : ℕ) (h : s+j ≤ w) (hΔ : G.maxDegree ≤ D) {P : Finset (Tuple V w)}
    (hP : P ⊆ paths G w) (B : Finset (Tuple V j)) :
    open Classical in (P.filter (fun p ↦ segment p s j h ∈ B)).card ≤ B.card * D^(w-j) := by
  classical
  let Q := P.filter (fun p ↦ segment p s j h ∈ B)
  have f : Set.MapsTo (fun p : Tuple V w ↦ segment p s j h) (↑Q : Set (Tuple V w)) (↑B : Set (Tuple V j)) := by
    intro p hp; exact (mem_filter.mp (show p ∈ Q from hp)).2
  calc
    Q.card = ∑ b ∈ B, (Q.filter (fun p ↦ segment p s j h = b)).card := card_eq_sum_card_fiberwise f
    _ ≤ ∑ _b ∈ B, D^(w-j) := by
      apply sum_le_sum; intro b _
      apply le_trans _ (card_paths_with_segment_le s j w h b hΔ)
      exact card_le_card (filter_subset_filter _ (subset_trans (filter_subset ..) hP))
    _ = _ := by simp

/-- The property at a single stage of the bounded-multiplicity induction. -/
private def Stage {U : Type} (H : SimpleGraph U) (K w b : ℕ) : Prop :=
  ∃ C L D0 : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D0 ≤ d → G.maxDegree ≤ K*d → d+w ≤ G.minDegree → H.Free G →
      ∃ P ⊆ paths G w, Fintype.card V * d^w ≤ C*P.card ∧ Light P b L

private theorem stage_one {U : Type} (H : SimpleGraph U) (K w : ℕ) : Stage H K w 1 := by
  refine ⟨1,1,0,by decide, ?_⟩
  intro V _ G _ d _ _ hm _
  exact ⟨paths G w, subset_rfl, by simpa using card_paths_ge hm, light_one _⟩

private theorem stage_succ {U : Type} {H : SimpleGraph U} {K k w j : ℕ}
    (hND : NoDense H k K) (hK : 1 ≤ K) (hj : 2 ≤ j) (hjk : j ≤ k) (hjw : j ≤ w)
    (hOld : Stage H K w (j-1)) : Stage H K w j := by
  classical
  obtain ⟨C,L,D,hC,hOld⟩ := hOld
  let o := w-j+1
  let T := o*(2*C)*K^(w-j)
  obtain ⟨M,D',small⟩ := sparse_cleared hND hj hjk hK T L
  refine ⟨2*C, max L (M*(j+1)*L^2), max D D', by positivity, ?_⟩
  intro V _ G _ d hd hΔ hδ hfree
  obtain ⟨P,hP,mass,light⟩ := hOld G d ((le_max_left ..).trans hd) hΔ hδ hfree
  let I := Fin o
  have hs (s : I) : s.val + j ≤ w := by have := s.isLt; dsimp [o] at this; omega
  let seg (s : I) (p : Tuple V w) := segment p s.val j (hs s)
  let Q (s : I) := P.image (seg s)
  have hQ (s : I) : Q s ⊆ paths G j := by
    rintro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; exact segment_mem_paths (hP hp) (hs s)
  have hL (s : I) : Light (Q s) (j-1) L := light.segment s.val j (hs s)
  let Bad (s : I) := cleared G (Q s) M
  have hBad (s : I) : T * (Bad s).card ≤ Fintype.card V*d^j :=
    small G d ((le_max_right ..).trans hd) hΔ ((Nat.le_add_right d w).trans hδ) hfree _ (hQ s) (hL s)
  let Rem (s : I) := P.filter (fun p ↦ seg s p ∈ Bad s)
  have hRem (s : I) : o*(2*C)*(Rem s).card ≤ Fintype.card V*d^w := by
    calc
      _ ≤ o*(2*C)*((Bad s).card*(K*d)^(w-j)) :=
        Nat.mul_le_mul_left _ (pullback_le s.val (hs s) hΔ hP (Bad s))
      _ = (T*(Bad s).card)*d^(w-j) := by dsimp [T]; rw [mul_pow]; ac_rfl
      _ ≤ (Fintype.card V * d^j) * d^(w-j) := Nat.mul_le_mul_right _ (hBad s)
      _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hjw]
  let U0 := (univ : Finset I).biUnion Rem
  have hU : U0 ⊆ P := by
    intro p hp; obtain ⟨s, _, hps⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hps).1
  have hUrem : (2*C)*U0.card ≤ Fintype.card V*d^w := by
    apply Nat.le_of_mul_le_mul_left (hc := show 0 < o by dsimp [o]; omega) (c := o)
    calc
      _ = o*(2*C)*U0.card := (Nat.mul_assoc ..).symm
      _ ≤ o*(2*C)*(∑ s : I, (Rem s).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ s : I, o*(2*C)*(Rem s).card := mul_sum ..
      _ ≤ ∑ _s : I, Fintype.card V*d^w := sum_le_sum fun s _ ↦ hRem s
      _ = _ := by simp [I]
  let P' := P \ U0
  refine ⟨P', (sdiff_subset ..).trans hP, ?_, ?_⟩
  · have he : P'.card + U0.card = P.card := card_sdiff_add_card_eq_card hU
    rw [← he, Nat.mul_add] at mass
    rw [Nat.mul_assoc, two_mul] at hUrem ⊢
    omega
  · intro s l h hl e
    have hsub : P' ⊆ P := sdiff_subset ..
    by_cases hlj : l = j
    · subst l
      let i : I := ⟨s, by dsimp [o]; omega⟩
      let S := ((P'.image (seg i)).filter (fun p ↦ endpoints p = e))
      change S.card ≤ _
      by_cases hc : Clear G j M e.1 e.2
      · have hem : S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro q hq
          obtain ⟨hq, he⟩ := mem_filter.mp hq
          obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
          obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
          apply hout
          refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hp,?_⟩⟩
          exact mem_filter.mpr ⟨mem_image_of_mem _ hp, by simpa only [he] using hc⟩
        simp [hem]
      · have hsq : S ⊆ (Q i).filter (fun q ↦ endpoints q = e) :=
          filter_subset_filter _ (image_subset_image hsub)
        exact (card_le_card hsq).trans ((card_small_fiber hj (hQ i) (hL i) e hc).trans (le_max_right ..))
    · exact (light.mono hsub s l h (by omega) e).trans (le_max_left ..)

/-- In a sufficiently high-degree `NoDense` host, a constant fraction of labelings on the
natural `n d^(k+2)` scale survive with uniformly bounded multiplicities at all short
segment endpoints. -/
theorem exists_light {U : Type} {H : SimpleGraph U} {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hH : NoDense H k K) :
    ∃ C L D0 : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), D0 ≤ d → G.maxDegree ≤ K*d → d+(k+2) ≤ G.minDegree → H.Free G →
        ∃ P ⊆ paths G (k+2), Fintype.card V * d^(k+2) ≤ C*P.card ∧ Light P k L := by
  have induction_step : ∀ j ≤ k, 1 ≤ j → Stage H K (k+2) j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj _
      cases j with
      | zero => exact stage_one H K _
      | succ j => exact stage_succ hH hK (by omega) hj (by omega) (by simpa using ih (by omega) (by omega))
  exact induction_step k le_rfl hk

end Erdos571.PathCount
