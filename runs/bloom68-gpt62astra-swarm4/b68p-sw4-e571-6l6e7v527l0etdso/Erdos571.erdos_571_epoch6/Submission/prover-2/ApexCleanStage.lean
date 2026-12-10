import Submission.ApexHeavyLaw
import Submission.ApexCleanFibers

/-! # Removing the segments in large endpoint fibers

Use the heavy law at a constant chosen *before* the host graph. At a single
position take all heavy segments together, and charge their extensions to the
raw segment bound. Sum over the positions, consuming at most half of the
abundance guaranteed on entry to the stage.
-/

open SimpleGraph Finset Fintype

namespace Erdos571.ApexPaths.Clean

private lemma tripleCount_mono {V : Type*} {h : ℕ} {P Q : Finset (Seq V h)}
    (hs : P ⊆ Q) (hh : 0 < h) (x v y : V) :
    tripleCount P hh x v y ≤ tripleCount Q hh x v y := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ hs)

private lemma exists_of_endsCount_pos {V : Type*} {h : ℕ} {P : Finset (Seq V h)}
    {x y : V} (hp : 0 < endsCount P x y) : ∃ p ∈ P, p 0 = x ∧ p (Fin.last h) = y := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hp
  exact ⟨p, Finset.mem_filter.mp hp⟩

private lemma fixed_preimage {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (P : Finset (Seq V m))
    (valid : ∀ p ∈ P, MapPath G m p) (Δ : ℕ) (hmax : ∀ v, G.degree v ≤ Δ) (i h : ℕ)
    (hi : i+h ≤ m) (T : Finset (Seq V h))
    [inst : DecidablePred (fun p : Seq V m ↦ seg p i h hi ∈ T)] :
    (P.filter (fun p ↦ seg p i h hi ∈ T)).card ≤ Δ^(m-h)*T.card := by
  apply le_trans (b := _) _ (seg_preimage_bound G P valid Δ hmax i h hi T)
  apply le_of_eq
  apply congrArg Finset.card
  congr!

/-- Charge the extensions at one position to its heavy segments. The large
constant on `b` is independent of the host, including its degree scale. -/
private lemma charge_position {m h K L d n a b : ℕ} (hhm : h ≤ m) (hK : 1 ≤ K)
    (hraw : a ≤ (K*d)^(m-h)*b) (hheavy : ((m+1)*(2*L)*K^m)*b ≤ n*d^h) :
    ((m-h+1)*(2*L))*a ≤ n*d^m := by
  have hcoeff : (m-h+1)*(2*L)*K^(m-h) ≤ (m+1)*(2*L)*K^m := by
    apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
    exact Nat.pow_le_pow_right hK (Nat.sub_le _ _)
  calc
    _ ≤ ((m-h+1)*(2*L))*((K*d)^(m-h)*b) := Nat.mul_le_mul_left _ hraw
    _ = d^(m-h)*(((m-h+1)*(2*L)*K^(m-h))*b) := by rw [mul_pow]; ac_rfl
    _ ≤ d^(m-h)*(n*d^h) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hcoeff).trans hheavy)
    _ = n * (d^(m-h)*d^h) := by ac_rfl
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hhm]

private lemma charge_union {α : Type*} [DecidableEq α] {s a N : ℕ} (hs : 0 < s)
    (B : Fin s → Finset α) (each : ∀ i, (s*a)*(B i).card ≤ N) :
    a*(Finset.univ.biUnion B).card ≤ N := by
  apply Nat.le_of_mul_le_mul_left (c := s) _ hs
  calc
    _ = (s*a)*(Finset.univ.biUnion B).card := by ac_rfl
    _ ≤ (s*a)*∑ i, (B i).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i, (s*a)*(B i).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin s, N := Finset.sum_le_sum fun i _ ↦ each i
    _ = s*N := by simp

/-- Upgrade a uniform family of clean length-`m` paths from stage `h-1` to
stage `h`. The new fiber and degree thresholds are chosen before the host and
before the input family. The cost in abundance is just a factor of two. -/
lemma upgrade_stage {W : Type} (H : SimpleGraph W) {j K m h F L : ℕ}
    (heavy : HeavyLaw H j K) (hh : 2 ≤ h) (hhj : h ≤ j) (hhm : h ≤ m) (hK : 1 ≤ K) :
    ∃ T D : ℕ, F ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), D ≤ d →
      H.Free G → (∀ v, G.degree v ≤ K*d) → ∀ P : Finset (Seq V m),
      (∀ p ∈ P, MapPath G m p) → GoodSegs P (h-1) F → Fintype.card V * d^m ≤ L*P.card →
      ∃ Q : Finset (Seq V m), (∀ p ∈ Q, MapPath G m p) ∧ GoodSegs Q h T ∧
        Fintype.card V * d^m ≤ (2*L)*Q.card := by
  let C := (m+1)*(2*L)*K^m
  obtain ⟨R, D, hheavy⟩ := heavy h hh hhj C F
  let T := (h+1)*R*(F*F)
  refine ⟨max F T, D, le_max_left _ _, ?_⟩
  intro V _ _ G _ d hd hfree hmax P valid good abundant
  classical
  let I := Fin (m-h+1)
  have pos (i : I) : i.val+h ≤ m := by have := i.isLt; change i.val < m-h+1 at this; omega
  let segs (i : I) := slices P i.val h (pos i)
  let hot (i : I) := (segs i).filter (fun q ↦ T < endsCount (segs i) (q 0) (q (Fin.last h)))
  let bad (i : I) := P.filter (fun p ↦ seg p i.val h (pos i) ∈ hot i)
  let U := Finset.univ.biUnion bad
  let Q := P \ U
  have hv (i : I) : ∀ q ∈ hot i, MapPath G h q :=
    fun q hq ↦ slices_valid valid i h (pos i) q (Finset.mem_filter.mp hq).1
  have hr (i : I) : ∀ q ∈ hot i, Rich G h R (q 0) (q (Fin.last h)) := by
    intro q hq
    exact rich_of_large_fiber valid good i (pos i) _ _ (Finset.mem_filter.mp hq).2
  have htr (i : I) (x z y : V) : tripleCount (hot i) (by omega) x z y ≤ F :=
    (tripleCount_mono (Finset.filter_subset _ (segs i)) _ x z y).trans
      (tripleCount_slices_le hh good i (pos i) x z y)
  have bud (i : I) : ((m-h+1)*(2*L))*(bad i).card ≤ Fintype.card V * d^m := by
    apply charge_position (b := (hot i).card) hhm hK
    · exact fixed_preimage G P valid (K*d) hmax i h (pos i) (hot i)
    · exact hheavy G d hd hmax hfree (hot i) (hv i) (hr i) (htr i)
  have loss : (2*L)*U.card ≤ Fintype.card V * d^m := charge_union (by omega) bad bud
  have hsub : Q ⊆ P := Finset.sdiff_subset
  refine ⟨Q, fun p hp ↦ valid p (hsub hp), ?_, ?_⟩
  · intro l hl₁ hl i hi x y
    by_cases he : l = h
    · subst l
      let a : I := ⟨i, by omega⟩
      have hmono := endsCount_mono (Finset.image_subset_image (f := fun p ↦ seg p i h hi) hsub) x y
      by_cases hp : 0 < endsCount (slices Q i h hi) x y
      · obtain ⟨q, hq, hx, hy⟩ := exists_of_endsCount_pos hp
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hn : p ∉ U := (Finset.mem_sdiff.mp hp).2
        have light : endsCount (segs a) x y ≤ T := by
          by_contra! hlarger
          apply hn
          refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hsub hp, ?_⟩⟩
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_image_of_mem _ (hsub hp), ?_⟩
          simpa only [show seg p a.val h (pos a) 0 = x from hx,
            show seg p a.val h (pos a) (Fin.last h) = y from hy] using hlarger
        exact (hmono.trans light).trans (le_max_right _ _)
      · exact (Nat.eq_zero_of_not_pos hp).le.trans (Nat.zero_le _)
    · exact ((endsCount_mono (Finset.image_subset_image hsub) x y).trans
        (good l hl₁ (by omega) i hi x y)).trans (le_max_left _ _)
  · have hc : L*P.card ≤ L*Q.card + L*U.card := by
      simpa only [Nat.mul_add] using Nat.mul_le_mul_left L (Finset.card_le_card_sdiff_add_card (s := P) (t := U))
    rw [Nat.mul_assoc] at loss ⊢
    omega

end Erdos571.ApexPaths.Clean
