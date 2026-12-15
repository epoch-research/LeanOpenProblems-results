import Submission.Batch
/-! # Greedy extraction and regularity of heavy carriers -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset
variable {I : Type} {Q : Form I} {A B C T : Family I} {d a b k : ℕ} {L D ε : ℝ}

lemma greedy (hA : Reg Q d a L A) (ht : T ⊆ A) (hts : count T ≤ (L/D)^a)
    (hd : 1 < D) (hL : D ≤ L) :
    ∃ (U : Family I) (f : ℕ → Family I) (g : ℕ → P I → Family I),
      U ⊆ T ∧ Reg Q d a (L/D) U ∧ (∀ k, 1 ≤ k → k < a → Batch Q d a k L D A (f k) (g k)) ∧
      T \ U ⊆ (Ico 1 a).biUnion (fun k => pack (f k) (g k)) := by
  classical
  have hscale : 1 ≤ L / D := (one_le_div (zero_lt_one.trans hd)).mpr hL
  induction T using Finset.strongInductionOn generalizing A with
  | _ T ih =>
    by_cases hcap : ∀ k : ℕ, 1 ≤ k → k < a → ∀ M : P I, Label Q M (d-k) →
        pop T M ≤ (L/D)^(a-k)
    · refine ⟨T, fun _ => ∅, fun _ _ => ∅, Subset.refl _,
        ⟨hscale, hA.pos, hA.low, fun X hX => hA.labels X (ht hX), hts, hcap⟩, ?_, by simp⟩
      intro k _ _
      exact ⟨by simp, by simp, by simp, by simp⟩
    push Not at hcap
    obtain ⟨k, hk, hka, M, hM, hheavy⟩ := hcap
    let S := occupants T M
    let R := T \ S
    have hp : 0 < (L/D)^(a-k) := pow_pos (zero_lt_one.trans_le hscale) _
    have hR : R ⊂ T := sdiff_ssubset (filter_subset _ _) (cnt_pos.mp (hp.trans hheavy))
    have hRA : R ⊆ A := hR.1.trans ht
    -- Use R itself as the recursive parent, so every later group lies in R.
    have hreg : Reg Q d a L R :=
      ⟨hA.one, hA.pos, hA.low, fun X hX => hA.labels X (hRA hX),
        (cnt_mono hRA).trans hA.size, fun i hi hia W hW =>
          (pop_mono hRA le_rfl).trans (hA.cap i hi hia W hW)⟩
    obtain ⟨U, f, g, hU, hu, hb, hcov⟩ :=
      ih R hR (A := R) hreg (Subset.refl _) ((cnt_mono hR.1).trans hts)
    have hbA (i : ℕ) (hi : 1 ≤ i) (hia : i < a) : Batch Q d a i L D A (f i) (g i) := by
      have b := hb i hi hia
      exact ⟨b.labels, fun W hW => (b.sub W hW).trans (filter_subset_filter _ hRA),
        b.heavy, b.disj⟩
    have bk := hb k hk hka
    -- All occupants of M were removed, but each group must be nonempty.
    have hn : M ∉ f k := by
      intro hm
      obtain ⟨X, hX⟩ := cnt_pos.mp (hp.trans (bk.heavy M hm))
      obtain ⟨hXR, hXM⟩ := mem_occupants.mp (bk.sub M hm hX)
      obtain ⟨hXT, hXS⟩ := mem_sdiff.mp hXR
      exact hXS (mem_occupants.mpr ⟨hXT, hXM⟩)
    let G := Function.update (g k) M S
    have hGM : G M = S := Function.update_self ..
    have hG (W : P I) (hW : W ∈ f k) : G W = g k W :=
      Function.update_of_ne (fun e : W = M => hn (e ▸ hW)) _ _
    have hins : Batch Q d a k L D A (insert M (f k)) G := by
      have b := hbA k hk hka
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro W hW
        rcases mem_insert.mp hW with rfl | hw
        · exact hM
        · exact b.labels W hw
      · intro W hW
        rcases mem_insert.mp hW with rfl | hw
        · rw [hGM]
          exact filter_subset_filter _ ht
        · rw [hG W hw]
          exact b.sub W hw
      · intro W hW
        rcases mem_insert.mp hW with rfl | hw
        · rw [hGM]
          exact hheavy
        · rw [hG W hw]
          exact b.heavy W hw
      · rw [coe_insert]
        apply Set.PairwiseDisjoint.insert
        · exact b.disj.mono_on fun W hW => (hG W hW).le
        · intro W hW _
          rw [hGM, hG W hW]
          have hWR : g k W ⊆ R := (bk.sub W hW).trans (filter_subset _ _)
          exact disjoint_sdiff.mono_right hWR
    have hpack : pack (insert M (f k)) G = S ∪ pack (f k) (g k) := by
      unfold pack
      rw [biUnion_insert, hGM, biUnion_congr rfl hG]
    refine ⟨U, Function.update f k (insert M (f k)), Function.update g k G,
      hU.trans hR.1, hu, ?_, ?_⟩
    · intro i hi hia
      by_cases he : i = k
      · subst i
        simpa only [Function.update_self] using hins
      · rw [Function.update_of_ne he, Function.update_of_ne he]
        exact hbA i hi hia
    · intro X hX
      obtain ⟨hXT, hXU⟩ := mem_sdiff.mp hX
      by_cases hXS : X ∈ S
      · refine mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hk, hka⟩, ?_⟩
        rw [Function.update_self, Function.update_self, hpack]
        exact mem_union_left _ hXS
      · have hx : X ∈ R \ U := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hXT, hXS⟩, hXU⟩
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hcov hx)
        refine mem_biUnion.mpr ⟨i, hi, ?_⟩
        by_cases he : i = k
        · subst i
          rw [Function.update_self, Function.update_self, hpack]
          exact mem_union_right _ hxi
        · rw [Function.update_of_ne he, Function.update_of_ne he]
          exact hxi

lemma Batch.reg {g : P I → Family I} (h : Batch Q d a k L D A C g)
    (hA : Reg Q d a L A) (hd : 1 < D) (hL : D ≤ L) (hk : 1 ≤ k) (hka : k < a) :
    Reg Q d k (D^d * L) C := by
  classical
  have hd0 : 0 < D := zero_lt_one.trans hd
  have hscale : 0 < L/D := zero_lt_one.trans_le ((one_le_div hd0).mpr hL)
  -- Count either all carriers (j = 0) or just those lying in a fixed section.
  have bound (j : ℕ) (hj : j < k) (X Y : Family I) (hX : X ⊆ C)
      (hg : ∀ W ∈ X, g W ⊆ Y) (hY : count Y ≤ L^(a-j)) :
      count X ≤ (D^d * L)^(k-j) := by
    have hdisj : (X : Set (P I)).PairwiseDisjoint g := h.disj.subset hX
    have hcount : count X * (L/D)^(a-k) ≤ L^(a-j) := by
      calc
        count X * (L/D)^(a-k) = ∑ _W ∈ X, (L/D)^(a-k) := (cnt_sum X _).symm
        _ ≤ ∑ W ∈ X, count (g W) := sum_le_sum fun W hW => (h.heavy W (hX hW)).le
        _ = count (X.biUnion g) := by simp only [count, card_biUnion hdisj, Nat.cast_sum]
        _ ≤ count Y := cnt_mono (biUnion_subset.mpr hg)
        _ ≤ L^(a-j) := hY
    calc
      count X ≤ D^(a-k) * L^(k-j) := by
        apply le_of_mul_le_mul_right _ (pow_pos hscale (a-k))
        refine hcount.trans_eq ?_
        rw [mul_right_comm, ← mul_pow, mul_div_cancel₀ L hd0.ne', ← pow_add,
          show a-k+(k-j) = a-j by omega]
      _ ≤ (D^d * L)^(k-j) := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hA.Lpos.le _)
        exact (pow_le_pow_right₀ hd.le ((Nat.sub_le a k).trans hA.low)).trans
          (le_self_pow₀ (one_le_pow₀ hd.le) (by omega))
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd.le) hA.one,
    hk, hka.le.trans hA.low, h.labels, ?_, ?_⟩
  · exact bound 0 hk C A (Subset.refl _)
      (fun W hW => (h.sub W hW).trans (filter_subset _ _)) hA.size
  · intro j hj hjk M hM
    refine bound j hjk (occupants C M) (occupants A M) (filter_subset _ _) ?_
      (hA.cap j hj (hjk.trans hka) M hM)
    intro W hW X hX
    obtain ⟨hWC, hWM⟩ := mem_occupants.mp hW
    obtain ⟨hXA, hXW⟩ := mem_occupants.mp (h.sub W hWC hX)
    exact mem_occupants.mpr ⟨hXA, hXW.trans hWM⟩

end Erdos1083.Inc
