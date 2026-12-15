import Submission.Caps
/-! # Orthogonal boxes cannot carry positive mass of the main edges. -/

noncomputable section
namespace Erdos1083.Inc
open Module Finset
variable {I : Type} [Fintype I] {Q : Form I} {A B C T : Family I} {d a b k : ℕ} {L D ε : ℝ}
open Filter

private lemma rich_dim (hA : Reg Q d a L A) (hs : Q.IsSymm) {M : P I}
    (hr : Rich a L A M) : d < finrank ℝ M ∧ (finrank ℝ M ≤ d+1 → IsoPlane Q M) := by
  have hn : ¬(finrank ℝ M ≤ d ∨ (finrank ℝ M ≤ d+1 ∧ ¬IsoPlane Q M)) := by
    intro h
    have hle : pop A M ≤ 10 * L^(a-1) := (hA.shallow_one hs h).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hA.Lpos.le _))
    exact hle.not_gt hr
  push Not at hn
  exact hn

omit [Fintype I] in
private lemma light_product (hA : Reg Q d a L A) (hB : Reg Q d b L B) {M N : P I}
    (hM : ¬Rich a L A M) : pop A M * pop B N ≤ 20 * L^(a+b-1) := by
  have hL := hA.Lpos
  have ha := hA.pos
  calc
    _ ≤ 10 * L^(a-1) * L^b := mul_le_mul (le_of_not_gt hM)
      ((pop_le_size B N).trans hB.size) (pop0 B N) (by positivity)
    _ = 10 * L^(a+b-1) := by rw [mul_assoc, ← pow_add, show a-1+b = a+b-1 by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- A nonempty orthogonal box of clean edges cannot be rich on both sides. -/
private lemma box_bound (sp : Split Q d) (hA : Reg Q d a L A) (hB : Reg Q d b L B)
    (M N : P I) (s : Edges I) (hc : s ⊆ clean Q d a b L A B)
    (hs : ∀ e ∈ s, Perp Q M N ∧ e.1 ≤ M ∧ e.2 ≤ N) :
    count s ≤ 20 * L^(a+b-1) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · have := hA.Lpos
    rw [count, card_empty, Nat.cast_zero]
    positivity
  have hsub : s ⊆ occupants A M ×ˢ occupants B N := by
    intro z hz
    obtain ⟨hx, hy, _⟩ := mem_clean.mp (hc hz)
    obtain ⟨-, hl, hr⟩ := hs z hz
    exact mem_product.mpr ⟨mem_occupants.mpr ⟨hx, hl⟩, mem_occupants.mpr ⟨hy, hr⟩⟩
  refine (cnt_mono hsub).trans ?_
  rw [cnt_product]
  change pop A M * pop B N ≤ _
  by_cases hM : Rich a L A M
  · rw [mul_comm (pop A M), Nat.add_comm a b]
    apply light_product hB hA
    intro hN
    -- Both dimensions must be d+1, so both planes equal the annihilator of N.
    obtain ⟨hp, hl, hr⟩ := hs e he
    have hMN : M ≤ ann Q N := hp
    have dm := (rich_dim hA sp.sym hM).1
    obtain ⟨dn, hn⟩ := rich_dim hB sp.sym hN
    have := Submodule.finrank_mono hMN
    have := ann_finrank sp.nd N
    have := sp.dim
    have hi := hn (by omega)
    have em : M = ann Q N := Submodule.eq_of_le_of_finrank_eq hMN (by omega)
    have en : N = ann Q N := Submodule.eq_of_le_of_finrank_eq hi (by omega)
    rw [em, ← en] at hl hM
    exact (mem_clean.mp (hc he)).2.2.2 N ⟨hi, by omega⟩ hl hr ⟨hM, hN⟩
  · exact light_product hA hB hM

lemma no_box (sp : Split Q d) (U : Ultrafilter ℕ) (L : ℕ → ℝ) (A B : ℕ → Family I)
    (hA : ∀ n, Reg Q d a (L n) (A n)) (hB : ∀ n, Reg Q d b (L n) (B n))
    (big : ∀ c : ℝ, 0 < c → ∀ᶠ n in (U : Filter ℕ),
      20 * (L n)^(a+b-1) < c * count (main Q d a b (L n) (A n) (B n)))
    (V : Ultrafilter (ℕ × Pair I))
    (h : Wide U (fun n => main Q d a b (L n) (A n) (B n)) V) :
    ¬Perp (sform V Q) (hull (base V) (up V Prod.fst)) (hull (base V) (up V Prod.snd)) := by
  intro hp
  obtain ⟨P, hP⟩ := ul_of_def (hull_def (base V) (up V Prod.fst))
  obtain ⟨R, hR⟩ := ul_of_def (hull_def (base V) (up V Prod.snd))
  have hl : up V Prod.fst ≤ fixedP V P := (le_hull ..).trans hP.ge
  have hr : up V Prod.snd ≤ fixedP V R := (le_hull ..).trans hR.ge
  rw [← hP, ← hR] at hp
  let S : Set (ℕ × Pair I) := {j | Perp Q (P j.1) (R j.1) ∧ j.2.1 ≤ P j.1 ∧ j.2.2 ≤ R j.1}
  have hS : S ∈ (V : Filter (ℕ × Pair I)) :=
    ((ul_perp ..).mp hp).and (((ul_le ..).mp hl).and ((ul_le ..).mp hr))
  obtain ⟨c, hc, hm⟩ := h.mass S hS
  obtain ⟨n, hbig, hn⟩ := ((big c hc).and hm).exists
  refine hbig.not_ge (hn.trans (box_bound sp (hA n) (hB n) (P n) (R n) _ ?_ ?_))
  · intro e he
    simp only [mem_filter, mem_main] at he
    exact he.1.1
  · intro e he
    simp only [mem_filter] at he
    exact he.2

end Erdos1083.Inc
