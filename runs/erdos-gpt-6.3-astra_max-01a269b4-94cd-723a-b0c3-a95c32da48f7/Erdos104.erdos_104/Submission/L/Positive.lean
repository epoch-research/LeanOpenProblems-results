import Submission.L.Tools
noncomputable section
namespace Erdos104.L
open Erdos104 D A M W T Z H P Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

-- A single intercept tent dominates all unit cones based in this strip.
theorem Line_upper (z : Lens Y C F) (H : ℝ) : ∃ B : ℝ, 0 < B ∧
    ∀ l : Line z, |l.b| ≤ H → l.θ 0 1 ≤ B := by
  let A := (a.K + a.K) + |H|
  have hk := zero_lt_one.trans_le a.hk
  have hA : 0 < A + 1 := by unfold A; positivity
  let g : Cost := fun i t => tent 0 (A + 1) ((z.atI i).b t)
  have hg : Localized z g := by
    refine ⟨A + 1, hA, Eventually.of_forall fun i t _ => ⟨tent_abs _ _ _ hA, ?_⟩⟩
    intro hn
    by_contra! he
    apply hn
    unfold g
    rw [tent, sub_zero, max_eq_left (sub_nonpos.mpr he.le)]
  have hs : Z.Sum (fun t : Line z => tent 0 (A + 1) t.b) (massL z g) :=
    ⟨g, hg, fun t => (tent_cont z.time t.intercept 0 (A + 1)).limUnder_eq, rfl⟩
  refine ⟨max (massL z g) 1, zero_lt_one.trans_le (le_max_right _ _), fun l hl => ?_⟩
  have hu := l.fund 0 1 one_pos
  rw [mul_one] at hu
  refine le_max_of_le_left (hu.mono hs fun t => ?_)
  rw [Z.cone]
  split_ifs with he
  · exact le_max_left _ _
  rw [mul_one]
  by_cases hi : |l.inter t| ≤ 1
  · have hb : |t.b| ≤ A := by
      rw [← sub_add_cancel t.b l.b, ← AlignAux.cross he]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hl.trans (le_abs_self _)))
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans
        ((abs_sub _ _).trans (add_le_add l.mag t.mag))
    refine (le_abs_self _).trans ((tent_abs _ _ _ one_pos).trans (le_max_of_le_right ?_))
    rw [sub_zero]
    linarith only [hb]
  · rw [tent, sub_zero, max_eq_left (sub_nonpos.mpr (le_of_not_ge hi))]
    exact le_max_left _ _

theorem positive (hh : EquippedLab h C) {r : R} {x : Vec ι} (hx : h.Supp z r x)
    {φ : Vec ι → ℝ} (hp : Continuous φ) (hn : ∀ y, 0 ≤ φ y) (hv : 0 < φ x) (H : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (l : Line z), l.Active → |l.b| ≤ H → l.role ≠ r →
      ∀ c, Rate l (h.test r φ) c → δ ≤ c := by
  have hnear : ∀ᶠ y in 𝓝 x, φ x / 2 < φ y :=
    hp.continuousAt.eventually (lt_mem_nhds (half_lt_self hv))
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨A, hA⟩ := hx
  obtain ⟨f, w, hw, hs, hf⟩ := (hA ε he).weight
  obtain ⟨B, hB, hu⟩ := Line_upper z H
  -- Every crossing with this fixed population lies in the core of one tent.
  let D := a.K * (|A| + |H|)
  have hk := zero_lt_one.trans_le a.hk
  have hd : 0 < D + 1 := by unfold D; positivity
  have hden : 0 < B * (D + 1)^2 := by positivity
  refine ⟨(φ x / 2 * w) / (B * (D + 1)^2), by positivity, ?_⟩
  intro l ha hb hr c hc
  have hlow : φ x / 2 * w ≤ l.θ 0 (D + 1) * c := by
    refine (hs.mul (φ x / 2)).mono (hc 0 (D + 1) hd) fun t => ?_
    rcases hf t with ht | ⟨ht, hta, htr, htb, htx⟩
    · rw [ht, mul_zero, Z.cone]
      split
      · exact le_rfl
      refine mul_nonneg (le_max_left _ _) ?_
      unfold Lab.test
      split
      · exact hn _
      · exact le_rfl
    · have hne : l.role ≠ t.role := by rwa [htr]
      have hi : |l.inter t| ≤ D := by
        refine (AlignAux.pull (Line.sep hne) _).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
        rw [AlignAux.cross hne]
        exact (abs_sub _ _).trans (add_le_add (htb.trans (le_abs_self _)) (hb.trans (le_abs_self _)))
      have htent : 1 ≤ tent 0 (D + 1) (l.inter t) := by
        refine le_max_of_le_right ?_
        rw [sub_zero]
        linarith only [hi]
      rw [ht, mul_one, Z.cone, if_neg hne, Lab.test, if_pos ⟨hta, htr⟩]
      exact (hε htx).le.trans (le_mul_of_one_le_left (hn _) htent)
  have hcp := pos_of_mul_pos_right ((mul_pos (half_pos hv) hw).trans_le hlow) (l.nonneg 0 hd)
  rw [(Erdos104.H.flat hh.equip z l ha).2 0 _ hd] at hlow
  exact (div_le_iff₀' hden).mpr (hlow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hu l hb) (sq_nonneg _)) hcp.le))

end Erdos104.L
