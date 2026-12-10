import Submission.Proof66.Work66.SlowSchedule

/-! # Three interlocking calendars, with cumulative cost and window allowances -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66
open Filter

/-- Calendar for index levels `r`, active window lengths `k`, and buffers `B`.
The backward window and interval coverage hold even in the initial transient. -/
structure Grid (cost : ℕ → ℕ) where
  r : ℕ → ℕ
  k : ℕ → ℕ
  B : ℕ → ℕ
  r_mono : Monotone r
  k_mono : Monotone k
  B_mono : Monotone B
  r_tendsto : Tendsto r atTop atTop
  k_tendsto : Tendsto k atTop atTop
  B_tendsto : Tendsto B atTop atTop
  r_le : ∀ i, r i ≤ i
  k_le : ∀ i, k i ≤ r i
  B_pos : ∀ i, 0 < B i
  r_step : ∀ i, r (i + 1) ≤ r i + 1
  k_step : ∀ i, k (i + 1) ≤ k i + 1
  B_step : ∀ i, B (i + 1) ≤ B i + 1
  r_future : ∀ i, r (i + 2 * k i + 20) ≤ r i + 1
  r_past : ∀ i, r i ≤ r (i - (2 * k i + 20)) + 1
  coverWindow : ∀ i s t, i - (2 * k i + 20) ≤ s → t ≤ i + 2 * k i + 20 → r t ≤ r s + 1
  smallK : ∀ᶠ i in atTop, 2 ^ ((k i + 10)^2) ≤ r i
  bigK : ∀ᶠ i in atTop, (B i + 1)^5 ≤ k i
  roomMajorant : ∀ᶠ i in atTop, ∀ j ≤ r i + 3, (2 ^ ((r i + 10)^2) + cost j)^10 ≤ i

namespace Grid

variable {cost : ℕ → ℕ} (G : Grid cost)

theorem coverInterval (i s : ℕ) (hs : s ∈ Finset.Icc (i - G.k i) i) :
    G.r i ≤ G.r s + 1 := G.coverWindow i s i (by have := (Finset.mem_Icc.mp hs).1; omega) (by omega)

theorem room : ∀ᶠ i in atTop, (2 ^ ((G.r i + 10)^2) + cost (G.r i + 3))^10 ≤ i :=
  G.roomMajorant.mono (fun _ h ↦ h _ le_rfl)

end Grid

/-- Every cost function admits a full three-layer calendar. -/
theorem exists_grid (cost : ℕ → ℕ) : Nonempty (Grid cost) := by
  let F (j : ℕ) : ℕ := (2 ^ ((j + 10)^2) + (Finset.range (j + 4)).sup cost)^10
  let W (j : ℕ) := 4 * j + 100
  rcases Erdos66.exists_slow_level_majorant F W with
    ⟨r, rm, rt, rCost, rForw, rBack, rid⟩
  rcases Erdos66.exists_slow_level_majorant (fun j ↦ 2 ^ ((j + 10)^2)) (fun _ ↦ 1) with
    ⟨κ, κm, κt, κCost, κForw, _, κid⟩
  rcases Erdos66.exists_slow_level_majorant (fun j ↦ (j + 2)^5) (fun _ ↦ 1) with
    ⟨β, βm, βt, βCost, βForw, _, _⟩
  let k (i : ℕ) := κ (r i)
  let B (i : ℕ) := β (k i) + 1
  have kle (i : ℕ) : k i ≤ r i := κid (r i)
  have kt : Tendsto k atTop atTop := κt.comp rt
  have rs (i : ℕ) : r (i + 1) ≤ r i + 1 :=
    (rm (show i + 1 ≤ i + W 0 by simp [W])).trans (rForw i 0 (Nat.zero_le _))
  have ks (i : ℕ) : k (i + 1) ≤ k i + 1 :=
    (κm (rs i)).trans (κForw (r i) 0 (Nat.zero_le _))
  have cover (i s t : ℕ) (hs : i - (2 * k i + 20) ≤ s) (ht : t ≤ i + 2 * k i + 20) :
      r t ≤ r s + 1 := by
    let x := i + 2 * k i + 20
    have hx : r i ≤ r x := rm (by dsimp [x]; omega)
    have hs' : x - W (r x + 2) ≤ s := by
      have := kle i
      dsimp [x, W] at *
      omega
    exact ((rm ht).trans (rBack x (r x + 2) le_rfl)).trans (Nat.add_le_add_right (rm hs') 1)
  refine ⟨{
    r := r, k := k, B := B, r_mono := rm, k_mono := κm.comp rm,
    B_mono := fun i j h ↦ Nat.add_le_add_right (βm ((κm.comp rm) h)) 1,
    r_tendsto := rt, k_tendsto := kt, B_tendsto := (tendsto_add_atTop_nat 1).comp (βt.comp kt),
    r_le := rid, k_le := kle, B_pos := fun _ ↦ Nat.succ_pos _,
    r_step := rs, k_step := ks, B_step := fun i ↦
      Nat.add_le_add_right ((βm (ks i)).trans (βForw (k i) 0 (Nat.zero_le _))) 1,
    r_future := fun i ↦ cover i i _ (Nat.sub_le ..) le_rfl,
    r_past := fun i ↦ cover i _ i le_rfl (by omega),
    coverWindow := cover, smallK := ?_, bigK := ?_, roomMajorant := ?_ }⟩
  · exact (rt.eventually κCost).mono (fun i h ↦ h (k i) (by dsimp [k]; omega))
  · exact (kt.eventually βCost).mono (fun i h ↦ h (β (k i)) (by omega))
  · apply rCost.mono
    intro i h j hj
    apply le_trans _ (h (r i) (by omega))
    have hsup := Finset.le_sup (f := cost) (Finset.mem_range.mpr (show j < r i + 4 by omega))
    dsimp [F]
    gcongr

end E66
