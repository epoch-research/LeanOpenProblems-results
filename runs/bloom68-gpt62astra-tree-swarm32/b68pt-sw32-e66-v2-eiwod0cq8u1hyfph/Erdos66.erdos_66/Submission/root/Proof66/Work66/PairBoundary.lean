import Submission.Proof66.Work66.VirtualBoundary
import Submission.Proof66.Work66.Stage

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Scheduled
open Filter Topology
variable {cost : ℕ → ℕ} {G : Grid cost} {L : Layout}

private theorem pairNearArith {i j : ℕ} (hi : i ∈ Layout.nearIdx j) : i ≤ j ∧ j ≤ i+4 := by
  obtain ⟨hla,hha⟩ := Finset.mem_Ico.mp hi
  exact ⟨by omega, by omega⟩

private theorem pairBottomMonotone (h : Scheduled G L) : Monotone L.bot := h.bot_eq ▸ G.bottom_mono

/-- Finite offsets above a tending-to-infinity parameter preserve eventual
statements uniformly on the whole near-index window. -/
private theorem pairNearEventually {P : ℕ → Prop} (hp : ∀ᶠ i in atTop, P i) :
    ∀ᶠ j : ℕ in atTop, ∀ i ∈ Layout.nearIdx j, P i := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hp
  exact eventually_atTop.mpr ⟨n+4, fun j hj i hi => hn i (by have := (pairNearArith hi).2; omega)⟩

/-- One factor of two controls the tag spread across a mixed pair. -/
theorem pair_tag_le_twice (h : Scheduled G L) {i j : ℕ} (hi : i ∈ Layout.nearIdx j) : L.J j ≤ 2*L.J i := by
  obtain ⟨hij,hji⟩ := pairNearArith hi
  have hr := G.coverWindow j i j (by omega) (by omega)
  rw [h.tags_eq]
  calc
    (2:ℕ)^(G.r j) ≤ 2^(G.r i + 1) := Nat.pow_le_pow_right (by decide) hr
    _ = 2*2^(G.r i) := by ring

/-- Both tag moduli embed in the common pinned prefix; the small tag also
divides the large one. -/
theorem pair_archive_divisibility (h : Scheduled G L) : ∀ᶠ j : ℕ in atTop,
    ∀ i ∈ Layout.nearIdx j, L.J i ∣ L.J j ∧ L.J j ∣ L.M (min (L.bot i) (L.bot j)) := by
  filter_upwards [pairNearEventually h.tags_dvd_archive] with j hj
  intro i hi
  obtain ⟨hij,hji⟩ := pairNearArith hi
  exact ⟨h.tags_eq ▸ G.tags_dvd hij, by rw [min_eq_left (pairBottomMonotone h hij)]; exact hj i hi j (by omega)⟩

theorem pair_guard_le (h : Scheduled G L) (hS : ∀ s, L.J s ≤ (L.slot s).S)
    {i j : ℕ} (hi : i ∈ Layout.nearIdx j) :
    (∑ s ∈ Finset.Ico (min (L.bot i) (L.bot j)) (max i j), 1/((L.slot s).S:ℝ)) ≤
      2*((G.r j:ℝ)+4)/(2:ℝ)^(G.r j) := by
  obtain ⟨hij,hji⟩ := pairNearArith hi
  rw [min_eq_left (pairBottomMonotone h hij),max_eq_right hij,h.bot_eq]
  have hcard : (Finset.Ico (G.bottom i) j).card ≤ G.r j+4 := by
    have hle := (G.k_le i).trans (G.r_mono hij)
    rw [Nat.card_Ico, Grid.bottom]; omega
  have hrow (s : ℕ) (hs : s ∈ Finset.Ico (G.bottom i) j) :
      1/((L.slot s).S:ℝ) ≤ 2/(2:ℝ)^(G.r j) := by
    have hlo := (Finset.mem_Ico.mp hs).1
    change i-G.k i ≤ s at hlo
    have hr := G.coverWindow j s j (by have := G.k_mono hij; omega) (by omega)
    have hh : (2:ℕ)^(G.r j) ≤ 2*(L.slot s).S := calc
      _ ≤ 2^(G.r s+1) := Nat.pow_le_pow_right (by decide) hr
      _ = 2*L.J s := by rw [h.tags_eq]; dsimp [Grid.tags]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hS s)
    rw [div_le_div_iff₀ (by exact_mod_cast (zero_lt_one.trans (L.slot s).hS)) (by positivity),one_mul]
    exact_mod_cast hh
  calc
    _ ≤ ∑ _s ∈ Finset.Ico (G.bottom i) j, 2/(2:ℝ)^(G.r j) := Finset.sum_le_sum hrow
    _ = (2*(Finset.Ico (G.bottom i) j).card)/(2:ℝ)^(G.r j) := by simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)) (by positivity)

theorem pairGuard_bound (h : Scheduled G L) (hS : ∀ s, L.J s ≤ (L.slot s).S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ i ∈ Layout.nearIdx j,
      (∑ s ∈ Finset.Ico (min (L.bot i) (L.bot j)) (max i j), 1/((L.slot s).S:ℝ)) ≤ ε := by
  intro ε hε
  have h1 := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (r:=(2:ℝ)⁻¹) (by norm_num) (by norm_num)).comp G.r_tendsto
  have h0 := (tendsto_pow_const_mul_const_pow_of_lt_one 0 (r:=(2:ℝ)⁻¹) (by norm_num) (by norm_num)).comp G.r_tendsto
  have hU : Tendsto (fun j => 2*((G.r j:ℝ)+4)/(2:ℝ)^(G.r j)) atTop (𝓝 0) := by
    have hh := (h1.add (h0.const_mul 4)).const_mul 2
    simpa only [Function.comp_def,pow_zero,pow_one,one_mul,inv_pow,mul_zero,zero_add,Pi.add_apply,
      div_eq_mul_inv,mul_assoc,add_mul] using hh
  filter_upwards [hU.eventually_le_const hε] with j hj
  exact fun i hi => (pair_guard_le h hS hi).trans hj

theorem pairArchive_bound (h : Scheduled G L) : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j : ℕ in atTop, ∀ i ∈ Layout.nearIdx j,
    (2:ℝ)*(L.J j:ℝ)/(L.M (min (L.bot i) (L.bot j)) : ℝ) ≤ ε := by
  intro ε hε
  filter_upwards [pairNearEventually (h.tag_archive_tendsto.eventually_le_const (show 0<ε/2 by positivity))] with j hj
  intro i hi
  rw [min_eq_left (pairBottomMonotone h (pairNearArith hi).1)]
  have hh := hj i hi
  change (2:ℝ)*(L.J i:ℝ)/(L.D i : ℝ) ≤ ε/2 at hh
  have htar : (L.J j:ℝ) ≤ 2*(L.J i:ℝ) := by exact_mod_cast pair_tag_le_twice h hi
  change (2:ℝ)*(L.J j:ℝ)/(L.D i : ℝ) ≤ ε
  calc
    _ ≤ 2*((2:ℝ)*(L.J i:ℝ)/(L.D i:ℝ)) := by rw [←mul_div_assoc]; gcongr
    _ ≤ ε := by linarith

/-- The sum of the two boundary errors is uniformly negligible as well. -/
theorem pairBoundary_bound (h : Scheduled G L) (hS : ∀ s, L.J s ≤ (L.slot s).S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ i ∈ Layout.nearIdx j,
      (∑ s ∈ Finset.Ico (min (L.bot i) (L.bot j)) (max i j), 1/((L.slot s).S:ℝ)) +
      (2:ℝ)*(L.J j:ℝ)/(L.M (min (L.bot i) (L.bot j)):ℝ) ≤ ε := by
  intro ε hε
  filter_upwards [h.pairGuard_bound hS (ε/2) (by positivity), h.pairArchive_bound (ε/2) (by positivity)] with j h1 h2
  exact fun i hi => by linarith [h1 i hi,h2 i hi]

end E66.Scheduled
