import Submission.CFSPick
/-! # Natural-number capacity from power slack bounds -/
open Filter
namespace Erdos184.CFS

theorem eventual_cap_room {a b c : ℝ} (habc : a < b + c) :
    ∀ᶠ n : ℕ in atTop, ∀ {T L Δ supply demand m : ℕ},
      (T : ℝ) ≤ (n : ℝ) ^ a → (n : ℝ) ^ b ≤ L →
      (Δ : ℝ) ≤ m / (n : ℝ) ^ c →
      100 * demand ≤ 5 * m → 7 * m ≤ 100 * supply →
      demand + (2 * T / L) * Δ ≤ supply := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (b + c - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr habc)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (100:ℝ)), eventually_ge_atTop 1]
    with n hn h1
  intro T L Δ supply demand m hT hL hΔ hdem hsup
  change 100 ≤ (n : ℝ) ^ (b + c - a) at hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hpp (t : ℝ) := Real.rpow_pos_of_pos hn' t
  have hp : 100 * (n : ℝ)^a ≤ (n:ℝ)^b * (n:ℝ)^c := calc
    _ ≤ (n:ℝ)^(b+c-a)*(n:ℝ)^a := by gcongr
    _ = _ := by rw [← Real.rpow_add hn', sub_add_cancel, Real.rpow_add hn']
  have hL' : 0 < (L : ℝ) := (hpp _).trans_le hL
  have hb : (((2*T/L : ℕ) : ℝ) * Δ) ≤ m / 50 := calc
    _ ≤ (((2*T : ℕ):ℝ) / L) * (Δ : ℝ) := by gcongr; exact Nat.cast_div_le
    _ ≤ (2 * (n:ℝ)^a / (n:ℝ)^b) * (m / (n:ℝ)^c) := by
      push_cast
      gcongr
    _ ≤ _ := by
      have hden := mul_pos (hpp b) (hpp c)
      field_simp [ne_of_gt (hpp b), ne_of_gt (hpp c), ne_of_gt hden]
      nlinarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) m)]
  have hd : 100 * (demand:ℝ) ≤ 5 * m := by exact_mod_cast hdem
  have hs : 7 * (m:ℝ) ≤ 100 * supply := by exact_mod_cast hsup
  exact_mod_cast (show (demand:ℝ) + ((2*T/L : ℕ):ℝ) * Δ ≤ supply by linarith)

/-- Instantiation at the numerical powers for sparse cluster-pair routing.
`m` may be zero: in that case all three left-hand contributions vanish. -/
theorem eventual_placeholder_room :
    ∀ᶠ n : ℕ in atTop, ∀ {m T Δ p s : ℕ},
      (T : ℝ) ≤ (n : ℝ) ^ (1.02 : ℝ) →
      ⌈(n : ℝ) ^ (0.7 : ℝ)⌉₊ * Δ ≤ m →
      100 * p ≤ 5 * m → 7 * m ≤ 100 * s →
      p + (2 * T / ⌈(n : ℝ) ^ (0.45 : ℝ)⌉₊) * Δ ≤ s := by
  filter_upwards [eventual_cap_room (a := (1.02:ℝ)) (b := (0.45:ℝ)) (c := (0.7:ℝ))
    (by norm_num), eventually_ge_atTop 1] with n hn hn1
  intro m T Δ p s hT hΔ hp hs
  refine hn hT (Nat.le_ceil _) ?_ hp hs
  refine (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _)).mpr ?_
  exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg Δ)).trans
    (by exact_mod_cast mul_comm Δ _ ▸ hΔ)

open Finset

/-- For large `n`, choose the placeholders under the power bounds on load and
maximum degree. The large-`n` threshold is uniform in *all* the finite families. -/
theorem eventual_placeholder_embedding_power {I J E V : Type*} [Fintype V] :
    open scoped Classical in
    ∀ᶠ n : ℕ in atTop,
    ∀ (jobs : Finset I) (kind : I → J) (candidates : J → Finset E)
      (ends : E → Finset V) (Δ m : J → ℕ),
    Pairwise (fun j k ↦ Disjoint (candidates j) (candidates k)) →
    (∀ j e, e ∈ candidates j → (ends e).card ≤ 2) →
    (∀ j v, ((candidates j).filter fun e ↦ v ∈ ends e).card ≤ Δ j) →
    (jobs.card : ℝ) ≤ (n : ℝ) ^ (1.02 : ℝ) →
    (∀ j, ⌈(n : ℝ) ^ (0.7 : ℝ)⌉₊ * Δ j ≤ m j) →
    (∀ j, 100 * (jobs.filter (fun i ↦ kind i = j)).card ≤ 5 * m j) →
    (∀ j, 7 * m j ≤ 100 * (candidates j).card) →
    ∃ f : ↥jobs ↪ E, (∀ i : jobs, f i ∈ candidates (kind i)) ∧
      ∀ v, (univ.filter fun i : jobs ↦ v ∈ ends (f i)).card ≤ ⌈(n : ℝ) ^ (0.45 : ℝ)⌉₊ := by
  classical
  filter_upwards [eventual_placeholder_room, eventually_ge_atTop 1] with n hn hn1
  intro jobs kind candidates ends Δ m hd he hdeg hjobs hΔ hp hs
  have hL : 0 < ⌈(n : ℝ) ^ (0.45 : ℝ)⌉₊ := Nat.ceil_pos.mpr
    (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _)
  exact exists_placeholder_embedding jobs kind candidates ends Δ _ hd he hL hdeg
    (fun i _ ↦ hn hjobs (hΔ _) (hp _) (hs _))
end Erdos184.CFS
