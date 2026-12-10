import Submission.Proof66.Work66.PinCount

/-! Number of neighbors of a cell under `a ↦ n-a`, and possible stages of the late term. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Layout.Geometry
open Finset
variable (L : Layout)

theorem M_mono : Monotone L.M := fun _ _ hij ↦
  prod_le_prod_of_subset_of_one_le' (range_mono hij) (fun s _ _ ↦ (L.slot s).size_gt_one.le)

theorem M_succ (i : ℕ) : L.M (i+1) = L.M i * (L.slot i).size := prod_range_succ _ _

/-- If early cells are no longer than late cells, each early cell has at most two possible
late neighbors. These depend only on the target and the early cell (not the realization). -/
theorem neighbors {i j a n : ℕ} (hij : i ≤ j) (ha : a ≤ n) :
    L.cell j (n-a) ∈ ({L.cell j (n - L.cell i a * L.M i),
      L.cell j (n - L.cell i a * L.M i) - 1} : Finset ℕ) := by
  have hstart : L.cell i a * L.M i ≤ a := Nat.div_mul_le_self _ _
  have hx : a - L.cell i a * L.M i = a % L.M i := by
    have h := Nat.mod_add_div a (L.M i)
    rw [mul_comm (L.M i)] at h
    change a - a / L.M i * L.M i = _
    omega
  have hs : a - L.cell i a * L.M i < L.M j := hx.symm ▸ (Nat.mod_lt _ (L.M_pos i)).trans_le (M_mono L hij)
  have he : a - L.cell i a * L.M i ≤ n - L.cell i a * L.M i := Nat.sub_le_sub_right ha _
  have h := Pin.two_cells L j hs he
  have hr : n - L.cell i a * L.M i - (a - L.cell i a * L.M i) = n-a := by omega
  rwa [hr] at h

/-- If both terms of a representation lie in the same cell, that cell is unique. -/
theorem same_at_center {i a b n : ℕ} (hs : a + b = n) (hc : L.cell i a = L.cell i b) :
    L.cell i a = L.cell i (n / 2) := by
  have hmin : min a b ≤ n / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hmax : n / 2 ≤ max a b := by omega
  have hm : Monotone (L.cell i) := fun _ _ h ↦ Nat.div_le_div_right h
  have h₁ := hm hmin
  have h₂ := hm hmax
  rw [hm.map_min, hc, min_self] at h₁
  rw [hm.map_max, hc, max_self] at h₂
  exact hc.trans (h₁.antisymm h₂)

theorem N_mono : Monotone L.N := fun _ _ h ↦ M_mono L (Nat.add_le_add_right h 4)

theorem N_doubles (i : ℕ) : 2 * L.N i ≤ L.N (i+1) := by
  show 2 * L.M (i+4) ≤ L.M ((i+4)+1)
  rw [M_succ L (i+4), mul_comm 2]
  exact Nat.mul_le_mul_left _ (L.slot (i+4)).size_gt_one

theorem N_le_of_stage {n : ℕ} (h : L.stage n ≠ 0) : L.N (L.stage n) ≤ n :=
  Nat.findGreatest_of_ne_zero (P:=fun j ↦ L.N j ≤ n) (n:=n) rfl h

theorem le_M (i : ℕ) : i ≤ L.M i := by
    induction i with
    | zero => omega
    | succ k ih =>
      rw [M_succ L k]
      have hn := L.M_pos k
      have hk : 2 * L.M k ≤ L.M k * (L.slot k).size := by
        rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (L.slot k).size_gt_one
      omega

/-- The larger summand of a representation comes from stage `stage n` or its predecessor. -/
theorem late_stage {a b n : ℕ} (hs : a + b = n) (hab : a ≤ b)
    {i : ℕ} (hi : L.InStage i b) : i ∈ ({L.stage n, L.stage n-1} : Finset ℕ) := by
  have hNi : L.N i ≤ b := hi.1
  have hN2 : n < L.N (i+2) := calc
    n ≤ 2*b := by omega
    _ < 2 * L.N (i+1) := Nat.mul_lt_mul_of_pos_left hi.2 (by decide)
    _ ≤ _ := N_doubles L (i+1)
  have hin : i ≤ n := (le_M L i).trans ((M_mono L (Nat.le_add_right i 4)).trans (hNi.trans (by omega)))
  have hl : i ≤ L.stage n := Nat.le_findGreatest hin (hNi.trans (by omega))
  have hu : L.stage n ≤ i + 1 := by
    by_contra! hh
    have hs' := N_le_of_stage L (n:=n) (by omega)
    exact (Nat.not_le_of_lt hN2) ((N_mono L hh).trans hs')
  simp only [mem_insert,mem_singleton]
  omega

/-- Aggregating the deterministic pin-small contribution over all late stages costs at most
four representations for a target (canonical orientation = early term first). -/
theorem all_pin_small (ω : L.Sample) (n : ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ≤ n ∧ a ≤ n-a ∧ a < L.D (L.stage (n-a)) ∧ n-a ∈ L.realization ω) :
    A.card ≤ 4 := by
  classical
  let C : Finset ℕ := {L.stage n, L.stage n - 1}
  have HC : C.card ≤ 2 := by
    simpa [C] using card_insert_le (L.stage n) ({L.stage n - 1} : Finset ℕ)
  have hsub : A ⊆ C.biUnion (fun i ↦ Pin.candidates L ω i n) := by
    intro a ha
    obtain ⟨han, hle, hlt, hb⟩ := hA a ha
    exact mem_biUnion.mpr ⟨L.stage (n-a), late_stage L (Nat.add_sub_of_le han) hle hb.1,
      (Pin.mem_candidates L).mpr ⟨hlt, han, hb.2.2⟩⟩
  calc A.card ≤ (C.biUnion _).card := card_le_card hsub
    _ ≤ ∑ i ∈ C, (Pin.candidates L ω i n).card := card_biUnion_le
    _ ≤ ∑ _ ∈ C, 2 := sum_le_sum fun i _ ↦ Pin.card_candidates_le_two L ω i n
    _ ≤ 4 := by simpa using Nat.mul_le_mul_right 2 HC

end E66.Layout.Geometry
