import Submission.Proof66.Work66.QueryAdapter
import Submission.Proof66.Work66.PeriodMean

/-! Calibrated periods, tag restrictions and residual interval estimates. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Layout

def tagWeight (L : Layout) (i j n J : ℕ) (hJ : 0 < J) (E : Finset (Fin J)) (x : ℕ) : ℕ :=
  if (⟨x%J,Nat.mod_lt _ hJ⟩ : Fin J) ∈ E then L.periodicWeight i j n x else 0

def residualWeight (L : Layout) (i j n J : ℕ) (hJ : 0 < J) (E : Finset (Fin J)) (x : ℕ) : ℝ :=
  L.tagWeight i j n J hJ E x * ((L.P i : ℝ)*L.P j)

private theorem mb_dvd_m (L : Layout) (i j : ℕ) : L.M (min (L.bot i) (L.bot j)) ∣ L.M (max i j) := by
  let b := min (L.bot i) (L.bot j)
  have H (k : ℕ) (h : b ≤ k) : L.M b ∣ L.M k := by
    induction k, h using Nat.le_induction with
    | base => exact dvd_rfl
    | succ k _ ih =>
      have h' : L.M (k+1) = L.M k*(L.slot k).size := prod_range_succ _ _
      rw [h']; exact dvd_mul_of_dvd_left ih _
  exact H _ ((min_le_left _ _).trans <| (L.bot_le _).trans <| le_max_left _ _)

theorem residualWeight_periodic (L : Layout) (i j n J : ℕ) (hJ : 0<J) (E : Finset (Fin J))
    (hJM : J ∣ L.M (max i j)) : Function.Periodic (L.residualWeight i j n J hJ E) (L.M (max i j)) := by
  intro x
  have h : (x + L.M (max i j)) % J = x%J := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hJM, add_zero, Nat.mod_mod]
  simp only [residualWeight, tagWeight, periodic_period L i j n x, h]

theorem residualWeight_agree (L : Layout) {i j n J x : ℕ} (hJ : 0<J) (E : Finset (Fin J)) (hx : x≤n)
    (hi : L.J i ∣ L.M (max i j)) (hj : L.J j ∣ L.M (max i j)) :
    L.residualWeight i j n J hJ E x = (by classical exact
      if (⟨x%J,Nat.mod_lt _ hJ⟩ : Fin J) ∈ E ∧ L.eligible i x ∧ L.eligible j (n-x)
      then ((L.P i : ℝ) * (L.P j : ℝ)) else 0) := by
  classical
  simp only [residualWeight, tagWeight, periodic_agree L hx hi hj]
  split_ifs <;> simp_all

theorem tagWeight_sum (L : Layout) (i j n J : ℕ) (hJ : 0<J) (E : Finset (Fin J)) :
    ∑ x ∈ range (L.M (max i j)), L.tagWeight i j n J hJ E x = L.restrictedReps i j n J hJ E := by
  classical
  let m := L.M (max i j)
  have hm : 0 < m := L.M_pos _
  let keep (x : ℕ) : Prop := (⟨x%J,Nat.mod_lt _ hJ⟩ : Fin J) ∈ E
  let U := (range m).filter (fun x ↦ keep x ∧ L.eligible i x ∧ L.eligible j (periodicMate m n x))
  have hU : ∑ x ∈ range m, L.tagWeight i j n J hJ E x = U.card := by
    rw [card_filter]
    apply sum_congr rfl
    intro x hx
    have h₀ := Nat.mod_eq_of_lt (mem_range.mp hx)
    change (if keep x then (if L.eligible i (x%m) ∧ L.eligible j (periodicMate m n x) then 1 else 0) else 0) = _
    rw [h₀]
    split_ifs <;> simp_all
  rw [hU]
  unfold restrictedReps
  refine card_nbij' (fun x ↦ (x, periodicMate m n x)) Prod.fst ?_ ?_ (fun _ _ ↦ rfl) ?_
  · intro x hx
    rcases mem_filter.mp hx with ⟨hx,hk,h1,h2⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_range.mpr (Nat.mod_lt _ hm)⟩,
      h1,h2,periodicMate_spec hm n x⟩, hk⟩
  · intro p hp
    rcases mem_filter.mp hp with ⟨hp,hk⟩
    rcases mem_filter.mp hp with ⟨hp,h1,h2,h⟩
    rcases mem_product.mp hp with ⟨hx,hy⟩
    exact mem_filter.mpr ⟨hx,hk,h1,periodicMate_unique hm (mem_range.mp hy) h ▸ h2⟩
  · intro p hp
    have H := mem_filter.mp (mem_filter.mp hp).1
    apply Prod.ext
    · rfl
    · exact (periodicMate_unique hm (mem_range.mp (mem_product.mp H.1).2) H.2.2.2).symm

theorem residualWeight_sum (L : Layout) (i j n J : ℕ) (hJ : 0<J) (hi : L.J i ∣ J) (hj : L.J j ∣ J)
    (hMb : J ∣ L.M (min (L.bot i) (L.bot j))) (E : Finset (Fin J)) :
    ∑ x ∈ range (L.M (max i j)), L.residualWeight i j n J hJ E x =
      L.M (max i j) * (L.query i j n J E).value L := by
  have hpos : (0:ℝ)<L.M (max i j) := Nat.cast_pos.mpr (L.M_pos _)
  simp only [residualWeight, ← sum_mul, ← Nat.cast_sum, tagWeight_sum, query_value L i j n J hJ hi hj hMb]
  field_simp

theorem residualWeight_nonneg (L : Layout) (i j n J : ℕ) (hJ : 0<J) (E : Finset (Fin J)) (x : ℕ) :
    0 ≤ L.residualWeight i j n J hJ E x := by
  unfold residualWeight
  positivity

theorem residualWeight_periodic_of_archive (L : Layout) (i j n J : ℕ) (hJ : 0<J) (E : Finset (Fin J))
    (hMb : J ∣ L.M (min (L.bot i) (L.bot j))) : Function.Periodic (L.residualWeight i j n J hJ E) (L.M (max i j)) :=
  residualWeight_periodic L i j n J hJ E (hMb.trans (mb_dvd_m L i j))

theorem residualWeight_agree_of_archive (L : Layout) {i j n J x : ℕ} (hJ : 0<J) (E : Finset (Fin J)) (hx : x≤n)
    (hi : L.J i ∣ J) (hj : L.J j ∣ J) (hMb : J ∣ L.M (min (L.bot i) (L.bot j))) :
    L.residualWeight i j n J hJ E x = (by classical exact
      if (⟨x%J,Nat.mod_lt _ hJ⟩ : Fin J) ∈ E ∧ L.eligible i x ∧ L.eligible j (n-x)
      then ((L.P i : ℝ)*(L.P j : ℝ)) else 0) :=
  residualWeight_agree L hJ E hx (hi.trans (hMb.trans (mb_dvd_m L i j))) (hj.trans (hMb.trans (mb_dvd_m L i j)))

end E66.Layout
