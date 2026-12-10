import Submission.HeavyCore
import Submission.Admission

/-! The penultimate-vertex decomposition of admissible paths. -/
namespace Erdos571.Seq
open Finset Function

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (bound : ℕ → ℕ)

/-- The prefix weight at `z` for seeding from `X`. -/
noncomputable def prefWt (j : ℕ) (X : Finset V) (z : V) : ℕ :=
  ∑ x ∈ X, (fibers (light G bound (j-1)) x z).card

theorem prefWt_le (j : ℕ) (X : Finset V) (z : V) :
    prefWt G bound j X z ≤ X.card * bound (j-1) := by
  calc _ ≤ ∑ _ ∈ X, bound (j-1) := sum_le_sum fun x _ => light_fiber_le (G := G) x z
       _ = _ := by simp

/-- Deleting the last vertex of a path is injective on paths with fixed last vertex. -/
theorem sub_init_injOn {j : ℕ} {x y : V} (s : Finset (Word V j)) :
    Set.InjOn (fun p : Word V j => sub p 0 (j-1) (by omega)) (fibers s x y : Finset (Word V j)) := by
  intro p hp q hq he
  obtain ⟨_, _, hp'⟩ := mem_fibers.mp hp
  obtain ⟨_, _, hq'⟩ := mem_fibers.mp hq
  funext i
  by_cases h : i.1 ≤ j-1
  · simpa only [sub, Nat.zero_add, Fin.eta] using congrFun he ⟨i.1, by omega⟩
  · have hi : i = Fin.last j := Fin.ext (by have := i.isLt; simp; omega)
    rw [hi]; exact hp'.trans hq'.symm

/-- Each admissible path with prescribed endpoints factors into a light prefix and its final edge. -/
theorem adm_fiber_prefix_le [DecidableRel G.Adj] {j : ℕ} (hj : 1 ≤ j) (x y : V) :
    (fibers (adm G bound j) x y).card ≤
      ∑ z : V, if G.Adj y z then (fibers (light G bound (j-1)) x z).card else 0 := by
  classical
  let s := fibers (adm G bound j) x y
  let i : Fin (j+1) := ⟨j-1, by omega⟩
  have hpart : s.card = ∑ z : V, (atPos s i z).card :=
    card_eq_sum_card_fiberwise (s := s) (t := univ) (f := fun p : Word V j => p i) (by simp [Set.MapsTo])
  rw [show (fibers (adm G bound j) x y).card = s.card by rfl, hpart]
  apply sum_le_sum; intro z _
  have hmem (p : Word V j) (hp : p ∈ atPos s i z) :
      G.Adj y z ∧ sub p 0 (j-1) (by omega) ∈ fibers (light G bound (j-1)) x z := by
    obtain ⟨hf, hz⟩ := mem_atPos.mp hp
    obtain ⟨ha, hx, hy⟩ := mem_fibers.mp hf
    have hv := (mem_adm.mp ha).1
    have h1 := hv.1 (⟨j-1, by omega⟩ : Fin j)
    have he : (⟨j-1, by omega⟩ : Fin j).succ = Fin.last j := Fin.ext (by simp; omega)
    rw [he] at h1
    exact ⟨hy ▸ hz ▸ h1.symm, mem_fibers.mpr ⟨sub_mem_light_of_adm ha _ _ _ (by omega),
      by simpa [sub, fst] using hx, by simpa [sub, lst, i, Fin.last] using hz⟩⟩
  split
  next h =>
    refine card_le_card_of_injOn (fun p => sub p 0 (j-1) (by omega)) (fun p hp => (hmem p hp).2) ?_
    exact (sub_init_injOn (adm G bound j)).mono (fun _ hp => (mem_atPos.mp hp).1)
  next h =>
    suffices H : atPos s i z = ∅ by simp [H]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp; exact h (hmem p hp).1

/-- A heavy pair counted by this relation contributes more than `bound j` distinct admissible
paths. The right hand side counts all compatible light prefixes and final edges. -/
theorem heavy_weighted_pairs [DecidableRel G.Adj] {j : ℕ} (hj : 1 ≤ j) (X S : Finset V) :
    bound j * Heavy.edges (fun x y => bound j < (fibers (adm G bound j) x y).card) X S ≤
      ∑ z : V, prefWt G bound j X z * (S.filter (fun y => G.Adj y z)).card := by
  classical
  let b (x z : V) := (fibers (light G bound (j-1)) x z).card
  calc bound j * _ = ∑ x ∈ X, ∑ y ∈ S, if bound j < (fibers (adm G bound j) x y).card then bound j else 0 := by
         simp only [Heavy.edges, Finset.card_filter, mul_sum, mul_ite, mul_one, mul_zero]
       _ ≤ ∑ x ∈ X, ∑ y ∈ S, ∑ z : V, if G.Adj y z then b x z else 0 := by
         apply sum_le_sum; intro x _; apply sum_le_sum; intro y _; split
         next h => exact (Nat.le_of_lt h).trans (adm_fiber_prefix_le G bound hj x y)
         next h => exact Nat.zero_le _
       _ = ∑ z : V, ∑ x ∈ X, ∑ y ∈ S, if G.Adj y z then b x z else 0 := by
         simp_rw [← Finset.sum_comm (s := univ) (t := S)]
         exact sum_comm
       _ = _ := by
         apply sum_congr rfl; intro z _
         simp only [Finset.card_filter, prefWt, mul_sum, mul_ite, mul_one, mul_zero]
         rw [sum_comm]
         apply sum_congr rfl; intro y _; by_cases hy : G.Adj y z <;> simp [hy, b]

/-- Split any finite family by its ordered endpoint pair. -/
theorem card_sum_fibers {l : ℕ} (T : Finset (Word V l)) (X Y : Finset V)
    (hX : ∀ p ∈ T, fst p ∈ X) (hY : ∀ p ∈ T, lst p ∈ Y) :
    T.card = ∑ x ∈ X, ∑ y ∈ Y, (fibers T x y).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fst) (s := T) (t := X) (fun p hp => hX p hp)]
  apply sum_congr rfl; intro x _
  rw [card_eq_sum_card_fiberwise (f := lst) (s := T.filter (fun p => fst p=x)) (t := Y)
    (fun p hp => hY p (mem_filter.mp hp).1)]
  apply sum_congr rfl; intro y _; congr 1
  ext p; simp [and_assoc]

/-- Fixing the second vertex and both endpoints of a heavy path leaves at most `bound (j-1)`
possibilities: each is determined by its light suffix. -/
theorem fixed_heavy_fiber (b1 : bound 1 = 1) {j : ℕ} (hj : 2 ≤ j) (v x y : V) :
    let i : Fin (j+1) := ⟨1, by omega⟩
    (fibers (atPos (heavy G bound j) i v) x y).card ≤ bound (j-1) := by
  classical
  dsimp only
  let i : Fin (j+1) := ⟨1, by omega⟩
  have e : fibers (atPos (heavy G bound j) i v) x y = atPos (fibers (heavy G bound j) x y) i v := by
    ext p; simp only [mem_fibers, mem_atPos]; tauto
  change (fibers (atPos _ i v) x y).card ≤ _
  rw [e]
  calc (atPos (fibers (heavy G bound j) x y) i v).card ≤ bound i.1 * bound (j-i.1) := by
          apply interior_bound (s := heavy G bound j) (by simp [i]) (by simp [i]; omega)
          · intro p hp; exact sub_mem_light_of_adm (mem_heavy.mp hp).1 _ _ _ (by simp [i]; omega)
          · intro p hp; exact sub_mem_light_of_adm (mem_heavy.mp hp).1 _ _ _ (by simp [i]; omega)
       _ = _ := by simp [i, b1]

/-- The dense relation on endpoint pairs after the second vertex `v` has been fixed. -/
theorem fixed_heavy_dense (b1 : bound 1 = 1) {j : ℕ} (hj : 2 ≤ j) (v : V) (X Y : Finset V) :
    let i : Fin (j+1) := ⟨1, by omega⟩
    let T := atPos (heavy G bound j) i v
    (∀ p ∈ T, fst p ∈ X) → (∀ p ∈ T, lst p ∈ Y) →
      T.card ≤ bound (j-1) * Heavy.edges (fun x y => bound j < (fibers (adm G bound j) x y).card) X Y := by
  classical
  intro i T hX hY
  rw [card_sum_fibers T X Y hX hY]
  simp only [Heavy.edges, Finset.card_filter, mul_sum, mul_ite, mul_one, mul_zero]
  apply sum_le_sum; intro x _; apply sum_le_sum; intro y _; split
  next h => exact fixed_heavy_fiber G bound b1 hj v x y
  next h =>
    suffices e : fibers T x y = ∅ by simp [e]
    apply eq_empty_iff_forall_notMem.mpr; intro p hp
    obtain ⟨ha, rfl, rfl⟩ := mem_fibers.mp hp
    exact h (mem_heavy.mp (mem_atPos.mp ha).1).2

/-- Fixing the second vertex of a global family of paths loses at most `Fintype.card V`. -/
theorem exists_fixed_atPos [Nonempty V] {j d E : ℕ} (i : Fin (j+1)) (T : Finset (Word V j))
    (h : Fintype.card V * d ≤ E * T.card) : ∃ v, d ≤ E * (atPos T i v).card := by
  classical
  obtain ⟨v, _, hv⟩ := univ.exists_max_image (fun v : V => (atPos T i v).card) univ_nonempty
  have hs : T.card ≤ Fintype.card V * (atPos T i v).card := by
    rw [← card_univ]
    calc T.card = ∑ z : V, (atPos T i z).card := card_eq_sum_card_fiberwise (s := T) (t := univ)
           (f := fun p => p i) (by simp [Set.MapsTo])
         _ ≤ ∑ _ : V, (atPos T i v).card := sum_le_sum hv
         _ = _ := by simp
  have he := Nat.mul_le_mul_left E hs
  exact ⟨v, Nat.le_of_mul_le_mul_left (by nlinarith [he.trans_eq (by ring : E*(Fintype.card V*(atPos T i v).card) = Fintype.card V * (E*(atPos T i v).card))]) Fintype.card_pos⟩

end Erdos571.Seq
