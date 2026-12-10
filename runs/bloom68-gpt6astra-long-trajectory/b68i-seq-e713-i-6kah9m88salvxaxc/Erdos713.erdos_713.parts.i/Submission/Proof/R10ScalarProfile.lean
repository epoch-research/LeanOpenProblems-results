import Submission.Proof.R10Histogram
import Submission.Proof.R10Analytic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext
namespace Density160
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Every reverse-rank histogram is made from the actual whole cells. -/
def histogram (D : Finset V) (r : V → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin 10 => countRank D r (i.val+1))

theorem rank_sum (D : Finset V) (r : V → ℕ)
    (hr : ∀ y ∈ D, 1 ≤ r y ∧ r y ≤ 10) (w : ℕ → ℕ) :
    (∑ i : Fin 10, w (i.val+1)*countRank D r (i.val+1)) = ∑ y ∈ D, w (r y) := by
  simp only [countRank, card_eq_sum_ones, sum_filter, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  let j : Fin 10 := ⟨r y-1,by have := hr y hy; omega⟩
  have hj : j.val+1 = r y := by have := hr y hy; dsimp [j]; omega
  rw [sum_eq_single j]
  · simp [hj]
  · intro i hi hij
    rw [if_neg]
    intro he
    apply hij
    apply Fin.ext
    have := hr y hy
    dsimp [j]
    omega
  · intro hj'; exact (hj' (mem_univ j)).elim

theorem dot_ofFn {n : ℕ} (w : ℕ → ℕ) (a : ℕ) (f : Fin n → ℕ) :
    Scalar.dot w a (List.ofFn f) = ∑ i : Fin n, w (a+i.val)*f i := by
  induction n generalizing a with
  | zero => simp [Scalar.dot]
  | succ n ih =>
    rw [List.ofFn_succ, Scalar.dot_cons, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero,add_zero,Fin.val_succ]
    congr 1
    apply sum_congr rfl
    intro i hi
    congr 2
    omega

theorem histogram_sum (D : Finset V) (r : V → ℕ)
    (hr : ∀ y ∈ D, 1 ≤ r y ∧ r y ≤ 10) : (histogram D r).sum = D.card := by
  rw [histogram,List.sum_ofFn]
  simpa only [one_mul,sum_const,nsmul_eq_mul,mul_one, Nat.cast_id] using rank_sum D r hr (fun _ => 1)

theorem histogram_dot (D : Finset V) (r : V → ℕ)
    (hr : ∀ y ∈ D, 1 ≤ r y ∧ r y ≤ 10) (w : ℕ → ℕ) :
    Scalar.dot w 1 (histogram D r) = ∑ y ∈ D, w (r y) := by
  rw [histogram,dot_ofFn]
  simpa [Nat.add_comm] using rank_sum D r hr w

theorem histogram_get (D : Finset V) (r : V → ℕ) (i : Fin 10) :
    (histogram D r).getD i.val 0 = countRank D r (i.val+1) := by
  simp only [histogram,List.getD_eq_getElem?_getD,List.getElem?_ofFn,Fin.isLt, ↓reduceDIte, Option.getD_some]

theorem histogram_bound (D : Finset V) (r : V → ℕ)
    (hr : ∀ y ∈ D, 1 ≤ r y ∧ r y ≤ 10) :
    Scalar.bound (histogram D r) = Scalar.envelope D.card (excess D r)
      (countRank D r 1) (countRank D r 2) (countRank D r 3) := by
  unfold Scalar.bound
  rw [histogram_sum D r hr,histogram_dot D r hr]
  have h0 : (histogram D r).getD 0 0 = countRank D r 1 := histogram_get D r ⟨0,by decide⟩
  have h1 : (histogram D r).getD 1 0 = countRank D r 2 := histogram_get D r ⟨1,by decide⟩
  have h2 : (histogram D r).getD 2 0 = countRank D r 3 := histogram_get D r ⟨2,by decide⟩
  rw [h0,h1,h2]
  rfl

theorem actual_rank_range (J H : SimpleGraph V) (hr : RankBound J H 10)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) :
    ∀ y ∈ D, 1 ≤ (cell J H y x).card ∧ (cell J H y x).card ≤ 10 := by
  intro y hy
  have hxy := (J.mem_neighborFinset x y).mp (parts_subset_neighbors hD hy)
  exact ⟨card_pos.mpr ⟨x,cell_self hxy.symm⟩,Mask28.Patch.cell_rank J H 10 hr hxy.symm⟩

/-- Kernel bridge from actual clean stars to the finite histogram envelope.
This proves coverage; it does not ask the caller for a profile certificate. -/
theorem actual_sigma_envelope (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (hr : RankBound J H 10) {x : V} {D : Finset V}
    (hD : D ∈ parts J H x) (hc : PatchClean J H (x,D)) :
    sigma J H x D ≤ Scalar.bound (histogram D (fun y => (cell J H y x).card)) := by
  rw [histogram_bound D _ (actual_rank_range J H hr hD), Scalar.envelope]
  split_ifs with hs
  · simpa [add_assoc] using small_sigma_envelope J H hcl hD hc
  · exact large_sigma_envelope J H hcl hD hc (by omega)

/-- Actual nonempty stars discharge every side condition of the exhaustive
integer certificate (184755 enlarged histograms, including the triple full row). -/
theorem actual_integer_certificate (J H : SimpleGraph V) (hr : RankBound J H 10)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) :
    let h := histogram D (fun y => (cell J H y x).card)
    0 < Scalar.z h ∧ Scalar.bound h ≤ 9*D.card^2 ∧
      Scalar.z h ^ 2 * (D.card^2 + Scalar.bound h) ≤
        27*D.card^2*(10000*D.card^2 - (Scalar.bound h - 2*D.card^2)) := by
  let r : V → ℕ := fun y => (cell J H y x).card
  have hh := Scalar.valid_histogram (histogram D r) (by simp [histogram])
    (by rw [histogram_sum D r (actual_rank_range J H hr hD)]; exact hr x D hD)
  have hs := histogram_sum D r (actual_rank_range J H hr hD)
  have hpos := (parts_nonempty hD).card_pos
  rcases hh with hh | hh
  · omega
  · simpa only [hs] using hh

end
end Density160
