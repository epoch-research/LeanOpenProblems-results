import Submission.Proof.FiberPacketRows

/-! # Uniform finite number of completions over one physical role -/
namespace Audit104.FiberPacket
noncomputable section
open Finset
open scoped Classical

/-- Test arbitrary finite samples; the resulting statement includes actual
finiteness (and so cannot be vacuous by `ncard` of an infinite set being 0). -/
theorem count_of_samples {α : Type*} (A : Set α) {K : ℕ}
    (cap : ∀ S : Finset α, (S : Set α) ⊆ A → S.card ≤ K) : A.Finite ∧ A.ncard ≤ K := by
  have fin : A.Finite := by
    by_contra inf
    obtain ⟨S,sub,hs⟩ := Set.Infinite.exists_subset_card_eq inf (K+1)
    have := cap S sub; omega
  refine ⟨fin,?_⟩; rw [Set.ncard_eq_toFinset_card _ fin]; exact cap _ fin.coe_toFinset.subset

namespace Template
variable {V : Role → Type} {E : Type} [∀ r, Fintype (V r)] [Fintype E]
variable (T : Template V E)

/-- Numerical interface before choosing a density cutoff. The genuine
simple packet would exceed its checked power. -/
theorem samples_le {n : ℕ} (width : Width (V := V) n) (c : Role) (p : V c → ℂ)
    {q : ℝ} (hq : 0 < q) (deg : T.MinOff c (q+1)) (gap : (powerConstant : ℝ)*PacketStrata.mass 30 n < q^2)
    (S : Finset (Frame V E)) (sub : (S : Set _) ⊆ T.fiber c p) : S.card ≤ price n := by
  by_contra! large
  obtain ⟨D,_⟩ := slice_of_many width S sub large
  exact gap.not_ge ((D.packet_mass hq deg width).trans (D.packet width).bound)

/-- Main fixed-role fiber count. The bound depends on neither `d`, the
incidence maps, the chosen role, nor its assigned positions. Only the lower
size threshold depends on `d`. The input `p` need not even be realizable. -/
theorem fixed_role_count {n : ℕ} {d : ℝ} (hd : 0 < d) (large : cutoff d ≤ n)
    (width : Width (V := V) n) (c : Role) (deg : T.MinOff c (d*n)) (p : V c → ℂ) :
    (T.fiber c p).Finite ∧ (T.fiber c p).ncard ≤ price n := by
  obtain ⟨pos,gap⟩ := quadratic_gap hd large
  apply count_of_samples; apply T.samples_le width c p pos _ gap
  simpa only [sub_add_cancel] using deg

/-- A finite list of permitted physical positions for the fixed role, not
a single labeling. The count below buys the assignment just once. -/
def overList (c : Role) (L : Finset ℂ) : Set (Frame V E) := {w | T.Proper w ∧ ∀ v, pin w c v ∈ L}

theorem list_count {n : ℕ} {d : ℝ} (hd : 0 < d) (large : cutoff d ≤ n)
    (width : Width (V := V) n) (c : Role) (deg : T.MinOff c (d*n)) (L : Finset ℂ) :
    (T.overList c L).Finite ∧ (T.overList c L).ncard ≤ price n * L.card^(Fintype.card (V c)) := by
  apply count_of_samples; intro S sub
  let P := Fintype.piFinset fun _ : V c ↦ L
  have hp : P.card = L.card^(Fintype.card (V c)) := by simp [P]
  rw [← hp]
  apply card_le_mul_card_image_of_maps_to (f := fun w ↦ pin w c) (fun w hw ↦ Fintype.mem_piFinset.mpr (sub hw).2)
  intro f _; let A := S.filter fun w ↦ pin w c = f
  obtain ⟨fin,cap⟩ := T.fixed_role_count hd large width c deg f
  have incl : A ⊆ fin.toFinset := fun w hw ↦ fin.mem_toFinset.mpr ⟨(sub (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
  exact (card_le_card incl).trans ((Set.ncard_eq_toFinset_card _ fin) ▸ cap)

/-- Mesoscopic scale version: width at most `B*t`, degree at least `b*t`
and a pool of at most `t` fixed-role positions. No factor involves an
ambient parent size. -/
theorem child_list_count {B t : ℕ} (hB : 0 < B) {b : ℝ} (hb : 0 < b)
    (large : cutoff (b/B) ≤ t) (width : Width (V := V) (B*t)) (c : Role) (deg : T.MinOff c (b*t))
    (L : Finset ℂ) (hL : L.card ≤ t) : (T.overList c L).Finite ∧
    (T.overList c L).ncard ≤ price (B*t) * t^(Fintype.card (V c)) := by
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have hn : cutoff (b/B) ≤ B*t := large.trans (Nat.le_mul_of_pos_left _ hB)
  have eq : b/(B:ℝ)*(B*t:ℕ) = b*t := by push_cast; field_simp
  obtain ⟨fin,cap⟩ := T.list_count (div_pos hb bp) hn width c (eq.symm ▸ deg) L
  exact ⟨fin,cap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _))⟩

end Template
end
end Audit104.FiberPacket
