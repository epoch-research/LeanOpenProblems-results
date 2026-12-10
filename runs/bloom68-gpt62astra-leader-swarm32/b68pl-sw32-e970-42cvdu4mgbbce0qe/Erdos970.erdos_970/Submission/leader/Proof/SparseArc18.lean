import Submission.Proof.Physical18
import Submission.Proof.ActualCost16

/-! A fixed parent key turns the signed sparse statistic into the literal
`ActualCost16.dev`, on all the candidate digits, not just the true digit. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.SparseKeys18
open Brun18.DelMeso Keys Finset Physical18
open scoped Classical
noncomputable section

def period (w : ℝ) (S : Finset ℕ) := primorial ⌊w⌋₊ * ∏ p ∈ S, p

/-- The constant slope law on every selected prime uses the full candidate
index (not the candidate's residue on the tiny wheel). -/
def arcs (a : ℤ) (q : ℕ) (v : Key) (p : ℕ) : Panel21.Arc p :=
  ⟨(↑(-a) : ZMod p) - v.v, unitOrOne (v.u : ZMod p), unitOrOne ((v.u : ZMod p)* (q : ZMod p))⟩

def slots (a : ℤ) (w : ℝ) (S : Finset ℕ) (q n : ℕ) (v : Key)
    (α : Fin (primorial ⌊w⌋₊)) : Finset ℕ :=
  Keys.core (Row15.small w) (fun _ ↦ -a) n (row (period w S) q v α)

theorem slots_sub (a : ℤ) (w : ℝ) (S : Finset ℕ) (q n : ℕ) (v : Key)
    (α : Fin (primorial ⌊w⌋₊)) : slots a w S q n v α ⊆ range n := filter_subset ..

lemma small_dvd {w : ℝ} (hw : 1 ≤ w) (S : Finset ℕ) {p} (hp : p ∈ Row15.small w) :
    p ∣ period w S ∧ p ∣ primorial ⌊w⌋₊ := by
  obtain ⟨h,_,h'⟩ := (Mertens10.mem_primeBand le_rfl (zero_le_one.trans hw)).1 hp
  have hC := h.dvd_primorial_iff.2 ((Nat.le_floor_iff (zero_le_one.trans hw)).2 h')
  exact ⟨dvd_mul_of_dvd_left hC _,hC⟩

lemma mask_dvd (w : ℝ) {S : Finset ℕ} {p} (hp : p ∈ S) : p ∣ period w S :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) _

instance nz (z : ℕ) : NeZero (primorial z) := ⟨primorial_ne_zero _⟩

/-- Exactly the signed physical histogram as a unit arc catalog on the primorial
core, including the correct tiny slots for the given candidate residue. -/
theorem dev_eq {w : ℝ} (hw : 1 ≤ w) (S : Finset ℕ) (a : ℤ) (q n : ℕ) (v : Key)
    (hU : ∀p ∈ Row15.medium w ∩ S, IsUnit (v.u : ZMod p) ∧ q.Coprime p)
    (r : List ℕ) (i : Fin q) :
    maskedDefect (rowHit (-a) (row (period w S) q v i)) w S n r =
    ActualCost16.dev (Row15.medium w) S (HistLink15.lc w) (HistLink15.labels w) r
      (fun _ ↦ arcs a q v) (slots a w S q n v) (fun _ _ ↦ 1) i := by
  classical
  have hslot : Row15.avoid (rowHit (-a) (row (period w S) q v i)) (Row15.small w) n =
      ActualCost16.slots (slots a w S q n v) i := by
    rw [avoid_rowHit]; exact core_periodic _ _ _ _ _ _ _ _ (fun _ hp ↦ small_dvd hw S hp)
  unfold maskedDefect ActualCost16.dev; rw [hslot]
  congr 1; funext j p
  by_cases hs : (p:ℕ) ∈ S
  · have hu := hU p (mem_inter.mpr ⟨p.property,hs⟩)
    have h := arc_hit_iff v (mask_dvd w hs) hu.1 hu.2 (-a) (i:ℕ) j
    change (rowHit (-a) (row (period w S) q v i) j p ↔ (arcs a q v p).hit i j) at h
    simp only [Catalog16.mark,if_pos hs,Row15.hits,h]
  · simp [Catalog16.mark,hs]

/-- Reindex `range q` as the finite start type fed to `ActualCost16.dev`. -/
lemma fixed_le_card {q M n : ℕ} (T : Test) (v : Key) (E : Fin q → Prop)
    (he : ∀i : Fin q, T n (row M q v i) → E i) :
    (fixed T M q n v).card ≤ (univ.filter E).card := by
  classical
  let f (j : ↥(fixed T M q n v)) : ↥(univ.filter E) :=
    let i : Fin q := ⟨j,mem_range.mp (mem_filter.mp j.property).1⟩
    ⟨i,mem_filter.mpr ⟨mem_univ _,he i (mem_filter.mp j.property).2⟩⟩
  exact card_le_card_of_injective (f := f) (fun j k e ↦ Subtype.ext (congrArg (fun z ↦ ((z.1 : Fin q) : ℕ)) e))

end
end Erdos970.SparseKeys18
