import Submission.Layout
import Submission.DRC.Bins
import Submission.DRC.Extraction
import Submission.DRC.Peeling

/-!
# Deterministic binned dependent random choice

Keep the equipartition fixed while peeling classes from the remaining ports.
A class retains the bin and the injective tuple used to find it. In particular,
the palette is obtained *during* the averaging argument, not by trying to
choose 513 common neighbors after enforcing the pairwise conditions.
-/

noncomputable section
open Finset
namespace EG
universe u
namespace DRC

private structure Piece (V : Type u) where
  ports : Finset V
  label : ℕ
  palette : Finset V
  deriving Inhabited

open scoped Classical in
private structure Certified {V : Type u} [Fintype V] (G : SimpleGraph V)
    (bin : V → ℕ) (m : ℕ) (c : Piece V) : Prop where
  count : c.palette.card = 513
  incl : c.palette ⊆ fiber bin c.label
  adj : ∀ x ∈ c.ports, ∀ z ∈ c.palette, G.Adj x z
  pairs : ∀ x ∈ c.ports, ∀ y ∈ c.ports, x ≠ y →
    m^950000 ≤ ((fiber bin c.label).filter fun z ↦ G.Adj x z ∧ G.Adj y z).card

open scoped Classical in
/-- An explicit uniform cutoff suffices for the construction. -/
theorem classes_of_large {V : Type u} [Fintype V] (G : SimpleGraph V) (A : Finset V) (m : ℕ)
    (hm : 513*513 ≤ m) (hlo : m^1000000 ≤ Fintype.card V) (hhi : Fintype.card V ≤ m^1000001)
    (hdeg : ∀ a ∈ A, m^999990 ≤ G.degree a) : Nonempty (Classes G A m) := by
  classical
  have hm2 : 2 ≤ m := le_trans (by decide : 2 ≤ 513*513) hm
  have hm0 : 0 < m := (by decide : 0 < 2).trans_le hm2
  obtain ⟨bin,hbin,hlobin,hhibin⟩ := balanced_bins m hm2 hlo hhi
  have get (T : Finset V) (hTA : T ⊆ A) (ht : m^999500 < T.card) :
      ∃ c : Piece V, c.ports ⊆ T ∧ m^993000 ≤ c.ports.card ∧ Certified G bin m c := by
    have hd (x) (hx : x ∈ T) : Fintype.card V ≤ m^11 * G.degree x := by
      calc
        Fintype.card V ≤ m^1000001 := hhi
        _ = m^11*m^999990 := by rw [← pow_add, show 11+999990 = 1000001 by decide]
        _ ≤ _ := Nat.mul_le_mul_left _ (hdeg x (hTA hx))
    obtain ⟨j,hj,hinc⟩ := dense_bin G T bin (pow_pos_nat hm0 30000) hbin hd
    obtain ⟨C,hC,hs,W,hW,hw,hadj,hmany⟩ := extract_from_dense T (fiber bin j) G.Adj
      hm ht.le (card_le_univ T) hhi (hlobin j hj) hinc
    exact ⟨⟨C,j,W⟩,hC,hs,⟨hw,hW,hadj,hmany⟩⟩
  obtain ⟨r,cs,hr,hcs,hloss⟩ := peel Piece.ports (Certified G bin m) (m^993000) (m^999500)
    (pow_pos_nat hm0 _) A get
  let D := (range r).biUnion fun i ↦ (cs i).ports
  have idx (x) (hx : x ∈ D) : ∃ i, i < r ∧ x ∈ (cs i).ports := by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact ⟨i,mem_range.mp hi,hx⟩
  let col (x : V) := if hx : x ∈ D then (idx x hx).choose else 0
  have hcol (x) (hx : x ∈ D) : col x < r ∧ x ∈ (cs (col x)).ports := by
    simpa only [col, dif_pos hx] using (idx x hx).choose_spec
  have cert (i) (hi : i < r) : Certified G bin m (cs i) := (hcs i hi).2
  refine ⟨{ D := D, sub := biUnion_subset.mpr (fun i hi ↦ (hcs i (mem_range.mp hi)).1),
            loss := hloss, r := r, rc := ?_, col := col, lt_col := fun x hx ↦ (hcol x hx).1,
            bin := bin, bin_lt := hbin, small_bin := hhibin, ubin := fun i ↦ (cs i).label,
            wit := fun i ↦ (cs i).palette, wit_card := fun i hi ↦ (cert i hi).count,
            wit_bin := fun i hi z hz ↦ (mem_filter.mp ((cert i hi).incl hz)).2,
            wit_adj := fun x hx ↦ (cert _ (hcol x hx).1).adj x (hcol x hx).2,
            many := ?_ }⟩
  · apply Nat.le_of_mul_le_mul_right (c := m^993000) _ (pow_pos_nat hm0 _)
    calc
      r*m^993000 ≤ A.card := hr
      _ ≤ Fintype.card V := card_le_univ A
      _ ≤ m^1000001 := hhi
      _ ≤ m^(7100+993000) := pow_mono_exp hm0 (by decide)
      _ = m^7100*m^993000 := pow_add ..
  · intro x hx y hy hne heq
    have hy' : y ∈ (cs (col x)).ports := heq ▸ (hcol y hy).2
    simpa only [fiber, filter_filter] using
      (cert _ (hcol x hx).1).pairs x (hcol x hx).2 y hy' hne

end DRC

open scoped Classical in
/-- Binned DRC produces the port classes and their common palettes. -/
theorem exists_classes : ∃ M : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    (A : Finset V) (m : ℕ), M ≤ m → m^1000000 ≤ Fintype.card V →
    Fintype.card V ≤ m^1000001 → (∀ a ∈ A, m^999990 ≤ G.degree a) →
    Nonempty (Classes G A m) :=
  ⟨513*513, fun G A m ↦ DRC.classes_of_large G A m⟩

end EG
