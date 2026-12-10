import Submission.Route713.Mass
import Submission.Route713.Split
import Submission.Route713.RowCounts
import Submission.Route713.Heavy
import Submission.Route713.Light
import Submission.Route713.DRC

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Large active repeated-wedge mass produces a physical embedding of the oriented skeleton. -/
open Finset SimpleGraph
namespace Route713
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The entire heavy/light argument as a finite lower bound on the robust relation. -/
theorem arc_count_of_repeated {M b : ℕ} (hM : 16 ≤ M) (hb : b ≤ M)
    (hn : Fintype.card V ≤ M^1024) (hΔ : ∀ v, G.degree v ≤ M^513)
    (hrect : Rect.RectBound G (M : ℝ)) {U : Finset V} {ref : V → Finset V}
    (href : ∀ x ∈ U, (ref x).card ≤ M)
    (hload : ∀ v, (U.filter fun x => v ∈ ref x).card ≤ M^8) {T : Lens V}
    (hsupp : Supports G U ref T) (hr : M^2045 ≤ repeated G U) :
    M^1883 ≤ DRC.edgeCount (Arc G T b) := by
  classical
  let H := univ.filter (fun h => M^1018 ≤ rowMass G M U ref h)
  have hc : M^1016 ≤ H.card := many_large_rows_of_repeated G hM hn hΔ href hr
  have hrow (h : V) (hh : h ∈ H) : M^867 ≤ (univ.filter (Arc G T b h)).card := by
    have hm : M^1018 ≤ rowMass G M U ref h := (mem_filter.mp hh).2
    rcases heavy_or_light_of_rowMass G hM hΔ hrect hm with
      ⟨R, hR, hcR, hmany⟩ | ⟨R, hR, hcR, hmany⟩
    · refine (heavy_row_count G hM hn hrect (fun w hw => ((mem_ports G).mp (hR hw)).2.2)
        hcR).trans (card_le_card ?_)
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,arc_of_heavy G hM hb hload hsupp hR hmany (mem_filter.mp hz).2⟩
    · refine (light_row_count G hM hn hΔ hrect (fun w hw => ((mem_ports G).mp (hR hw)).2.2)
        hcR h).trans (card_le_card ?_)
      intro z hz
      obtain ⟨hne,hex,hnr⟩ := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _,arc_of_light G hM hb hload hsupp hne.symm hR hmany hex hnr⟩
  calc
    M ^ 1883 = M ^ 1016 * M ^ 867 := by rw [←pow_add]
    _ ≤ H.card * M ^ 867 := Nat.mul_le_mul_right _ hc
    _ ≤ ∑ h ∈ H, (univ.filter (Arc G T b h)).card := H.card_nsmul_le_sum _ _ hrow
    _ ≤ DRC.edgeCount (Arc G T b) := by
      rw [DRC.edgeCount_eq_sum_rows]
      exact sum_le_sum_of_subset (subset_univ _)

/-- Version independent of any particular analytic or square-book definitions. -/
theorem skeleton_of_repeated {M b : ℕ} (hM : 16 ≤ M) (hb : b ≤ M)
    (hn : Fintype.card V ≤ M^1024) (hΔ : ∀ v, G.degree v ≤ M^513)
    (hrect : Rect.RectBound G (M : ℝ)) {U : Finset V} {ref : V → Finset V}
    (href : ∀ x ∈ U, (ref x).card ≤ M)
    (hload : ∀ v, (U.filter fun x => v ∈ ref x).card ≤ M^8) {T : Lens V}
    (hsupp : Supports G U ref T) (hr : M^2045 ≤ repeated G U)
    {P L : Type*} [Fintype P] [Fintype L] (inc : P → L → Prop) [DecidableRel inc]
    (hL : 3 ≤ Fintype.card L) (hinc : ∀ p, (univ.filter (inc p)).card ≤ 3)
    (hPL : DRC.densityCoeff (Fintype.card P) (Fintype.card L) ≤ M) :
    ∃ C : P ⊕ L ↪ V, ∀ p l, inc p l → Arc G T b (C (.inl p)) (C (.inr l)) := by
  apply DRC.exists_sum_embedding _ inc hL hinc
  have hE := arc_count_of_repeated G hM hb hn hΔ hrect href hload hsupp hr
  calc
    (Fintype.card V) ^ 5 * _ ≤ (M ^ 1024) ^ 5 * M := Nat.mul_le_mul (Nat.pow_le_pow_left hn _) hPL
    _ = M^5121 := by rw [←pow_mul, ←pow_succ]
    _ < M^5649 := pow_lt_pow_right₀ (by omega) (by decide)
    _ = (M^1883)^3 := by rw [←pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hE _

end Route713
