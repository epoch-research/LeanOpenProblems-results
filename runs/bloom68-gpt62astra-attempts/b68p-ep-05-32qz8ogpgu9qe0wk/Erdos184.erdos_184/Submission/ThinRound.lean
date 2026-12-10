import Submission.ThinShave

/-! Convert order shaving into a reduction in the edge-to-order ratio.
A circumference cutoff bounds the maximum order of a partition part, while
the sum of part orders controls both the bill and the residual. -/
namespace EG184.Thin
open Finset

private theorem cut_long (E : ES) (L : ℕ) : ∃ F k, Strip E F k ∧ k*L ≤ E.card ∧
    ∀ C ⊆ F, Circ C → C.card ≤ L := by
  classical
  by_cases hall : ∀ C ⊆ E, Circ C → C.card ≤ L
  · exact ⟨E,0,Strip.refl E,by simp,hall⟩
  · push Not at hall
    obtain ⟨C,hCE,hC,hl⟩ := hall
    have hstrip : Strip E (E \ C) 1 := ⟨sdiff_subset,by rw [Finset.sdiff_sdiff_eq_self hCE]; exact Pay.circ hC⟩
    have hpart := card_sdiff_add_card_eq_card hCE
    obtain ⟨F,k,hF,hk,hbar⟩ := cut_long (E \ C) L
    exact ⟨F,1+k,hstrip.trans hF,by rw [add_mul,one_mul]; omega,hbar⟩
termination_by E.card
decreasing_by omega

/-- One average-degree round, in entirely integral parameters. -/
theorem round (endp : EndPaths ℕ) (part : CircPartition) (E : ES) (A : Block) (L s : ℕ)
    (hE : Simple E) (hA : verts E ⊆ A) (hL : 2 ≤ L) (hs : 16 ≤ s) (hc : E.card ≤ A.card*L)
    (hscale : 4*L ≤ s^100) : ∃ R, Strip E R (5*A.card) ∧ R.card ≤ 8*A.card*s^99 := by
  classical
  obtain ⟨F,k,hF,hk,hbar⟩ := cut_long E L
  have hbill := Nat.le_of_mul_le_mul_right (hk.trans hc) (by omega : 0 < L)
  obtain ⟨J,hJ,hd,hmax,hsum⟩ := part F A L (hE.mono hF.1) ((verts_mono hF.1).trans hA) hL hbar
  have jobs (P : ES) (hP : P ∈ J) : ∃ R, Strip P R (verts P).card ∧ R.card ≤ 2*(verts P).card*s^99 := by
    have hPF : P ⊆ F := hJ ▸ subset_biUnion_of_mem id hP
    exact order_shave endp P (verts P) s hs ((hmax _ hP).trans hscale) (hE.mono (hPF.trans hF.1)) le_rfl
  choose! r hr hcount using jobs
  have hpart := strip_union_family (E := id) (R := r) hd hr
  rw [hJ] at hpart
  refine ⟨J.biUnion r,strip_le (hF.trans hpart) (by omega),?_⟩
  calc
    _ ≤ ∑ P ∈ J, (r P).card := card_biUnion_le
    _ ≤ ∑ P ∈ J, 2*(verts P).card*s^99 := sum_le_sum hcount
    _ = (2*∑ P ∈ J, (verts P).card)*s^99 := by rw [mul_sum,sum_mul]
    _ ≤ (2*(4*A.card))*s^99 := by gcongr
    _ = _ := by ring

end EG184.Thin
