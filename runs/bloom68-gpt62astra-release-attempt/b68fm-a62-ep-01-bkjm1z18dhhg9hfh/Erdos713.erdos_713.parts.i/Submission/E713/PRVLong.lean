import Submission.E713.PRVCross
import Submission.E713.PRVPlacement

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Freeness predicts the closing label. A reference start is chosen separately
for each word by averaging its disagreements over two independent starts. -/
noncomputable section
set_option maxRecDepth 5000
open Filter Topology SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PRV
variable {hs : Hosts} (h : Covered hs) (ht : Thin hs)

include ht in
lemma two_close : UA (fun i (p : Two (V hs i)) ↦
    product (h.t i) p.1.1 p.2 = (h.t i).tr (label (h.t i) (moves (h.t i) p.1.1 p.1.2) 63) p.2) := by
  have suc := (success_full h ht).prod_fst (Y := V hs)
  have cr := across_full h ht
  have rc := cr.comp_equiv fun i ↦ swapStarts (V hs i)
  apply (((suc.and (success_other h ht)).and cr).and rc).mono
  rintro i ⟨⟨w,a⟩,b⟩ ⟨⟨⟨sa,sb⟩,c₁⟩,c₂⟩
  let t := h.t i
  let m : Bool → Rail (V hs i) := fun s ↦ if s then moves t w b else moves t w a
  have hc : ∀ s, Clean (h.closed i) (m s) := by
    intro s; cases s
    · exact sa.toClean
    · exact sb.toClean
  have cross : ∀ s u, s ≠ u → Across (h.closed i) (m s) (m u) := by
    rintro (_|_) (_|_) ne
    · exact (ne rfl).elim
    · exact c₁
    · exact c₂
    · exact (ne rfl).elim
  have same (j : Ix) (n : j ≠ 63) : label t (m false) j = label t (m true) j := by
    let k : Fin 63 := ⟨j.val,Fin.val_lt_last n⟩
    exact (sa.shared k).trans (sb.shared k).symm
  have eq : label t (m false) 63 = label t (m true) 63 := by
    by_contra split; exact hs.free i (placement m hc cross same split).contained
  change product t w b = t.tr (label t (m false) 63) b
  rw [eq]; exact (close_apply t w b (sb.edge 63)).symm

def LongLaw {hs : Hosts} (h : Covered hs) :=
  ∃ B : ∀ i, Word 63 (V hs i) → V hs i, UA (fun i (p : Draw (V hs i)) ↦
    product (h.t i) p.1 p.2 = (h.t i).tr (B i p.1) p.2)

include ht in
theorem long_law : LongLaw h := by
  let bad i (w : Word 63 (V hs i)) (q : V hs i × V hs i) :=
    product (h.t i) w q.2 ≠ (h.t i).tr (label (h.t i) (moves (h.t i) w q.1) 63) q.2
  have pick i (w : Word 63 (V hs i)) : ∃ a, rate (fun b ↦ bad i w (a,b)) ≤ rate (bad i w) := by
    let : Nonempty (V hs i) := ⟨w 0⟩; exact exists_row_rate_le _
  choose a ha using pick
  have hh := (two_close h ht).comp_equiv fun _ ↦ (Equiv.prodAssoc _ _ _).symm
  refine ⟨fun i w ↦ label (h.t i) (moves (h.t i) w (a i w)) 63,UA.of_rate_le hh ?_⟩
  apply Eventually.of_forall; intro i
  change rate (fun p : Draw (V hs i) ↦ bad i p.1 (a i p.1,p.2)) ≤
    rate (fun p : Word 63 (V hs i) × V hs i × V hs i ↦ bad i p.1 p.2)
  rw [rate_prod_eq_expect, rate_prod_eq_expect (fun p : Word 63 (V hs i) × _ ↦ bad i p.1 p.2)]
  exact Finset.expect_le_expect fun w _ ↦ ha i w

end Erdos713Partial.Prism.PRV
