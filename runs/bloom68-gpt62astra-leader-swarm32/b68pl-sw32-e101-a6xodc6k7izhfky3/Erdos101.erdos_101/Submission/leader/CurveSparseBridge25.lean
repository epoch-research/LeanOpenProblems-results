import Submission.CurveHost25
import Submission.WebFromCurve28

/-! Use the same finite obstruction as for the complex parallel family, directly
on the actual real polynomial curve catalogue. -/

open scoped Classical
open Finset
namespace Erdos101.FinitePictures25
open CurveWeb28

lemma multi_iff_pattern {V W : Type*} (row : W → Fin 4 → V) (Z : V → Prop) (S k m : ℕ) :
    CurveWeb28.MultiCopy (k:=k) (m:=m) row S Z ↔ Pattern row Z k m (3*(2400*S^2*k+1)) (64*S) := by
  have he : 3*Patch28.wsize S k = 3*(2400*S^2*k+1) := by unfold Patch28.wsize; ring
  unfold MultiCopy Pattern
  rw [he]
  rfl

theorem Sparse.no_multicopy (h : Sparse) (S : ℕ) : ∃ k m : ℕ,0<k ∧ 0 < m ∧
    ∀{V W : Type*} [Fintype V] (row : W → Fin 4 → V) (q : V → ℝ × ℝ),
      Function.Injective q → (∀w,Function.Injective (row w)) →
      (∀i j : Fin 4,i≠j → Function.Injective (fun w => (row w i,row w j))) →
      (∀w i j l,side (q (row w i)) (q (row w j)) (q (row w l))=0) →
      (∀v u : V,v≠u → ((univ : Finset V).filter fun i => side (q v) (q u) (q i)=0).card≤4) →
      ∀Z:V → Prop, ¬MultiCopy (k:=k) (m:=m) row S Z := by
  obtain ⟨k,m,hk,hm,hh⟩ := h.no_curve_pattern S
  exact ⟨k,m,hk,hm,fun row q hq hi hp hl hc Z hM => hh row q hq hi hp hl hc Z
    ((multi_iff_pattern row Z S k m).mp hM)⟩

theorem Sparse.curve_sparse (h : Sparse) (s t D : ℕ) (hs : 0<s) (ht : 0<t) : ∃ N:ℕ,
    ∀ {V W : Type*} [Fintype V] [Fintype W] (row : W → Fin 4 → V) (q : V → ℝ × ℝ),
      N ≤ Fintype.card V → Function.Injective q → (∀w,Function.Injective (row w)) →
      (∀i j : Fin 4,i≠j → Function.Injective (fun w => (row w i,row w j))) →
      (∀w i j l,side (q (row w i)) (q (row w j)) (q (row w l))=0) →
      (∀v u : V,v≠u → ((univ : Finset V).filter fun i => side (q v) (q u) (q i)=0).card≤4) →
      (∀v,Fintype.card V ≤ t*∑j,(atSite row j v).card) →
      ∀F:MvPolynomial (Fin 2) ℝ,F≠0 → F.totalDegree≤D →
      s*((univ:Finset V).filter fun v => MvPolynomial.eval ![(q v).1,(q v).2] F=0).card < Fintype.card V := by
  let S := strength s t D D
  obtain ⟨k,m,hk,hm,hh⟩ := h.no_multicopy S
  obtain ⟨N,hN⟩ := CurveWeb28.curve_sparse s t D k m hs ht hk
  refine ⟨N,?_⟩
  intro V W _ _ row q hn hq hi hp hl hc hd
  exact hN row q hn hq hi hp hl hc hd (hh row q hq hi hp hl hc _)

end Erdos101.FinitePictures25

#print axioms Erdos101.FinitePictures25.multi_iff_pattern
#print axioms Erdos101.FinitePictures25.Sparse.curve_sparse
