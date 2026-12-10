import Submission.Proof.RightFace13
import Submission.Proof.CatchesJoin13
import Submission.Proof.FiscalLength13

/-! # From matching original branch incomes to a quadratic-root capture

This module does not assume any independent size of the reduced rows. The
length bound follows from the very same cofactor inequality required on the
original marked pairs. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Face13
open Filter Finset Real Box21 ShelfFiscal17 RectRun17 Origin13

lemma lengths {N K H : ℕ} {δ c α:ℝ} {a:ℤ} {B:Finset Pair} {t:Box21.Key}
    (den : shape K N α H B t) (h : rows K N δ c H a B) :
    CatchesJoin13.Bounded (500*N) (K+1) H a B t := by
  apply FiscalLength13.edge_lengths den a
  intro v hv
  have z := h v hv
  refine ⟨Nat.lcm_pos z.1.1 z.2.1.1,?_⟩
  simpa only [gridW,Nat.cast_pow] using z.2.2.2.1.2

/-- Bind one actual `N`, before asking for an arbitrarily small height
price. Neither analytic premise is generated here. -/
theorem captures (left : Left) (right : Right) :
    ∃β>(0:ℝ), 4<β*(log 2+1/2) ∧ ∃d>(0:ℝ), ∃κ>(0:ℝ), Catches β d κ := by
  obtain ⟨β,hβ,hm,K,hK,c,hc,hc',δ,hδ,α,hα,hα',yes⟩ := left
  refine ⟨β,hβ,hm,(α/4)^2,by positivity,2/5,by norm_num,?_⟩
  let N : ℕ := 100
  have hN : 100≤N := le_rfl
  let g := 500*N
  have hg : 0<g := by decide
  let read := fun H a B (_t:Box21.Key) => rows K N δ c H a B
  apply CatchesJoin13.catches (κ:=TestIndex) (g:=g) (j:=K+6) (L:=K+1) (C:=4)
    (T:=K+1) (read:=read) hg hα hα'
  · exact yes N hN
  · filter_upwards [right K N δ c α hK hN hδ hc hc' hα hα'] with H choose a B t den obs
    exact ⟨lengths den obs,choose a B t den obs⟩

end Erdos970.Face13
