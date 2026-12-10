import Submission.AnchorRectangle
import Submission.QuarticMarks

/-! # Uniform finite cutoff from a dense family of coherent quartic snapshots -/

namespace Erdos104.QuarticRows
open Finset Polynomial Filter AnchorRectangle

noncomputable section
universe u

lemma collect {I : Type u} [Fintype I] {n κ d : ℕ} (R : Row I n κ)
    (hn : 0<n) (hlarge : 4*κ*cost κ d ≤ n) (hd : n^2 ≤ d*Fintype.card I) :
    ∃ s : Sample R, n^2 ≤ 2*cost κ d*s.marks.card := by
  classical
  have cap : Cap univ (recPair R.pt 1) (recPair R.pt 2) κ := by
    intro u v
    apply (card_le_card (monotone_filter_right _ (fun e _ h ↦
      show (R.pt false 1 e).1 = u.1.1 ∧ (R.pt false 2 e).1 = v.1.1 from
        ⟨congrArg (fun t ↦ t.1.1) h.1,congrArg (fun t ↦ t.1.1) h.2⟩)) ).trans (R.cap _ _)
  obtain ⟨z,_,T,_,hT,cross⟩ := AnchorRectangle.proper univ (recPair R.pt 1) (recPair R.pt 2)
    hn hlarge cap (R.size 1 (by decide)) (R.size 2 (by decide)) (by simpa using hd)
  have see (e:T) := cross e.val e.property
  choose b _ hbb hbc using fun e:T ↦ (see e).2.2.1
  choose c _ hcb hcc using fun e:T ↦ (see e).2.2.2
  exact ⟨⟨z,T,(fun s e ↦ if s then b e else c e),fun e ↦
    ⟨hbb e,hbc e,hcb e,hcc e⟩⟩,hT⟩

/-- The polynomial-only bridge used by `cutoff`. This is just preservation of
irreducibility, degree and evaluation for bounded rows, with no geometric conditions. -/
def TransferLaw := ∀ {J : ℕ→Type u} (V : Ultrafilter (Sigma J)) (P : ℕ → ℂ[X][X]),
  (∀ n,Irreducible (P n)) → (∀ n,2≤(P n).natDegree) → (∀ n,GenericSecant.Bounded (P n) 4) →
  (∀ n,∃j≤4, ((P n).coeff j).coeff (4-j)≠0) → PolyLaw V P

/-- Quantitative sparsity, stated for a single family of finite plane-chart rows. -/
def Sparse (κ d : ℕ) : Prop := ∃ N : ℕ, ∀ n≥N, ∀ (I:Type u) [Fintype I],
  Row I n κ → d*Fintype.card I<n^2

set_option linter.style.haveILetI false in
lemma cutoff (transfer : TransferLaw.{u}) (κ d : ℕ) : Sparse.{u} κ d := by
  classical
  by_contra! H
  unfold Sparse at H
  push Not at H
  choose w room I inst R hd using (fun i : ℕ ↦ H (i+4*κ*cost κ d+1))
  letI := inst
  have hw (i : ℕ) : i ≤ w i := le_trans (by omega) (room i)
  have ht : Tendsto w atTop atTop := tendsto_atTop_mono hw tendsto_id
  choose A good using (fun i ↦ collect (R i) (by have := room i; omega)
    (by have := room i; omega) (hd i))
  exact sampled R A ht good <| fun V ↦ transfer V _ (fun i ↦ (R i).irred) (fun i ↦ (R i).dY)
    (fun i ↦ (R i).bounded) (fun i ↦ (R i).top)

end
end Erdos104.QuarticRows
