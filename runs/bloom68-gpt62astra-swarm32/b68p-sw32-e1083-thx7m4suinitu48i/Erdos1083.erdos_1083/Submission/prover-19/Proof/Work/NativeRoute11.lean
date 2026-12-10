import Submission.Proof.Work.NativeRaw11

/-! # Single-node and empty exits of the native rank induction -/
noncomputable section
namespace Erdos1083.NativeRaw11
open PolarClaims5 PolarForest32 PositiveScreenFold11
open scoped Classical

theorem fmt_mono {ι : Type*} {S : Set (ι → ℝ)} {D M : ℕ}
    (h : RQE.HasFormat (RingHom.id ℝ) S D) (hm : D ≤ M) : RQE.HasFormat (RingHom.id ℝ) S M := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T, ht.card_le.trans hm, fun p hp => (ht.degree_le p hp).trans hm, ht.controls⟩

theorem dim_mono {ι : Type*} [Fintype ι] {S T : Set (ι → ℝ)} (h : S ⊆ T) : RealRank.dim S ≤ RealRank.dim T :=
  Finset.sup_mono (f := Finset.card) (RealRank.active_mono h)

variable {d e f L r t fmt : ℕ} {i : SplitInput RealCanon d e f L}
variable {E : Finset (Space i.A.V × Space i.A.V)} {H : SourceMask (splitFamily RealCanon d e f L)} {ε : ℝ}

/-- A zero mask is discarded, even at rank zero. Otherwise retain its ORIGINAL
label representation and a witness to an actually lower pair of support dimensions. -/
def lowerExit (eligible : E ⊆ (splitFamily RealCanon d e f L).flags i)
    (w : E.Nonempty → ∃ t < r, Mask d e f L t fmt i E) :
    Exit (Prior (Mask d e f L) H r) ε i fmt 1 0 E.card := by
  classical
  by_cases hn : E.Nonempty
  · exact Exit.one eligible (by
      obtain ⟨t,ht,hN⟩ := w hn
      exact prior_rank ht hN)
  · have he : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hp : (E.card : ℝ) ≤ 0 * price (d-e) (d-f) i.R ε := by simp [he]
    exact (Exit.bill hp).mono (by decide) le_rfl le_rfl

/-- Widen the two format receipts, not the sets or even the rank bound. -/
def Node.widen (x : Node r fmt i E) {M : ℕ} (h : fmt ≤ M) : Node r M i E :=
  {x with red_fmt := fmt_mono x.red_fmt h, blue_fmt := fmt_mono x.blue_fmt h}

end Erdos1083.NativeRaw11
