import Submission.RectangleGerm
import Submission.FoldConvention
import Submission.ThreePort
noncomputable section
open Filter Polynomial
open scoped PowerSeries
namespace Erdos104.ThreePort
open ScalarPacketPower FoldLimit FoldConvention
private structure Branch (H : Poly) where
  K : Type
  [field : Field K]
  [alg : Algebra ℂ K]
  [closed : IsAlgClosed K]
  s : Fin 3 → K⟦X⟧
  flags : FoldFlags (pack ℂ H) (s 2) (s 1) (s 0)
attribute [instance] Branch.field Branch.alg Branch.closed
private theorem Foldable.nonempty_branch {H : Poly} (h : Foldable H) : Nonempty (Branch H) := by
  obtain ⟨_, _, K, _, _, _, s, eqn, tr, vC, vB, vA⟩ := h
  refine ⟨⟨K, s, ⟨?_, tr 2, tr 1, tr 0, vA, vB, vC⟩⟩⟩
  have hvec : ![s 0, s 1, s 2] = s := by ext i : 1; fin_cases i <;> rfl
  exact (eval₂RingHom_pack H (s 2) (s 1) (s 0)).trans (hvec ▸ eqn)
private def nested {t k : ℕ} {H : Poly} (D : Rectangle t k (OnPoly H)) :
    Rectangle t k (fun a b c => eval3 (RingHom.id ℂ) a b c (pack ℂ H) = 0) :=
  {D with onRel := fun i j l =>
    (eval₂RingHom_pack H _ _ _).trans (D.onRel i j l)}
theorem noRectangle (d : ℕ) : ∃ t > 0, ∀ H : Poly, Foldable H → H.totalDegree ≤ d →
    ¬ Nonempty (Rectangle t (2*d*d) (OnPoly H)) := by
  classical
  by_contra! h
  have hall (n : ℕ) : ∃ H : Poly, Foldable H ∧ H.totalDegree ≤ d ∧
      Nonempty (Rectangle (n+1) (2*d*d) (OnPoly H)) := h (n+1) (by omega)
  choose H hf hd hn using hall
  let D := fun i => nested (Classical.choice (hn i))
  let S := fun i => Classical.choice (hf i).nonempty_branch
  let u := hyperfilter ℕ
  let H' (i : ℕ) := pack ℂ (H i)
  have hb : ∀ᶠ i in u, Bounded d (H' i) := .of_forall fun i => bounds_of_totalDegree_le (H i) (hd i)
  have hi : ∀ᶠ i in u, Irreducible (H' i) := .of_forall fun i => (irreducible_pack_iff _).mpr (hf i).1
  have hC : ∀ᶠ i in u, 0 < (H' i).natDegree := .of_forall fun i => positive_outer _ ((hf i).2.1 0)
  have hB : ∃ l, 0 < ((limitPoly u d H').coeff l).natDegree :=
    (positive_middle_iff u hb).mpr (.of_forall fun i => positive_middle _ ((hf i).2.1 1))
  obtain ⟨hir, _, hCp, flags⟩ := polynomial_and_fold u (fun i => (S i).K) hb hi hC
    (fun i => (S i).s 2) (fun i => (S i).s 1) (fun i => (S i).s 0) (.of_forall (fun i => (S i).flags))
  have hg : FreshFiber.Grows u (fun i => i + 1) := fun m =>
    Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun i hi => hi.trans (Nat.le_succ i))
  have stop := RectangleGerm.card_le u id d (2*d*d) hg H' D hb hir hCp hB _ _ _ flags
  omega
end Erdos104.ThreePort
