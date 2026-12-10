import Submission.ParentSpokes
import Submission.Closure
import Submission.SparseElementary

/-! # Parent closure conditional only on the oriented internal candidate lists -/
namespace EG
noncomputable section
open Finset Hierarchy
variable {V : Type*} [DecidableEq V]

namespace Parent

/-- Pay for the exact residual, once it is supported on the two small
reservoirs. The logarithm is compared to that of `S`, not the ambient order. -/
theorem reservoir_cleanup {A B C S : Finset V} (hA : A ⊆ C) (hB : B ⊆ C) (hC : C ⊆ S)
    (hL : 0 < logOrder S.card) (hsize : sz A + sz B ≤ sz C / logOrder S.card)
    (G : Edges V) (hon : On G (A ∪ B)) : Parts G (4 * sz C) := by
  let U := A ∪ B
  have hu : sz U * logOrder S.card ≤ sz C := (le_div_iff₀ hL).mp ((size_union A B).trans hsize)
  have hlog : Real.log (2*sz U) ≤ logOrder S.card := by
    by_cases hz : U.card = 0
    · simpa only [sz,ElementaryBucketSampling.sz,hz,Nat.cast_zero,mul_zero,Real.log_zero] using hL.le
    · have hpos : 0 < sz U := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (size_mono ((union_subset hA hB).trans hC)) (by norm_num))
  apply (elementaryParts_log2n G U hon).mono
  change 4*sz U*Real.log (2*sz U) ≤ 4*sz C
  calc _ ≤ 4*sz U*logOrder S.card := mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num) (size_nn U))
       _ ≤ _ := by linarith only [hu]

end Parent

/-- The parent decomposition with a supplied family of actual internal
neighbors. Rows need only have a lower length bound; they need not be trimmed
before sampling. The hypothesis on `F` concerns its support, not `F ⊆ E`. -/
theorem parent_parts_of_candidates [Fintype V] {E F : Edges V} {S : Finset V}
    (w : Cluster E S (logOrder S.card)) (hn : Parent.threshold ≤ S.card)
    (hon : On F (w.C ∪ w.Y)) (hcut : Cut F w.C (kappa (logOrder S.card)) ((w.s:ℝ)/4))
    (hlist : ∀ y ∈ w.Y, w.list y ⊆ nb F w.C y) (p : V → Finset V)
    (hp : ∀ x ∈ w.C, p x ⊆ nb F w.C x ∧ listSize (logOrder S.card) ≤ (p x).card)
    (hcap : ∀ u ∈ w.C, (w.C.filter fun x => u ∈ p x).card ≤ listCap (logOrder S.card))
    (hdir : ∀ x ∈ w.C, ∀ y ∈ p x, x ∉ p y) : Parts F (50*(w.C.card:ℝ)) := by
  have q := Parent.bounds_at_threshold hn w.scale_lo w.scale_hi
  let d := Parent.Rows.ofCandidates w hlist p hp hcap hdir
  obtain ⟨z⟩ := Parent.choose_reservoirs w q hcut d.ports (fun x hx =>
    ⟨(d.valid x hx).trans (filter_subset ..),d.long x hx⟩)
  have hL : 0 < logOrder S.card := by linarith only [q.log_large]
  have paid := twoReservoirClosure hon (z.split subset_union_left) (d.spokes z subset_union_left)
    (Subset.rfl : F ⊆ F) z.routerA z.routerB (Parent.reservoir_cleanup z.a_sub z.b_sub w.parent_sub hL z.small)
  apply paid.mono
  change 6*sz (w.C ∪ w.Y) + 4*sz w.C ≤ 50*sz w.C
  linarith only [size_union w.C w.Y,w.listed_size,size_nn w.C]

end
end EG
