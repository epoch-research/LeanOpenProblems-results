import Submission.HNGeom.ConeTags
import Submission.HNGeom.ComponentTags

/-! # Finite component carriers for cone charts

Apply `ComponentTags.all_hue_tags` to `closure (O i) ∩ Qbig`. Each tag is a
pair (hue, bounded code); its ambient fiber lies in the compact carrier, even
though the numerical code itself is defined on the entire plane.
-/

namespace HNCones.Tags
open Set

/-- Additional guarantees for tags constructed on `Qbig`. The connected set
for two marked points need not be the whole fiber. -/
structure CarrierSpec {ι T : Type*} {O : ι → Set ℂ} {Q : Set ℂ}
    (A : Tags T O Q) (Qbig S : Set ℂ) (d : ℝ) : Prop where
  inside : ∀ t, A.F t ⊆ Qbig
  compact : ∀ t, IsCompact (A.F t)
  diam_lt : ∀ t, Metric.diam (A.F t) < d
  separated : ∃ δ > (0 : ℝ), ∀ {t s x y}, x ∈ A.F t → y ∈ A.F s →
    A.hue t = A.hue s → dist x y < δ → t = s
  marked : ∀ t {x y : ℂ}, x ∈ S → y ∈ S → x ∈ A.F t → y ∈ A.F t →
    ∃ C ⊆ closure (O (A.hue t)) ∩ Qbig, IsConnected C ∧ x ∈ C ∧ y ∈ C

variable {ι T : Type*} {O : ι → Set ℂ} {Q Qbig S : Set ℂ} {d : ℝ} {A : Tags T O Q}

/-- Pointwise version of the strict diameter bound. -/
theorem CarrierSpec.dist_lt (h : CarrierSpec A Qbig S d) {t : T} {x y : ℂ}
    (hx : x ∈ A.F t) (hy : y ∈ A.F t) : dist x y < d :=
  (Metric.dist_le_diam_of_mem (h.compact t).isBounded hx hy).trans_lt (h.diam_lt t)

/-- Two marked points with a common tag are in a preconnected subset of the
closure of that tag's hue. -/
theorem CarrierSpec.marked_closure (h : CarrierSpec A Qbig S d) {t : T} {x y : ℂ}
    (hxs : x ∈ S) (hys : y ∈ S) (hx : x ∈ A.F t) (hy : y ∈ A.F t) :
    ∃ C ⊆ closure (O (A.hue t)), IsPreconnected C ∧ x ∈ C ∧ y ∈ C := by
  obtain ⟨C, hC, hc, hxC, hyC⟩ := h.marked t hxs hys hx hy
  exact ⟨C, hC.trans inter_subset_left, hc.isPreconnected, hxC, hyC⟩

/-- Construct finite tags for cone charts covering any `Q ⊆ Qbig`. Pass
`Subset.rfl` to cover `Qbig` itself. Neither the hue pieces nor their fibers
are required to be nonempty, and the marked set need not lie in `Qbig`. -/
theorem exists_compCarrier [Fintype ι] [Nonempty ι]
    (hO : ∀ i, IsOpen (O i)) (hfree : ∀ i, UnitFree (O i))
    (hbig : IsCompact Qbig) (hQ : Q ⊆ Qbig) (hS : S.Finite) (hd : 1 < d) :
    ∃ (n : ℕ) (A : Tags (ι × Fin (n + 1)) O Q),
      (∀ t, A.hue t = t.1) ∧ CarrierSpec A Qbig S d := by
  classical
  let K (i : ι) := closure (O i) ∩ Qbig
  have hK (i : ι) : IsCompact (K i) := hbig.inter_left isClosed_closure
  have hi (i : ι) (x : ℂ) (hx : x ∈ O i) (y : ℂ) (hy : y ∈ O i) : dist x y ≠ 1 := by
    simpa only [dist_eq_norm] using hfree i hx hy
  -- Leave slack when passing from pairwise distance bounds to a supremum.
  obtain ⟨r, hr, hrd⟩ := exists_between hd
  obtain ⟨tag, N, δ, hδ, hN, hsmall, hdiam, hmark⟩ :=
    ComponentTags.all_hue_tags O K hO hi hK (fun _ => inter_subset_left) hS hr
  let n := Finset.univ.sup N
  have hbound (i : ι) (z : ℂ) : tag i z < n + 1 :=
    Nat.lt_succ_of_le ((hN i z).trans (Finset.le_sup (Finset.mem_univ i)))
  let F (t : ι × Fin (n + 1)) := {z | z ∈ K t.1 ∧ tag t.1 z = t.2.val}
  have hFK (t) : F t ⊆ K t.1 := fun _ hz => hz.1
  have hclosed (t) : IsClosed (F t) := by
    apply isClosed_of_closure_subset
    intro x hx
    have hxK := closure_minimal (hFK t) (hK t.1).isClosed hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx δ hδ
    exact ⟨hxK, (hsmall t.1 x hxK y hy.1 hxy).trans hy.2⟩
  have near {t s : ι × Fin (n + 1)} {x y : ℂ} (hx : x ∈ F t) (hy : y ∈ F s)
      (he : t.1 = s.1) (hdist : dist x y < δ) : t = s := by
    rcases t with ⟨i, a⟩
    rcases s with ⟨j, b⟩
    change i = j at he
    subst j
    exact Prod.ext rfl (Fin.ext (hx.2.symm.trans ((hsmall i x hx.1 y hy.1 hdist).trans hy.2)))
  let A : Tags (ι × Fin (n + 1)) O Q := {
    hue := Prod.fst
    F := F
    closed := hclosed
    faithful := fun t => (hFK t).trans inter_subset_left
    cover := fun z hz i hzi => ⟨(i, ⟨tag i z, hbound i z⟩), rfl, ⟨hzi, hQ hz⟩, rfl⟩
    unique := by
      intro z t s hx hy he
      exact near hx hy he (by simpa only [dist_self] using hδ) }
  refine ⟨n, A, fun _ => rfl, ?_⟩
  refine {
    inside := fun t => (hFK t).trans inter_subset_right
    compact := fun t => (hK t.1).of_isClosed_subset (hclosed t) (hFK t)
    diam_lt := ?_
    separated := ⟨δ, hδ, fun hx hy he hxy => near hx hy he hxy⟩
    marked := ?_ }
  · intro t
    apply lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (zero_lt_one.trans hr).le ?_) hrd
    intro x hx y hy
    exact (hdiam t.1 x hx.1 y hy.1 (hx.2.trans hy.2.symm)).le
  · intro t x y hxs hys hx hy
    obtain ⟨C, hCK, hc, hxC, hyC⟩ := hmark t.1 x hx.1 y hy.1 hxs hys (hx.2.trans hy.2.symm)
    exact ⟨C, hCK, ⟨⟨x, hxC⟩, hc⟩, hxC, hyC⟩

end HNCones.Tags

#print axioms HNCones.Tags.exists_compCarrier
#print axioms HNCones.Tags.CarrierSpec.dist_lt
#print axioms HNCones.Tags.CarrierSpec.marked_closure
