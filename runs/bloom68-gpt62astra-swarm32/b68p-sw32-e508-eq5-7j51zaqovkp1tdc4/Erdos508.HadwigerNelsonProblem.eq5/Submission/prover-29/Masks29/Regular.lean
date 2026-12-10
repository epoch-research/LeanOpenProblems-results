import Submission.Masks29.TwinGeom

/-!
# Open partial coloring from an almost-everywhere cover with local two-color palettes

The only geometric input is `Reg29.twoLinks` (persistence of two transverse unit links).
The compactness step retains closed unary constraints when promoting a conull coloring to
an everywhere-defined coloring.  No regularity of the latter coloring is asserted.
-/

open Set Filter MeasureTheory Function
open scoped Topology

namespace Reg29

/-- Compactness preserves closed palette constraints. The scalar color function need not be
measurable. Only conullness of `X` and exact propriety on `X` enter the proof. -/
theorem closed_palette_extension {k : ℕ} (F : Fin k → Set ℂ) (hFc : ∀ i, IsClosed (F i))
    {X : Set ℂ} (hX : ∀ᵐ x : ℂ, x ∈ X) (c : ℂ → Fin k)
    (hc : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y) (hF : ∀ x ∈ X, x ∈ F (c x)) :
    ∃ d : ℂ → Fin k, (∀ x, x ∈ F (d x)) ∧ ∀ x y, dist x y = 1 → d x ≠ d y := by
  classical
  have ht (s : Finset ℂ) : ∃ t : ℂ, ∀ x ∈ s, x + t ∈ X ∧ ∀ i, x + t ∈ F i → x ∈ F i := by
    have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∈ s, ∀ i, x + t ∈ F i → x ∈ F i := by
      refine s.eventually_all.mpr fun x _ => Filter.eventually_all.mpr fun i => ?_
      by_cases hx : x ∈ F i
      · exact .of_forall fun _ _ => hx
      · have hx' : x + 0 ∈ (F i)ᶜ := by simpa using hx
        have hev : ∀ᶠ t in 𝓝 (0 : ℂ), x + t ∈ (F i)ᶜ :=
          (continuous_const_add x).continuousAt.preimage_mem_nhds ((hFc i).isOpen_compl.mem_nhds hx')
        exact hev.mono fun t hn ht => False.elim (hn ht)
    have hnearm : ∃ᵐ t : ℂ, ∀ x ∈ s, ∀ i, x + t ∈ F i → x ∈ F i :=
      frequently_ae_iff.mpr (Measure.measure_pos_of_mem_nhds volume hnear).ne'
    have hgood : ∀ᵐ t : ℂ, ∀ x ∈ s, x + t ∈ X :=
      s.eventually_all.mpr fun x _ => (measurePreserving_add_left volume x).quasiMeasurePreserving.ae hX
    obtain ⟨t, hg, hn⟩ := (hgood.and_frequently hnearm).exists
    exact ⟨t, fun x hx => ⟨hg x hx, hn x hx⟩⟩
  choose t ht' using ht
  obtain ⟨d, hd⟩ := Finset.rado_selection (β := fun _ : ℂ => Fin k) (fun s x => c (x + t s))
  refine ⟨d, ?_, ?_⟩
  · intro x
    obtain ⟨s, hs, he⟩ := hd {x}
    have h := ht' s x (hs (by simp))
    rw [he x (by simp)]
    exact h.2 _ (hF _ h.1)
  · intro x y hxy
    obtain ⟨s, hs, he⟩ := hd {x, y}
    have hx := (ht' s x (hs (by simp))).1
    have hy := (ht' s y (hs (by simp))).1
    rw [he x (by simp), he y (by simp)]
    exact hc _ hx _ hy (by simpa using hxy)

/-- The sites from which no unit edge reaches `s`. -/
def Safe (s : Set ℂ) : Set ℂ := {x | ∀ y ∈ s, dist y x ≠ 1}

private theorem closed_safe {s : Set ℂ} (hs : IsOpen s) : IsClosed (Safe s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  change ¬ ∀ y ∈ s, dist y x ≠ 1 at hx
  push Not at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hv : ∀ᶠ z in 𝓝 x, (y - x) + z ∈ s :=
    (continuous_const_add _).continuousAt.preimage_mem_nhds (hs.mem_nhds (by simpa using hy))
  filter_upwards [hv] with z hz hsafe
  exact hsafe _ hz (by simpa [dist_eq_norm] using hxy)

private theorem dense_frontier_free {k : ℕ} (K : Fin k → Set ℂ) (hc : ∀ i, IsClosed (K i)) :
    Dense (⋂ i, (frontier (K i))ᶜ) := by
  refine dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl) fun i x => ?_
  rw [closure_compl, interior_frontier (hc _)]
  exact id

private theorem has_safe {k : ℕ} (d : ℂ → Fin k) (hc : ∀ x y, dist x y = 1 → d x ≠ d y)
    (K : Fin k → Set ℂ) (hK : ∀ i, K i = closure {x | d x = i})
    {a b : Fin k} {W : Set ℂ} (hW : IsOpen W) (hcW : ∀ z ∈ W, d z = a ∨ d z = b)
    {q : ℂ} (hq : q ∈ W) : q ∈ Safe (interior (K a)) ∨ q ∈ Safe (interior (K b)) := by
  by_contra h
  simp only [Safe, mem_ofPred_eq, not_or, not_forall, not_not, exists_prop] at h
  obtain ⟨⟨p, hp, hpq⟩, r, hr, hrq⟩ := h
  obtain ⟨U, V, hoU, hoV, hnU, hnV, hsU, hsV, hUV⟩ :=
    twoLinks isOpen_interior isOpen_interior hW hq hp hr hpq hrq
  obtain ⟨x, hx⟩ := hnU
  obtain ⟨y, hy⟩ := hnV
  have hxa : x ∈ closure {z | d z = a} := hK a ▸ interior_subset (hsU hx)
  have hyb : y ∈ closure {z | d z = b} := hK b ▸ interior_subset (hsV hy)
  obtain ⟨x', hx', ha⟩ := (mem_closure_iff.mp hxa) U hoU hx
  obtain ⟨y', hy', hb⟩ := (mem_closure_iff.mp hyb) V hoV hy
  obtain ⟨z, hz, hxz, hyz⟩ := hUV x' hx' y' hy'
  rcases hcW z hz with haz | hbz
  · exact hc _ _ hxz (Eq.trans ha haz.symm)
  · exact hc _ _ hyz (Eq.trans hb hbz.symm)

/-- Disjointify a finite closed cover on an open dense set, keeping each open piece inside
its designated color's interior. -/
private theorem disjoint_open_refine {k : ℕ} (M : Fin k → Set ℂ) (hM : ∀ i, IsClosed (M i))
    (hcov : ⋃ i, M i = univ) :
    ∃ O : Fin k → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧ Pairwise (Disjoint on O) ∧
      ∀ i, O i ⊆ interior (M i) := by
  classical
  let O (i : Fin k) := interior (M i) ∩ ⋂ j : {j : Fin k // j < i}, (M j)ᶜ
  refine ⟨O, fun i => isOpen_interior.inter (isOpen_iInter_of_finite fun j => (hM j).isOpen_compl),
    (dense_frontier_free M hM).mono ?_, ?_, fun _ => inter_subset_left⟩
  · intro x hx
    have h : x ∈ ⋃ i, M i := hcov ▸ mem_univ x
    let s := Finset.univ.filter fun i : Fin k => x ∈ M i
    obtain ⟨i', hi'⟩ := mem_iUnion.mp h
    have hsn : s.Nonempty := ⟨i', by simpa [s] using hi'⟩
    let i := s.min' hsn
    have hi : x ∈ M i := by simpa [s] using (s.min'_mem hsn : i ∈ s)
    refine mem_iUnion.mpr ⟨i, (mem_interior_iff_notMem_frontier hi).mpr ((mem_iInter.mp hx) i), ?_⟩
    apply mem_iInter.mpr
    intro j hj
    exact (not_le.mpr j.prop) (s.min'_le j.val (by simpa [s] using hj))
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · exact mem_iInter.mp hxj.2 ⟨i, h⟩ (interior_subset hxi.1)
    · exact mem_iInter.mp hxi.2 ⟨j, h⟩ (interior_subset hxj.1)

/-- A conull proper coloring with closed supports, carrying at most two possible labels on a
dense set, yields disjoint independent **open** hues with dense union. -/
theorem regular_cover {k : ℕ} (F : Fin k → Set ℂ) (hFc : ∀ i, IsClosed (F i))
    (h2 : Dense {q : ℂ | ∃ a b, ∀ i : Fin k, q ∈ F i → i = a ∨ i = b})
    {X : Set ℂ} (hX : ∀ᵐ x : ℂ, x ∈ X) (c : ℂ → Fin k)
    (hc : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y) (hF : ∀ x ∈ X, x ∈ F (c x)) :
    ∃ O : Fin k → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧ Pairwise (Disjoint on O) ∧
      ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1 := by
  classical
  obtain ⟨d, hdF, hd⟩ := closed_palette_extension F hFc hX c hc hF
  let K (i : Fin k) := closure {x | d x = i}
  have hKd : ∀ x, x ∈ K (d x) := fun x => subset_closure (rfl : d x = d x)
  have hKF (i) : K i ⊆ F i := (hFc i).closure_subset_iff.mpr fun x h => h ▸ hdF x
  let M (i) := K i ∩ Safe (interior (K i))
  have hM (i) : IsClosed (M i) := isClosed_closure.inter (closed_safe isOpen_interior)
  have hcov : Dense (⋃ i, M i) := by
    refine h2.mono ?_
    intro q hq
    obtain ⟨a, b, hab⟩ := hq
    have hall : ∀ i, q ∈ K i → i = a ∨ i = b := fun i hi => hab i (hKF _ hi)
    let J := {i : Fin k // q ∉ K i}
    let W := ⋂ i : J, (K i)ᶜ
    have hW : IsOpen W := isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl
    have hqW : q ∈ W := mem_iInter.mpr fun j => j.prop
    have hW' (z) (hz : z ∈ W) : q ∈ K (d z) := by
      by_contra h
      exact mem_iInter.mp hz ⟨d z, h⟩ (hKd z)
    by_cases ha : q ∈ K a
    · by_cases hb : q ∈ K b
      · rcases has_safe d hd K (fun _ => rfl) hW (fun z hz => hall _ (hW' z hz)) hqW with h | h
        · exact mem_iUnion.mpr ⟨a, ha, h⟩
        · exact mem_iUnion.mpr ⟨b, hb, h⟩
      · have ha' (z) (hz : z ∈ W) : d z = a := (hall _ (hW' z hz)).resolve_right fun h => hb (h ▸ hW' z hz)
        have hs := has_safe (a := a) (b := a) d hd K (fun _ => rfl) hW (fun z hz => Or.inl (ha' z hz)) hqW
        exact mem_iUnion.mpr ⟨a, ha, hs.elim id id⟩
    · have hb' (z) (hz : z ∈ W) : d z = b := (hall _ (hW' z hz)).resolve_left fun h => ha (h ▸ hW' z hz)
      have hb : q ∈ K b := hb' q hqW ▸ hKd q
      have hs := has_safe (a := b) (b := b) d hd K (fun _ => rfl) hW (fun z hz => Or.inl (hb' z hz)) hqW
      exact mem_iUnion.mpr ⟨b, hb, hs.elim id id⟩
  obtain ⟨O, ho, hD, hdisj, hsub⟩ := disjoint_open_refine M hM (by
    rw [← (isClosed_iUnion_of_finite hM).closure_eq]
    exact hcov.closure_eq)
  refine ⟨O, ho, hD, hdisj, fun i x hx y hy => ?_⟩
  have hs : y ∈ Safe (interior (K i)) := (interior_subset (hsub i hy)).2
  exact hs _ (interior_mono (inter_subset_left : M i ⊆ K i) (hsub i hx))

end Reg29

#print axioms Reg29.regular_cover
