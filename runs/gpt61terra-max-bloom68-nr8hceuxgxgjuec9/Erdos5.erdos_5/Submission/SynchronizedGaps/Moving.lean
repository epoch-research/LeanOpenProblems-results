import Submission.SynchronizedGaps.Syndetic

/-!
# Synchronizing a moving short-window tuple

The uniform 395-tuple theorem and Ramsey produce the same moving raw gap
at finitely many different scales.  All arithmetic and size hypotheses for
the moving tuple are visible in the theorem statement; there is no claim
here that a prescribed pair is selected.
-/

open Finset Filter
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace SynchronizedGaps

open GPY.SelbergBridge Maynard.GrowingWheel Maynard.SeparatedLocal
open Maynard.SixthConsecutive Maynard.GeneralShortGeometry Maynard.WeightedPintz

/-- At this scale, a two-element index edge has a realized raw gap. -/
def MovingEdge {m : ℕ} (h : Fin m → ℕ) (X : ℕ) (e : Finset (Fin m)) : Prop :=
  ∃ i j : Fin m, i < j ∧ e = {i, j} ∧ GapAt X (h j - h i)

/-- Under simultaneous separation, factorial admissibility, shortness, and
size conditions, every 395-subset has a realized edge at each scale. -/
theorem moving_eventually_hits {m r : ℕ}
    (h : ℕ → Fin m → ℕ) (f : Fin r → ℕ → ℕ)
    (hf : ∀ s, Tendsto (f s) atTop atTop)
    (hmono : ∀ᶠ t : ℕ in atTop, StrictMono (h t))
    (hdiv : ∀ᶠ t : ℕ in atTop, ∀ i, Nat.factorial 395 ∣ h t i)
    (hsep : ∀ᶠ t : ℕ in atTop, ∀ s, SeparatesDifferences (h t) (wheel (f s t)))
    (hwidth : ∀ᶠ t : ℕ in atTop, ∀ s i,
      (h t i : ℝ) ≤ sixthWindow * Real.log (f s t : ℝ))
    (hsize : ∀ᶠ t : ℕ in atTop, ∀ s i, h t i ≤ f s t) :
    ∀ᶠ t : ℕ in atTop, ∀ s : Fin r,
      Hits 395 (MovingEdge (h t) (f s t)) Finset.univ := by
  classical
  have hdetect : ∀ᶠ t : ℕ in atTop, ∀ s : Fin r,
      ∀ a : Fin 395 → ℕ,
        SeparatesDifferences a (wheel (f s t)) → Function.Injective a →
        Admissible (Finset.univ.image a) →
        (tupleWidth a : ℝ) ≤ sixthWindow * Real.log (f s t : ℝ) →
        ∃ n ∈ Finset.Ioc (f s t) (2 * f s t), ∃ i j : Fin 395,
          a i < a j ∧ (n + a i).Prime ∧ (n + a j).Prime ∧
            ∀ p : ℕ, n + a i < p → p < n + a j → ¬ p.Prime := by
    apply Filter.eventually_all.mpr
    intro s
    exact (hf s).eventually uniform_short_property
  filter_upwards [hdetect, hmono, hdiv, hsep, hwidth, hsize] with t ht hm hd hs hw hz
  intro s U _ hU
  let e : Fin 395 ≃ U := (Finset.equivFinOfCardEq hU).symm
  let a : Fin 395 → ℕ := fun i => h t (e i).1
  have hainj : Function.Injective a := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact hm.injective hij
  have hcard : (Finset.univ.image a).card = 395 := by
    rw [Finset.card_image_of_injective _ hainj]
    simp
  have hadm : Admissible (Finset.univ.image a) := by
    apply Maynard.Admissible.factorial_multiples_admissible 395 _ hcard
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hd (e i).1
  have hasep : SeparatesDifferences a (wheel (f s t)) := by
    intro i j hij p hp hdist
    have hneq : (e i).1 ≠ (e j).1 := by
      intro he
      exact hij (e.injective (Subtype.ext he))
    exact hs s (e i).1 (e j).1 hneq p hp hdist
  have hnonempty : (Finset.univ : Finset (Fin 395)).Nonempty :=
    ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin 395)) hnonempty a
  have hawidth : (tupleWidth a : ℝ) ≤ sixthWindow * Real.log (f s t : ℝ) := by
    change ((Finset.univ.sup a : ℕ) : ℝ) ≤ _
    rw [hmax]
    exact hw s (e i₀).1
  obtain ⟨n, hn, i, j, hij, hpi, hpj, hvoid⟩ := ht s a hasep hainj hadm hawidth
  have hindex : (e i).1 < (e j).1 := (hm.lt_iff_lt).mp hij
  have hp : GapAt (f s t) (h t (e j).1 - h t (e i).1) := by
    have hn' := Finset.mem_Ioc.mp hn
    have hshift : h t (e i).1 < h t (e j).1 := hm hindex
    have hbound := hz s (e i).1
    have hend : n + h t (e i).1 + (h t (e j).1 - h t (e i).1) =
        n + h t (e j).1 := by omega
    refine ⟨n + h t (e i).1, by omega, by omega, hpi, ?_, ?_⟩
    · simpa only [hend] using hpj
    · intro p hp1 hp2
      apply hvoid p hp1
      simpa only [hend] using hp2
  refine ⟨{(e i).1, (e j).1}, ?_, ?_, (e i).1, (e j).1, hindex, rfl, hp⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(e i).2, (e j).2⟩
  · simp [ne_of_lt hindex]

/-- A fixed pair of indices supplies exactly the same moving raw gap at all
chosen scales for cofinally many common parameters. -/
theorem moving_fixed_pair_simultaneous {m r : ℕ}
    (h : ℕ → Fin m → ℕ) (f : Fin r → ℕ → ℕ) (hm : budget 395 r ≤ m)
    (hf : ∀ s, Tendsto (f s) atTop atTop)
    (hmono : ∀ᶠ t : ℕ in atTop, StrictMono (h t))
    (hdiv : ∀ᶠ t : ℕ in atTop, ∀ i, Nat.factorial 395 ∣ h t i)
    (hsep : ∀ᶠ t : ℕ in atTop, ∀ s, SeparatesDifferences (h t) (wheel (f s t)))
    (hwidth : ∀ᶠ t : ℕ in atTop, ∀ s i,
      (h t i : ℝ) ≤ sixthWindow * Real.log (f s t : ℝ))
    (hsize : ∀ᶠ t : ℕ in atTop, ∀ s i, h t i ≤ f s t) :
    ∃ i j : Fin m, i < j ∧ ∃ᶠ t : ℕ in atTop, ∀ s : Fin r,
      GapAt (f s t) (h t j - h t i) := by
  classical
  have hevent : ∀ᶠ t : ℕ in atTop,
      ∃ e : Finset (Fin m), e.card = 2 ∧
        ∀ s : Fin r, MovingEdge (h t) (f s t) e := by
    filter_upwards [moving_eventually_hits h f hf hmono hdiv hsep hwidth hsize] with t ht
    let ps : List (Finset (Fin m) → Prop) :=
      List.ofFn (fun s : Fin r => MovingEdge (h t) (f s t))
    have hc : budget 395 ps.length ≤ (Finset.univ : Finset (Fin m)).card := by
      simpa [ps] using hm
    have hh : ∀ P ∈ ps, Hits 395 P Finset.univ := by
      intro P hP
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hP
      exact ht s
    obtain ⟨e, _, he2, hall⟩ := common_edge_of_finite_hits ps Finset.univ hc hh
    refine ⟨e, he2, ?_⟩
    intro s
    exact hall (MovingEdge (h t) (f s t)) (List.mem_ofFn.mpr ⟨s, rfl⟩)
  obtain ⟨e, he⟩ := Filter.frequently_exists.mp hevent.frequently
  obtain ⟨t, ht⟩ := he.exists
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp ht.1
  rcases lt_or_gt_of_ne hxy with hxylt | hyxlt
  · refine ⟨x, y, hxylt, ?_⟩
    apply he.mono
    intro t ht s
    obtain ⟨u, v, huv, heuv, hp⟩ := ht.2 s
    have heq : ({x, y} : Finset (Fin m)) = {u, v} := hpair.symm.trans heuv
    obtain ⟨rfl, rfl⟩ := ordered_pair_of_same_edge hxylt huv heq
    exact hp
  · have hpair' : e = {y, x} := by simpa [Finset.pair_comm] using hpair
    refine ⟨y, x, hyxlt, ?_⟩
    apply he.mono
    intro t ht s
    obtain ⟨u, v, huv, heuv, hp⟩ := ht.2 s
    have heq : ({y, x} : Finset (Fin m)) = {u, v} := hpair'.symm.trans heuv
    obtain ⟨rfl, rfl⟩ := ordered_pair_of_same_edge hyxlt huv heq
    exact hp

#print axioms moving_eventually_hits
#print axioms moving_fixed_pair_simultaneous

end SynchronizedGaps
