import Submission.Geometry.ShadowMap

/-! # Trace-size and return constraints from transverse shadows

Two directions parallel to the same nonzero radius either coincide or are
antipodal. Consequently transverse tests suffice to prove a *closed* rim
constraint everywhere, and two suitably chosen outgoing probes suffice for
an arbitrary incoming radius.
-/

namespace Erdos508.Geometry
open Set Filter Topology Complex

local instance : Nontrivial Circle := ⟨⟨_, _, Circle.neg_ne_self 1⟩⟩

/-- There are at most two bad unit offsets for a given nonzero source radius. -/
private theorem eq_or_neg_of_parallel {p : ℂ} (hp : p ≠ 0) {v w : Circle}
    (hv : (star p*(v:ℂ)).im = 0) (hw : (star p*(w:ℂ)).im = 0) :
    v = w ∨ v = -w := by
  have hsq (u : Circle) (hu : (star p*(u:ℂ)).im = 0) :
      (star p*(u:ℂ))^2 = (normSq (star p) : ℂ) := by
    calc (star p*(u:ℂ))^2 = (normSq (star p*(u:ℂ)) : ℂ) := by
           rw [normSq_eq_conj_mul_self, conj_eq_iff_im.mpr hu, sq]
         _ = _ := by rw [normSq_mul, Circle.normSq_coe, mul_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq v hv).trans (hsq w hw).symm) with he | he
  · exact Or.inl (Circle.ext (mul_left_cancel₀ (star_ne_zero.mpr hp) he))
  · exact Or.inr (Circle.ext (mul_left_cancel₀ (star_ne_zero.mpr hp) (by simpa using he)))

private theorem frequently_transverse {p : ℂ} (hp : p ≠ 0) (w : Circle) :
    ∃ᶠ v : Circle in 𝓝 w, (star p*(v:ℂ)).im ≠ 0 := by
  classical
  intro h
  have he : ∀ᶠ v : Circle in 𝓝 w, (star p*(v:ℂ)).im = 0 := by simpa only [not_not] using h
  obtain ⟨v, hv, hne⟩ := (infinite_of_mem_nhds w he).exists_notMem_finset {w, -w}
  exact hne (by simpa using eq_or_neg_of_parallel hp hv he.self_of_nhds)

/-- If all three names outside a pair hold on source arcs, then the pair
covers the whole unit rim about the common arc point, including tangencies. -/
private theorem pairAt_of_arcs (C : Cover) {x p : ℂ} (hp : p ≠ 0)
    {T : Mask} {a b : Fin 5} (hc : Tᶜ = {a,b}) (ha : ∀ i ∈ T, C.Arc x p i) :
    C.PairAt a b (x+p) := by
  intro w
  have hup : ∀ᶠ v : Circle in 𝓝 w, C.L (x+p+(v:ℂ)) ⊆ C.L (x+p+(w:ℂ)) :=
    (show Continuous (fun v : Circle => x+p+(v:ℂ)) by fun_prop).continuousAt.tendsto.eventually
      (C.upper _)
  obtain ⟨v,hv,hs⟩ := ((frequently_transverse hp w).and_eventually hup).exists
  obtain ⟨i,hi⟩ := C.nonempty (x+p+(v:ℂ))
  have hcomp : i ∈ Tᶜ := Finset.mem_compl.mpr fun h =>
    C.shadows x p (v:ℂ) i (ha i h) (Circle.norm_coe v) hv hi
  simp only [hc, Finset.mem_insert, Finset.mem_singleton] at hcomp
  rcases hcomp with rfl | rfl
  · exact Or.inl (hs hi)
  · exact Or.inr (hs hi)

/-- Local finiteness on compact windows rules out a regular subarc of
triple incidence, on circles of any positive radius. -/
theorem Cover.small_of_pairFinite (C : Cover) (h : C.PairFinite) : C.Small := by
  classical
  intro x p hp hr
  by_contra hcard
  obtain ⟨T, hT, hthree⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (C.L (x+p)).card)
  obtain ⟨a,b,hab,hcomp⟩ := Finset.card_eq_two.mp (show Tᶜ.card = 2 by simp [Finset.card_compl, hthree])
  let g (t : Circle) := x+(t:ℂ)*p
  have hpairs : ∀ᶠ t in 𝓝 (1 : Circle), C.PairAt a b (g t) := by
    filter_upwards [eventually_eventually_nhds.mpr hr] with t ht
    apply pairAt_of_arcs C (mul_ne_zero (Circle.coe_ne_zero t) hp) hcomp
    intro i hi
    exact (C.arc_turn_iff x p t i).mpr (ht.mono fun _ he => he.symm ▸ hT hi)
  have hg : Function.Injective g := fun _ _ he =>
    Circle.ext (mul_right_cancel₀ hp (add_left_cancel he))
  have hK : IsCompact (range g) := isCompact_range (by dsimp [g]; fun_prop)
  have hfin := (h a b hab (range g) hK).preimage hg.injOn
  apply infinite_of_mem_nhds (1 : Circle) _ hfin
  exact hpairs.mono fun t ht => ⟨mem_range_self t, ht⟩

/-- Uniform near `x`: every regular outgoing unit-rim list has a name
missing from any arriving regular arc list. The neighborhood is chosen
before the arriving radius, the arriving center and the outgoing pose. -/
theorem Cover.returnFilter (C : Cover) (x : ℂ) :
    ∀ᶠ y in 𝓝 x, ∀ (z p : ℂ), z+p = y → p ≠ 0 → C.RegularAt z p →
      ∀ u : Circle, C.RegularAt x (u:ℂ) → (C.L (x+(u:ℂ)) \ C.L y).Nonempty := by
  classical
  let Out (M : Mask) := ∃ u : Circle, C.RegularAt x (u:ℂ) ∧ C.L (x+(u:ℂ)) = M
  have perMask (M : Subtype Out) : ∀ᶠ y in 𝓝 x, ∀ (z p : ℂ), z+p = y → p ≠ 0 →
      C.RegularAt z p → (M.val \ C.L y).Nonempty := by
    obtain ⟨u, hu, hM⟩ := M.property
    have same : ∀ᶠ w : Circle in 𝓝 u, C.L (x+(w:ℂ)) = M.val := by
      simpa only [mul_one, hM] using (C.regularAt_turn_iff x 1 u).mp (by simpa using hu)
    obtain ⟨w, hw, hsep⟩ := (infinite_of_mem_nhds u same).exists_notMem_finset {u, -u}
    have near (v : Circle) (hv : C.L (x+(v:ℂ)) = M.val) :
        ∀ᶠ y in 𝓝 x, C.L (y+(v:ℂ)) ⊆ M.val := by
      rw [← hv]
      exact (show Continuous (fun y : ℂ => y+(v:ℂ)) by fun_prop).continuousAt.tendsto.eventually
        (C.upper _)
    filter_upwards [near u hM, near w hw] with y hyu hyw z p he hp hr
    subst y
    have probe (v : Circle) (hv : C.L (z+p+(v:ℂ)) ⊆ M.val) (ht : (star p*(v:ℂ)).im ≠ 0) :
        (M.val \ C.L (z+p)).Nonempty := by
      obtain ⟨i, hi⟩ := C.nonempty (z+p+(v:ℂ))
      exact ⟨i, Finset.mem_sdiff.mpr ⟨hv hi, fun h =>
        C.shadows z p _ i (hr.arc h) (Circle.norm_coe v) ht hi⟩⟩
    by_cases ht : (star p*(u:ℂ)).im = 0
    · apply probe w hyw
      intro hw'
      exact hsep (by simpa using eq_or_neg_of_parallel hp hw' ht)
    · exact probe u hyu ht
  filter_upwards [Filter.eventually_all.mpr perMask] with y hy z p he hp hr u hu
  exact hy ⟨_, u, hu, rfl⟩ z p he hp hr

end Erdos508.Geometry
