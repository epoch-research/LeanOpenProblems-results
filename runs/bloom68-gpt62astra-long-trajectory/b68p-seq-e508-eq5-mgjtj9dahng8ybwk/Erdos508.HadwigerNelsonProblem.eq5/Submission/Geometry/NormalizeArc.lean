import Submission.Geometry.ShadowMap

/-! # The opposite-arc test via two-sided circular arms

For a unit direction `a` close to `p`, trace the short arc
`y = x - a + s*a` (`s` near `1`). Except at the center, this is a transverse
unit offset from **both** rim points `x-a` and `x+s*a`. Their arc names are
therefore absent from `L(y)`. If the difference mask has at most one name,
that name is forced on an entire circular arc through `x`. Varying `a` lets
us make the forced arc transverse to any given unit bar out of `x`.
-/

namespace Erdos508.Geometry
open Set Filter Topology Complex

local instance : Nontrivial Circle := ⟨⟨_, _, Circle.neg_ne_self 1⟩⟩

private theorem unit_parallel {a b : Circle} (h : (star (a:ℂ)*(b:ℂ)).im = 0) :
    b = a ∨ b = -a := by
  have hsq : (star (a:ℂ)*(b:ℂ))^2 = (1:ℂ)^2 := by
    calc
      _ = (normSq (star (a:ℂ)*(b:ℂ)) : ℂ) := by
        rw [normSq_eq_conj_mul_self, conj_eq_iff_im.mpr h, sq]
      _ = _ := by simp [normSq_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · exact Or.inl (Circle.ext (mul_left_cancel₀ (star_ne_zero.mpr (Circle.coe_ne_zero a))
      (he.trans (star_coe_mul_self a).symm)))
  · apply Or.inr (Circle.ext (mul_left_cancel₀ (star_ne_zero.mpr (Circle.coe_ne_zero a)) ?_))
    rwa [Circle.coe_neg, mul_neg, star_coe_mul_self]

private theorem unit_transverse {a b : Circle} (hne : b ≠ a) (hop : b ≠ -a) :
    (star (a:ℂ)*(b:ℂ)).im ≠ 0 := fun h => (unit_parallel h).elim hne hop

/-- Stability gives an actual arc for every original name at every nearby turn. -/
private theorem nearby_arcs (D : Cover) {x : ℂ} {u : Circle} (hr : D.RegularAt x (u:ℂ)) :
    ∀ᶠ a : Circle in 𝓝 u, ∀ i ∈ D.L (x+(u:ℂ)), D.Arc x (a:ℂ) i := by
  have h : ∀ᶠ a : Circle in 𝓝 u, D.L (x+(a:ℂ)) = D.L (x+(u:ℂ)) :=
    (eventually_turn_iff u _).mp hr
  filter_upwards [eventually_eventually_nhds.mpr h] with a ha i hi
  exact (eventually_turn_iff a (fun b => i ∈ D.L (x+(b:ℂ)))).mpr (ha.mono fun _ e => e.symm ▸ hi)

/-- Two transverse unit steps can be taken in either order, omitting both arc masks. -/
private theorem omit_at_sum (D : Cover) {x : ℂ} {a b : Circle} {A B : Mask}
    (hA : ∀ i ∈ A, D.Arc x (a:ℂ) i) (hB : ∀ i ∈ B, D.Arc x (b:ℂ) i)
    (hne : a ≠ b) (hop : a ≠ -b) {i : Fin 5} (hi : i ∈ D.L (x+(a:ℂ)+(b:ℂ))) :
    i ∉ A ∪ B := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact D.shadows _ _ _ i (hA i h) (Circle.norm_coe b)
      (unit_transverse hne.symm (fun e => hop (by simp [e]))) hi
  · exact D.shadows _ _ _ i (hB i h) (Circle.norm_coe a)
      (unit_transverse hne hop) (by rwa [add_right_comm])

/-- If only `c` can survive both endpoint masks, a whole family of short
circular arcs through the center are contained in the closed pin of `c`. -/
theorem Cover.eventually_forced_arc (D : Cover) {x : ℂ} {u : Circle} {c : Fin 5}
    (hr : D.RegularAt x (u:ℂ)) (hs : D.RegularAt x (-(u:ℂ))) (hc : c ∈ D.L x)
    (hd : D.L x \ (D.L (x+(u:ℂ)) ∪ D.L (x+ -(u:ℂ))) ⊆ {c}) :
    ∀ᶠ a : Circle in 𝓝 u, D.Arc (x-(a:ℂ)) (a:ℂ) c := by
  have hminus := (continuous_neg.continuousAt (x := u)).tendsto.eventually
    (nearby_arcs D (u := -u) hs)
  filter_upwards [eventually_eventually_nhds.mpr (nearby_arcs D hr), hminus] with a hP hN
  have hsmall : ∀ᶠ s : Circle in 𝓝 1, D.L (x-(a:ℂ)+(s:ℂ)*(a:ℂ)) ⊆ D.L x := by
    apply Filter.Tendsto.eventually _ (D.upper x)
    simpa using ((show Continuous (fun s : Circle => x-(a:ℂ)+(s:ℂ)*(a:ℂ)) by fun_prop).continuousAt
      (x := 1)).tendsto
  filter_upwards [(eventually_turn_iff a _).mpr hP, hsmall,
    eventually_ne_nhds (Circle.neg_ne_self 1).symm] with s hA hL hneg
  by_cases he : s = 1
  · simpa [he] using hc
  obtain ⟨i, hi⟩ := D.nonempty (x-(a:ℂ)+(s:ℂ)*(a:ℂ))
  have hne : s*a ≠ -a := fun e => hneg (mul_right_cancel (e.trans (neg_one_mul a).symm))
  have hop : s*a ≠ - -a := by
    rw [neg_neg]; exact fun e => he (mul_right_cancel (e.trans (one_mul a).symm))
  have hi' : i ∈ D.L (x+((s*a:Circle):ℂ)+((-a:Circle):ℂ)) := by
    simpa only [Circle.coe_mul, Circle.coe_neg, sub_eq_add_neg, add_right_comm] using hi
  have hm := omit_at_sum D hA hN hne hop hi'
  have ei := Finset.mem_singleton.mp (hd (Finset.mem_sdiff.mpr ⟨hL hi, hm⟩))
  exact ei ▸ hi

/-- A rim witness in each larger closure at every triple suffices for the
opposite bound. The test uses both covers' proven transverse shadows. -/
theorem Cover.opposite_of_rim_neighbors (D M : Cover) (hDM : ∀ i, D.F i ⊆ M.F i)
    (hrim : ∀ x, 3 ≤ (D.L x).card → ∀ c, ∃ v : ℂ, ‖v‖ = 1 ∧ x+v ∈ M.F c) :
    D.Opposite := by
  classical
  intro x p hx hp hpos hneg
  let u : Circle := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
  let T := D.L x \ (D.L (x+p) ∪ D.L (x+ -p))
  by_contra hcard
  have hle : T.card ≤ 1 := by dsimp [T]; omega
  obtain ⟨c, hc, hsub⟩ : ∃ c ∈ D.L x, T ⊆ {c} := by
    by_cases hT : T.Nonempty
    · obtain ⟨c, hc⟩ := hT
      exact ⟨c, (Finset.mem_sdiff.mp hc).1, fun i hi =>
        Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp hle hi hc)⟩
    · obtain ⟨c, hc⟩ := D.nonempty x
      exact ⟨c, hc, fun i hi => (hT ⟨i, hi⟩).elim⟩
  obtain ⟨v, hv, hq⟩ := hrim x hx c
  let w : Circle := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  have hforce := D.eventually_forced_arc (u := u) hpos hneg hc hsub
  obtain ⟨a, ha, hsep⟩ := (infinite_of_mem_nhds u hforce).exists_notMem_finset {w,-w}
  have htrans : (star (a:ℂ)*v).im ≠ 0 := by
    intro e
    rcases unit_parallel (b := w) e with h | h <;> exact hsep (by simp [h])
  have hArc : D.Arc (x-(a:ℂ)) (a:ℂ) c := ha
  have hM : M.Arc (x-(a:ℂ)) (a:ℂ) c := hArc.mono fun _ h => M.mem_L.mpr (hDM c (D.mem_L.mp h))
  exact M.shadows _ _ v c hM hv htrans (by simpa using M.mem_L.mpr hq)

end Erdos508.Geometry
