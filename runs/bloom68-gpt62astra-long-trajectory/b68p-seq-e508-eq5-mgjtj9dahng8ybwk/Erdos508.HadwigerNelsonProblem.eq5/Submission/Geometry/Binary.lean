import Submission.Geometry.Targets

/-! # Binary traces on unit rims

Transverse shadows across the unit chords of an inscribed hexagon exchange the
names of a covering pair, even at nonregular turns. At an exact triple, the
opposite-cone bound and pin exclusion supply just such a pair.
-/

namespace Erdos508.Geometry
open Set Filter Topology

/-- The trace of a single closure list name on a fixed unit rim is closed. -/
theorem Cover.isClosed_rimTrace (C : Cover) (x : ℂ) (i : Fin 5) :
    IsClosed {u : Circle | i ∈ C.L (x + (u : ℂ))} := by
  simp only [C.mem_L]
  exact isClosed_closure.preimage (show Continuous (fun u : Circle => x + (u : ℂ)) by fun_prop)

private theorem arc_of_missing {C : Cover} {x : ℂ} {a b : Fin 5} (hp : C.PairAt a b x)
    {u : Circle} (hm : b ∉ C.L (x + (u : ℂ))) : C.Arc x (u : ℂ) a := by
  have hn : ∀ᶠ v : Circle in 𝓝 u, b ∉ C.L (x + (v : ℂ)) :=
    (C.isClosed_rimTrace x b).compl_mem_nhds hm
  exact (eventually_turn_iff u _).mpr (hn.mono fun v hv => (hp v).resolve_right hv)

/-- Shadow along a transverse unit chord from one point of the rim to another. -/
private theorem shadow_chord {C : Cover} (hs : C.Shadows) {x : ℂ} {i : Fin 5} {u v : Circle}
    (hd : ‖(v : ℂ) - (u : ℂ)‖ = 1) (ht : (star (u : ℂ) * (v : ℂ)).im ≠ 0)
    (ha : C.Arc x (u : ℂ) i) : i ∉ C.L (x + (v : ℂ)) := by
  have ht' : (star (u : ℂ) * ((v : ℂ) - (u : ℂ))).im ≠ 0 := by
    rwa [mul_sub, star_coe_mul_self, Complex.sub_im, Complex.one_im, sub_zero]
  simpa [add_assoc] using hs x _ _ i ha hd ht'

/-- Each sixth-turn chord gives a shadow in *both* directions. -/
private theorem sixth_shadows {C : Cover} (hs : C.Shadows) (x : ℂ) (u : Circle) (i : Fin 5) :
    (C.Arc x (u : ℂ) i → i ∉ C.L (x + ((u * sixth : Circle) : ℂ))) ∧
    (C.Arc x ((u * sixth : Circle) : ℂ) i → i ∉ C.L (x + (u : ℂ))) := by
  have hd : ‖((u * sixth : Circle) : ℂ) - (u : ℂ)‖ = 1 := calc
    _ = ‖((u * hex 2 : Circle) : ℂ)‖ := by simp only [Circle.coe_mul, hex_two, mul_sub, mul_one]
    _ = 1 := Circle.norm_coe _
  have him : (sixth : ℂ).im ≠ 0 := by rw [sixth_im]; positivity
  constructor
  · apply shadow_chord hs hd
    rwa [Circle.coe_mul, ← mul_assoc, star_coe_mul_self, one_mul]
  · apply shadow_chord hs ((norm_sub_rev ..).trans hd)
    rwa [Circle.coe_mul, star_mul, mul_assoc, star_coe_mul_self, mul_one, Complex.star_def,
      Complex.conj_im, neg_ne_zero]

private theorem flip_on_pair {C : Cover} (hs : C.Shadows) {a b : Fin 5} {x : ℂ}
    (hp : C.PairAt a b x) (u : Circle) :
    a ∈ C.L (x + (u : ℂ)) ↔ b ∈ C.L (x + ((u * sixth : Circle) : ℂ)) := by
  constructor
  · intro ha
    by_contra hn
    exact (sixth_shadows hs x u a).2 (arc_of_missing hp hn) ha
  · intro hb
    by_contra hn
    exact (sixth_shadows hs x u b).1 (arc_of_missing hp.symm hn) hb

/-- The pointwise sixth-turn flip and residual approximation on a pair-covered rim. -/
theorem Cover.binaryLaw (C : Cover) (hs : C.Shadows) : C.BinaryLaw where
  flip := fun _ hp => flip_on_pair hs hp
  approx := by
    intro a b x _ hp u ha P hP
    -- An entire neighborhood of `b` would shadow the `b` forced at the next turn.
    have hmiss : ∃ᶠ v : Circle in 𝓝 u, b ∉ C.L (x + (v : ℂ)) := by
      apply not_eventually.mp
      intro h
      exact (sixth_shadows hs x u b).1 ((eventually_turn_iff u _).mpr h)
        ((flip_on_pair hs hp u).mp ha)
    -- Absence is open: around each such turn we can also impose `P`.
    apply frequently_frequently_nhds.mp
    refine hmiss.mono fun v hv => ?_
    have hn : ∀ᶠ w : Circle in 𝓝 v, b ∉ C.L (x + (w : ℂ)) :=
      (C.isClosed_rimTrace x b).compl_mem_nhds hv
    exact ((frequently_of_residual v hP).and_eventually hn).mono fun w hw =>
      ⟨hw.1, hw.2, arc_of_missing hp hw.2⟩

/-- An exact triple can equivalently be specified by naming its two exterior colors. -/
theorem Cover.card_eq_three_iff_exterior_pair (C : Cover) (x : ℂ) :
    (C.L x).card = 3 ↔ ∃ a b : Fin 5, a ≠ b ∧ (C.L x)ᶜ = {a, b} := by
  rw [← Finset.card_eq_two, Finset.card_compl, Fintype.card_fin]
  omega

/-- At a regular antipodal pair, the positive endpoint cannot use just center names.
The opposite bound would leave it at most one name, and pins exclude that singleton. -/
private theorem regular_not_subset {C : Cover} (ho : C.Opposite) {x : ℂ} (hc : (C.L x).card = 3)
    {u : Circle} (hr : C.RegularAt x (u : ℂ)) (hr' : C.RegularAt x (-(u : ℂ))) :
    ¬ C.L (x + (u : ℂ)) ⊆ C.L x := by
  intro hsub
  have hleft : 2 ≤ (C.L x \ C.L (x + (u : ℂ))).card :=
    (ho x (u : ℂ) hc.ge (Circle.norm_coe u) hr hr').trans
      (Finset.card_le_card (Finset.sdiff_subset_sdiff_right (C.L x) Finset.subset_union_left))
  rw [Finset.card_sdiff_of_subset hsub, hc] at hleft
  have hne := C.nonempty (x + (u : ℂ))
  have hsingle : (C.L (x + (u : ℂ))).card = 1 := by
    have := Finset.card_pos.mpr hne
    omega
  have hd : dist x (x + (u : ℂ)) = 1 := by simp [dist_eq_norm, Circle.norm_coe]
  obtain ⟨i, hi⟩ := hne
  exact Finset.disjoint_left.mp (C.pins x _ hd (.inr hsingle)) (hsub hi) hi

/-- The exterior pair at a triple covers its whole rim, not just its regular offsets. -/
theorem Cover.tripleRims (C : Cover) (ho : C.Opposite) : C.TripleRims := by
  intro x a b hab hcomp
  have hc := (C.card_eq_three_iff_exterior_pair x).mpr ⟨a, b, hab, hcomp⟩
  have hreg : ∀ᶠ u : Circle in residual Circle,
      C.RegularAt x (u : ℂ) ∧ C.RegularAt x (-(u : ℂ)) := by
    simpa only [mul_neg, mul_one] using (C.eventually_regular x 1).and (C.eventually_regular x (-1))
  have hpair : ∀ᶠ u : Circle in residual Circle, a ∈ C.L (x + (u : ℂ)) ∨ b ∈ C.L (x + (u : ℂ)) := by
    filter_upwards [hreg] with u hu
    obtain ⟨i, hi, hout⟩ := Finset.not_subset.mp (regular_not_subset ho hc hu.1 hu.2)
    have h := Finset.mem_compl.mpr hout
    rw [hcomp, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Or.inl hi
    · exact Or.inr hi
  intro u
  exact ((C.isClosed_rimTrace x a).union (C.isClosed_rimTrace x b)).closure_subset
    (dense_of_mem_residual hpair u)

/-- At some turn of an exact triple both exterior names occur: their nonempty
closed traces cover the connected circle, so must intersect. -/
theorem Cover.exists_flip (C : Cover) (hb : C.BinaryLaw) (ht : C.TripleRims) {x : ℂ}
    (hc : (C.L x).card = 3) : ∃ u, C.FlipsAt x u := by
  obtain ⟨a, b, hab, hcomp⟩ := (C.card_eq_three_iff_exterior_pair x).mp hc
  have hp := ht hab hcomp
  let A (i : Fin 5) := {u : Circle | i ∈ C.L (x + (u : ℂ))}
  have hne : (A a).Nonempty ∧ (A b).Nonempty := by
    rcases hp 1 with h | h
    · exact ⟨⟨1, h⟩, ⟨1 * sixth, (hb.flip hab hp 1).mp h⟩⟩
    · exact ⟨⟨1 * sixth, (hb.flip hab.symm hp.symm 1).mp h⟩, ⟨1, h⟩⟩
  obtain ⟨u, _, ha, hb'⟩ := isPreconnected_closed_iff.mp isPreconnected_univ (A a) (A b)
    (C.isClosed_rimTrace x a) (C.isClosed_rimTrace x b) (fun v _ => hp v)
    (by simpa only [univ_inter] using hne.1) (by simpa only [univ_inter] using hne.2)
  refine ⟨u, hc, ?_⟩
  rw [hcomp]
  exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb')

end Erdos508.Geometry
