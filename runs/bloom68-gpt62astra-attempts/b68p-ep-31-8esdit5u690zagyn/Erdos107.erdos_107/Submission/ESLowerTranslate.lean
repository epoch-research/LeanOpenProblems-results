import Submission.ESLowerBase

/-! Realizing an arbitrary high join by a translation of its right child. -/

open EuclideanGeometry

namespace ES107Lower

noncomputable def shift (P : Finset ℝ²) (t : ℝ²) : Finset ℝ² := P.image (· + t)

private theorem add_mem_shift {P : Finset ℝ²} {a : ℝ²} (ha : a ∈ P) (t : ℝ²) : a + t ∈ shift P t :=
  Finset.mem_image_of_mem _ ha

@[simp] theorem card_shift (P : Finset ℝ²) (t : ℝ²) : (shift P t).card = P.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

private theorem ordered_shift {P : Finset ℝ²} {f : ℝ → Prop} {t : ℝ²} :
    OrderedTriples f (shift P t) ↔ OrderedTriples f P := by
  constructor
  · intro h a b c ha hb hc hab hbc
    simpa only [turn_translate] using h (add_mem_shift ha t) (add_mem_shift hb t) (add_mem_shift hc t)
      (add_lt_add_left hab _) (add_lt_add_left hbc _)
  · intro h a b c ha hb hc hab hbc
    obtain ⟨a,ha₀,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hb₀,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c,hc₀,rfl⟩ := Finset.mem_image.mp hc
    rw [turn_translate]
    exact h ha₀ hb₀ hc₀ (lt_of_add_lt_add_right hab) (lt_of_add_lt_add_right hbc)

private theorem admissible_of_shift {P : Finset ℝ²} {t : ℝ²} (h : Admissible (shift P t)) :
    Admissible P := by
  intro a b c d ha hb hc hd habd hacd hbcd
  simpa only [turn_translate] using h (add_mem_shift ha t) (add_mem_shift hb t) (add_mem_shift hc t)
    (add_mem_shift hd t) (by simpa only [turn_translate] using habd)
    (by simpa only [turn_translate] using hacd) (by simpa only [turn_translate] using hbcd)

private theorem bound_shift {P : Finset ℝ²} {test : Finset ℝ² → Prop} {k : ℕ} {t : ℝ²}
    (h : Bound P test k) (ht : ∀ S, test (shift S t) → test S) : Bound (shift P t) test k := by
  intro S hS hs
  obtain ⟨A,hA,rfl⟩ := Finset.subset_image_iff.mp hS
  change (shift A t).card ≤ k
  rw [card_shift]
  exact h A hA (ht A hs)

theorem Profile.shift {P : Finset ℝ²} {u v m : ℕ} (h : Profile P u v m) (t : ℝ²) :
    Profile (ES107Lower.shift P t) u v m where
  distinctX := by
    intro a ha b hb he
    obtain ⟨a,ha₀,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hb₀,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg (· + t) (h.distinctX ha₀ hb₀ (add_right_cancel he))
  general := ordered_shift.mpr h.general
  cups := bound_shift h.cups fun _ => ordered_shift.mp
  caps := bound_shift h.caps fun _ => ordered_shift.mp
  polys := bound_shift h.polys fun _ => admissible_of_shift

private noncomputable def xy (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x,y]

@[simp] private theorem xy_zero (x y : ℝ) : xy x y 0 = x := rfl
@[simp] private theorem xy_one (x y : ℝ) : xy x y 1 = y := rfl

private theorem finite_bound {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ M : ℝ, ∀ a ∈ s, f a < M := by
  obtain ⟨C,hC⟩ := (s.finite_toSet.image f).bddAbove
  refine ⟨C+1, fun a ha => ?_⟩
  have hle : f a ≤ C := hC (Set.mem_image_of_mem f ha)
  linarith

/-- A horizontal shift separates abscissas. With that shift fixed, every
required turn gives a strict lower bound on the final vertical shift. -/
theorem exists_highJoin_shift (L R : Finset ℝ²) : ∃ t : ℝ², HighJoin L (shift R t) := by
  obtain ⟨u,hu⟩ := finite_bound (L ×ˢ R) (fun p => p.1 0 - p.2 0)
  obtain ⟨vL,hL⟩ := finite_bound (L ×ˢ (L ×ˢ R)) (fun p =>
    -turn p.1 p.2.1 (p.2.2 + xy u 0) / (p.2.1 0 - p.1 0))
  obtain ⟨vR,hR⟩ := finite_bound (L ×ˢ (R ×ˢ R)) (fun p =>
    turn p.1 (p.2.1 + xy u 0) (p.2.2 + xy u 0) / (p.2.2 0 - p.2.1 0))
  let v := max vL vR
  refine ⟨xy u v, ?_⟩
  constructor
  · intro a b ha hb
    obtain ⟨b,hb₀,rfl⟩ := Finset.mem_image.mp hb
    have h : a 0 - b 0 < u := hu (a,b) (Finset.mem_product.mpr ⟨ha,hb₀⟩)
    change a 0 < b 0 + u; linarith
  · intro a b c ha hb hc hab
    obtain ⟨c,hc₀,rfl⟩ := Finset.mem_image.mp hc
    have h : -turn a b (c + xy u 0) / (b 0 - a 0) < vL :=
      hL (a,b,c) (Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨hb,hc₀⟩⟩)
    have h' := (div_lt_iff₀ (sub_pos.mpr hab)).mp (h.trans_le (le_max_left vL vR))
    have he : turn a b (c + xy u v) = turn a b (c + xy u 0) + v * (b 0 - a 0) := by
      simp only [turn, PiLp.add_apply, xy_zero, xy_one]; ring
    rw [he]; change -turn a b (c + xy u 0) < v * (b 0 - a 0) at h'; linarith
  · intro a b c ha hb hc hbc
    obtain ⟨b,hb₀,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c,hc₀,rfl⟩ := Finset.mem_image.mp hc
    have h : turn a (b + xy u 0) (c + xy u 0) / (c 0 - b 0) < vR :=
      hR (a,b,c) (Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨hb₀,hc₀⟩⟩)
    have hbc' : b 0 < c 0 := lt_of_add_lt_add_right hbc
    have h' := (div_lt_iff₀ (sub_pos.mpr hbc')).mp (h.trans_le (le_max_right vL vR))
    have he : turn a (b + xy u v) (c + xy u v) =
        turn a (b + xy u 0) (c + xy u 0) - v * (c 0 - b 0) := by
      simp only [turn, PiLp.add_apply, xy_zero, xy_one]; ring
    rw [he]; exact sub_neg.mpr h'

end ES107Lower
