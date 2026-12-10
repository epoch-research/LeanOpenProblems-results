import Submission.Sel.SharpMeasurable

/-! A null pure border has a point followed by two off-border sharp shifts. -/
namespace HNSel.Pure
open Set MeasureTheory

private lemma border_nonempty (s : Pure) : s.border.Nonempty := by
  by_contra h
  have cover : (univ : Set ℝ) ⊆ s.pos ∪ s.neg :=
    fun x _ => not_not.mp fun hx => h ⟨x, hx⟩
  rcases isPreconnected_univ.subset_or_subset s.pos_open s.neg_open s.disjoint_sets cover with hp | hn
  · exact disjoint_left.mp s.disjoint_sets (hp (mem_univ 0)) ((s.flip_pos 0).mp (hp (mem_univ _)))
  · exact disjoint_left.mp s.disjoint_sets ((s.flip_neg 0).mp (hn (mem_univ _))) (hn (mem_univ 0))

/-- A closed periodic set containing a forward sharp orbit contains every real lift. -/
private lemma eq_univ_of_kappa_orbit {C : Set ℝ} (hc : IsClosed C)
    (hp : Function.Periodic C (2 * Real.pi)) {a : ℝ} (ho : ∀ n : ℕ, a + n • sharpKappa ∈ C) :
    C = univ := by
  let p := 2 * Real.pi
  let : Fact (0 < p) := ⟨Real.two_pi_pos⟩
  have hd : DenseRange (· • (sharpKappa : AddCircle p) : ℕ → AddCircle p) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr Sharp.irrational_kappa)
  let e := Homeomorph.addLeft (a : AddCircle p)
  have hclosed : IsClosed (hp.lift : Set (AddCircle p)) :=
    (QuotientAddGroup.isQuotientMap_mk _).isClosed_preimage.mp hc
  exact eq_univ_of_forall fun x =>
    (e.surjective.denseRange.comp hd e.continuous).induction_on (p := hp.lift) (x : AddCircle p)
      hclosed ho

/-- Some border point has neither of its next two sharp translates on the border. -/
theorem exists_good (s : Pure) (hn : volume s.border = 0) :
    ∃ x ∈ s.border, x + sharpKappa ∉ s.border ∧ x + 2 * sharpKappa ∉ s.border := by
  by_contra h
  let C := s.border ∪ (· + sharpKappa) ⁻¹' s.border
  have step (t : ℝ) (ht : t ∈ C) : t + sharpKappa ∈ C := by
    change t ∈ s.border ∨ t + sharpKappa ∈ s.border at ht
    change t + sharpKappa ∈ s.border ∨ t + sharpKappa + sharpKappa ∈ s.border
    by_contra! gap
    exact h ⟨t, ht.resolve_right gap.1, gap.1, by simpa only [two_mul, ← add_assoc] using gap.2⟩
  obtain ⟨a, ha⟩ := border_nonempty s
  have orbit (n : ℕ) : a + n • sharpKappa ∈ C := by
    induction n with
    | zero => simpa only [zero_smul, add_zero] using (show a ∈ C from Or.inl ha)
    | succ n ih => simpa only [succ_nsmul, ← add_assoc] using step _ ih
  have hb : IsClosed s.border := (s.pos_open.union s.neg_open).isClosed_compl
  have hc : IsClosed C := hb.union (hb.preimage (continuous_id.add_const _))
  have per (t : ℝ) : t + sixth ∈ s.border ↔ t ∈ s.border := by
    simp only [border, mem_compl_iff, mem_union, s.flip_pos, s.flip_neg, or_comm]
  have hs : Function.Periodic C sixth := by
    intro t; apply propext
    change (t + sixth ∈ s.border ∨ t + sixth + sharpKappa ∈ s.border) ↔ _
    rw [per, add_right_comm t sixth sharpKappa, per]
    rfl
  have hp : Function.Periodic C (2 * Real.pi) := by
    convert hs.nat_mul 6 using 1
    dsimp [sixth]
    ring
  have hnull : volume C = 0 :=
    measure_union_null hn ((measurePreserving_add_right volume sharpKappa).preimage_null hn)
  rw [eq_univ_of_kappa_orbit hc hp orbit, Real.volume_univ] at hnull
  exact ENNReal.top_ne_zero hnull

end HNSel.Pure
