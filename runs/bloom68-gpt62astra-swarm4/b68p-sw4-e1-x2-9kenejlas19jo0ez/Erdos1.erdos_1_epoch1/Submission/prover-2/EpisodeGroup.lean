import Submission.WalkData

/-!
# The finite group of an episode

Project the valid flows onto the difference and failure coordinates. In the quotient by
this image, any balanced ternary relation lifts to a flow with zero failure. To count
cosets, first keep the input coordinate but reduce it modulo the input-axis period `H`.
-/

namespace E1Walk.Episode

variable {ι : Type} [Fintype ι] (E : Episode ι)

private abbrev Payload (ι : Type) := (ι → ℤ) × ℤ

private abbrev dropInput (ι : Type) : Triple ι →+ Payload ι := AddMonoidHom.snd _ _

/-- Relations on the difference and failure coordinates after forgetting the input. -/
def relations : AddSubgroup ((ι → ℤ) × ℤ) := E.flow.map (dropInput ι)

/-- The desired group, retaining the failure coordinate in the quotient. -/
abbrev GroupType := ((ι → ℤ) × ℤ) ⧸ E.relations

private abbrev labelHom : (ι → ℤ) →+ E.GroupType :=
  (QuotientAddGroup.mk' E.relations).comp (AddMonoidHom.inl _ _)

/-- The label at a split is the class of its unit difference vector with no failure. -/
noncomputable def generator (i : ι) : E.GroupType := by
  classical exact E.labelHom (Pi.single i 1)

private theorem sum_generator (d : ι → ℤ) :
    (∑ i, d i • E.generator i) = E.labelHom d := by
  classical
  calc
    _ = E.labelHom (∑ i, d i • Pi.single i (1 : ℤ)) := by
      simp only [map_sum, map_zsmul, generator]
    _ = _ := congrArg E.labelHom (pi_eq_sum_univ' d).symm

private theorem zero_of_nonneg_flow (h : ℤ) (d : ι → ℤ) (hf : (h, (d, 0)) ∈ E.flow)
    (hd : ∀ i, |d i| ≤ 1) (hs : ∑ i, d i = 0) (hh : 0 ≤ h) : d = 0 := by
  obtain ⟨_, _, hzero, hsum⟩ := E.sound h d 0 hf hd hh
  exact hzero ((hsum rfl).symm.trans hs)

/-- A balanced ternary relation among the labels is trivial. -/
theorem generator_sound (d : ι → ℤ) (hd : ∀ i, |d i| ≤ 1) (hs : ∑ i, d i = 0)
    (hz : ∑ i, d i • E.generator i = 0) : d = 0 := by
  have hm : (d, (0 : ℤ)) ∈ E.relations :=
    (QuotientAddGroup.eq_zero_iff (N := E.relations) _).mp ((E.sum_generator d).symm.trans hz)
  obtain ⟨⟨h, v⟩, hv, he⟩ := AddSubgroup.mem_map.mp hm
  change v = (d, 0) at he
  subst v
  rcases le_total 0 h with hh | hh
  · exact E.zero_of_nonneg_flow h d hv hd hs hh
  · have hf : (-h, (-d, 0)) ∈ E.flow := by
      simpa only [Prod.neg_mk, neg_zero] using E.flow.neg_mem hv
    apply neg_eq_zero.mp
    exact E.zero_of_nonneg_flow (-h) (-d) hf (fun i => by simpa using hd i)
      (by simp only [Pi.neg_apply, Finset.sum_neg_distrib, hs, neg_zero]) (neg_nonneg.mpr hh)

/-- Also mod out by the input period, without yet forgetting the input. -/
private def hatRelations : AddSubgroup (Triple ι) :=
  E.flow ⊔ AddSubgroup.zmultiples ((E.H : ℤ), (0 : Payload ι))

private abbrev Hat := Triple ι ⧸ E.hatRelations

private theorem failure_period : ((0 : ℤ), (0, (E.u : ℤ))) ∈ E.hatRelations := by
  have ha : ((E.H : ℤ), (0, (E.u : ℤ))) ∈ E.hatRelations := AddSubgroup.mem_sup_left E.axis
  have hb : ((E.H : ℤ), (0 : Payload ι)) ∈ E.hatRelations :=
    AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
  have ht := E.hatRelations.sub_mem ha hb
  change ((E.H : ℤ) - E.H, ((0 : ι → ℤ) - 0, (E.u : ℤ) - 0)) ∈ E.hatRelations at ht
  simpa only [sub_self, sub_zero] using ht

private theorem failure_period_mul (k : ℤ) : (0, (0, k * E.u)) ∈ E.hatRelations := by
  simpa only [Prod.smul_mk, smul_zero, zsmul_eq_mul, Int.cast_id] using
    E.hatRelations.zsmul_mem E.failure_period k

private def representative (p : (ι → Bool) × Fin E.u) : E.Hat :=
  QuotientAddGroup.mk' E.hatRelations (0, (bits p.1, (p.2.val : ℤ)))

/-- Remove a valid flow using `cover`, then reduce the remaining failure modulo `u`. -/
private theorem representative_surjective : Function.Surjective E.representative := by
  intro g
  obtain ⟨⟨h, d, f⟩, rfl⟩ := QuotientAddGroup.mk'_surjective E.hatRelations g
  obtain ⟨b, t, ht⟩ := E.cover h d
  let j := f - t
  let r := j % (E.u : ℤ)
  have hu : 0 < (E.u : ℤ) := Int.natCast_pos.mpr E.posu
  have hr : 0 ≤ r := Int.emod_nonneg _ hu.ne'
  let k : Fin E.u := ⟨r.toNat, (Int.toNat_lt hr).mpr (Int.emod_lt_of_pos _ hu)⟩
  have hdiv : f - (k.val : ℤ) = t + (j / E.u) * (E.u : ℤ) := by
    change f - (r.toNat : ℤ) = _
    rw [Int.toNat_of_nonneg hr]
    have he := Int.emod_add_ediv_mul j E.u
    dsimp only [r, j] at *
    omega
  refine ⟨(b, k), Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr ?_)⟩
  change (h - 0, (d - bits b, f - (k.val : ℤ))) ∈ E.hatRelations
  rw [sub_zero, hdiv]
  have hflow : (h, (d - bits b, t)) ∈ E.hatRelations := AddSubgroup.mem_sup_left ht
  simpa only [Prod.mk_add_mk, add_zero] using
    E.hatRelations.add_mem hflow (E.failure_period_mul (j / E.u))

private noncomputable instance hatFintype : Fintype E.Hat := by
  classical exact Fintype.ofSurjective _ E.representative_surjective

private def project : E.Hat →+ E.GroupType :=
  QuotientAddGroup.map E.hatRelations E.relations (dropInput ι)
    (sup_le (AddSubgroup.le_comap_map _ E.flow) (AddSubgroup.zmultiples_le.mpr E.relations.zero_mem))

private theorem project_surjective : Function.Surjective E.project := by
  intro g
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective E.relations g
  exact ⟨QuotientAddGroup.mk' E.hatRelations (0, v), rfl⟩

noncomputable instance groupFintype : Fintype E.GroupType := by
  classical exact Fintype.ofSurjective _ E.project_surjective

/-- The intersection of the enlarged relation subgroup with the input axis is exactly
`H` times that axis. In particular the projection that forgets input has large fibers. -/
private theorem input_period_iff (h : ℤ) :
    (h, (0 : Payload ι)) ∈ E.hatRelations ↔ (E.H : ℤ) ∣ h := by
  constructor
  · intro hm
    obtain ⟨⟨s, v⟩, hs, z, hz, he⟩ := AddSubgroup.mem_sup.mp hm
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    have hv : v = 0 := by simpa using congrArg Prod.snd he
    have hh : s + k * E.H = h := by simpa [zsmul_eq_mul] using congrArg Prod.fst he
    subst v
    have hzero := E.axis_eq s 0 hs
    rw [mul_zero] at hzero
    have hs0 := (mul_eq_zero.mp hzero.symm).resolve_left (Int.natCast_ne_zero.mpr E.posu.ne')
    exact ⟨k, by simpa only [hs0, zero_add, mul_comm] using hh.symm⟩
  · rintro ⟨k, rfl⟩
    apply AddSubgroup.mem_sup_right
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp [Prod.smul_mk, mul_comm]⟩

private def inputClass (i : Fin E.H) : E.Hat := QuotientAddGroup.mk' E.hatRelations (i.val, 0)

private theorem inputClass_injective : Function.Injective E.inputClass := by
  intro i j he
  have ht : (((i.val : ℤ), (0 : Payload ι)) - ((j.val : ℤ), (0 : Payload ι))) ∈ E.hatRelations :=
    QuotientAddGroup.eq_iff_sub_mem.mp he
  have hm : (E.H : ℤ) ∣ (i.val : ℤ) - j.val :=
    (E.input_period_iff _).mp (by simpa only [Prod.mk_sub_mk, sub_zero] using ht)
  have hmod := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hm)
  exact Fin.ext (hmod.eq_of_lt_of_lt j.isLt i.isLt).symm

private theorem project_inputClass (i : Fin E.H) : E.project (E.inputClass i) = 0 := rfl

/-- Choose a section of the projection. Over each point, adding the `H` distinct input
classes to its lift gives `H` distinct elements. -/
theorem card_group_mul_H_le : Fintype.card E.GroupType * E.H ≤ 2 ^ Fintype.card ι * E.u := by
  classical
  let s := Function.surjInv E.project_surjective
  let lift (p : E.GroupType × Fin E.H) := s p.1 + E.inputClass p.2
  have inj : Function.Injective lift := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    change s x + E.inputClass i = s y + E.inputClass j at he
    have hxy := congrArg E.project he
    simp only [map_add, project_inputClass, add_zero, s, Function.surjInv_eq] at hxy
    subst y
    exact Prod.ext rfl (E.inputClass_injective (add_left_cancel he))
  calc
    _ = Fintype.card (E.GroupType × Fin E.H) := by simp
    _ ≤ Fintype.card E.Hat := Fintype.card_le_of_injective lift inj
    _ ≤ Fintype.card ((ι → Bool) × Fin E.u) :=
      Fintype.card_le_of_surjective E.representative E.representative_surjective
    _ = _ := by simp

/-- Every episode produces a finite additive abelian group with no nontrivial balanced
ternary relation on its labels, at the indicated cost in cardinality. -/
theorem exists_group : ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : ι → G),
    (∀ d : ι → ℤ, (∀ i, |d i| ≤ 1) → (∑ i, d i) = 0 → (∑ i, d i • a i) = 0 → d = 0) ∧
    Fintype.card G * E.H ≤ 2 ^ Fintype.card ι * E.u :=
  ⟨E.GroupType, inferInstance, E.groupFintype, E.generator, E.generator_sound, E.card_group_mul_H_le⟩

end E1Walk.Episode
