import Submission.E138.FineCommon

/-! # Finite biased-bit trials

The sample space is just all Boolean assignments to a finite type. A product
of failure probabilities is used only for events on disjoint coordinate sets.
-/

namespace E138.Sparse
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical

/-- The bias is the probability of `true`. -/
abbrev trial (V : Type*) [Fintype V] (q : unitInterval) : Measure (V → Bool) :=
  Measure.pi fun _ : V => bernoulliMeasure true false q

def bitMass (q : unitInterval) (c : Bool) : ℝ := if c then q else 1 - (q : ℝ)

/-- Prescribing one bit on an entire finite set. -/
def matchOn {V : Type*} (s : Finset V) (c : Bool) : Set (V → Bool) :=
  {ω | ∀ x ∈ s, ω x = c}

theorem mass_matchOn {V : Type*} [Fintype V] (q : unitInterval) (s : Finset V) (c : Bool) :
    (trial V q).real (matchOn s c) = (bitMass q c)^s.card := by
  change ((trial V q) ((s : Set V).pi (fun _ => {c}))).toReal = _
  rw [Measure.pi_pi_finset]; simp only [Finset.prod_const, ENNReal.toReal_pow]
  congr 1
  change (bernoulliMeasure true false q).real {c} = _
  cases c <;> simp [bitMass]

/-- Disjoint finite coordinate sets give independent events. -/
private theorem mass_inter {V : Type*} [Fintype V] (q : unitInterval) {s t : Finset V}
    (hd : Disjoint s t) {P Q : Set (V → Bool)} (hP : DependsOn P s) (hQ : DependsOn Q t) :
    (trial V q).real (P ∩ Q) = (trial V q).real P * (trial V q).real Q := by
  have hind : iIndepFun (fun (i : V) (ω : V → Bool) => ω i) (trial V q) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hab := hind.indepFun_finset s t hd (fun i => measurable_pi_apply i)
  have meas (R : Set (V → Bool)) (u : Finset V) (hR : DependsOn R u) :
      MeasurableSet[MeasurableSpace.comap (fun (ω : V → Bool) (i : u) => ω i) inferInstance] R := by
    obtain ⟨g, hg⟩ := dependsOn_iff_exists_comp.mp hR
    exact ⟨{z | g z}, .of_discrete, hg.symm⟩
  exact congrArg ENNReal.toReal (hab.meas_inter (meas P s hP) (meas Q t hQ)) |>.trans
    ENNReal.toReal_mul

/-- Multiplication rule for any events carried by pairwise-disjoint blocks. -/
theorem mass_all {I V : Type*} [Fintype V] (q : unitInterval) (s : Finset I)
    (N : I → Finset V) (P : I → Set (V → Bool)) (hP : ∀ i, DependsOn (P i) (N i))
    (hd : (s : Set I).PairwiseDisjoint N) :
    (trial V q).real {ω | ∀ i ∈ s, ω ∈ P i} = ∏ i ∈ s, (trial V q).real (P i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hi] at hd
    have hsep : Disjoint (N i) (s.biUnion N) := (Finset.disjoint_biUnion_right ..).mpr hd.2
    have hrest : DependsOn ({ω | ∀ j ∈ s, ω ∈ P j} : Set (V → Bool)) (s.biUnion N) := by
      intro a b hab
      apply propext
      have eqv (j) (hj : j ∈ s) : (a ∈ P j) = (b ∈ P j) :=
        hP j (fun x hx => hab x (Finset.mem_biUnion.mpr ⟨j,hj,hx⟩))
      exact forall_congr' (fun j => forall_congr' (fun hj => (eqv j hj).to_iff))
    rw [show {ω | ∀ j ∈ insert i s, ω ∈ P j} = P i ∩ {ω | ∀ j ∈ s, ω ∈ P j} by
      ext; simp, mass_inter q hsep (hP i) hrest, ih hd.1, Finset.prod_insert hi]

/-- Missing every all-prescribed-bit certificate on disjoint neighborhoods. -/
theorem mass_miss {I V : Type*} [Fintype V] (q : unitInterval) (s : Finset I)
    (N : I → Finset V) (d : I → Bool) (hd : (s : Set I).PairwiseDisjoint N) :
    (trial V q).real {ω | ∀ i ∈ s, ω ∉ matchOn (N i) (d i)} =
      ∏ i ∈ s, (1 - (bitMass q (d i))^(N i).card) := by
  let P (i : I) := (matchOn (N i) (d i))ᶜ
  have hP i : DependsOn (P i) (N i) := by
    intro a b hab
    apply propext
    change (¬ ∀ x ∈ N i, a x = d i) ↔ ¬ ∀ x ∈ N i, b x = d i
    exact not_congr (forall_congr' fun x => forall_congr' fun hx => by rw [hab x hx])
  change (trial V q).real {ω | ∀ i ∈ s, ω ∈ P i} = _
  rw [mass_all q s N P hP hd]
  exact Finset.prod_congr rfl fun i _ => by
    dsimp only [P]; rw [probReal_compl_eq_one_sub .of_discrete, mass_matchOn]

end
end E138.Sparse
