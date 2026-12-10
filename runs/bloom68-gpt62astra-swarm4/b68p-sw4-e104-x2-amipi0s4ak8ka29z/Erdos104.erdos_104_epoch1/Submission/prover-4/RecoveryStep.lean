import Submission.FieldRecovery
import Submission.TwinFiber

/-!
# A field-recovery step for a family of actual stars

If many new sites cannot be recovered from pairs of known sites, the *same*
nontrivial twin works on all but two original center positions at each such
site. Those remaining incidences satisfy the two explicit bounded-degree
polynomial equations of `TwinFiber`. There is no density claim about these
correspondences in this file.
-/

open scoped EuclideanGeometry

namespace Erdos104.RecoveryStep

open FieldRecovery TwinFiber

noncomputable section

/-- A list of tests, supplied as genuine incidences, indexed by their distinct
original centers. It is convenient to allow the ambient point list to be larger. -/
structure CenterTests (P : Finset ℝ²) (K : Subfield ℝ) (p : ℝ²) where
  centers : Finset ℝ²
  get : centers → PairTest K p
  get_center : ∀ c, (get c).center = (c : ℝ²)
  left_mem : ∀ c, (get c).a ∈ P
  right_mem : ∀ c, (get c).b ∈ P

private theorem inject_three (S : Finset ℝ²) (hs : 3 ≤ S.card) : Nonempty (Fin 3 ↪ S) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa using hs

/-- A nonfixed pin of a center-indexed family is accompanied by a single real
alternate and a set of at most two exceptional centers. Away from these,
`Link` holds with the actual chosen center, and the original and alternate
centers are different. -/
theorem recovered_or_link {P : Finset ℝ²} {K : Subfield ℝ} {p : ℝ²} (T : CenterTests P K p)
    (h3 : 3 ≤ T.centers.card) : InField K p ∨
    ∃ q : ℝ², q ≠ p ∧ ∃ B : Finset ℝ², B.card ≤ 2 ∧
      ∀ c : T.centers, (c : ℝ²) ∉ B →
        Marked p q (T.get c).a (T.get c).b c ∧
        Link p q (T.get c).a (T.get c).b ∧
        opp (T.get c).a (T.get c).b c ≠ c := by
  classical
  rcases inject_three T.centers h3 with ⟨j⟩
  let t i := T.get (j i)
  have hi : Function.Injective (fun i : Fin 3 => (t i).center) := by
    intro i i' he
    apply j.injective
    apply Subtype.ext
    simpa only [t,T.get_center] using he
  rcases inField_or_moved_twin t hi with hp | ⟨σ,hq,-⟩
  · exact Or.inl hp
  · right
    let q := conjugate σ (pin_in_testField t hi)
    have hqp : q ≠ p := hq
    obtain ⟨e,f,hef⟩ := twin_except_two σ (pin_in_testField t hi) hqp
    refine ⟨q, hqp, {e,f}, Finset.card_le_two, ?_⟩
    intro c hc
    have h₁ : (T.get c).center ≠ e := by
      rw [T.get_center]; intro h; exact hc (h ▸ Finset.mem_insert_self ..)
    have h₂ : (T.get c).center ≠ f := by
      rw [T.get_center]; intro h; exact hc (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self _))
    obtain ⟨hd,htw⟩ := hef (T.get c) h₁ h₂
    have hd' : dist q c ≠ 1 := by simpa only [q,T.get_center] using hd
    have ha : dist (c : ℝ²) (T.get c).a = 1 := by simpa only [T.get_center] using (T.get c).unit_a
    have hb : dist (c : ℝ²) (T.get c).b = 1 := by simpa only [T.get_center] using (T.get c).unit_b
    have hm : Marked p q (T.get c).a (T.get c).b c := by
      refine ⟨by simpa only [T.get_center] using (T.get c).unit_p, ha, hb, ?_⟩
      rw [dist_comm]
      simpa only [q, TwinOn, opposite, opp,T.get_center] using htw
    have hn1 : q ≠ (T.get c).a := fun h => hd' ((dist_comm ..).trans (h ▸ ha))
    have hn2 : q ≠ (T.get c).b := fun h => hd' ((dist_comm ..).trans (h ▸ hb))
    refine ⟨hm, ⟨⟨(T.get c).ap.symm, hn1, (T.get c).bp.symm, hn2, (T.get c).ab⟩,
      c, hm⟩, ?_⟩
    intro he
    exact hd' ((dist_comm ..).trans (he ▸ hm.twin))

/-- Large unrecovered stars force large actual twinned families in the explicit
finite-fiber polynomial correspondence. The input and output center sets,
rather than triangle lists with uncontrolled multiplicity, are counted. -/
theorem unrecovered_yields_twins {P : Finset ℝ²} {K : Subfield ℝ} {p : ℝ²}
    (T : CenterTests P K p) (h3 : 3 ≤ T.centers.card) (hp : ¬ InField K p) :
    ∃ q : ℝ², q ≠ p ∧ ∃ S : Finset ℝ², S ⊆ T.centers ∧ T.centers.card ≤ S.card + 2 ∧
      ∀ c ∈ S, ∃ b ∈ P, ∃ d ∈ P, Marked p q b d c ∧ Link p q b d := by
  classical
  obtain ⟨q, hq, B, hB, h⟩ := (recovered_or_link T h3).resolve_left hp
  refine ⟨q,hq,T.centers \ B,Finset.sdiff_subset,?_,?_⟩
  · have he := Finset.card_sdiff_add_card_inter T.centers B
    have hb := Finset.card_le_card (Finset.inter_subset_right (s₁ := T.centers) (s₂ := B))
    omega
  · intro c hc
    obtain ⟨hc,hcb⟩ := Finset.mem_sdiff.mp hc
    let v : T.centers := ⟨c,hc⟩
    have hh := h v hcb
    exact ⟨(T.get v).a,T.left_mem v,(T.get v).b,T.right_mem v,hh.1,hh.2.1⟩

open Classical in
/-- The conditional arithmetic transition, uniformly in the ground subfield.
A uniform geometric upper bound `bound` on the number of `k`-test twin rows
in the actual point set is also an upper bound for the number of unrecovered
rows if each row has at least max(3,k+2) old opposite-pair tests. -/
theorem unrecovered_card_le {A P : Finset ℝ²} {K : Subfield ℝ} {k bound : ℕ}
    (T : (p : A) → CenterTests P K p) (hT : ∀ p : A, max 3 (k+2) ≤ (T p).centers.card)
    (hbound : ∀ U ⊆ A, (∀ p ∈ U, ∃ q : ℝ², q ≠ p ∧ ∃ S : Finset ℝ², k ≤ S.card ∧
      (∀ c ∈ S, ∃ b ∈ P, ∃ d ∈ P, Marked p q b d c ∧ Link p q b d)) → U.card ≤ bound) :
    (A.filter fun p => ¬ InField K p).card ≤ bound := by
  classical
  apply hbound _ (Finset.filter_subset ..)
  intro p hp
  obtain ⟨hpa,hnp⟩ := Finset.mem_filter.mp hp
  let a : A := ⟨p,hpa⟩
  have h3 := (le_max_left _ _).trans (hT a)
  have hk := (le_max_right _ _).trans (hT a)
  obtain ⟨q,hq,S,-,hs,h⟩ := unrecovered_yields_twins (T a) h3 hnp
  exact ⟨q,hq,S,by omega,h⟩

end
end Erdos104.RecoveryStep
