import Submission.FoldedDifference

/-!
Four-difference convolution fibers for an abstract B₃ set.  These results
prove the nonzero 2k cap and the exact zero fiber used in the paper reduction.
They do not assume that an integer B₃ set remains B₃ after reduction mod N.
-/

open Finset

namespace IndependentUpperConvolution

open IndependentUpperMatching IndependentUpperDifference

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Ordered pairs of nonzero directed differences with prescribed sum. -/
def diffReps (A : Finset G) (y : G) : Finset (G × G) :=
  ((differences A).product (differences A)).filter (fun p => p.1+p.2 = y)

@[simp] theorem mem_diffReps {A : Finset G} {x z y : G} :
    (x,z) ∈ diffReps A y ↔ x ∈ differences A ∧ z ∈ differences A ∧ x+z=y := by
  simp [diffReps, and_assoc]

/-- Every difference-pair representation comes from an alternating quadruple. -/
theorem diffReps_subset_quad_image (A : Finset G) (y : G) :
    diffReps A y ⊆ (FourReps A y).image
      (fun p => (p.1.1-p.2.1, p.1.2-p.2.2)) := by
  intro p hp
  rcases p with ⟨x,z⟩
  rcases mem_diffReps.mp hp with ⟨hx,hz,hs⟩
  rcases mem_differences.mp hx with ⟨a,ha,c,hc,hac,hx'⟩
  rcases mem_differences.mp hz with ⟨b,hb,d,hd,hbd,hz'⟩
  apply Finset.mem_image.mpr
  refine ⟨((a,b),(c,d)), ?_, ?_⟩
  · apply mem_fourReps.mpr
    refine ⟨ha,hb,hc,hd,?_⟩
    calc
      a+b-c-d = (a-c)+(b-d) := by abel
      _ = x+z := by rw [hx',hz']
      _ = y := hs
  · exact Prod.ext hx' hz'

theorem diffReps_card_le_quad_card (A : Finset G) (y : G) :
    (diffReps A y).card ≤ (FourReps A y).card := by
  exact (Finset.card_le_card (diffReps_subset_quad_image A y)).trans Finset.card_image_le

/-- At a nondifference, the abstract matching theorem caps the convolution by 2k. -/
theorem nondifference_card_le_twice {A : Finset G} {y : G} (hA : IsB3 A)
    (hy : ∀ u ∈ A, ∀ v ∈ A, y ≠ u-v) :
    (diffReps A y).card ≤ 2*A.card :=
  (diffReps_card_le_quad_card A y).trans (fourReps_card_le_twice hA hy)

/-- For a nonzero difference u-v, each pair of differences summing to it
    follows one of the two chains u-t, t-v. -/
theorem difference_chain {A : Finset G} (hA : IsB3 A)
    {u v x z : G} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (hx : x ∈ differences A) (hz : z ∈ differences A) (hs : x+z = u-v) :
    (∃ t ∈ A, x = u-t ∧ z = t-v) ∨
    (∃ t ∈ A, x = t-v ∧ z = u-t) := by
  rcases mem_differences.mp hx with ⟨a,ha,c,hc,hac,hx'⟩
  rcases mem_differences.mp hz with ⟨b,hb,d,hd,hbd,hz'⟩
  have ht : a+b+v = c+d+u := by
    have hh : (a-c)+(b-d)=u-v := by simpa [hx',hz'] using hs
    calc
      a+b+v = ((a-c)+(b-d))+(c+d+v) := by abel
      _ = (u-v)+(c+d+v) := by rw [hh]
      _ = c+d+u := by abel
  have hm := triple_unique hA ha hb hv hc hd hu ht
  have hUm : u ∈ ({a,b,v} : Multiset G) := by rw [hm]; simp
  have hVm : v ∈ ({c,d,u} : Multiset G) := by rw [←hm]; simp
  have hU : u=a ∨ u=b ∨ u=v := by
    simpa only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] using hUm
  have hV : v=c ∨ v=d ∨ v=u := by
    simpa only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] using hVm
  rcases hU with hUa | hUb | hUv
  · rcases hV with hVc | hVd | hVu
    · have hbd' : b=d := by
        calc
          b = (a+b+v)-a-v := by abel
          _ = (c+d+u)-a-v := by rw [ht]
          _ = d := by rw [←hUa, ←hVc]; abel
      exact (hbd hbd').elim
    · have hbc : b=c := by
        calc
          b = (a+b+v)-a-v := by abel
          _ = (c+d+u)-a-v := by rw [ht]
          _ = c := by rw [←hUa, ←hVd]; abel
      left
      refine ⟨b,hb,?_,?_⟩
      · rw [←hx', ←hUa, ←hbc]
      · rw [←hz', ←hVd]
    · exact (huv hVu.symm).elim
  · rcases hV with hVc | hVd | hVu
    · have had : a=d := by
        calc
          a = (a+b+v)-b-v := by abel
          _ = (c+d+u)-b-v := by rw [ht]
          _ = d := by rw [←hUb, ←hVc]; abel
      right
      refine ⟨a,ha,?_,?_⟩
      · rw [←hx', ←hVc]
      · rw [←hz', ←hUb, ←had]
    · have hac' : a=c := by
        calc
          a = (a+b+v)-b-v := by abel
          _ = (c+d+u)-b-v := by rw [ht]
          _ = c := by rw [←hUb, ←hVd]; abel
      exact (hac hac').elim
    · exact (huv hVu.symm).elim
  · exact (huv hUv).elim

/-- On a nonzero difference the chain classification implies the same 2k cap. -/
theorem difference_card_le_twice {A : Finset G} (hA : IsB3 A)
    {u v : G} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    (diffReps A (u-v)).card ≤ 2*A.card := by
  let S := A.image (fun t => (u-t,t-v))
  let T := A.image (fun t => (t-v,u-t))
  have hsub : diffReps A (u-v) ⊆ S ∪ T := by
    intro p hp
    rcases p with ⟨x,z⟩
    rcases mem_diffReps.mp hp with ⟨hx,hz,hs⟩
    rcases difference_chain hA hu hv huv hx hz hs with h | h
    · rcases h with ⟨t,ht,rfl,rfl⟩
      exact Finset.mem_union_left T (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
    · rcases h with ⟨t,ht,rfl,rfl⟩
      exact Finset.mem_union_right S (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
  calc
    (diffReps A (u-v)).card ≤ (S ∪ T).card := Finset.card_le_card hsub
    _ ≤ S.card+T.card := Finset.card_union_le S T
    _ ≤ A.card+A.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2*A.card := by omega

/-- Every nonzero four-difference convolution fiber has size at most 2k. -/
theorem nonzero_card_le_twice {A : Finset G} {y : G} (hA : IsB3 A) (hy : y ≠ 0) :
    (diffReps A y).card ≤ 2*A.card := by
  by_cases h : ∃ u ∈ A, ∃ v ∈ A, y = u-v
  · rcases h with ⟨u,hu,v,hv,heq⟩
    have huv : u ≠ v := by
      intro h'
      apply hy
      rw [heq,h',sub_self]
    rw [heq]
    exact difference_card_le_twice hA hu hv huv
  · apply nondifference_card_le_twice hA
    intro u hu v hv heq
    exact h ⟨u,hu,v,hv,heq⟩

theorem differences_neg_mem {A : Finset G} {x : G} (hx : x ∈ differences A) :
    -x ∈ differences A := by
  rcases mem_differences.mp hx with ⟨a,ha,b,hb,hab,hx'⟩
  apply mem_differences.mpr
  refine ⟨b,hb,a,ha,hab.symm,?_⟩
  rw [←hx']
  abel

/-- At zero, the representations are exactly (x,-x) for x in the difference set. -/
theorem zero_reps_eq (A : Finset G) :
    diffReps A 0 = (differences A).image (fun x => (x,-x)) := by
  ext p
  rcases p with ⟨x,z⟩
  constructor
  · intro hp
    rcases mem_diffReps.mp hp with ⟨hx,hz,hs⟩
    have hz' : z = -x := by
      calc
        z = (x+z)-x := by abel
        _ = 0-x := by rw [hs]
        _ = -x := by simp
    apply Finset.mem_image.mpr
    exact ⟨x,hx,Prod.ext rfl hz'.symm⟩
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨t,ht,heq⟩
    have hx : t=x := congrArg Prod.fst heq
    have hz : -t=z := congrArg Prod.snd heq
    subst x
    subst z
    exact mem_diffReps.mpr ⟨ht,differences_neg_mem ht,add_neg_cancel t⟩

theorem zero_card (A : Finset G) : (diffReps A 0).card = (differences A).card := by
  rw [zero_reps_eq]
  apply Finset.card_image_of_injOn
  intro x _ y _ hxy
  exact congrArg Prod.fst hxy

theorem zero_card_of_b3 {A : Finset G} (hA : IsB3 A) :
    (diffReps A 0).card = A.card*(A.card-1) := by
  rw [zero_card, differences_card hA]

#print axioms diffReps_subset_quad_image
#print axioms difference_chain
#print axioms nonzero_card_le_twice
#print axioms zero_card_of_b3
end IndependentUpperConvolution
