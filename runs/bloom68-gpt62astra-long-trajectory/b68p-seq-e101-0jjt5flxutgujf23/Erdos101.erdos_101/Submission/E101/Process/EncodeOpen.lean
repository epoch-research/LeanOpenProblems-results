import Submission.E101.Process.EncodeWitness

/-! # Openness of the distinct-name tests

The strip is **open**, while name and occupancy tests involve only discrete
coordinates. Thus superlevel events for the count are open, even though the
real-valued count in a finite flag window need not be continuous.
-/
namespace E101.Process
open Finset Filter Topology
open scoped Classical

private theorem isOpen_liveBit (p : Cell) : IsOpen {x : Code | x.live p = true} := by
  have hc : Continuous (fun x : Code => x.live p) := by unfold Code.live; fun_prop
  exact hc.isOpen_preimage {true} (isOpen_discrete _)

private theorem isOpen_negativeBit (i j : Flag) : IsOpen {x : Code | x.same i j = false} := by
  have hc : Continuous (fun x : Code => x.same i j) := by unfold Code.same; fun_prop
  exact hc.isOpen_preimage {false} (isOpen_discrete _)

private theorem isOpen_abs_off_lt (i : Flag) (M : ℝ) : IsOpen {x : Code | |x.off i| < M} := by
  have hc : Continuous (fun x : Code => x.off i) := by unfold Code.off Code.pos Code.vel Code.loc; fun_prop
  exact isOpen_lt hc.abs continuous_const

theorem isOpen_finsetWitness (M : ℝ) (A : Finset Flag) : IsOpen {x : Code | FinsetWitness x M A} := by
  refine isOpen_iff_eventually.2 fun x hx => ?_
  have used : ∀ᶠ y : Code in 𝓝 x, ∀ i ∈ A, y.live i.1 = true ∧ |y.off i| < M :=
    (eventually_all_finset A).2 fun i hi =>
      ((isOpen_liveBit i.1).inter (isOpen_abs_off_lt i M)).mem_nhds (hx.1 i hi)
  have neg : ∀ᶠ y : Code in 𝓝 x, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → y.same i j = false := by
    apply (eventually_all_finset A).2; intro i hi
    apply (eventually_all_finset A).2; intro j hj
    by_cases e : i = j
    · exact .of_forall fun _ ne => (ne e).elim
    · have bit : ∀ᶠ y : Code in 𝓝 x, y.same i j = false := (isOpen_negativeBit i j).mem_nhds (hx.2 hi hj e)
      exact bit.mono fun _ ny _ => ny
  filter_upwards [used,neg] with y u n
  exact ⟨u,fun i hi j hj ne => n i hi j hj ne⟩

theorem isOpen_listWitness (M : ℝ) (l : List Flag) : IsOpen {x : Code | ListWitness x M l} :=
  isOpen_const.inter (isOpen_finsetWitness M l.toFinset)

theorem isOpen_hasListWitness (M : ℝ) (n : ℕ) : IsOpen {x : Code | HasListWitness x M n} := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨l,len,w⟩
  exact ⟨_,fun _ h => ⟨l,len,h⟩,isOpen_listWitness M l,w⟩

theorem isOpen_le_distinct (M : ℝ) (F : Finset Flag) (n : ℕ) :
    IsOpen {x : Code | n ≤ distinct x M F} := by
  refine isOpen_iff_forall_mem_open.2 fun x h => ?_
  obtain ⟨A,sub,w,size⟩ := (le_distinct_iff x M F n).1 h
  exact ⟨_,fun y wy => (le_distinct_iff y M F n).2 ⟨A,sub,wy,size⟩, isOpen_finsetWitness M A, w⟩

theorem lowerSemicontinuous_distinct (M : ℝ) (F : Finset Flag) :
    LowerSemicontinuous fun x => distinct x M F := by
  apply lowerSemicontinuous_iff_isOpen_preimage.2
  intro n; exact isOpen_le_distinct M F (n+1)

theorem lowerSemicontinuous_real_distinct (M : ℝ) (F : Finset Flag) :
    LowerSemicontinuous fun x => (distinct x M F : ℝ) :=
  (continuous_of_discreteTopology : Continuous (Nat.cast : ℕ → ℝ)).comp_lowerSemicontinuous
    (lowerSemicontinuous_distinct M F) Nat.mono_cast

end E101.Process
