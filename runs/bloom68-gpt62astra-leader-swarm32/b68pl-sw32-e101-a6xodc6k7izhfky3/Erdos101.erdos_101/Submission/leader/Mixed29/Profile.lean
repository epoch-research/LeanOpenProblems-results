import Submission.Mixed29.Rank
import Submission.UChart2

/-! The two-rank/three-minor valuation records feed an actual common sequence of plane drawings. -/
noncomputable section
namespace Erdos101.Mixed29
open Matrix Function UChart ProfileTransfer Filter
open scoped Topology
variable {V E K I : Type*} [Field K]
variable {S : Finset E} {p : Fin 4 → E → V} {q : V → I → K}

private lemma both_bits {h : Fin 4 → Bool} (hm : ∃ i j, h i ≠ h j) :
    ∃ i j, h i = true ∧ h j = false := by
  rcases hm with ⟨i,j,hm⟩
  cases hi : h i <;> cases hj : h j <;> first | exact ⟨j,i,hj,hi⟩ | exact ⟨i,j,hi,hj⟩ | exact (hm (hi.trans hj.symm)).elim

/-- All assertions on the source integral matrix are literally the normalized
rank profile in `IntegralWeb26.tag_data`. The plane limit is the actual `UChart.PlaneLimit`.
None of its sample or limit masks is assumed transverse apart from the residue horizon. -/
def of_plane {A B D : Type*} [CommRing A] [CommRing B] [IsDomain B]
    (W : Trace S p q) (hit : V → Bool) (π : A →+* B) (M : V × D → A) (h : D)
    (hmask : ∀ i, π (M (i,h)) = 0 ↔ hit i = true)
    (h2 : ∀ i j : V, (∀ a b : D, M (i,a)*M (j,b) = M (i,b)*M (j,a)) ↔
      ¬LinearIndependent K ![q i,q j])
    (h3 : ∀ x : Fin 3 → V, (∀ c : Fin 3 → D, (Matrix.of (fun i j => M (x i, c j))).det = 0) ↔
      ¬ LinearIndependent K (q ∘ x)) (X : UChart.PlaneLimit M (π ∘ M) h) : Profile q hit S p where
  sample := X.Q
  xlim i := (X.L i).1
  tends i := (continuous_fst.tendsto _).comp ((tendsto_pi_nhds.mp X.tends) i)
  xsep n i j hn := fun he => ((h2 i j).1 ((X.sample_abscissa n i j).1 he)) hn
  key n i j := UChart.join (X.Q n i) (X.Q n j)
  exactLine n i j hn k := by
    have hc : q ∘ ![i,j,k] = ![q i,q j,q k] := funext fun w => by fin_cases w <;> rfl
    exact (X.exact_line n i j (fun he => (h2 i j).1 he hn) k).trans
      ((h3 ![i,j,k]).trans (by rw [hc]; rfl))
  binary e he hm := by
    classical
    let r := fun i => p i e
    obtain ⟨a,b,ha,hb⟩ := both_bits (h := fun i => hit (r i)) hm
    have flat : FlatTriple (π ∘ M) r := UChart.flat_map π M r fun j => (h3 (r ∘ j)).2 (W.flat he j)
    have ha' : (π ∘ M) (r a,h) = 0 := (hmask _).2 ha
    have hb' : (π ∘ M) (r b,h) ≠ 0 := fun h => by simpa [hb] using (hmask _).1 h
    obtain ⟨hsep,hh⟩ := X.mixed r flat ha' hb'
    have hx (i : Fin 4) : (X.L (r i)).1 = if hit (r i) = true then (X.L (r a)).1 else (X.L (r b)).1 := by
      have hi := congrArg Prod.fst (hh i)
      by_cases hy : hit (r i) = true
      · simpa [hy, (show π (M (r i,h)) = 0 from (hmask _).2 hy)] using hi
      · simpa [hy, (show π (M (r i,h)) ≠ 0 from mt (hmask _).1 hy)] using hi
    intro i j
    change (X.L (r i)).1 = (X.L (r j)).1 ↔ _
    rw [hx i,hx j]
    change _ ↔ hit (r i) = hit (r j)
    cases hi : hit (r i) <;> cases hj : hit (r j) <;> simp [hsep,hsep.symm]

end Erdos101.Mixed29
#print axioms Erdos101.Mixed29.of_plane
