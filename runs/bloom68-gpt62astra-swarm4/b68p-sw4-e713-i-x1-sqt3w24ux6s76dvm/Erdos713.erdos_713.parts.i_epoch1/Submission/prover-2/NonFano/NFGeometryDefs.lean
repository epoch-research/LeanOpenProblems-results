import Submission.NonFano.FanoDefs
/-! Coupling data for the frame-count and Latin-chart lemmas. -/
namespace NonFano.Geo
open SimpleGraph Finset
open scoped Classical
variable {V : Type*}
/-- A pair of different labels has exactly one common neighbor. -/
def Uniq (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ∃! c, G.Adj x c ∧ G.Adj y c

noncomputable def cn [Fintype V] (G : SimpleGraph V) (x y : V) : ℕ :=
  ((univ : Finset V).filter fun c => G.Adj x c ∧ G.Adj y c).card

/-- Includes repetitions; counting with weight 1+codegree is needed to re-root frames. -/
noncomputable def badMass [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ x, ∑ y, if Uniq G x y then 0 else cn G x y + 1

/-- Alternative public input defect used in the single-graph reduction. -/
noncomputable def excess [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ x, ∑ y, if x = y then 0 else cn G x y - 1

/-- Fano incidence: the six side lines and the single diagonal line. -/
def fanoRow (l : Fin 7) : Finset (Fin 7) :=
  ![{0,1,4},{2,3,4},{0,2,5},{1,3,5},{0,3,6},{1,2,6},{4,5,6}] l

/-- Side line labels are `0..5`, diagonal line is 6. -/
def Good (G : SimpleGraph V) (p l : Fin 7 → V) : Prop :=
  Function.Injective p ∧ Function.Injective l ∧
  (∀ i j, i ∈ fanoRow j → G.Adj (p i) (l j)) ∧
  (∀ ⦃i j⦄, i ≠ j → Uniq G (p i) (p j)) ∧
  ∀ ⦃i j : Fin 6⦄, i ≠ j → Uniq G (l i.castSucc) (l j.castSucc)

noncomputable def frames [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ.filter fun b : (Fin 7 → V) × (Fin 7 → V) => Good G b.1 b.2).card

lemma uniq_of_cn [Fintype V] {G : SimpleGraph V} {x y : V} :
    Uniq G x y ↔ x ≠ y ∧ cn G x y = 1 := by
  classical
  rw [Uniq, cn, Finset.card_eq_one]
  apply and_congr_right'
  constructor
  · rintro ⟨c,h,u⟩
    refine ⟨c, ?_⟩
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨u z, fun e => e ▸ h⟩
  · rintro ⟨c, h⟩
    have hm (z : V) : G.Adj x z ∧ G.Adj y z ↔ z = c := by
      have e := Finset.ext_iff.mp h z
      simpa using e
    exact ⟨c, (hm c).mpr rfl, fun z hz => (hm z).mp hz⟩

lemma Uniq.eq {G : SimpleGraph V} {x y z z' : V} (h : Uniq G x y)
    (hz : G.Adj x z ∧ G.Adj y z) (hz' : G.Adj x z' ∧ G.Adj y z') : z = z' :=
  h.2.unique hz hz'

lemma Uniq.symm {G : SimpleGraph V} {x y : V} (h : Uniq G x y) : Uniq G y x :=
  ⟨h.1.symm, by simpa [and_comm] using h.2⟩

end NonFano.Geo
