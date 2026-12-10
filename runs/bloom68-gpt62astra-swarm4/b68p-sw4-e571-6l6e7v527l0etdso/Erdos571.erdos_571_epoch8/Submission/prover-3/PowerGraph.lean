import FormalConjecturesUtil

/-! Graph powers with a common root set, and graphs defined by vector-valued functions. -/

open SimpleGraph Function

namespace Erdos571
namespace Lower

noncomputable section

abbrev PowerV (R U J : Type) := R ⊕ (J × U)

def tag {R U J : Type} (j : J) : R ⊕ U ↪ PowerV R U J where
  toFun := Sum.map id (Prod.mk j)
  inj' := Sum.map_injective.mpr ⟨injective_id, fun _ _ h => congrArg Prod.snd h⟩

def power {R U : Type} (H : SimpleGraph (R ⊕ U)) (J : Type) :
    SimpleGraph (PowerV R U J) := ⨆ j : J, H.map (tag j)

lemma power_adj_iff {R U : Type} (H : SimpleGraph (R ⊕ U)) (J : Type)
    {v w : PowerV R U J} : (power H J).Adj v w ↔
      ∃ (j : J), ∃ x y, H.Adj x y ∧ tag j x = v ∧ tag j y = w := by
  simp [power, iSup_adj, SimpleGraph.map_adj]

lemma tag_adj {R U J : Type} {H : SimpleGraph (R ⊕ U)} {x y} (h : H.Adj x y) (j : J) :
    (power H J).Adj (tag j x) (tag j y) := (power_adj_iff _ _).mpr ⟨_,_,_,h,rfl,rfl⟩

abbrev Cds (A C : Type) := A ⊕ C
abbrev Pts (A C : Type) := Cds A C ⊕ C
abbrev HV (A C K : Type) := Bool × (Cds A C → K)

def site {A C K : Type} (x y : HV A C K) : Pts A C → K :=
  Sum.elim x.2 (fun i => y.2 (.inr i))

def oriented {A C K : Type} (f : (Pts A C → K) → A → K) (x y : HV A C K) : Prop :=
  x.1 = false ∧ y.1 = true ∧ ∀ i, f (site x y) i = y.2 (.inl i)

def graphOf {A C K : Type} (f : (Pts A C → K) → A → K) : SimpleGraph (HV A C K) where
  Adj x y := oriented f x y ∨ oriented f y x
  symm.symm _ _ := Or.symm
  loopless.irrefl x := by rintro (h|h) <;> exact Bool.noConfusion (h.1.symm.trans h.2.1)

def leftPt {A C K : Type} (s : Pts A C → K) : HV A C K :=
  (false, fun i => s (.inl i))

def rightPt {A C K : Type} (f : (Pts A C → K) → A → K) (s : Pts A C → K) : HV A C K :=
  (true, Sum.elim (f s) (fun i => s (.inr i)))

@[simp] lemma site_pts {A C K : Type} (f : (Pts A C → K) → A → K) (s : Pts A C → K) :
    site (leftPt s) (rightPt f s) = s := by ext i; cases i <;> rfl

lemma oriented_pts {A C K : Type} (f : (Pts A C → K) → A → K) (s : Pts A C → K) :
    oriented f (leftPt s) (rightPt f s) :=
  ⟨rfl, rfl, fun i => by rw [site_pts]; rfl⟩

lemma reconstruct {A C K : Type} {f : (Pts A C → K) → A → K} {x y : HV A C K}
    (h : oriented f x y) : leftPt (site x y) = x ∧ rightPt f (site x y) = y := by
  constructor
  · exact Prod.ext h.1.symm rfl
  · apply Prod.ext h.2.1.symm; funext i; cases i with
    | inl a => exact h.2.2 a
    | inr _ => rfl

open scoped Classical in
lemma card_graphOf_edges {A C K : Type} [Fintype A] [Fintype C] [Fintype K]
    (f : (Pts A C → K) → A → K) :
    Fintype.card K ^ (Fintype.card A + Fintype.card C + Fintype.card C) ≤
    (graphOf f).edgeFinset.card := by
  classical
  let e (s : Pts A C → K) : (graphOf f).edgeFinset :=
    ⟨s(leftPt s, rightPt f s), (graphOf f).mem_edgeFinset.mpr (Or.inl (oriented_pts _ _))⟩
  have he : Injective e := by
    intro u v hv
    have hh : s(leftPt u, rightPt f u) = s(leftPt v, rightPt f v) := congrArg Subtype.val hv
    rcases Sym2.eq_iff.mp hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simpa using congrArg₂ site h1 h2
    · exact Bool.noConfusion (congrArg Prod.fst h1)
  simpa only [Pts, Cds, Fintype.card_coe, Fintype.card_fun, Fintype.card_sum] using Fintype.card_le_of_injective _ he

open scoped Classical in
lemma card_HV {A C K : Type} [Fintype A] [Fintype C] [Fintype K] :
    Fintype.card (HV A C K) = 2 * Fintype.card K ^ (Fintype.card A + Fintype.card C) := by
  simp [HV, Cds]

/-- Redundant monomials encoded by words, so interpolation requires no degree bookkeeping. -/
def wordEval {A C L K : Type} [Fintype A] [Fintype C] [Fintype L] [DecidableEq L]
    [CommSemiring K] (c : A × (L → Option (Pts A C)) → K) (x : Pts A C → K) (i : A) : K :=
  ∑ w, c (i, w) * ∏ j : L, (w j).elim 1 x

lemma map_wordEval {A C L K K' : Type} [Fintype A] [Fintype C] [Fintype L] [DecidableEq L]
    [CommSemiring K] [CommSemiring K'] (h : K →+* K') (c : A × (L → Option (Pts A C)) → K)
    (x : Pts A C → K) (i : A) : h (wordEval c x i) = wordEval (h ∘ c) (h ∘ x) i := by
  classical
  simp only [wordEval, map_sum, map_mul, map_prod, comp_apply]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  cases w j <;> simp

end
end Lower
end Erdos571
