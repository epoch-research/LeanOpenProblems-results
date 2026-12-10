import Submission.RankField27

/-! Borel connectedness of retained hot sites under genuine coordinate equality. Reanchoring
is exact even at exceptional worlds because the full ordered field construction is total. -/
namespace Erdos101.RowReach27
open MeasureTheory Set PrimaryMarks27 StationaryLimit27 RankField27 MvPolynomial Relation
noncomputable section

private theorem measurable_chain {V Ω : Type*} [MeasurableSpace Ω]
    (edge : Ω → V → V → Prop) (hm : ∀ g h, MeasurableSet {w | edge w g h}) :
    ∀ l : List V, MeasurableSet {w | l.IsChain (edge w)}
  | [] => by simp
  | [_] => by simp
  | a :: b :: xs => by
    simp only [List.isChain_cons_cons]
    exact (hm a b).inter (measurable_chain edge hm (b::xs))

/-- For a countable set of sites, existence of an actual finite path is a Borel condition. -/
theorem measurable_reflTransGen {V Ω : Type*} [Countable V] [MeasurableSpace Ω]
    (edge : Ω → V → V → Prop) (hm : ∀ g h, MeasurableSet {w | edge w g h}) (a b : V) :
    MeasurableSet {w | ReflTransGen (edge w) a b} := by
  have eq : {w | ReflTransGen (edge w) a b} = ⋃ l : List V,
      {w | (a::l).IsChain (edge w) ∧ (a::l).getLast (List.cons_ne_nil _ _) = b} := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨List.exists_isChain_cons_of_relationReflTransGen, fun ⟨l,hh,he⟩ =>
      List.relationReflTransGen_of_exists_isChain_cons l hh he⟩
  rw [eq]
  exact MeasurableSet.iUnion fun l => (measurable_chain edge hm (a::l)).inter (MeasurableSet.const _)

variable {A K : Type*}
variable (ax : Fin 4 → Fin 2 → K) (Q : Set (Space A K))

def point (ω : Space A K) (z : Rank) (i : Fin 4) : F ω × F ω :=
  (coords ω (z,ax i 0),coords ω (z,ax i 1))

def active (ω : Space A K) (z : Rank) := shift z ω ∈ Q
def edge (ω : Space A K) (x y : Rank) := active Q ω x ∧ active Q ω y ∧ ∃ i, point ax ω x i = point ax ω y i
def reach (ω : Space A K) := ReflTransGen (edge ax Q ω)

lemma active_move (g z : Rank) (ω : Space A K) : active Q (shift g ω) z ↔ active Q ω (g+z) := by
  have : shift z (shift g ω) = shift (g+z) ω := by funext j; simp [shift,add_assoc]
  simp only [active,this]

lemma point_move (g x y : Rank) (i j : Fin 4) (ω : Space A K) :
    point ax (shift g ω) x i = point ax (shift g ω) y j ↔ point ax ω (g+x) i = point ax ω (g+y) j := by
  have h k l : coords (shift g ω) (x,k) = coords (shift g ω) (y,l) ↔
      coords ω (g+x,k) = coords ω (g+y,l) := by
    rw [← (relabel g ω).injective.eq_iff, relabel_coords,relabel_coords]
    rfl
  simp only [point,Prod.mk.injEq,h]

lemma edge_move (g x y : Rank) (ω : Space A K) :
    edge ax Q (shift g ω) x y ↔ edge ax Q ω (g+x) (g+y) := by simp only [edge,active_move,point_move]

lemma reach_move (g x y : Rank) (ω : Space A K) :
    reach ax Q (shift g ω) x y ↔ reach ax Q ω (g+x) (g+y) := by
  constructor
  · exact ReflTransGen.lift (g+·) (fun a b => (edge_move ax Q g a b ω).mp) x y
  · intro h
    have he (a b : Rank) (hh : edge ax Q ω a b) : edge ax Q (shift g ω) (-g+a) (-g+b) :=
      (edge_move ax Q g _ _ ω).2 (by simpa using hh)
    have hh : reach ax Q (shift g ω) (-g+(g+x)) (-g+(g+y)) :=
      ReflTransGen.lift (fun j : Rank => -g+j) he _ _ h
    simpa only [neg_add_cancel_left] using hh

lemma reach_symm (ω : Space A K) {x y : Rank} (hh : reach ax Q ω x y) : reach ax Q ω y x := by
  induction hh with
  | refl => exact .refl
  | tail _ hb ih =>
    obtain ⟨h1,h2,i,hh⟩ := hb
    exact ih.head ⟨h2,h1,i,hh.symm⟩

lemma active_of_reach (ω : Space A K) {x y : Rank} (h : active Q ω x) (hh : reach ax Q ω x y) : active Q ω y := by
  cases hh with
  | refl => exact h
  | tail _ hb => exact hb.2.1

section Meas
variable [MeasurableSpace A] [Countable K]
omit [Countable K] in
lemma active_meas (hQ : MeasurableSet Q) (z : Rank) : MeasurableSet {w | active Q w z} :=
  (measurable_pi_lambda _ (fun j : Rank => measurable_pi_apply (z+j))) hQ

lemma same_meas (x y : Rank) (i j : Fin 4) : MeasurableSet {w : Space A K | point ax w x i = point ax w y j} := by
  simp only [point,Prod.mk.injEq]
  apply MeasurableSet.inter
  · exact (family (A:=A) (K:=K)).eq (coords_section _) (coords_section _)
  · exact (family (A:=A) (K:=K)).eq (coords_section _) (coords_section _)

lemma edge_meas (hQ : MeasurableSet Q) (x y : Rank) : MeasurableSet {w | edge ax Q w x y} := by
  apply (active_meas Q hQ x).inter
  apply (active_meas Q hQ y).inter
  change MeasurableSet {w | ∃ i, point ax w x i = point ax w y i}
  simp only [ofPred_exists]; exact MeasurableSet.iUnion fun i => same_meas ax x y i i

lemma reach_meas (hQ : MeasurableSet Q) (x y : Rank) : MeasurableSet {w | reach ax Q w x y} :=
  measurable_reflTransGen (edge ax Q) (edge_meas ax Q hQ) x y
end Meas
end
end Erdos101.RowReach27
#print axioms Erdos101.RowReach27.reach_move
#print axioms Erdos101.RowReach27.reach_meas
