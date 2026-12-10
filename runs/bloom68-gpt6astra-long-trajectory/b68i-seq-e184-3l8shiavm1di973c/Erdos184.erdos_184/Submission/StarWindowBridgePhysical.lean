import Submission.StarWindowBridge
import Submission.StarWindowBridgeSupport

/-!
# A finite law on actual simple ambient bridge paths

The terminals are distinct and external to an injectively embedded actual
bulk. Both access sets consist of actual ambient neighbors. Positive traces
are mapped, after holding removal and loop erasure, to `G.Path x y`. All
marginals below are under this unconditioned finite pushforward law.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridge
open StarWindowMixing FiniteLaw StarWindowFiniteKernel
variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable (B : SimpleGraph V) [DecidableRel B.Adj]
variable {G : SimpleGraph A} [DecidableRel G.Adj]

section Origins
variable (φ : B →g G) {x y : A} (hinj : Function.Injective φ)
variable (hxext : ∀ v, φ v ≠ x) (hyext : ∀ v, φ v ≠ y) (hxy : x ≠ y)
variable {n : ℕ} (w : Trace V n) (hw : Legal B w)
variable (hx : G.Adj x (φ (w 0))) (hy : G.Adj y (φ (w (Fin.last n))))

include hinj hxext hxy in
lemma left_spoke_origin (u : V)
    (he : s(x, φ u) ∈ (physicalPath B φ w hw hx hy).val.edges) : w 0 = u := by
  rcases physicalPath_edges B φ w hw hx hy he with hs | hs | ⟨j, _, hs⟩
  · rcases Sym2.eq_iff.mp hs with hs | hs
    · exact hinj hs.2.symm
    · exact (hxext _ hs.1.symm).elim
  · rcases Sym2.eq_iff.mp hs with hs | hs
    · exact (hxy hs.1).elim
    · exact (hxext _ hs.1.symm).elim
  · rcases Sym2.eq_iff.mp hs with hs | hs
    · exact (hxext _ hs.1.symm).elim
    · exact (hxext _ hs.1.symm).elim

include hinj hyext hxy in
lemma right_spoke_origin (u : V)
    (he : s(y, φ u) ∈ (physicalPath B φ w hw hx hy).val.edges) : w (Fin.last n) = u := by
  rcases physicalPath_edges B φ w hw hx hy he with hs | hs | ⟨j, _, hs⟩
  · rcases Sym2.eq_iff.mp hs with hs | hs
    · exact (hxy hs.1.symm).elim
    · exact (hyext _ hs.1.symm).elim
  · rcases Sym2.eq_iff.mp hs with hs | hs
    · exact hinj hs.2.symm
    · exact (hyext _ hs.1.symm).elim
  · rcases Sym2.eq_iff.mp hs with hs | hs
    · exact (hyext _ hs.1.symm).elim
    · exact (hyext _ hs.1.symm).elim

include hinj hxext hyext in
/-- An actual path bulk edge must have been traversed in one of its two orientations. -/
lemma bulk_edge_origin (u v : V)
    (he : s(φ u, φ v) ∈ (physicalPath B φ w hw hx hy).val.edges) :
    ∃ j : Fin n, edgeStep u v j w := by
  rcases physicalPath_edges B φ w hw hx hy he with hs | hs | ⟨j, _, hs⟩
  · rcases Sym2.eq_iff.mp hs with hs | hs
    · exact (hxext u hs.1).elim
    · exact (hxext v hs.2).elim
  · rcases Sym2.eq_iff.mp hs with hs | hs
    · exact (hyext u hs.1).elim
    · exact (hyext v hs.2).elim
  · refine ⟨j, ?_⟩
    rcases Sym2.eq_iff.mp hs with hs | hs
    · exact Or.inl ⟨hinj hs.1.symm, hinj hs.2.symm⟩
    · exact Or.inr ⟨hinj hs.2.symm, hinj hs.1.symm⟩

end Origins

/-- Physical request data only: actual spokes, access rows and external endpoints. -/
structure Request (φ : B →g G) (x y : A) where
  leftAccess : Finset V
  rightAccess : Finset V
  left_nonempty : leftAccess.Nonempty
  right_nonempty : rightAccess.Nonempty
  left_adj : ∀ u ∈ leftAccess, G.Adj x (φ u)
  right_adj : ∀ u ∈ rightAccess, G.Adj y (φ u)
  injective : Function.Injective φ
  left_external : ∀ u, φ u ≠ x
  right_external : ∀ u, φ u ≠ y
  distinct : x ≠ y

/-- The entire physical interior set of an actual ambient simple path. -/
def pathInterior {x y : A} (p : G.Path x y) : Finset A :=
  (p.val.support.toFinset.erase x).erase y

namespace Request
variable {B} {φ : B →g G} {x y : A} (R : Request B φ x y)

/-- The endpoint distributions are genuinely uniform on actual access sets. -/
def leftLaw : Distribution V := uniformOn R.leftAccess R.left_nonempty

def rightLaw : Distribution V := uniformOn R.rightAccess R.right_nonempty

def traceLaw (D : MixingData B) : Distribution (Trace V D.length) :=
  law B D R.leftLaw R.rightLaw

lemma trace_left_member (D : MixingData B) (w : PositiveSupport (R.traceLaw D)) :
    w.val 0 ∈ R.leftAccess := by
  have hh := ((law_positive_iff B D R.leftLaw R.rightLaw w.val).mp w.property).1
  exact (uniformOn_pos_iff _ _ _).mp hh

lemma trace_right_member (D : MixingData B) (w : PositiveSupport (R.traceLaw D)) :
    w.val (Fin.last D.length) ∈ R.rightAccess := by
  have hh := ((law_positive_iff B D R.leftLaw R.rightLaw w.val).mp w.property).2.2
  exact (uniformOn_pos_iff _ _ _).mp hh

/-- A supported trace becomes an ACTUAL simple ambient path. -/
def pathFromTrace (D : MixingData B) (w : PositiveSupport (R.traceLaw D)) : G.Path x y :=
  physicalPath B φ w.val (law_legal B D R.leftLaw R.rightLaw w.val w.property)
    (R.left_adj _ (R.trace_left_member D w)) (R.right_adj _ (R.trace_right_member D w))

/-- The physical graph law, not a law on virtual transitions. -/
def pathLaw (D : MixingData B) : Distribution (G.Path x y) :=
  (supportLaw (R.traceLaw D)).map (R.pathFromTrace D)

lemma pathFromTrace_length (D : MixingData B) (w : PositiveSupport (R.traceLaw D)) :
    (R.pathFromTrace D w).val.length ≤ D.length + 2 := physicalPath_length B φ _ _ _ _

lemma pathFromTrace_interior (D : MixingData B) (w : PositiveSupport (R.traceLaw D)) :
    pathInterior (R.pathFromTrace D w) ⊆ Finset.univ.image (fun i : Fin (D.length + 1) => φ (w.val i)) :=
  interiorVertices_subset B φ _ _ _ _

lemma pathFromTrace_interior_card (D : MixingData B) (w : PositiveSupport (R.traceLaw D)) :
    (pathInterior (R.pathFromTrace D w)).card ≤ D.length + 1 := interiorVertices_card B φ _ _ _ _

/-- All supported outcomes have short actual paths and only bulk interiors. -/
theorem pathLaw_supported (D : MixingData B) (p : G.Path x y)
    (hp : 0 < (R.pathLaw D).weight p) :
    p.val.length ≤ D.length + 2 ∧ (pathInterior p).card ≤ D.length + 1 ∧
      ∀ z ∈ pathInterior p, ∃ v : V, φ v = z := by
  obtain ⟨w, rfl, _⟩ := (supportLaw (R.traceLaw D)).map_pos_iff (R.pathFromTrace D) p |>.mp hp
  refine ⟨R.pathFromTrace_length D w, R.pathFromTrace_interior_card D w, ?_⟩
  intro z hz
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (R.pathFromTrace_interior D w hz)
  exact ⟨w.val i, hi⟩

/-- Every physical interior avoids the supplied full taboo, pointwise on support. -/
theorem pathLaw_avoids (D : MixingData B) (W : Finset A) (hW : ∀ v, φ v ∉ W)
    (p : G.Path x y) (hp : 0 < (R.pathLaw D).weight p) : Disjoint (pathInterior p) W := by
  apply Finset.disjoint_left.mpr
  intro z hz hzW
  obtain ⟨v, rfl⟩ := (R.pathLaw_supported D p hp).2.2 z hz
  exact hW v hzW

/-- Each LEFT endpoint spoke has the proved `5/(3 |A_x|)` tariff. -/
theorem left_spoke_bound (D : MixingData B) (u : V) :
    (R.pathLaw D).prob (fun p => s(x, φ u) ∈ p.val.edges) ≤ 5 / (3 * (R.leftAccess.card : ℝ)) := by
  have hc : 0 < (R.leftAccess.card : ℝ) := by exact_mod_cast R.left_nonempty.card_pos
  calc
    _ ≤ (R.traceLaw D).prob (fun w => w 0 = u) := by
      apply mapped_support_prob_le
      intro w he
      exact left_spoke_origin B φ R.injective R.left_external R.distinct _ _ _ _ u he
    _ ≤ _ := start_bound B D R.leftLaw R.rightLaw hc
      (uniform_weight_le R.leftAccess R.left_nonempty) u

/-- Each RIGHT endpoint spoke has the same tariff, with its own access size. -/
theorem right_spoke_bound (D : MixingData B) (u : V) :
    (R.pathLaw D).prob (fun p => s(y, φ u) ∈ p.val.edges) ≤ 5 / (3 * (R.rightAccess.card : ℝ)) := by
  have hc : 0 < (R.rightAccess.card : ℝ) := by exact_mod_cast R.right_nonempty.card_pos
  calc
    _ ≤ (R.traceLaw D).prob (fun w => w (Fin.last D.length) = u) := by
      apply mapped_support_prob_le
      intro w he
      exact right_spoke_origin B φ R.injective R.right_external R.distinct _ _ _ _ u he
    _ ≤ _ := end_bound B D R.leftLaw R.rightLaw hc
      (uniform_weight_le R.rightAccess R.right_nonempty) u

lemma left_spoke_lt (D : MixingData B) (u : V) :
    (R.pathLaw D).prob (fun p => s(x, φ u) ∈ p.val.edges) < 2 / (R.leftAccess.card : ℝ) :=
  (R.left_spoke_bound D u).trans_lt (endpoint_constant_lt (by exact_mod_cast R.left_nonempty.card_pos))

lemma right_spoke_lt (D : MixingData B) (u : V) :
    (R.pathLaw D).prob (fun p => s(y, φ u) ∈ p.val.edges) < 2 / (R.rightAccess.card : ℝ) :=
  (R.right_spoke_bound D u).trans_lt (endpoint_constant_lt (by exact_mod_cast R.right_nonempty.card_pos))

/-- The PHYSICAL graph-law edge inclusion is bounded by raw traversal expectation. -/
theorem inclusion_le_traversals (D : MixingData B) (u v : V) :
    (R.pathLaw D).prob (fun p => s(φ u, φ v) ∈ p.val.edges) ≤
      (R.traceLaw D).expectation (traversals u v) := by
  calc
    _ ≤ (R.traceLaw D).prob (fun w => ∃ j, edgeStep u v j w) := by
      apply mapped_support_prob_le
      intro w he
      exact bulk_edge_origin B φ R.injective R.left_external R.right_external _ _ _ _ u v he
    _ ≤ _ := use_le_traversals B D R.leftLaw R.rightLaw u v

/-- The actual graph-law bulk-edge tariff. -/
theorem bulk_edge_bound (D : MixingData B) {a : ℝ} (ha : 0 < a)
    (hleft : a ≤ (R.leftAccess.card : ℝ)) (hright : a ≤ (R.rightAccess.card : ℝ))
    {u v : V} (huv : B.Adj u v) :
    (R.pathLaw D).prob (fun p => s(φ u, φ v) ∈ p.val.edges) ≤ 2 * (D.length : ℝ) / (a * D.δ) := by
  refine (R.inclusion_le_traversals D u v).trans ?_
  apply traversal_bound B D R.leftLaw R.rightLaw ha ?_ ?_ huv
  · intro z
    exact (uniform_weight_le R.leftAccess R.left_nonempty z).trans (one_div_le_one_div_of_le ha hleft)
  · intro z
    exact (uniform_weight_le R.rightAccess R.right_nonempty z).trans (one_div_le_one_div_of_le ha hright)

/-- The local-cycle owner's `32/d_R(x)` endpoint price follows from actual access. -/
lemma left_reference_tariff (D : MixingData B) {d : ℝ} (hd : 0 < d)
    (haccess : d / 16 ≤ (R.leftAccess.card : ℝ)) (u : V) :
    (R.pathLaw D).prob (fun p => s(x, φ u) ∈ p.val.edges) ≤ 32 / d := by
  refine (R.left_spoke_lt D u).le.trans ?_
  have hc : 0 < (R.leftAccess.card : ℝ) := by exact_mod_cast R.left_nonempty.card_pos
  apply (div_le_div_iff₀ hc hd).mpr
  linarith

lemma right_reference_tariff (D : MixingData B) {d : ℝ} (hd : 0 < d)
    (haccess : d / 16 ≤ (R.rightAccess.card : ℝ)) (u : V) :
    (R.pathLaw D).prob (fun p => s(y, φ u) ∈ p.val.edges) ≤ 32 / d := by
  refine (R.right_spoke_lt D u).le.trans ?_
  have hc : 0 < (R.rightAccess.card : ℝ) := by exact_mod_cast R.right_nonempty.card_pos
  apply (div_le_div_iff₀ hc hd).mpr
  linarith

/-- Useful existential API: every analytic conclusion is proved from `MixingData`.
No oracle for relative mixing, normalization, routing, or marginals is an input. -/
theorem exists_physical_bridge (D : MixingData B) {a : ℝ} (ha : 0 < a)
    (hleft : a ≤ (R.leftAccess.card : ℝ)) (hright : a ≤ (R.rightAccess.card : ℝ)) :
    ∃ L : Distribution (G.Path x y),
      (∀ p, 0 < L.weight p → p.val.length ≤ D.length + 2 ∧
        (pathInterior p).card ≤ D.length + 1 ∧
          ∀ z ∈ pathInterior p, ∃ v : V, φ v = z) ∧
      (∀ u, L.prob (fun p => s(x, φ u) ∈ p.val.edges) ≤ 5 / (3 * (R.leftAccess.card : ℝ))) ∧
      (∀ u, L.prob (fun p => s(y, φ u) ∈ p.val.edges) ≤ 5 / (3 * (R.rightAccess.card : ℝ))) ∧
      (∀ u v, B.Adj u v → L.prob (fun p => s(φ u, φ v) ∈ p.val.edges) ≤
        2 * (D.length : ℝ) / (a * D.δ)) :=
  ⟨R.pathLaw D, R.pathLaw_supported D, R.left_spoke_bound D, R.right_spoke_bound D,
    fun _ _ huv => R.bulk_edge_bound D ha hleft hright huv⟩

end Request
end StarWindowBridge
