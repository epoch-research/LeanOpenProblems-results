import Submission.Paths.ToCover
import Submission.Paths.TriTrim
import Submission.Paths.FromPerm

/-! Use incidence balance and a local successor permutation to obtain short path families. -/
namespace Erdos184
open SimpleGraph Finset
universe u

open scoped Classical in
/-- The path covering step uses a parity correction and an ordered bipartite transition lemma.
The increasing order is used on the low copies of vertices and its opposite on the high copies;
a turn away from a break places the next vertex strictly between the previous two. -/
theorem exists_pathCover_of_transitions {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (parity : ∀ H : SimpleGraph (V ⊕ V), ∃ F : SimpleGraph (V ⊕ V),
      F ≤ H ∧ F.edgeFinset.card ≤ Fintype.card (V ⊕ V) ∧ ∀ v, Even ((H \ F).degree v))
    (loc : ∀ {E A B : Type u} [Fintype E] [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
       (a : E → A) (b : E → B), Function.Injective (fun i ↦ (a i,b i)) →
       (∀ x, Even (univ.filter fun e ↦ a e = x).card) →
       (∀ y, Even (univ.filter fun e ↦ b e = y).card) →
       ∃ (R : E → Bool) (p : Equiv.Perm E), (∀ e, R (p e) = !R e) ∧
       (∀ e, if R e then b (p e) = b e else a (p e) = a e) ∧
       (∀ v, (univ.filter fun e ↦ R e = false ∧ a e = v ∧ b (p e) < b e).card ≤ 1) ∧
       (∀ v, (univ.filter fun e ↦ R e = true ∧ b e = v ∧ a (p e) < a e).card ≤ 1)) :
    Nonempty (PackedPaths G) := by
  classical
  let : LinearOrder V := (Fintype.equivFin V).linearOrder
  obtain ⟨E, iE, a, b, hlt, hadj, hinj, hmiss, haev, hbev⟩ := Tri.packedData_of_parity G parity
  let : Fintype E := iE
  let bd : E → Vᵒᵈ := b
  have hinjd : Function.Injective (fun i ↦ (a i,bd i)) := hinj
  obtain ⟨R,p,flip,stay,hA,hB⟩ := @loc E V Vᵒᵈ iE _ _ (inferInstanceAs (LinearOrder V)) (OrderDual.instLinearOrder V) a bd hinjd haev hbev
  obtain ⟨T⟩ := NestedTurns.of_p G a b hlt hadj hinj hmiss R p flip stay hA hB
  exact T.cover
end Erdos184
