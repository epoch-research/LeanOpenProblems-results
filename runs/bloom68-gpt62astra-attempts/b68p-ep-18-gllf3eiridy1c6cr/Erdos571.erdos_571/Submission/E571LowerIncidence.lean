import Submission.E571LowerBank
import Submission.E571LowerPolyChart
import Submission.E571LowerSlots

/-! A chart for an oriented list of left/right endpoint slots. Only the number of
slots, not a priori restrictions on how they are used, enters the dimension bound. -/
namespace E571Lower
noncomputable section
open MvPolynomial
variable {V S Y K A F : Type} [Fintype S] [Field K] [CommRing A]
  [Field F] [Algebra K F] {b m h : ℕ}

abbrev WeightCount (m : ℕ) := m*m+1

abbrev IncCoeff (S Y : Type) (b m : ℕ) := BankCoeff (WeightCount m) (Fin b ⊕ S) m Y
abbrev IncTag (V S : Type) (b m : ℕ) := (Fin m → V) × (Fin m → V) × ((Fin b ⊕ S) → Fin (WeightCount m))
/-- A vector at each vertex slot, the unselected coefficient blocks, and two scalars:
`ζ` (at `true`) and the inverse determinant (at `false`). -/
abbrev IncVars (Y : Type) (q : IncTag V S b m) :=
  (V × Fin b) ⊕ (OtherCoeff q.2.2 m Y ⊕ Bool)

def incidenceCoordinates (e : S ⊕ Y ≃ Fin b) (d : Fin h → V) (j : Fin b)
    (q : IncTag V S b m) (w : IncVars Y q → A) : Fin h ⊕ IncCoeff S Y b m → A :=
  let v := fun k i => w (.inl (k,i))
  Sum.elim (fun i => v (d i) j) (solveBlock (w (.inr (.inr true))) q.2.2
    (fun i => rowInput e v (q.1 i) (q.2.1 i)) (fun i => rowTarget e v (q.2.1 i))
    (fun o => w (.inr (.inl o))) (w (.inr (.inr false))))

private theorem specialize_incidence (e : S ⊕ Y ≃ Fin b) (d : Fin h → V) (j : Fin b)
    (q : IncTag V S b m) (w : IncVars Y q → F) (o : Fin h ⊕ IncCoeff S Y b m) :
    aeval w (incidenceCoordinates e d j q (X (R := K)) o) = incidenceCoordinates e d j q w o := by
  cases o with
  | inl i => simp [incidenceCoordinates]
  | inr c =>
    simp only [incidenceCoordinates,Sum.elim_inr,map_solveBlock,aeval_X]
    congr 1
    · funext i k; cases k <;> simp [rowInput]
    · funext i y; simp [rowTarget]
    · funext i; simp

/-- The real incidence data. The equations tie the right output to the input
formed from the left endpoint and the free coordinates of the right endpoint. -/
def InConfiguration (e : S ⊕ Y ≃ Fin b) (d : Fin h → V) (j : Fin b) (z : Fin h → F)
    (ζ : F) (c : IncCoeff S Y b m → F) : Prop :=
  ∃ (v : V → Fin b → F) (L R : Fin m → V),
    (∀ i, v (d i) j = z i) ∧ Function.Injective (fun i => rowInput e v (L i) (R i)) ∧
    ∀ i y, bankVal ζ c (rowInput e v (L i) (R i)) y = rowTarget e v (R i) y

private theorem realize_incidence (ζ : F)
    (hζ : Function.Injective (fun i : Fin (WeightCount m) => ζ ^ (i : ℕ))) (e : S ⊕ Y ≃ Fin b)
    (d : Fin h → V) (j : Fin b) (z : Fin h → F) (c : IncCoeff S Y b m → F)
    (hc : InConfiguration e d j z ζ c) : ∃ (q : IncTag V S b m) (w : IncVars Y q → F),
      ∀ o, aeval (R := K) w (incidenceCoordinates e d j q X o) = Sum.elim z c o := by
  classical
  obtain ⟨v,L,R,hz,hi,ht⟩ := hc
  let x := fun i => rowInput e v (L i) (R i)
  let t := fun i => rowTarget e v (R i)
  obtain ⟨l,hl⟩ := exists_separating ζ hζ (Nat.lt_succ_self _) x hi
  let q : IncTag V S b m := (L,R,l)
  let w : IncVars Y q → F := Sum.elim (fun s => v s.1 s.2)
    (Sum.elim (fun k => c (k.1.1,k.2)) (fun k => if k then ζ else (bankMatrix ζ l x).det⁻¹))
  refine ⟨q,w,?_⟩
  intro o
  rw [specialize_incidence]
  cases o with
  | inl i => exact hz i
  | inr o => exact congrFun (solveBlock_recovers ζ c l x hl t ht) o

open scoped Classical in
private theorem incidenceDim [Fintype V] [Fintype Y]
    (hdim : Fintype.card V * b + 2 < h + m * Fintype.card Y) (q : IncTag V S b m) :
    Fintype.card (IncVars Y q) < h + Fintype.card (IncCoeff S Y b m) := by
  classical
  have hn : 0 < Fintype.card ((Fin b ⊕ S) → Fin (WeightCount m)) := Fintype.card_pos
  have hcut : Fintype.card {k : (Fin b ⊕ S) → Fin (WeightCount m) // k ≠ q.2.2} + 1 =
      Fintype.card ((Fin b ⊕ S) → Fin (WeightCount m)) := by
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_unique]
    omega
  simp only [IncVars,IncCoeff,OtherCoeff,BankCoeff,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  rw [← hcut]
  nlinarith

private abbrev FullTag (V S : Type) (b m h : ℕ) := IncTag V S b m ⊕ Collision h
private def FullVars (Y : Type) : FullTag V S b m h → Type
  | .inl q => IncVars Y q
  | .inr q => CollisionVars q (IncCoeff S Y b m)

open scoped Classical in
private instance [Fintype V] [Fintype Y] (q : FullTag V S b m h) : Fintype (FullVars Y q) :=
  match q with
  | .inl q => inferInstanceAs (Fintype (IncVars Y q))
  | .inr q => inferInstanceAs (Fintype (CollisionVars q (IncCoeff S Y b m)))

private def fullPoly (e : S ⊕ Y ≃ Fin b) (d : Fin h → V) (j : Fin b) (q : FullTag V S b m h) :
    Fin h ⊕ IncCoeff S Y b m → MvPolynomial (FullVars Y q) K := match q with
  | .inl q => incidenceCoordinates e d j q X
  | .inr q => collisionPoly q

/-- Uniform finite-field bound from the disjoint-row charts. For a repeated
scalar use a diagonal chart instead, so the full Cartesian grid is covered. -/
theorem finite_configuration_bound [Fintype V] [Fintype Y]
    (hdim : Fintype.card V * b + 2 < h + m * Fintype.card Y) (e : S ⊕ Y ≃ Fin b)
    (d : Fin h → V) : ∃ N M : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra K F],
      N < Fintype.card F → ∃ c : IncCoeff S Y b m → F, ∀ (ζ : F),
      Function.Injective (fun i : Fin (WeightCount m) => ζ ^ (i : ℕ)) → ∀ B : Finset (Fin b → F),
      (∀ j (x : Fin h → Fin b → F), (∀ i, x i ∈ B) → Function.Injective (fun i => x i j) →
        InConfiguration e d j (fun i => x i j) ζ c) → B.card ≤ M := by
  classical
  have hd (q : FullTag V S b m h) : Fintype.card (FullVars Y q) < h + Fintype.card (IncCoeff S Y b m) := by
    cases q with
    | inl q => exact incidenceDim hdim q
    | inr q => exact collisionDim q
  obtain ⟨N,M,hM⟩ := finite_field_poly (K := K) (fullPoly e d) hd
  refine ⟨N,M,?_⟩
  intro F _ _ _ hF
  obtain ⟨c,hc⟩ := hM F hF
  refine ⟨c,fun ζ hζ B hB => hc B fun j x hx => ?_⟩
  by_cases hi : Function.Injective (fun i => x i j)
  · obtain ⟨q,w,hw⟩ := realize_incidence (K := K) ζ hζ e d j _ c (hB j x hx hi)
    exact ⟨.inl q,w,hw⟩
  · simp only [Function.Injective,not_forall] at hi
    obtain ⟨i,k,he,hne⟩ := hi
    let q : Collision h := ⟨(i,k),hne⟩
    obtain ⟨w,hw⟩ := collisionRealizes (K := K) q (fun i => x i j) c he
    exact ⟨.inr q,w,hw⟩

end
end E571Lower
