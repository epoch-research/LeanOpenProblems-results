import Submission.Blocks
import Submission.Incidence

/-! # Extracting a bounded point chart from rooted blocks in a function graph -/

namespace Erdos571.LBGraph
open Finset Fintype SimpleGraph Function

variable {K : Type} {a s : ℕ}

/-- The indexing agrees definitionally with `LB.input`. -/
abbrev vecInput (x y : Fin (a+s) → K) : Fin (a+s+s) → K :=
  Fin.append x (fun j : Fin s => y (Fin.natAdd a j))

/-- Permitting arbitrary functions here lets the chart lemmas avoid all algebra hypotheses. -/
abbrev rel (g : (Fin (a+s+s) → K) → (Fin a → K)) (x y : Fin (a+s) → K) : Prop :=
  ∀ j : Fin a, y (Fin.castAdd s j) = g (vecInput x y) j

abbrev host (g : (Fin (a+s+s) → K) → (Fin a → K)) := incidenceGraph (rel g)

/-- An input determines the oriented edge since it already contains the whole first point
and the tail of the second point. -/
theorem edge_of_input_eq {g : (Fin (a+s+s) → K) → (Fin a → K)}
    {x y x' y' : Fin (a+s) → K} (h : rel g x y) (h' : rel g x' y')
    (he : vecInput x y = vecInput x' y') : x = x' ∧ y = y' := by
  constructor
  · funext i; simpa [vecInput] using congrFun he (Fin.castAdd s i)
  · funext i; cases i using Fin.addCases with
    | left j => rw [h j,h' j,he]
    | right j => simpa [vecInput] using congrFun he (Fin.natAdd (a+s) j)

/-- Exact number of edges in the algebraic input graph. -/
lemma card_edges [Fintype K] [DecidableEq K] (g : (Fin (a+s+s) → K) → (Fin a → K)) :
    #(host g).edgeFinset = (Fintype.card K)^(a+s+s) := by
  classical
  rw [incidenceGraph.card_edges]
  let e : {p : (Fin (a+s) → K) × (Fin (a+s) → K) // rel g p.1 p.2} ≃
      (Fin (a+s) → K) × (Fin s → K) :=
    { toFun := fun p => (p.val.1,fun i => p.val.2 (Fin.natAdd a i))
      invFun := fun p => ⟨(p.1,Fin.append (g (Fin.append p.1 p.2)) p.2),by
        intro j; simp [vecInput]⟩
      left_inv := by
        rintro ⟨⟨x,y⟩,hp⟩
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rfl
        funext i; cases i using Fin.addCases with
        | left j => simpa using (hp j).symm
        | right j => simp
      right_inv := by intro p; simp }
  rw [Fintype.card_congr e, Fintype.card_prod]
  simp [pow_add]

section Chart
variable {B A C L J I E : Type} {g : (Fin (a+s+s) → K) → (Fin a → K)}

abbrev val : ((Fin (a+s) → K) ⊕ (Fin (a+s) → K)) → (Fin (a+s) → K) := Sum.elim id id

/-- Relabel the selected petals. -/
abbrev restrictSite (i : J → L) : A ⊕ (J × B) → A ⊕ (L × B) := Sum.map id (Prod.map i id)

/-- Coordinate assignment presented to `LB.compression`. -/
def pointMap (D : Blocks (host g) L A B C) (i : J → L) (x : A ⊕ (J × B)) : Fin (a+s) → K :=
  val (D.label (restrictSite i x))

@[simp] lemma pointMap_pet (D : Blocks (host g) L A B C) (i : J → L) (t : J) (b : B) :
    pointMap D i (.inr (t,b)) = val (D.label (.inr (i t,b))) := rfl

private lemma compatSite (i : J → L) (t : J) (v : A ⊕ B) :
    (restrictSite i (site t v)) = site (i t) v := by cases v <;> rfl

/-- From any selected petals and any list of distinct edges of these petals obtain row/column
indices satisfying all equations with distinct inputs. -/
theorem chart (D : Blocks (host g) L A B C) (i : J ↪ L) (e : E ↪ J × C) :
    let Y := pointMap D i
    ∃ rows cols : E → A ⊕ (J × B),
      (∀ k, rel g (Y (rows k)) (Y (cols k))) ∧
      Injective (fun k => vecInput (Y (rows k)) (Y (cols k))) := by
  let F := fun x : A ⊕ (J × B) => D.label (restrictSite i x)
  let y := pointMap D i
  let u := fun k : E => site (e k).1 (D.u (i (e k).1) (e k).2)
  let v := fun k : E => site (e k).1 (D.v (i (e k).1) (e k).2)
  have hf (k : E) : (host g).Adj (F (u k)) (F (v k)) := by
    simp only [F,u,v,compatSite]; exact D.adj _ _
  have he (k : E) : ∃ row col : A ⊕ (J × B),
      rel g (y row) (y col) ∧
      s(Sum.inl (y row),Sum.inr (y col)) = s(F (u k),F (v k)) := by
    have hh := hf k
    rcases ha : F (u k) with x|x <;> rcases hb : F (v k) with z|z
    · simp_all
    · refine ⟨u k,v k,?_,?_⟩
      all_goals change _ at ha hb; simp only [ha,hb] at hh ⊢
      · change rel g (val (F (u k))) (val (F (v k))); simpa [ha,hb] using hh
      · change s(Sum.inl (val (F (u k))),Sum.inr (val (F (v k)))) = s(Sum.inl x,Sum.inr z); rw [ha,hb]; rfl
    · refine ⟨v k,u k,?_,?_⟩
      · change rel g (val (F (v k))) (val (F (u k)))
        rw [ha,hb] at hh ⊢; exact hh
      · change s(Sum.inl (val (F (v k))),Sum.inr (val (F (u k)))) = s(Sum.inr x,Sum.inl z)
        rw [ha,hb]; exact Sym2.eq_swap
    · simp_all
  choose rows cols hrel hpair using he
  refine ⟨rows,cols,hrel,?_⟩
  intro k k' hkk
  obtain ⟨hR,hC⟩ := edge_of_input_eq (hrel k) (hrel k') hkk
  have hpair' : s(F (u k),F (v k)) = s(F (u k'),F (v k')) := by
    rw [← hpair,← hpair,hR,hC]
  simp only [F,u,v,compatSite] at hpair'
  have hit := @D.edge_inj (i (e k).1,(e k).2) (i (e k').1,(e k').2) hpair'
  apply e.injective
  exact Prod.ext (i.injective (congrArg Prod.fst hit)) (show (e k).2 = (e k').2 by exact congrArg (Prod.snd : L × C → C) hit)

end Chart
end Erdos571.LBGraph
