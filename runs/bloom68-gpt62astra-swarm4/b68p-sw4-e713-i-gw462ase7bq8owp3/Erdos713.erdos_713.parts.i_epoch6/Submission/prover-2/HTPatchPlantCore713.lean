import Submission.HTPatchPlantPack713

/-! From a large complete rectangle of robust links, plant the colored core.
First select both endpoint sets in a single packing; then pack a two-label
block for each of the `b²` paths. Its middle edge rules out internal conflict. -/
open Finset
open scoped Classical
namespace HTTrain713.Plant

structure CoreData {V : Type*} (b : ℕ) (R C : V → V → Prop) (X Y : Finset V) where
  pt : Core b → V
  sep : Pairwise (fun a z => ¬ C (pt a) (pt z))
  pool : ∀ a, if a.left then pt a ∈ X else pt a ∈ Y
  edge : ∀ ⦃a z⦄, CoreStep a z → R (pt a) (pt z)

private def endpoint {b} : Core b → Prop
  | .l _ | .r _ => True
  | .p _ _ | .w _ _ => False

private def tip {b} : Fin b ⊕ Fin b → Core b := Sum.elim Core.l Core.r

private theorem tip_inj {b} : Function.Injective (tip (b := b)) := by
  rintro (i|i) (j|j) he <;> simp_all [tip]

private def middle {b} : (Fin b × Fin b) × Bool → Core b
  | ((i,j),false) => .w i j
  | ((i,j),true) => .p i j

private theorem middle_inj {b} : Function.Injective (middle (b := b)) := by
  rintro ⟨⟨i,j⟩,d⟩ ⟨⟨k,l⟩,e⟩ he
  cases d <;> cases e <;> simp_all [middle]

theorem plant_core {V : Type*} [Fintype V] {b c t : ℕ} {R C : V → V → Prop}
    {X Y : Finset V} (hsym : ∀ ⦃x y⦄, C x y → C y x) (hdeg : ∀ x, (univ.filter (C x)).card ≤ c)
    (ht : Fintype.card (Core b) * c ≤ t) (hRC : ∀ x y, R x y → ¬ C x y)
    {A B : Finset V} (hA : t < A.card) (hB : t < B.card)
    (hrect : ∀ a ∈ A, ∀ y ∈ B, Link R X Y t a y) : Nonempty (CoreData b R C X Y) := by
  classical
  let ends : Set (Core b) := {x | endpoint x}
  let shore : Fin b ⊕ Fin b → Finset V := Sum.elim (fun _ => A) (fun _ => B)
  obtain ⟨v₀,_⟩ := card_pos.mp (Nat.zero_lt_of_lt hA)
  obtain ⟨f,_,hside,hsep⟩ := pack_points hsym hdeg ht ∅ ends (fun _ => v₀)
    (by simp [SepOn]) tip tip_inj (by simp) (by
      intro z hz
      cases z with
      | l i => exact Or.inr ⟨.inl i,rfl⟩
      | r j => exact Or.inr ⟨.inr j,rfl⟩
      | p _ _ | w _ _ => exact False.elim hz)
    (fun i x => x ∈ shore i) (by
      intro i S hS
      apply exists_mem_notMem_of_card_lt_card
      cases i <;> first | exact hS.trans_lt hA | exact hS.trans_lt hB)
  have link (i j : Fin b) := hrect _ (hside (.inl i)) _ (hside (.inr j))
  let good (k : Fin b × Fin b) (u : Bool → V) :=
    u false ∈ Y ∧ u true ∈ X ∧ R (f (.l k.1)) (u false) ∧ R (u true) (u false) ∧ R (u true) (f (.r k.2))
  obtain ⟨g,keep,hpaths,hsep'⟩ := pack_blocks hsym hdeg ht ends Set.univ f hsep middle middle_inj
    (by rintro ⟨i,j⟩ (_|_) <;> exact id) (by
      intro z _
      cases z with
      | l _ | r _ => exact Or.inl trivial
      | p i j => exact Or.inr ⟨(i,j),true,rfl⟩
      | w i j => exact Or.inr ⟨(i,j),false,rfl⟩)
    good (by
      intro ij S hS
      obtain ⟨v,hv,hnv,w,hw,hnw,ha,he,hz⟩ := (link ij.1 ij.2).2.2 S hS
      refine ⟨fun d => if d then w else v, ⟨hv,hw,ha,he,hz⟩, ?_, ?_⟩
      · rintro (_|_); exact hnv; exact hnw
      · intro d e ne
        cases d <;> cases e
        · exact (ne rfl).elim
        · exact fun h => hRC w v he (hsym h)
        · exact hRC w v he
        · exact (ne rfl).elim)
  have keepL (i : Fin b) : g (.l i) = f (.l i) := keep _ trivial
  have keepR (j : Fin b) : g (.r j) = f (.r j) := keep _ trivial
  have paths (i j : Fin b) : g (.w i j) ∈ Y ∧ g (.p i j) ∈ X ∧
      R (f (.l i)) (g (.w i j)) ∧ R (g (.p i j)) (g (.w i j)) ∧ R (g (.p i j)) (f (.r j)) :=
    hpaths (i,j)
  refine ⟨⟨g, ?_, ?_, ?_⟩⟩
  · intro a z ne; exact hsep' trivial trivial ne
  · intro a
    cases a with
    | l i => change g (.l i) ∈ X; rw [keepL]; exact (link i i).1
    | r j => change g (.r j) ∈ Y; rw [keepR]; exact (link j j).2.1
    | p i j => exact (paths i j).2.1
    | w i j => exact (paths i j).1
  · intro a z e
    cases e with
    | lw i j => rw [keepL]; exact (paths i j).2.2.1
    | pw i j => exact (paths i j).2.2.2.1
    | pr i j => rw [keepR]; exact (paths i j).2.2.2.2

end HTTrain713.Plant
