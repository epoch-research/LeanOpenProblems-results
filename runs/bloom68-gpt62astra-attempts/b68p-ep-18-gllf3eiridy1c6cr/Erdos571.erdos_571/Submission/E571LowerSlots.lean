import Submission.E571LowerGraph
import Submission.E571LowerRootPower

/-! Reading disjoint copies as distinct rows of the interpolation system. -/
namespace E571Lower
noncomputable section
open SimpleGraph
variable {R U B S Y F : Type} {h p : ℕ}

abbrev Slots (R U : Type) (h : ℕ) := R ⊕ (Fin h × U)

def slot (i : Fin h) : R ⊕ U → Slots R U h := Sum.map id (Prod.mk i)

def reindexSlots (g : Fin h → Fin p) : Slots R U h → Slots R U p :=
  Sum.map id (Prod.map g id)

theorem reindexSlots_injective {g : Fin h → Fin p} (hg : Function.Injective g) :
    Function.Injective (reindexSlots (R := R) (U := U) g) := by
  rintro (r|⟨i,u⟩) (s|⟨j,v⟩) he <;> simp_all [reindexSlots,hg.eq_iff]

theorem reindex_slot_adj (T : SimpleGraph (R ⊕ U)) (g : Fin h → Fin p) (i : Fin h)
    {u v : R ⊕ U} (he : T.Adj u v) :
    (purePower T p).Adj (reindexSlots g (slot i u)) (reindexSlots g (slot i v)) := by
  cases u <;> cases v <;> exact ⟨he,by trivial⟩

abbrev MapHost (B S Y F : Type) := (B → F) ⊕ ((S → F) × (Y → F))

/-- Read either vertex as one vector, forgetting its side. -/
def vertexPack (e : S ⊕ Y ≃ B) : MapHost B S Y F → B → F
  | .inl x => x
  | .inr (s,t) => (Sum.elim s t) ∘ e.symm

def rowInput {V : Type} (e : S ⊕ Y ≃ B) (v : V → B → F) (l r : V) : B ⊕ S → F :=
  Sum.elim (v l) (fun s => v r (e (.inl s)))

def rowTarget {V : Type} (e : S ⊕ Y ≃ B) (v : V → B → F) (r : V) (y : Y) : F :=
  v r (e (.inr y))

open scoped Classical in
private theorem edge_slot_injective [Fintype R] [Fintype U] (T : SimpleGraph (R ⊕ U))
    (hroot : ∀ r s : R, ¬T.Adj (.inl r) (.inl s)) : Function.Injective
      (fun q : Fin h × ↥T.edgeFinset => Sym2.map (slot q.1) q.2.1) := by
  rintro ⟨i,⟨e,he⟩⟩ ⟨j,⟨e',he'⟩⟩ hij
  change Sym2.map (slot i) e = Sym2.map (slot j) e' at hij
  let forget : Slots R U h → R ⊕ U := Sum.map id Prod.snd
  have hfg (k : Fin h) : forget ∘ slot k = id := by funext v; cases v <;> rfl
  have heq := congrArg (Sym2.map forget) hij
  simp only [Sym2.map_map,hfg,Sym2.map_id',id_eq] at heq
  subst e'
  have hn : ∃ u : U, Sum.inr u ∈ e := by
    clear hij he'
    induction e using Sym2.inductionOn with
    | _ x y =>
      cases x with
      | inr u => exact ⟨u,Sym2.mem_mk_left _ _⟩
      | inl r =>
        cases y with
        | inr u => exact ⟨u,Sym2.mem_mk_right _ _⟩
        | inl s => exact (hroot r s (mem_edgeFinset.mp he)).elim
  obtain ⟨u,hu⟩ := hn
  have hmem : Sum.inr (i,u) ∈ Sym2.map (slot j) e :=
    hij ▸ Sym2.mem_map.mpr ⟨.inr u,hu,rfl⟩
  obtain ⟨v,_,hv⟩ := Sym2.mem_map.mp hmem
  cases v with
  | inl r => cases hv
  | inr v => cases hv; rfl

open scoped Classical in
/-- Given injectively placed vertex slots realizing every edge of every copy, orient
all their edges left to right. The resulting `h*b` graph-map inputs are distinct. -/
theorem disjoint_rows [Fintype R] [Fintype U] (T : SimpleGraph (R ⊕ U))
    (hroot : ∀ r s : R, ¬T.Adj (.inl r) (.inl s)) (e : S ⊕ Y ≃ B)
    (f : (B → F) → (S → F) → Y → F) (v : Slots R U h → MapHost B S Y F)
    (hv : Function.Injective v)
    (ha : ∀ i x y, T.Adj x y → (mapGraph f).Adj (v (slot i x)) (v (slot i y))) :
    ∃ L R' : Fin (h * T.edgeFinset.card) → Slots R U h,
      Function.Injective (fun i => rowInput e (vertexPack e ∘ v) (L i) (R' i)) ∧
      ∀ i, ∃ (x : B → F) (s : S → F),
        rowInput e (vertexPack e ∘ v) (L i) (R' i) = Sum.elim x s ∧
        rowTarget e (vertexPack e ∘ v) (R' i) = f x s := by
  classical
  let I := Fin h × ↥T.edgeFinset
  let E : I ≃ Fin (h * T.edgeFinset.card) := Fintype.equivFinOfCardEq (by
    simp only [I, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe])
  have orient (i : Fin h) (z : Sym2 (R ⊕ U)) (hz : z ∈ T.edgeFinset) :
      ∃ (l r : Slots R U h) (x : B → F) (s : S → F),
        s(l,r) = Sym2.map (slot i) z ∧ v l = .inl x ∧ v r = .inr (s,f x s) := by
    induction z using Sym2.inductionOn with
    | _ a b =>
      have hab := ha i a b (mem_edgeFinset.mp hz)
      cases h₁ : v (slot i a) with
      | inl x =>
        cases h₂ : v (slot i b) with
        | inl x' => rw [h₁,h₂] at hab; exact hab.elim
        | inr st =>
          rw [h₁,h₂] at hab
          exact ⟨_,_,x,st.1,rfl,h₁,by simpa only [show f x st.1 = st.2 from hab] using h₂⟩
      | inr st =>
        cases h₂ : v (slot i b) with
        | inr st' => rw [h₁,h₂] at hab; exact hab.elim
        | inl x =>
          rw [h₁,h₂] at hab
          exact ⟨_,_,x,st.1,Sym2.eq_swap,h₂,by simpa only [show f x st.1 = st.2 from hab] using h₁⟩
  choose L R' X S' hpair hL hR using fun i => orient (E.symm i).1 (E.symm i).2.1 (E.symm i).2.2
  have hin i : rowInput e (vertexPack e ∘ v) (L i) (R' i) = Sum.elim (X i) (S' i) := by
    funext d; cases d <;> simp [rowInput,vertexPack,hL,hR]
  refine ⟨L,R',fun {i j} he => ?_,fun i => ⟨X i,S' i,hin i,?_⟩⟩
  · simp only [hin] at he
    have hx : X i = X j := funext fun d => congrFun he (.inl d)
    have hs : S' i = S' j := funext fun d => congrFun he (.inr d)
    have hl : L i = L j := hv (by rw [hL,hL,hx])
    have hr : R' i = R' j := hv (by rw [hR,hR,hx,hs])
    exact E.symm.injective (edge_slot_injective T hroot ((hpair i).symm.trans ((congrArg₂ Sym2.mk hl hr).trans (hpair j))))
  · funext y
    simp [rowTarget,vertexPack,hR]

/-- The side bit restores the one bit of information forgotten by `vertexPack`. -/
theorem card_le_twice_packs [DecidableEq (B → F)] (e : S ⊕ Y ≃ B) (v : Fin p → MapHost B S Y F)
    (hv : Function.Injective v) : p ≤ 2 * (Finset.univ.image (vertexPack e ∘ v)).card := by
  classical
  let T := Finset.univ.image (vertexPack e ∘ v)
  let g (i : Fin p) : Bool × ↥T := ((v i).isLeft, ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hg : Function.Injective g := by
    intro i j hij
    have hs : (v i).isLeft = (v j).isLeft := congrArg Prod.fst hij
    have hp : vertexPack e (v i) = vertexPack e (v j) := congrArg (fun z : Bool × ↥T => z.2.1) hij
    apply hv
    cases h₁ : v i with
    | inl x => cases h₂ : v j <;> simp_all [vertexPack]
    | inr st =>
      cases h₂ : v j with
      | inl x => simp_all
      | inr st' =>
        rw [h₁,h₂] at hp
        congr 1
        exact Prod.ext (funext fun d => by simpa [vertexPack] using congrFun hp (e (.inl d)))
          (funext fun d => by simpa [vertexPack] using congrFun hp (e (.inr d)))
  simpa [T] using Fintype.card_le_of_injective g hg

end
end E571Lower
