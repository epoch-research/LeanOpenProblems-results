import Submission.Proof713.Seq713

/-! The seven-pencil common core, on actual vertices of an ordinary graph.  We use
87 as the minimum degree so that fresh choices avoid *both* sides of the partial copy. -/
open SimpleGraph Finset Function
open scoped Classical
noncomputable section
namespace Erdos713.AliasUI
open Alias Erdos713.Seq

private inductive Node
  | x : I → Node
  | y : I → Node
  | b : I → Node
  | tag : Line → Node
  deriving DecidableEq, Fintype

private def hue : Line → I
  | .row j _ => anchor j
  | .w i | .s i | .t i | .r i _ | .u i => i

/-- The non-anchor roles form a rooted tree (including the line roles as vertices).
The six incoming macro edges at the non-root x's are in the concrete `Binary.table` order. -/
private def pred : Node → Node
  | .x i => .tag (.row ((![1,0,5,5,4,3,2] : I → Fin 8) i) 0)
  | .y i => .tag (.w i)
  | .b i => .tag (.u i)
  | .tag (.row j _) => .x (parent j)
  | .tag (.w i) | .tag (.s i) => .x i
  | .tag (.t i) | .tag (.u i) => .y i
  | .tag (.r i _) => .b i

private def level : Node → ℕ
  | .x i => 2 * (![2,3,0,1,6,4,5] : I → ℕ) i
  | .tag (.row j _) => 2 * (![2,3,0,1,6,4,5] : I → ℕ) (parent j) + 1
  | .tag (.w _) | .tag (.s _) => 13
  | .y _ => 14
  | .tag (.u _) | .tag (.t _) => 15
  | .b _ => 16
  | .tag (.r _ _) => 17

private abbrev root := Node.x 2
private theorem down : ∀ v : Node, v ≠ root → level (pred v) < level v := by decide

private def locate : Point → I ⊕ Node
  | .a i => .inl i
  | .x i => .inr (.x i)
  | .y i => .inr (.y i)
  | .b i => .inr (.b i)

private theorem locate_inj : Injective locate := by decide
private theorem locate_ne_tag : ∀ p l, locate p ≠ .inr (.tag l) := by decide
/-- Finite verification that the color edge and the two possible orientations of
rooted-tree edges account for *every* mandatory flag. -/
private def checkFlag (l : Line) : I ⊕ Node → Bool
  | .inl i => decide (i = hue l)
  | .inr v => decide (pred (.tag l) = v ∨ v ≠ root ∧ pred v = .tag l)

private theorem flag_cert : ∀ p l, flag p l → checkFlag l (locate p) = true := by decide

variable {V : Type*} [Fintype V]

private def pool (X : Finset V) (Y : I → Finset V) : Node → Finset V
  | .tag l => Y (hue l)
  | _ => X

private theorem pool_step (G : SimpleGraph V) (X : Finset V) (Y : I → Finset V)
    (hX : ∀ x ∈ X, ∀ i, 86 < ((Y i) ∩ nbr G x).card)
    (hY : ∀ i, ∀ y ∈ Y i, 86 < (X ∩ nbr G y).card) :
    ∀ v : Node, ∀ z ∈ pool X Y (pred v), 86 < (pool X Y v ∩ nbr G z).card := by
  rintro (i|i|i|l) z hz
  · exact hY _ _ hz
  · exact hY _ _ hz
  · exact hY _ _ hz
  · cases l <;> exact hX _ hz _

/-- Embedding from the ordinary (not necessarily disjoint) point and colored-line pools. -/
theorem not_free_of_core (G : SimpleGraph V) (a : I → V) (ha : Injective a)
    (X : Finset V) (Y : I → Finset V) (hXY : X.Nonempty)
    (hpencil : ∀ i, Y i ⊆ nbr G (a i))
    (hX : ∀ x ∈ X, ∀ i, 86 < ((Y i) ∩ nbr G x).card)
    (hY : ∀ i, ∀ y ∈ Y i, 86 < (X ∩ nbr G y).card) : ¬ H.Free G := by
  classical
  obtain ⟨x₀, hx₀⟩ := hXY
  have bigX : 86 < X.card := by
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt (hX x₀ hx₀ 0))
    exact (hY 0 y (mem_inter.mp hy).1).trans_le (card_le_card inter_subset_left)
  have aux (s : Finset Node) (hc : ∀ v ∈ s, v ≠ root → pred v ∈ s) :
      ∃ f : Node → V, Set.InjOn f s ∧ (∀ v ∈ s, ∀ i, f v ≠ a i) ∧
        (∀ v ∈ s, f v ∈ pool X Y v) ∧ (∀ v ∈ s, v ≠ root → G.Adj (f v) (f (pred v))) := by
    induction s using Finset.induction_on_max_value level with
    | empty => exact ⟨fun _ => x₀, by simp⟩
    | insert v s hv hm ih =>
      have old (w) (hw : w ∈ s) (hr : w ≠ root) : pred w ≠ v := by
        intro e; have := down w hr; rw [e] at this; exact (not_lt_of_ge (hm w hw)) this
      have hcs : ∀ w ∈ s, w ≠ root → pred w ∈ s := by
        intro w hw hr
        exact (mem_insert.mp (hc w (mem_insert_of_mem hw) hr)).resolve_left (old w hw hr)
      obtain ⟨f, hfi, hfa, hfp, hfe⟩ := ih hcs
      have hpre (hr : v ≠ root) : pred v ∈ s :=
        (mem_insert.mp (hc v (mem_insert_self ..) hr)).resolve_left
          (fun e => (down v hr).ne (congrArg level e))
      let T := if v = root then pool X Y v else pool X Y v ∩ nbr G (f (pred v))
      have hT : 86 < T.card := by
        by_cases hr : v = root
        · subst v; simpa [T, pool] using bigX
        · simpa [T, hr] using pool_step G X Y hX hY v _ (hfp _ (hpre hr))
      let F := s.image f ∪ univ.image a
      have hF : F.card ≤ 86 := calc
        _ ≤ (s.image f).card + (univ.image a).card := card_union_le ..
        _ ≤ Fintype.card Node + Fintype.card I :=
          Nat.add_le_add (card_image_le.trans (card_le_univ _)) (card_image_le.trans_eq card_univ)
        _ = _ := by decide
      obtain ⟨y, hy, hny⟩ := exists_mem_notMem_of_card_lt_card (hF.trans_lt hT)
      have ny (w) (hw : w ∈ s) : y ≠ f w := fun e => hny (mem_union_left _ (e ▸ mem_image_of_mem f hw))
      have na (i) : y ≠ a i := fun e => hny (mem_union_right _ (e ▸ mem_image_of_mem a (mem_univ i)))
      have hyp : y ∈ pool X Y v ∧ (v ≠ root → G.Adj y (f (pred v))) := by
        by_cases hr : v = root
        · exact ⟨by simpa [T, hr] using hy, by simp [hr]⟩
        · rw [show T = _ from if_neg hr] at hy
          exact ⟨(mem_inter.mp hy).1, fun _ => (mem_nbr.mp (mem_inter.mp hy).2).symm⟩
      let g (w : Node) := if w = v then y else f w
      have gv : g v = y := if_pos rfl
      have gs (w) (hw : w ∈ s) : g w = f w := if_neg (ne_of_mem_of_not_mem hw hv)
      refine ⟨g, ?_, ?_, ?_, ?_⟩
      · intro u hu w hw e
        by_cases huv : u = v
        · subst u
          rcases mem_insert.mp hw with h|hw
          · exact h.symm
          · rw [gv, gs _ hw] at e; exact (ny _ hw e).elim
        · have hus := (mem_insert.mp hu).resolve_left huv
          rcases mem_insert.mp hw with h|hws
          · rw [h, gv, gs _ hus] at e; exact (ny _ hus e.symm).elim
          · rw [gs _ hus, gs _ hws] at e; exact hfi hus hws e
      · intro w hw i; rcases mem_insert.mp hw with rfl|hw
        · simpa only [gv] using na i
        · simpa only [gs w hw] using hfa w hw i
      · intro w hw; rcases mem_insert.mp hw with rfl|hw
        · simpa only [gv] using hyp.1
        · simpa only [gs w hw] using hfp w hw
      · intro w hw hr; rcases mem_insert.mp hw with rfl|hw
        · rw [gv, gs _ (hpre hr)]; exact hyp.2 hr
        · rw [gs _ hw, gs _ (hcs _ hw hr)]; exact hfe _ hw hr
  obtain ⟨f,hfi,hfa,hfp,hfe⟩ := aux univ (by simp)
  let P := Sum.elim a f ∘ locate
  let L := f ∘ Node.tag
  have fi : Injective f := fun _ _ e => hfi (mem_univ _) (mem_univ _) e
  have joint : Injective (Sum.elim a f) := Sum.elim_injective.mpr
    ⟨ha, fi, fun i v => (hfa v (mem_univ _) i).symm⟩
  intro hfree
  refine hfree ⟨copyOfFlags P L (joint.comp locate_inj) (fi.comp (fun _ _ e => Node.tag.inj e)) ?_ ?_⟩
  · intro p l e; exact locate_ne_tag p l (joint (a₂ := .inr (.tag l)) e)
  · intro p l h
    have c := flag_cert p l h
    change G.Adj (Sum.elim a f (locate p)) (f (.tag l))
    cases hp : locate p with
    | inl i =>
      simp only [hp, checkFlag, decide_eq_true_eq] at c; subst i
      exact mem_nbr.mp (hpencil _ (hfp (.tag l) (mem_univ _)))
    | inr v =>
      simp only [hp, checkFlag, decide_eq_true_eq] at c; rcases c with c|⟨hr,c⟩
      · simpa only [Sum.elim_inr, c] using (hfe (.tag l) (mem_univ _) (by simp [root])).symm
      · simpa only [Sum.elim_inr, c] using hfe v (mem_univ _) hr

end Erdos713.AliasUI
