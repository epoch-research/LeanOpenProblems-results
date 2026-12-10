import Submission.MarkTemplate
import Submission.PairedPalettes

/-! # A clean book-palette system contains the marked selector

The palettes at the two witnesses on one incidence arm need not be disjoint.
Only distinct arms, or distinct unary palettes, must have disjoint footprints.
-/

namespace Erdos713.Mark
open SimpleGraph Function Finset
universe u v w
variable {U : Type u} {I : Type v} {V : Type w}

/-- A palette of `m` disjoint length-three pages around the spine from `x` to `y`.
Its `false` slots are adjacent to `x`, and its `true` slots are adjacent to `y`. -/
structure PagePalette (G : SimpleGraph V) (m : ℕ) (x y : V) where
  adj : G.Adj x y
  slots : (Fin m × Bool) ↪ V
  avoidRoot : ∀ p, slots p ≠ x
  avoidTip : ∀ p, slots p ≠ y
  path : ∀ j, G.Adj x (slots (j,false)) ∧ G.Adj (slots (j,false)) (slots (j,true)) ∧
    G.Adj (slots (j,true)) y

variable {G : SimpleGraph V} {d m : ℕ} {x y : V}

/-- The spine endpoints and all the internal vertices of the palette. -/
noncomputable def PagePalette.foot (P : PagePalette G m x y) : Finset V := by
  classical
  exact insert x (insert y (univ.map P.slots))

@[simp] theorem PagePalette.root_mem (P : PagePalette G m x y) : x ∈ P.foot := by
  classical exact mem_insert_self ..

theorem PagePalette.tip_mem (P : PagePalette G m x y) : y ∈ P.foot := by
  classical exact mem_insert_of_mem (mem_insert_self ..)

theorem PagePalette.slot_mem (P : PagePalette G m x y) (p : Fin m × Bool) : P.slots p ∈ P.foot := by
  classical exact mem_insert_of_mem (mem_insert_of_mem (mem_map.mpr ⟨p,mem_univ _,rfl⟩))

/-- Delete a possible page containing a prescribed label before splitting two palettes. -/
private theorem avoid_label {m k : ℕ} (M : Fin m × Bool ↪ V) (v : V) (hk : k+1 ≤ m) :
    ∃ e : Fin k ↪ Fin m, ∀ i b, M (e i,b) ≠ v := by
  classical
  let T := univ.filter fun j : Fin m ↦ ∃ b : Bool, M (j,b) = v
  have hT : T.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨b,hb⟩ := (mem_filter.mp hi).2
    obtain ⟨c,hc⟩ := (mem_filter.mp hj).2
    exact congrArg Prod.fst (M.injective (hb.trans hc.symm))
  have hk' : k ≤ Tᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  let e := Tᶜ.orderEmbOfCardLe hk'
  refine ⟨e.toEmbedding, fun i b h ↦ ?_⟩
  have hem : e i ∈ Tᶜ := orderEmbOfCardLe_mem _ hk' i
  exact (mem_compl.mp hem) (mem_filter.mpr ⟨mem_univ _, b, h⟩)

/-- Take `d` pairwise page-disjoint pages from each palette, while avoiding the other tip. -/
private theorem choose_paired (hm : 2*d+2 ≤ m) (M : Bool → Fin m × Bool ↪ V) (v : Bool → V) :
    ∃ f : Bool → Fin d ↪ Fin m,
      (∀ z i b, M z (f z i,b) ≠ v (!z)) ∧
      (∀ i j b c, M false (f false i,b) ≠ M true (f true j,c)) := by
  choose e he using fun z : Bool ↦ avoid_label (M z) (v (!z)) (show (2*d+1)+1 ≤ m by omega)
  let T (z : Bool) := ((e z).prodMap (Embedding.refl Bool)).trans (M z)
  obtain ⟨A,B,hA,hB,hAB⟩ := Palette.pair_split (m := 2*d+1) (d := d) le_rfl (T false) (T true)
  let f : Bool → Fin d ↪ Fin m
    | false => (A.orderEmbOfFin hA).toEmbedding.trans (e false)
    | true => (B.orderEmbOfFin hB).toEmbedding.trans (e true)
  refine ⟨f, ?_, ?_⟩
  · rintro (_|_) i b <;> exact he _ _ _
  · intro i j b c
    exact hAB _ (orderEmbOfFin_mem _ hA i) _ (orderEmbOfFin_mem _ hB j) b c

/-- A representative palette containing the given core label. -/
private def owner : Core U I → Center U I
  | .head v | .tip v => .unary v
  | .anchor i s => .binary i s false
  | .wit i s z => .binary i s z

variable (a : Core U I → V) (P : ∀ c : Center U I, PagePalette G m (a c.root) (a c.tip))

private lemma mem_owner (q : Core U I) : a q ∈ (P (owner q)).foot := by
  cases q with
  | head v => exact (P (.unary v)).root_mem
  | tip v => exact (P (.unary v)).tip_mem
  | anchor i s => exact (P (.binary i s false)).root_mem
  | wit i s z => exact (P (.binary i s z)).tip_mem

variable (sep : ∀ c c' : Center U I, c.root ≠ c'.root → Disjoint (P c).foot (P c').foot)
  (sib : ∀ i s, a (.wit i s false) ≠ a (.wit i s true))

include sep sib in
private theorem clean_core_injective : Injective a := by
  intro p q h
  have he : (owner p).root = (owner q).root := by
    by_contra hn
    exact disjoint_left.mp (sep _ _ hn) (mem_owner a P p) (h ▸ mem_owner a P q)
  cases p <;> cases q <;> simp only [owner, Center.root, Core.head.injEq, Core.anchor.injEq,
    reduceCtorEq] at he <;> try contradiction
  all_goals (try obtain ⟨_,_⟩ := he); subst_vars
  all_goals
    first
    | rfl
    | exact ((P (.unary _)).adj.ne h).elim
    | exact ((P (.unary _)).adj.ne' h).elim
    | exact ((P (.binary _ _ _)).adj.ne h).elim
    | exact ((P (.binary _ _ _)).adj.ne' h).elim
    | skip
  rename_i z i s z'
  cases z <;> cases z' <;> first | rfl | exact (sib i s h).elim | exact (sib i s h.symm).elim

/-- Clean palettes always contain the marked graph as an ordinary (not necessarily induced)
subgraph. Palettes from *distinct roots* are required disjoint, but the two palettes on
`anchor i s` may share their entire internal matching, or may hit each other's tips. -/
theorem of_clean_palettes (ends : I → Bool → U) (hs : 2*d+3 ≤ m)
    (hi : ∀ i s z, G.Adj (a (.head (ends i s))) (a (.wit i s z)))
    (he : ∀ i, G.Adj (a (.anchor i false)) (a (.anchor i true)))
    (sep : ∀ c c' : Center U I, c.root ≠ c'.root → Disjoint (P c).foot (P c').foot)
    (sib : ∀ i s, a (.wit i s false) ≠ a (.wit i s true)) : H ends d ⊑ G := by
  classical
  choose f hf hj using fun i s ↦ choose_paired (show 2*d+2 ≤ m by omega)
    (fun z ↦ (P (.binary i s z)).slots) (fun z ↦ a (.wit i s z))
  let idx : ∀ c : Center U I, Fin (pages d c) ↪ Fin m
    | .unary _ => Fin.castLEEmb (show d+d/2+1 ≤ m by omega)
    | .binary i s z => f i s z
  let b (q : Petal U I d) : V := (P q.1).slots (idx q.1 q.2.1, q.2.2)
  have mem (q : Petal U I d) : b q ∈ (P q.1).foot := (P q.1).slot_mem _
  have hb : Injective b := by
    rintro ⟨c,j,z⟩ ⟨c',j',z'⟩ hh
    have hr : c.root = c'.root := by
      by_contra hn
      exact disjoint_left.mp (sep _ _ hn) (mem ⟨c,j,z⟩) (hh ▸ mem ⟨c',j',z'⟩)
    by_cases hc : c = c'
    · subst c'
      have hslot := (P c).slots.injective hh
      have hidx := (idx c).injective (congrArg Prod.fst hslot)
      have hz := congrArg Prod.snd hslot
      congr
    cases c with
    | unary u => cases c' <;> simp_all [Center.root]
    | binary i s v =>
      cases c' with
      | unary => cases hr
      | binary i' s' v' =>
        simp only [Center.root, Core.anchor.injEq] at hr
        obtain ⟨rfl,rfl⟩ := hr
        cases v <;> cases v'
        all_goals
          first
          | exact (hc rfl).elim
          | exact (hj _ _ j j' z z' hh).elim
          | exact (hj _ _ j' j z' z hh.symm).elim
  have hab (p : Core U I) (q : Petal U I d) : a p ≠ b q := by
    intro hh
    rcases q with ⟨c,j,v⟩
    have hr : (owner p).root = c.root := by
      by_contra hn
      exact disjoint_left.mp (sep _ _ hn) (mem_owner a P p) (hh ▸ mem ⟨c,j,v⟩)
    cases p <;> cases c <;> simp only [owner, Center.root, Core.head.injEq, Core.anchor.injEq,
      reduceCtorEq] at hr <;> try contradiction
    all_goals (try obtain ⟨_,_⟩ := hr); subst_vars
    all_goals
      first
      | exact (P (.unary _)).avoidRoot _ hh.symm
      | exact (P (.unary _)).avoidTip _ hh.symm
      | exact (P (.binary _ _ _)).avoidRoot _ hh.symm
      | skip
    rename_i w i s z
    cases z <;> cases w <;> first | exact (P (.binary _ _ _)).avoidTip _ hh.symm | exact hf _ _ _ _ _ hh.symm
  exact ⟨copy ⟨a, clean_core_injective a P sep sib⟩ ⟨b,hb⟩ hab (fun c ↦ (P c).adj) hi he
    (fun c j ↦ (P c).path _)⟩

end Erdos713.Mark
