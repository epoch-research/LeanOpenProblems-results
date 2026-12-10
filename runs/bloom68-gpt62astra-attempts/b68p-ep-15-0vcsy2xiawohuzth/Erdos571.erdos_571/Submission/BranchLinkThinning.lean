import Submission.BranchInterfaces

/-! Position-coloring and packing a positive fraction of the two-ended paths. -/

noncomputable section
namespace Erdos571.Branch.LinkAux

open Finset

variable {V : Type} {G : SimpleGraph V} {h : ℕ}

/-- Recolor each vertex of a word with its position. Recording the old colors
on the word lets us recover the original coloring. Counting these encodings
gives the usual random position-coloring bound without using probabilities. -/
private theorem positionColoring {I : Type} [Fintype I] [Nonempty I] [Fintype V]
    (W : Finset (I → V)) (hw : ∀ w ∈ W, Function.Injective w) :
    ∃ (c : V → I) (T : Finset (I → V)), T ⊆ W ∧ (∀ w ∈ T, ∀ i, c (w i) = i) ∧
      W.card ≤ Fintype.card I ^ Fintype.card I * T.card := by
  classical
  let good (c : V → I) := W.filter (fun w => ∀ i, c (w i) = i)
  obtain ⟨c, _, hmax⟩ := (univ : Finset (V → I)).exists_max_image
    (fun g => (good g).card) univ_nonempty
  let enc (t : (I → V) × (V → I)) : (V → I) × (I → I) :=
    (Function.extend t.1 id t.2, t.2 ∘ t.1)
  have hcount : (W ×ˢ (univ : Finset (V → I))).card ≤
      (good c).card * (univ : Finset ((V → I) × (I → I))).card := by
    apply card_le_mul_card_image_of_maps_to (f := enc) (fun _ _ => mem_univ _) _
    rintro ⟨g, s⟩ _
    apply (card_le_card_of_injOn Prod.fst (t := good g) ?_ ?_).trans (hmax g (mem_univ _))
    · rintro ⟨w, f⟩ ht
      obtain ⟨ht, he⟩ := mem_filter.mp ht
      have hW := (mem_product.mp ht).1
      have hg : Function.extend w id f = g := congrArg Prod.fst he
      exact mem_filter.mpr ⟨hW, fun i => hg ▸ (hw w hW).extend_apply id f i⟩
    · rintro ⟨w, f⟩ ht ⟨w', f'⟩ ht' (rfl : w = w')
      have he := (mem_filter.mp ht).2.trans (mem_filter.mp ht').2.symm
      have hg : Function.extend w id f = Function.extend w id f' := congrArg Prod.fst he
      have hs : f ∘ w = f' ∘ w := congrArg Prod.snd he
      refine Prod.ext rfl (funext fun x => ?_)
      by_cases hx : ∃ i, w i = x
      · obtain ⟨i, rfl⟩ := hx
        exact congrFun hs i
      · simpa only [Function.extend_apply' _ _ _ hx] using congrFun hg x
  rw [card_product, card_univ, card_univ, Fintype.card_prod, Fintype.card_fun (α := I)] at hcount
  refine ⟨c, good c, filter_subset .., fun w hwt => (mem_filter.mp hwt).2, ?_⟩
  refine Nat.le_of_mul_le_mul_right (c := Fintype.card (V → I)) ?_ Fintype.card_pos
  convert hcount using 1; ac_rfl

/-- A maximum packing covers the family by the conflict neighborhoods of
its members. The relation includes self-conflicts. -/
private theorem pack {α : Type} (T : Finset α) (R : α → α → Prop)
    [DecidableRel R] (refl : ∀ x, R x x) (symm : ∀ {x y}, R x y → R y x)
    (k : ℕ) (load : ∀ w ∈ T, (T.filter (R w)).card ≤ k) :
    ∃ S ⊆ T, (∀ u ∈ S, ∀ v ∈ S, R u v → u = v) ∧ T.card ≤ k * S.card := by
  classical
  let free (s : Finset α) := ∀ u ∈ s, ∀ v ∈ s, R u v → u = v
  let choices := T.powerset.filter free
  have hn : ∅ ∈ choices := by simp [choices, free]
  obtain ⟨S, hS, hmax⟩ := choices.exists_max_image card ⟨_, hn⟩
  obtain ⟨hST, hfree⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hST
  refine ⟨S, hsub, hfree, ?_⟩
  have cover : T ⊆ S.biUnion (fun w => T.filter (R w)) := by
    intro v hv
    by_contra hmiss
    have hne (w) (hw : w ∈ S) : ¬ R w v := fun h =>
      hmiss (mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨hv, h⟩⟩)
    have hoff : v ∉ S := fun hm => hne v hm (refl v)
    have hi : insert v S ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hsub), ?_⟩
      intro x hx y hy he
      simp only [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact (hne _ hy (symm he)).elim
      · exact (hne _ hx he).elim
      · exact hfree x hx y hy he
    have := hmax _ hi
    rw [card_insert_of_notMem hoff] at this
    omega
  calc
    T.card ≤ _ := card_le_card cover
    _ ≤ S.card * k := card_biUnion_le_card_mul S _ k (fun w hw => load w (hsub hw))
    _ = _ := Nat.mul_comm ..

/-- No conflict is imposed for sharing just one tip. Since position colors
are fixed, interior intersections can only occur at the same index. -/
def Clash (u v : Word V (h+3)) : Prop :=
  (tipL v = tipL u ∧ tipR v = tipR u) ∨ ∃ i, inside v i = inside u i

private theorem clash_symm {u v : Word V (h+3)} : Clash u v → Clash v u
  | .inl ⟨hl, hr⟩ => .inl ⟨hl.symm, hr.symm⟩
  | .inr ⟨i, hi⟩ => .inr ⟨i, hi.symm⟩

open scoped Classical in
private theorem clash_load {B : ℕ} {T W : Finset (Word V (h+3))} (hT : T ⊆ W)
    (hp : ∀ x y, (W.filter fun w => tipL w = x ∧ tipR w = y).card ≤ B)
    (hm : ∀ i z, (W.filter fun w => inside w i = z).card ≤ B) (u : Word V (h+3)) :
    (T.filter (Clash u)).card ≤ (h+1) * B := by
  classical
  let tips := W.filter (fun w => tipL w = tipL u ∧ tipR w = tipR u)
  let hit (i : Fin h) := W.filter (fun w => inside w i = inside u i)
  have cover : T.filter (Clash u) ⊆ tips ∪ univ.biUnion hit := by
    intro v hv
    obtain ⟨hv, he | ⟨i, he⟩⟩ := mem_filter.mp hv
    · exact mem_union_left _ (mem_filter.mpr ⟨hT hv, he⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hT hv, he⟩⟩)
  have hu : (univ.biUnion hit).card ≤ h * B := by
    simpa using card_biUnion_le_card_mul univ hit B (fun i _ => hm i (inside u i))
  calc
    _ ≤ tips.card + (univ.biUnion hit).card := (card_le_card cover).trans (card_union_le ..)
    _ ≤ B + h*B := Nat.add_le_add (hp ..) hu
    _ = (h+1)*B := by rw [Nat.succ_mul, Nat.add_comm]

/-- A nonempty bundle whose position colors are fixed and whose distinct
words have distinct tip pairs and disjoint interiors. -/
structure Packed (G : SimpleGraph V) (h : ℕ) where
  a : V
  b : V
  words : Finset (Word V (h+3))
  color : V → Fin (h+4)
  nonempty : words.Nonempty
  path : ∀ w ∈ words, IsPath G w ∧ w 0 = a ∧ w (Fin.last (h+3)) = b
  colored : ∀ w ∈ words, ∀ i, color (w i) = i
  separate : ∀ u ∈ words, ∀ v ∈ words, Clash u v → u = v

/-- Quantitative extraction; the loss depends only on the length and the
loads in `Links`, not the size of the graph or the target pattern. -/
theorem packed_of_links [Fintype V] {B D : ℕ} (hD : 0 < D) (L : Links G h B D) :
    ∃ F : Packed G h, D^(h+3) ≤ (B * (h+4)^(h+4) * ((h+1)*B)) * Fintype.card V * F.words.card := by
  classical
  obtain ⟨a,b,W,paths,tipBound,insideBound,mass⟩ := L
  obtain ⟨c,T,hTW,hc,ht⟩ := positionColoring W (fun w hw => (paths w hw).1.1)
  obtain ⟨S,hST,hsep,hs⟩ := pack T Clash (fun _ => .inl ⟨rfl,rfl⟩) (fun e => clash_symm e)
    _ (fun u _ => clash_load hTW tipBound insideBound u)
  have hsize : D^(h+3) ≤ (B * (h+4)^(h+4) * ((h+1)*B)) * Fintype.card V * S.card := calc
    _ ≤ B * Fintype.card V * W.card := mass
    _ ≤ B * Fintype.card V * ((h+4)^(h+4) * T.card) :=
      Nat.mul_le_mul_left _ (by simpa using ht)
    _ ≤ B * Fintype.card V * ((h+4)^(h+4) * (((h+1)*B) * S.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by ac_rfl
  have hn : S.Nonempty := by
    by_contra! he
    rw [he, card_empty, Nat.mul_zero] at hsize
    exact (Nat.not_le_of_lt (pow_pos hD _)) hsize
  exact ⟨⟨a, b, S, c, hn, fun w hw => paths w (hTW (hST hw)),
    fun w hw => hc w (hST hw), hsep⟩, hsize⟩

end Erdos571.Branch.LinkAux
