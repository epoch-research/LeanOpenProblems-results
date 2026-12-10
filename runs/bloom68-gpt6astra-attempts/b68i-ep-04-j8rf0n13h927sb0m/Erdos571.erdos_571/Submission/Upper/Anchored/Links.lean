import Submission.Upper.Anchored.Embedding

/-! # Simultaneous greedy lifting of rich links -/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Anchored

open Paths

section Selection
variable {E A W : Type*} [Fintype E]

/-- Choose one object in each indexed disjoint family, avoiding a fixed set and
all earlier labels. The estimate deliberately overcounts the forbidden set. -/
theorem exists_disjoint_choices (P : E → Finset A) (labels : A → Finset W)
    (Z : Finset W) (r : ℕ)
    (hsize : ∀ e p, p ∈ P e → (labels p).card ≤ r)
    (hpair : ∀ e, (P e : Set A).Pairwise (fun p q => Disjoint (labels p) (labels q)))
    (hlarge : ∀ e, Z.card + Fintype.card E * r < (P e).card) :
    ∃ f : E → A, (∀ e, f e ∈ P e) ∧
      (∀ e, Disjoint (labels (f e)) Z) ∧
      (∀ e e', e ≠ e' → Disjoint (labels (f e)) (labels (f e'))) := by
  have hn (e : E) : (P e).Nonempty := Finset.card_pos.mp (by have := hlarge e; omega)
  choose f₀ hf₀ using hn
  have hstep (T : Finset E) : ∃ f : E → A,
      (∀ e, f e ∈ P e) ∧ (∀ e ∈ T, Disjoint (labels (f e)) Z) ∧
      (T : Set E).Pairwise (fun e e' => Disjoint (labels (f e)) (labels (f e'))) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨f₀, hf₀, by simp, by simp⟩
    | @insert e T he ih =>
      obtain ⟨f, hf, hfZ, hff⟩ := ih
      let used := Z ∪ T.biUnion (fun e => labels (f e))
      have hused : used.card ≤ Z.card + Fintype.card E * r := by
        calc
          _ ≤ Z.card + (T.biUnion fun e => labels (f e)).card := Finset.card_union_le _ _
          _ ≤ Z.card + ∑ e ∈ T, (labels (f e)).card := Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ Z.card + T.card * r := by
            gcongr
            exact (Finset.sum_le_sum fun e _ => hsize e (f e) (hf e)).trans_eq (by simp)
          _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_univ T)) _
      obtain ⟨p, hp, hpu⟩ := exists_disjoint_labels_avoiding (P e) labels (hpair e)
        used (hused.trans_lt (hlarge e))
      have hpZ : Disjoint (labels p) Z := hpu.mono_right Finset.subset_union_left
      have hpT (a : E) (ha : a ∈ T) : Disjoint (labels p) (labels (f a)) := by
        apply hpu.mono_right
        exact (Finset.subset_biUnion_of_mem (fun e => labels (f e)) ha).trans Finset.subset_union_right
      let g := Function.update f e p
      have hge : g e = p := Function.update_self _ _ _
      have hgT (a : E) (ha : a ∈ T) : g a = f a :=
        Function.update_of_ne (show a ≠ e from fun h => he (h ▸ ha)) _ _
      refine ⟨g, ?_, ?_, ?_⟩
      · intro a
        by_cases ha : a = e
        · subst a; simpa only [hge] using hp
        · simpa only [g, Function.update_of_ne ha] using hf a
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simpa only [hge] using hpZ
        · simpa only [hgT a ha] using hfZ a ha
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha
        · have hbT : b ∈ T := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
          simpa only [hge, hgT b hbT] using hpT b hbT
        · rcases Finset.mem_insert.mp hb with hbe | hb
          · subst b
            simpa only [hge, hgT a ha] using (hpT a ha).symm
          · simpa only [hgT a ha, hgT b hb] using hff ha hb hab
  obtain ⟨f, hf, hfZ, hff⟩ := hstep Finset.univ
  exact ⟨f, hf, fun e => hfZ e (Finset.mem_univ _),
    fun e e' h => hff (Finset.mem_univ _) (Finset.mem_univ _) h⟩

end Selection

variable {W : Type*} {G : SimpleGraph W} {ell h : ℕ}

/-- Richness uses simple paths with pairwise disjoint interiors. -/
def Rich (G : SimpleGraph W) (ell h : ℕ) (x y : W) : Prop :=
  ∃ P : Finset (Path G ell), h ≤ P.card ∧
    (∀ p ∈ P, p.start = x ∧ p.finish = y) ∧
    (P : Set (Path G ell)).Pairwise (fun p q => Disjoint p.internal q.internal)

theorem Rich.symm {x y : W} (hr : Rich G ell h x y) : Rich G ell h y x := by
  obtain ⟨P, hP, hend, hpair⟩ := hr
  refine ⟨P.image Path.reverse, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (show Function.Injective (Paths.Path.reverse (G := G) (k := ell)) from fun p q hpq => by
      have := congrArg Paths.Path.reverse hpq
      simpa only [Paths.Path.reverse_reverse] using this)]
    exact hP
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    simpa only [Path.start_reverse, Path.finish_reverse] using (hend q hq).symm
  · intro p hp q hq hpq
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    simpa only [Path.internal_reverse] using hpair hp' hq' (fun he => hpq (congrArg Paths.Path.reverse he))

/-- Lift all links at once. Avoidance is asserted for interiors, so the current
endpoints are never accidentally excluded from their own replacement paths. -/
theorem rich_simultaneous {E : Type*} [Fintype E] (x y : E → W)
    (Z : Finset W) (hr : ∀ e, Rich G ell h (x e) (y e))
    (hlarge : Z.card + Fintype.card E * (ell - 1) < h) :
    ∃ p : E → Path G ell, (∀ e, (p e).start = x e ∧ (p e).finish = y e) ∧
      (∀ e, Disjoint (p e).internal Z) ∧
      (∀ e e', e ≠ e' → Disjoint (p e).internal (p e').internal) := by
  choose P hP hend hpair using hr
  obtain ⟨p, hp, hpZ, hpp⟩ := exists_disjoint_choices P Path.internal Z (ell - 1)
    (fun _ p _ => le_of_eq p.card_internal) hpair (fun e => hlarge.trans_le (hP e))
  exact ⟨p, fun e => hend e (p e) (hp e), hpZ, hpp⟩

section Layout

variable {A E : Type*} [Fintype A] [Fintype E] (H : SimpleGraph A)

/-- A graph partitioned into fixed vertices and the interiors of private links.
Only the fixed-fixed edges and the consecutive link edges have to be checked. -/
structure LinkLayout (H : SimpleGraph A) (ell : ℕ) (E : Type*) where
  fixed : Finset A
  link : E → Fin (ell + 1) → A
  start_fixed : ∀ e, link e 0 ∈ fixed
  finish_fixed : ∀ e, link e (Fin.last ell) ∈ fixed
  interior_not_fixed : ∀ e (i : Fin (ell - 1)), link e ⟨i.val + 1, by omega⟩ ∉ fixed
  interior_injective : Function.Injective
    (fun ei : E × Fin (ell - 1) => link ei.1 ⟨ei.2.val + 1, by omega⟩)
  cover : ∀ a, a ∉ fixed → ∃ (e : E) (i : Fin (ell - 1)), link e ⟨i.val + 1, by omega⟩ = a
  edges : ∀ a b, H.Adj a b → (a ∈ fixed ∧ b ∈ fixed) ∨
    ∃ (e : E) (i : Fin ell), (link e i.castSucc = a ∧ link e i.succ = b) ∨
      (link e i.castSucc = b ∧ link e i.succ = a)

namespace LinkLayout
variable {H} (D : LinkLayout H ell E)

def decode : D.fixed ⊕ (E × Fin (ell - 1)) → A
  | .inl a => a.val
  | .inr (e, i) => D.link e ⟨i.val + 1, by omega⟩

theorem decode_bijective : Function.Bijective D.decode := by
  constructor
  · rintro (a | ⟨e, i⟩) (b | ⟨f, j⟩) hab
    · exact congrArg Sum.inl (Subtype.ext hab)
    · exact False.elim (D.interior_not_fixed f j (by change a.val = D.link f _ at hab; simpa only [← hab] using a.property))
    · exact False.elim (D.interior_not_fixed e i (by change D.link e _ = b.val at hab; simpa only [hab] using b.property))
    · exact congrArg Sum.inr (D.interior_injective hab)
  · intro a
    by_cases ha : a ∈ D.fixed
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · obtain ⟨e, i, hi⟩ := D.cover a ha
      exact ⟨.inr (e, i), hi⟩

/-- A fixed injective map plus sufficiently rich links gives an injective copy.
The full fixed set is forbidden to every new path interior. -/
theorem isContained (f : D.fixed → W) (hf : Function.Injective f)
    (hedge : ∀ a b : D.fixed, H.Adj a.val b.val → G.Adj (f a) (f b))
    (hr : ∀ e, Rich G ell h (f ⟨D.link e 0, D.start_fixed e⟩)
      (f ⟨D.link e (Fin.last ell), D.finish_fixed e⟩))
    (hlarge : D.fixed.card + Fintype.card E * (ell - 1) < h) : H ⊑ G := by
  let Z : Finset W := Finset.univ.image f
  have hZ : Z.card = D.fixed.card := by simp [Z, Finset.card_image_of_injective _ hf]
  obtain ⟨p, hp, hpZ, hpp⟩ := rich_simultaneous
    (fun e => f ⟨D.link e 0, D.start_fixed e⟩)
    (fun e => f ⟨D.link e (Fin.last ell), D.finish_fixed e⟩) Z hr (by simpa only [hZ] using hlarge)
  let F : D.fixed ⊕ (E × Fin (ell - 1)) → W := fun t => match t with
    | .inl a => f a
    | .inr (e, i) => p e ⟨i.val + 1, by omega⟩
  have hmem (e : E) (i : Fin (ell - 1)) :
      F (.inr (e, i)) ∈ (p e).internal := by
    exact (Path.mem_internal _ _).mpr ⟨⟨i.val + 1, by omega⟩, by simp, by dsimp; omega, rfl⟩
  have hF : Function.Injective F := by
    rintro (a | ⟨e, i⟩) (b | ⟨e', j⟩) hab
    · exact congrArg Sum.inl (hf hab)
    · exact False.elim (Finset.disjoint_left.mp (hpZ e') (hmem e' j)
        (hab ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)))
    · exact False.elim (Finset.disjoint_left.mp (hpZ e) (hmem e i)
        (hab.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ b)))
    · have he : e = e' := by
        by_contra he
        exact Finset.disjoint_left.mp (hpp e e' he) (hmem e i) (hab.symm ▸ hmem e' j)
      subst e'
      have hi : i = j := by
        have hh := congrArg Fin.val ((p e).injective hab)
        apply Fin.ext
        dsimp at hh
        omega
      subst j
      rfl
  let eqv := Equiv.ofBijective D.decode D.decode_bijective
  let g : A → W := F ∘ eqv.symm
  have hg : Function.Injective g := hF.comp eqv.symm.injective
  have hgdecode (a : D.fixed ⊕ (E × Fin (ell - 1))) : g (D.decode a) = F a := by
    exact congrArg F (eqv.symm_apply_apply a)
  have hgfixed (a : D.fixed) : g a.val = f a := hgdecode (.inl a)
  have hglink (e : E) (i : Fin (ell + 1)) : g (D.link e i) = p e i := by
    by_cases h0 : i = 0
    · subst i
      exact (hgfixed ⟨D.link e 0, D.start_fixed e⟩).trans (hp e).1.symm
    by_cases hl : i = Fin.last ell
    · subst i
      exact (hgfixed ⟨D.link e (Fin.last ell), D.finish_fixed e⟩).trans (hp e).2.symm
    have hi0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hil : i.val ≠ ell := fun h => hl (Fin.ext h)
    let j : Fin (ell - 1) := ⟨i.val - 1, by omega⟩
    have hi : (⟨j.val + 1, by omega⟩ : Fin (ell + 1)) = i := Fin.ext (by dsimp [j]; omega)
    simpa only [decode, F, hi] using hgdecode (.inr (e, j))
  refine ⟨⟨{ toFun := g, map_rel' := ?_ }, hg⟩⟩
  intro a b hab
  rcases D.edges a b hab with ⟨ha, hb⟩ | ⟨e, i, h | h⟩
  · simpa only [hgfixed ⟨a, ha⟩, hgfixed ⟨b, hb⟩] using hedge ⟨a, ha⟩ ⟨b, hb⟩ hab
  · rcases h with ⟨rfl, rfl⟩
    simpa only [hglink] using (p e).consecutive i
  · rcases h with ⟨rfl, rfl⟩
    simpa only [hglink] using ((p e).consecutive i).symm

end LinkLayout
end Layout

end Erdos571Proof.Anchored
