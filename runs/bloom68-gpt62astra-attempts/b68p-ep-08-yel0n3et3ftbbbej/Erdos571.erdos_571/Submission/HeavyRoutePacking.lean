import Submission.Reservoir

noncomputable section
open scoped Classical
open Function Finset

namespace Erdos571.HeavyRoute

/-- Vertices already used by an indexed collection. -/
def points {E V : Type} [Fintype E] (f : E → V) : Finset V := univ.image f

@[simp] theorem mem_points {E V : Type} [Fintype E] {f : E → V} {v : V} :
    v ∈ points f ↔ ∃ e, f e = v := by simp [points]

theorem in_points {E V : Type} [Fintype E] (f : E → V) (e : E) : f e ∈ points f :=
  mem_points.mpr ⟨e, rfl⟩

theorem card_points_le {E V : Type} [Fintype E] (f : E → V) :
    (points f).card ≤ Fintype.card E := by
  simpa only [points, card_univ] using (card_image_le (s := (univ : Finset E)) (f := f))

theorem card_points {E V : Type} [Fintype E] (f : E ↪ V) :
    (points f).card = Fintype.card E := by
  simpa only [points, card_univ] using (card_image_of_injective univ f.injective)

/-- Choose distinct representatives of `n` slots in a sufficiently large set. -/
theorem enumerate {V : Type} {n : ℕ} (S : Finset V) (hn : n ≤ S.card) :
    ∃ f : Fin n ↪ V, ∀ a, f a ∈ S := by
  let g : Fin n → S := fun a => S.equivFin.symm (a.castLE hn)
  exact ⟨⟨fun a => (g a).val, Subtype.val_injective.comp
    (S.equivFin.symm.injective.comp (Fin.castLE_injective hn))⟩, fun a => (g a).property⟩

/-- Pack a block of `k` fresh vertices for every index, keeping all blocks private.
The local construction need only handle forbidden sets within the total budget. -/
theorem packBlocks {E V : Type} [Fintype E] [Nonempty V] {k B : ℕ} (A : Finset V)
    (P : E → (Fin k → V) → Prop) (hB : A.card + Fintype.card E * k ≤ B)
    (make : ∀ e (W : Finset V), W.card + k ≤ B → ∃ f : Fin k → V,
      Injective f ∧ (∀ j, f j ∉ W) ∧ P e f) :
    ∃ g : E → Fin k → V, Injective (uncurry g) ∧ (∀ e j, g e j ∉ A) ∧ ∀ e, P e (g e) := by
  have partialPack (S : Finset E) : ∃ g : E → Fin k → V,
      (∀ e ∈ S, (∀ j, g e j ∉ A) ∧ P e (g e)) ∧
      ∀ e ∈ S, ∀ d ∈ S, ∀ j l, g e j = g d l → (e,j) = (d,l) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ _ => Classical.ofNonempty, by simp⟩
    | @insert e S he ih =>
      obtain ⟨g, hg, hinj⟩ := ih
      let used := (S ×ˢ (univ : Finset (Fin k))).image (uncurry g)
      have memUsed {d} (hd : d ∈ S) (j) : g d j ∈ used :=
        mem_image.mpr ⟨(d,j), mem_product.mpr ⟨hd, mem_univ _⟩, rfl⟩
      have hused : used.card ≤ S.card * k := by
        simpa only [card_product, card_univ, Fintype.card_fin] using
          (card_image_le (s := S ×ˢ (univ : Finset (Fin k))) (f := uncurry g))
      have hs : S.card + 1 ≤ Fintype.card E := by
        simpa [card_insert_of_notMem he] using card_le_univ (insert e S)
      have hk := Nat.mul_le_mul_right k hs
      rw [Nat.add_mul, Nat.one_mul] at hk
      obtain ⟨f, hf, hnew, hP⟩ := make e (A ∪ used) (by
        have := card_union_le A used
        omega)
      let g' (d : E) := if d = e then f else g d
      refine ⟨g', ?_, ?_⟩
      · intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · simpa [g'] using (And.intro (fun j h => hnew j (mem_union_left _ h)) hP :
              (∀ j, f j ∉ A) ∧ P d f)
        · have hde : d ≠ e := fun h => he (h ▸ hd)
          simpa [g', hde] using hg d hd
      · intro a ha b hb j l hab
        by_cases hae : a = e <;> by_cases hbe : b = e
        · subst a; subst b
          exact Prod.ext rfl (hf (by simpa [g'] using hab))
        · subst a
          have hbS := (mem_insert.mp hb).resolve_left hbe
          have h : f j = g b l := by simpa [g', hbe] using hab
          exact (hnew j (mem_union_right _ (h ▸ memUsed hbS l))).elim
        · subst b
          have haS := (mem_insert.mp ha).resolve_left hae
          have h : f l = g a j := by simpa [g', hae] using hab.symm
          exact (hnew l (mem_union_right _ (h ▸ memUsed haS j))).elim
        · exact hinj a ((mem_insert.mp ha).resolve_left hae) b ((mem_insert.mp hb).resolve_left hbe)
            j l (by simpa [g', hae, hbe] using hab)
  obtain ⟨g, hg, hinj⟩ := partialPack univ
  exact ⟨g, fun (a,j) (b,l) h => hinj a (mem_univ _) b (mem_univ _) j l h,
    fun e => (hg e (mem_univ _)).1, fun e => (hg e (mem_univ _)).2⟩

end Erdos571.HeavyRoute
