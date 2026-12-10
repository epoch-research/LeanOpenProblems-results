import Submission.FlagRouteBase

/-! # Bounded fresh packing, and simultaneous realization of robust segments

The tuple-packing argument is adapted from `FlagRoutingEmbed713`'s guard allocator.
Here it is shared by the path and guard constructions. -/
namespace FlagWalk
open Finset Function SimpleGraph

/-- Pack tuples injectively, protecting all old names and all earlier tuples. -/
theorem pack_tuples {A I B V : Type*} [Fintype A] [Fintype I] [Fintype B]
    (old : A ↪ V) (ok : I → (B → V) → Prop) (M : ℕ)
    (size : Fintype.card A + Fintype.card I * Fintype.card B ≤ M)
    (supply : ∀ i (T : Finset V), T.card ≤ M → ∃ e : B ↪ V, ok i e ∧ ∀ j, e j ∉ T) :
    ∃ f : A ⊕ I × B ↪ V, (∀ a, f (.inl a) = old a) ∧ ∀ i, ok i (fun j => f (.inr (i,j))) := by
  classical
  let O := univ.map old
  have pack (S : Finset I) : ∃ E : I → B ↪ V,
      (∀ i ∈ S, ok i (E i) ∧ ∀ j, E i j ∉ O) ∧
      ∀ i ∈ S, ∀ l ∈ S, i ≠ l → ∀ j t, E i j ≠ E l t := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun i => (supply i ∅ (by simp)).choose, by simp, by simp⟩
    | insert i S hi ih =>
      obtain ⟨E, valid, apart⟩ := ih
      let T := O ∪ S.biUnion (fun l => univ.map (E l))
      have count : T.card ≤ M := calc
        _ ≤ O.card + (S.biUnion (fun l => univ.map (E l))).card := card_union_le ..
        _ ≤ O.card + ∑ l ∈ S, (univ.map (E l)).card := Nat.add_le_add_left card_biUnion_le _
        _ = Fintype.card A + S.card*Fintype.card B := by simp [O]
        _ ≤ M := (Nat.add_le_add_left (Nat.mul_le_mul_right _ S.card_le_univ) _).trans size
      obtain ⟨e, good, out⟩ := supply i T count
      have newOld (j : B) {l} (hl : l ∈ S) (t : B) : e j ≠ E l t := by
        intro he
        exact out j (he ▸ mem_union_right _ (mem_biUnion.mpr ⟨l, hl, mem_map.mpr ⟨t, mem_univ _, rfl⟩⟩))
      refine ⟨Function.update E i e, ?_, ?_⟩
      · intro l hl
        rcases mem_insert.mp hl with rfl|hl
        · simpa using And.intro good (fun j (hj : e j ∈ O) => out j (mem_union_left _ hj))
        · simpa only [update_of_ne (ne_of_mem_of_not_mem hl hi)] using valid l hl
      · intro a ha l hl hal j t
        rcases mem_insert.mp ha with rfl|haS <;> rcases mem_insert.mp hl with rfl|hlS
        · exact (hal rfl).elim
        · simpa only [update_self, update_of_ne hal.symm] using newOld j hlS t
        · simpa only [update_self, update_of_ne hal] using (newOld t haS j).symm
        · simpa only [update_of_ne (ne_of_mem_of_not_mem hlS hi), update_of_ne (ne_of_mem_of_not_mem haS hi)]
            using apart _ haS _ hlS hal j t
  obtain ⟨E, valid, apart⟩ := pack univ
  let f (t : I × B) := E t.1 t.2
  have inj : Injective f := by
    rintro ⟨i,j⟩ ⟨l,t⟩ he
    by_cases h : i = l
    · subst l; exact Prod.ext rfl ((E i).injective he)
    · exact (apart i (mem_univ i) l (mem_univ l) h j t he).elim
  have sep (a) (t : I × B) : old a ≠ f t := by
    intro he
    exact (valid t.1 (mem_univ _)).2 t.2 (mem_map.mpr ⟨a, mem_univ _, he⟩)
  exact ⟨⟨Sum.elim old f, old.injective.sumElim inj sep⟩, fun _ => rfl, fun i => (valid i (mem_univ i)).1⟩

abbrev Interior (ell : ℕ) := {t : Fin (ell+1) // t ≠ 0 ∧ t ≠ Fin.last ell}

abbrev Packed (A I : Type*) (ell : ℕ) := A ⊕ I × Interior ell

variable {A I V : Type*} {G : SimpleGraph V} {C : Complex G} {ell : ℕ}

def packedFlags (a : A → C.F) (w : I → Fin (ell+1) → C.F) : Packed A I ell → C.F
  | .inl v => a v
  | .inr (i,t) => w i t.val

private def packedKey : Packed A I ell × Bool → (A × Bool) ⊕ I × (Interior ell × Bool)
  | (.inl a,b) => .inl (a,b)
  | (.inr (i,t),b) => .inr (i,t,b)

private theorem packedKey_injective : Injective (@packedKey A I ell) := by
  rintro ⟨a|⟨i,t⟩,b⟩ ⟨c|⟨j,s⟩,d⟩ h <;> simp_all [packedKey]

/-- Realize all segments at once. The only shared states are the designated coarse nodes:
both coordinates of every internal flag are fresh even against the opposite coordinates. -/
theorem pack_paths [Fintype A] [Fintype I] {M : ℕ} (a : A → C.F) (src dst : I → A)
    (inj : Injective (labels C a))
    (budget : Fintype.card (A × Bool) + Fintype.card I * Fintype.card (Interior ell × Bool) ≤ M)
    (good : ∀ i, Compatible C ell M (a (src i)) (a (dst i))) :
    ∃ w : I → Fin (ell+1) → C.F,
      (∀ i, w i 0 = a (src i) ∧ w i (Fin.last ell) = a (dst i) ∧
        ∀ j : Fin ell, Cross C (w i j.castSucc) (w i j.succ)) ∧
      Injective (labels C (packedFlags a w)) := by
  classical
  let old : A × Bool ↪ V := ⟨labels C a,inj⟩
  let ok (i : I) (b : Interior ell × Bool → V) := ∃ u : Fin (ell+1) → C.F,
    u 0 = a (src i) ∧ u (Fin.last ell) = a (dst i) ∧
    (∀ j : Fin ell, Cross C (u j.castSucc) (u j.succ)) ∧
    ∀ t : Interior ell × Bool, labels C u (t.1.val,t.2) = b t
  obtain ⟨f,prev,valid⟩ := pack_tuples old ok M budget (by
    intro i B hB
    obtain ⟨u,s,d,ad,ui,out⟩ := good i B hB
    exact ⟨⟨_,ui.comp (Subtype.val_injective.prodMap injective_id)⟩,
      ⟨u,s,d,ad,fun _ => rfl⟩,fun t => out t.1 t.1.prop.1 t.1.prop.2 t.2⟩)
  choose w start finish adj coord using valid
  refine ⟨w, fun i => ⟨start i,finish i,adj i⟩, ?_⟩
  have eqn : labels C (packedFlags a w) = f ∘ packedKey := by
    funext z
    rcases z with ⟨v|⟨i,t⟩,b⟩
    · exact (prev (v,b)).symm
    · exact coord i (t,b)
  rw [eqn]
  exact f.injective.comp packedKey_injective

end FlagWalk
