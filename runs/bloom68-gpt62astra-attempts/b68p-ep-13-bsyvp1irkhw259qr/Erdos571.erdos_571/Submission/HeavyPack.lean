import Submission.HeavyPath

/-! Realize finitely many requested links with disjoint interiors. Requests
are indexed by edge labels, not vertex pairs. -/
namespace T571.HeavyAux
open Finset SimpleGraph
open scoped Classical
variable {X : Type} {G : SimpleGraph X}

def inside {m : ℕ} (i : Fin m) : Fin (m+1+1) := ⟨i.val+1,by omega⟩

theorem inside_inj {m : ℕ} : Function.Injective (inside : Fin m → _) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [inside] at this
  omega

theorem Realizes.inside_fresh {m : ℕ} {p : Seq X (m+1)} {x y : X} {Z : Finset X}
    (h : Realizes G Z x y p) (i : Fin m) : p (inside i) ∉ Z := h.fresh _ (by simp [inside]) (by
      dsimp [inside]; omega)

theorem pack [Nonempty X] {E : Type} [Fintype E] (m M : ℕ) (Z : Finset X) (s t : E → X)
    (hb : Z.card + Fintype.card E*(m+2) ≤ M) (hne : ∀ e, s e ≠ t e)
    (h : ∀ e, Link G (m+1) M (s e) (t e)) :
    ∃ p : E → Seq X (m+1), (∀ e, Realizes G Z (s e) (t e) (p e)) ∧
      Function.Injective (fun ei : E × Fin m ↦ p ei.1 (inside ei.2)) := by
  classical
  have go (U : Finset E) : ∃ p : E → Seq X (m+1),
      (∀ e ∈ U, Realizes G Z (s e) (t e) (p e)) ∧
      ∀ e ∈ U, ∀ f ∈ U, ∀ i i', p e (inside i) = p f (inside i') → e=f ∧ i=i' := by
    induction U using Finset.induction_on with
    | empty => exact ⟨fun _ _ ↦ Classical.choice ‹Nonempty X›, by simp, by simp⟩
    | @insert e U he ih =>
      obtain ⟨p,hp,hsep⟩ := ih
      let W := Z ∪ U.biUnion (fun f ↦ univ.image (p f))
      have hW : W.card ≤ M := calc
        _ ≤ Z.card+(U.biUnion (fun f ↦ univ.image (p f))).card := card_union_le ..
        _ ≤ Z.card+U.card*(m+2) := Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ (fun f _ ↦
          by simpa using (card_image_le (f := p f) (s := univ)))) _
        _ ≤ Z.card + Fintype.card E*(m+2) := Nat.add_le_add_left (Nat.mul_le_mul_right _ U.card_le_univ) _
        _ ≤ M := hb
      obtain ⟨q,hq⟩ := h e (hne e) W hW
      have hq' : Realizes G Z (s e) (t e) q := ⟨hq.path,hq.start,hq.stop,fun i hi hj hz ↦
        hq.fresh i hi hj (mem_union_left _ hz)⟩
      have hmiss (f : E) (hf : f ∈ U) (i l : Fin m) : q (inside i) ≠ p f (inside l) := by
        intro eq
        apply hq.inside_fresh i
        exact eq ▸ mem_union_right _ (mem_biUnion.mpr ⟨f,hf,mem_image_of_mem _ (mem_univ _)⟩)
      let p' := Function.update p e q
      refine ⟨p',?_,?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hU
        · simpa [p'] using hq'
        · have hfe : f ≠ e := fun eq ↦ he (eq ▸ hU)
          simpa [p',hfe] using hp f hU
      · intro f hf g hg i l eq
        by_cases hfe : f=e
        · subst f
          by_cases hge : g=e
          · subst g
            exact ⟨rfl,inside_inj (hq.path.1 (by simpa [p'] using eq))⟩
          · have hg' := (mem_insert.mp hg).resolve_left hge
            exact False.elim (hmiss g hg' i l (by simpa [p',hge] using eq))
        · have hf' := (mem_insert.mp hf).resolve_left hfe
          by_cases hge : g=e
          · subst g
            exact False.elim (hmiss f hf' l i (by simpa [p',hfe] using eq.symm))
          · exact hsep f hf' g ((mem_insert.mp hg).resolve_left hge) i l (by simpa [p',hfe,hge] using eq)
  obtain ⟨p,hp,hs⟩ := go univ
  refine ⟨p,fun e ↦ hp e (mem_univ _),?_⟩
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  obtain ⟨rfl,rfl⟩ := hs e (mem_univ _) f (mem_univ _) i j h
  rfl

end T571.HeavyAux
