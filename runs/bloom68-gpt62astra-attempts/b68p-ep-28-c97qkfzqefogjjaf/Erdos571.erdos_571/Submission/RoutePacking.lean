import Submission.PathDefs

namespace E571.Routing
open SimpleGraph Finset
open scoped Classical
noncomputable section

/-- The positions that must be private in a single rich path. -/
abbrev Inside (l : ℕ) := {r : Fin (l+1) // r ≠ 0 ∧ r ≠ Fin.last l}
abbrev Expanded (C A : Type) (l : ℕ) := C ⊕ (A × Inside l)

/-- A subdivided segment uses the prescribed vertices at its two ends. -/
def bead {C A : Type} {l : ℕ} (x y : A → C) (a : A) (r : Fin (l+1)) : Expanded C A l :=
  if hz : r = 0 then .inl (x a) else if he : r = Fin.last l then .inl (y a)
    else .inr (a,⟨r,hz,he⟩)

@[simp] theorem bead_zero {C A : Type} {l : ℕ} (x y : A → C) (a : A) :
    bead x y a (0 : Fin (l+1)) = .inl (x a) := dif_pos rfl

theorem bead_last {C A : Type} {l : ℕ} (hl : 0 < l) (x y : A → C) (a : A) :
    bead x y a (Fin.last l) = .inl (y a) := by
  have h : Fin.last l ≠ 0 := fun he => hl.ne' (congrArg Fin.val he)
  simp [bead, h]

variable {W : Type} {G : SimpleGraph W} {l M : ℕ}

/-- A forbidden vertex can rule out at most one alternative at its interior. -/
private theorem rich_avoid {x y : W} (B : Finset W) (hb : B.card < M) (hr : Rich G l M x y) :
    ∃ p : Vec W l, IsPath G p ∧ p 0 = x ∧ p (Fin.last l) = y ∧ ∀ r : Inside l, p r.val ∉ B := by
  obtain ⟨p,hp,hd⟩ := hr
  by_cases ok : ∃ a, ∀ r : Inside l, p a r.val ∉ B
  · obtain ⟨a,ha⟩ := ok
    exact ⟨p a,(hp a).1,(hp a).2.1,(hp a).2.2,ha⟩
  push Not at ok
  choose r hit using ok
  let kill (a : Fin M) : B := ⟨p a (r a).val,hit a⟩
  have hi : Function.Injective kill := by
    intro a b h
    by_contra hn
    exact hd a b hn _ _ (r a).property.1 (r a).property.2 (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective kill hi
  simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega

variable {C A : Type} [Fintype C] [Fintype A]

/-- Greedily choose one path per segment. All prescribed vertices, including
those not incident to the current segment, are forbidden to its interior. -/
theorem expand_paths (f : C ↪ W) (x y : A → C) (hr : ∀ a, Rich G l M (f (x a)) (f (y a)))
    (cap : Fintype.card C + Fintype.card A * (l+1) < M) :
    ∃ g : Expanded C A l ↪ W, (∀ c, g (.inl c) = f c) ∧
      ∀ a (r : Fin l), G.Adj (g (bead x y a r.castSucc)) (g (bead x y a r.succ)) := by
  classical
  let Good (a : A) (p : Vec W l) := IsPath G p ∧ p 0 = f (x a) ∧ p (Fin.last l) = f (y a) ∧
    ∀ (r : Inside l) c, p r.val ≠ f c
  have pack (s : Finset A) : ∃ p : A → Vec W l, (∀ a ∈ s, Good a (p a)) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ r t : Inside l, p a r.val ≠ p b t.val := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun a _ => f (x a),by simp,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨p,hp,hd⟩ := ih
      let core := univ.image (f : C → W)
      let used := (s ×ˢ (univ : Finset (Fin (l+1)))).image (fun ar => p ar.1 ar.2)
      have h₁ : core.card ≤ Fintype.card C := by simpa [core] using card_image_le (s := univ) (f := (f : C → W))
      have h₂ : used.card ≤ Fintype.card A * (l+1) := calc
        used.card ≤ (s ×ˢ (univ : Finset (Fin (l+1)))).card := card_image_le
        _ = s.card * (l+1) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ s.card_le_univ
      obtain ⟨z,hz,hx,hy,hfree⟩ := rich_avoid (core ∪ used) ((card_union_le ..).trans_lt
        ((Nat.add_le_add h₁ h₂).trans_lt cap)) (hr a)
      have good : Good a z := ⟨hz,hx,hy,fun r c eq => hfree r (eq ▸ mem_union_left _
        (mem_image_of_mem _ (mem_univ c)))⟩
      have fresh (b : A) (hb : b ∈ s) (r t : Inside l) : z r.val ≠ p b t.val := fun eq =>
        hfree r (eq ▸ mem_union_right _ (mem_image.mpr ⟨(b,t.val),mem_product.mpr ⟨hb,mem_univ t.val⟩,rfl⟩))
      let p' (b : A) := if b = a then z else p b
      have same {b} (hb : b ∈ s) : p' b = p b := if_neg (fun (eq : b = a) => ha (eq ▸ hb))
      have new_eq : p' a = z := if_pos rfl
      refine ⟨p',?_,?_⟩
      · intro b hb; rcases mem_insert.mp hb with rfl | hb
        · rwa [new_eq]
        · rw [same hb]; exact hp b hb
      · intro b hb c hc hbc r t
        rcases mem_insert.mp hb with rfl | hb' <;> rcases mem_insert.mp hc with rfl | hc'
        · exact (hbc rfl).elim
        · rw [new_eq,same hc']; exact fresh _ hc' _ _
        · rw [new_eq,same hb']; exact (fresh _ hb' _ _).symm
        · rw [same hb',same hc']; exact hd _ hb' _ hc' hbc _ _
  obtain ⟨p,hp,hd⟩ := pack univ
  have good (a : A) := hp a (mem_univ a)
  let ins (ar : A × Inside l) := p ar.1 ar.2.val
  have ii : Function.Injective ins := by
    rintro ⟨a,r⟩ ⟨b,t⟩ h
    by_cases eq : a = b
    · subst b; exact Prod.ext rfl (Subtype.ext ((good a).1.1 h))
    · exact (hd _ (mem_univ _) _ (mem_univ _) eq r t h).elim
  let g : Expanded C A l ↪ W := ⟨Sum.elim f ins, f.injective.sumElim ii
    (fun c ar => ((good ar.1).2.2.2 ar.2 c).symm)⟩
  have val (a : A) (r : Fin (l+1)) : g (bead x y a r) = p a r := by
    by_cases hz : r = 0
    · subst r; exact (good a).2.1.symm
    · by_cases he : r = Fin.last l
      · subst r; simp only [bead, dif_neg hz]; exact (good a).2.2.1.symm
      · simp only [bead, dif_neg hz, dif_neg he]; rfl
  refine ⟨g,fun _ => rfl,?_⟩
  intro a r; rw [val,val]; exact (good a).1.2 r

end
end E571.Routing
