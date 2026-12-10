import Submission.PathBasic

/-! Assembly of simultaneous internally fresh routes into the slots of a model. -/
namespace E571
open Finset StringPath

open scoped Classical in
/-- Old branches and the two distinct apices, with no collisions. -/
structure Anchors (S : Shape) {V : Type} (G : SimpleGraph V) where
  point : Bool ⊕ S.V ↪ V
  adj : ∀ v, G.Adj (point (.inl (S.side v))) (point (.inr v))

namespace Anchors
variable {S : Shape} {V : Type} {G : SimpleGraph V}

open scoped Classical in
noncomputable def used (A : Anchors S G) : Finset V := univ.image A.point

open scoped Classical in
theorem card_used (A : Anchors S G) : A.used.card = 2 + Fintype.card S.V := by
  rw [used, card_image_of_injective _ A.point.injective]; simp

open scoped Classical in
/-- Make a model from routed edges; the fresh pieces are indexed only by interior slots. -/
theorem model (A : Anchors S G) (l : ℕ) (p : S.E → StringPath V (l+1))
    (hl : ∀ i, first (p i) = A.point (.inr (S.left i)))
    (hr : ∀ i, last (p i) = A.point (.inr (S.right i)))
    (he : ∀ i, Edges G (p i))
    (hf : ∀ i (r : Fin l), p i r.castSucc.succ ∉ A.used)
    (hi : Function.Injective (fun x : S.E × Fin l => p x.1 x.2.castSucc.succ)) : Model S l G := by
  let f : Slots S l → V := Sum.elim (fun b => A.point (.inl b)) <|
    Sum.elim (fun v => A.point (.inr v)) (fun x => p x.1 x.2.castSucc.succ)
  have hne (a : Bool ⊕ S.V) (x : S.E × Fin l) : A.point a ≠ p x.1 x.2.castSucc.succ := by
    intro e; apply hf; exact e ▸ mem_image_of_mem A.point (mem_univ a)
  have hfinj : Function.Injective f := by
    rintro (a | (a | a)) (b | (b | b)) e <;> dsimp [f] at e
    · simpa using A.point.injective e
    · cases A.point.injective e
    · exact (hne _ _ e).elim
    · cases A.point.injective e
    · simpa using A.point.injective e
    · exact (hne _ _ e).elim
    · exact (hne _ _ e.symm).elim
    · exact (hne _ _ e.symm).elim
    · simp [hi e]
  have hp (i : S.E) (r : Fin (l+2)) : f (pos S l i r) = p i r := by
    refine Fin.cases (hl i).symm (fun j => ?_) r
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simp only [pos, Fin.cases_succ, Fin.lastCases_last]
      exact (hr i).symm
    · simp [f, pos, middle]
  exact ⟨⟨f,hfinj⟩, A.adj, fun i r => by change G.Adj (f _) (f _); rw [hp, hp]; exact he i r⟩

end Anchors

open scoped Classical in
/-- Greedy simultaneous choice. A witness of type `T` spends `|J|` new vertices. -/
theorem fresh_witnesses {I J T V : Type} [Fintype I] [Fintype J] [Nonempty T]
    (v : T → J → V) (P : I → T → Prop) (base : Finset V)
    (h : ∀ i (Z : Finset V), Z.card ≤ base.card + Fintype.card I * Fintype.card J →
      ∃ t, P i t ∧ Function.Injective (v t) ∧ ∀ j, v t j ∉ Z) :
    ∃ f : I → T, (∀ i, P i (f i)) ∧ (∀ i j, v (f i) j ∉ base) ∧
      Function.Injective (fun x : I × J => v (f x.1) x.2) := by
  suffices H : ∀ s : Finset I, ∃ f : I → T, (∀ i ∈ s, P i (f i)) ∧
      (∀ i ∈ s, ∀ j, v (f i) j ∉ base) ∧ Set.InjOn (fun x : I × J => v (f x.1) x.2) (s ×ˢ univ) by
    obtain ⟨f,h₁,h₂,h₃⟩ := H univ
    exact ⟨f, by simpa using h₁, by simpa using h₂, fun _ _ => h₃ (by simp) (by simp)⟩
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary T, by simp, by simp, by simp⟩
  | @insert i s his ih =>
    obtain ⟨f,hf,hb,hin⟩ := ih
    let used := (s ×ˢ (univ : Finset J)).image (fun x => v (f x.1) x.2)
    have hc : used.card ≤ Fintype.card I * Fintype.card J := card_image_le.trans
      (by rw [card_product, card_univ]; exact Nat.mul_le_mul_right _ (card_le_univ _))
    obtain ⟨t,hp,ht,hj⟩ := h i (base ∪ used) ((card_union_le ..).trans (Nat.add_le_add_left hc _))
    let f' := Function.update f i t
    have hdiff {a : I} (ha : a ∈ s) : a ≠ i := fun e => his (e ▸ ha)
    have miss {a : I} (ha : a ∈ s) (b c : J) : v t c ≠ v (f a) b := by
      intro e; apply hj c; rw [e]; exact mem_union_right _ (mem_image.2 ⟨(a,b), mem_product.2 ⟨ha,mem_univ b⟩,rfl⟩)
    refine ⟨f', ?_, ?_, ?_⟩
    · intro a ha; rcases mem_insert.1 ha with rfl | ha
      · simpa [f'] using hp
      · simpa [f', hdiff ha] using hf a ha
    · intro a ha b; rcases mem_insert.1 ha with rfl | ha
      · simpa [f'] using (fun hb => hj b (mem_union_left used hb) : v t b ∉ base)
      · simpa [f', hdiff ha] using hb a ha b
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd
      rcases mem_insert.1 hab.1 with rfl | ha <;> rcases mem_insert.1 hcd.1 with rfl | hc
      · simp [f', ht.eq_iff]
      · simp [f', hdiff hc, miss hc d b]
      · simp [f', hdiff ha, (miss ha b d).symm]
      · simpa [f', hdiff ha, hdiff hc] using hin (x₁ := (a,b)) (x₂ := (c,d)) ⟨ha,mem_univ b⟩ ⟨hc,mem_univ d⟩

open scoped Classical in
theorem Anchors.model_flexible {S : Shape} {V : Type} {G : SimpleGraph V} (A : Anchors S G) (l : ℕ)
    (h : ∀ i (Z : Finset V), Z.card ≤ 2 + Fintype.card S.V + Fintype.card S.E * l →
      Link G (l+1) (A.point (.inr (S.left i))) (A.point (.inr (S.right i))) Z) : Model S l G := by
  have : Nonempty (StringPath V (l+1)) := ⟨fun _ => A.point (.inl false)⟩
  obtain ⟨p,hp,hf,hi⟩ := fresh_witnesses (I := S.E) (J := Fin l)
    (fun (p : StringPath V (l+1)) r => p r.castSucc.succ)
    (fun i p => first p = A.point (.inr (S.left i)) ∧ last p = A.point (.inr (S.right i)) ∧ Edges G p)
    A.used (by
      intro i Z hz; rw [A.card_used, Fintype.card_fin] at hz
      obtain ⟨p,ha,hb,he,hin,hclear⟩ := h i Z hz
      exact ⟨p, ⟨ha,hb,he⟩, fun _ _ eq => Fin.castSucc_injective _ (Fin.succ_injective _ (hin eq)),
        fun j => hclear j.castSucc.succ (by simp) (by simp)⟩)
  exact A.model l p (fun i => (hp i).1) (fun i => (hp i).2.1) (fun i => (hp i).2.2) hf hi

end E571
