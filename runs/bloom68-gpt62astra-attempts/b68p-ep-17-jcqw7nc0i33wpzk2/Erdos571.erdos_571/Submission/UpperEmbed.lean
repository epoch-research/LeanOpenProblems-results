import Submission.UpperLight

namespace E571.UpperProof
open Finset
variable {W : Type} {F : Frame} {k : ℕ} {G : SimpleGraph W}

structure Core (F : Frame) (G : SimpleGraph W) where
  f : (Bool ⊕ F.V) ↪ W
  adj : ∀ v, G.Adj (f (.inl (F.col v))) (f (.inr v))

def mkCore (pole : Bool → W) (old : F.V → W) (hp : Function.Injective pole) (hv : Function.Injective old)
    (hd : ∀ s v, pole s ≠ old v) (ha : ∀ v, G.Adj (pole (F.col v)) (old v)) : Core F G where
  f := ⟨Sum.elim pole old, by
    rintro (s|v) (s'|v') h
    · exact congrArg Sum.inl (hp h)
    · exact (hd _ _ h).elim
    · exact (hd _ _ h.symm).elim
    · exact congrArg Sum.inr (hv h)⟩
  adj := ha

def inner (p : Tuple W (k+1)) (i : Fin k) := p ⟨i.val+1, by omega⟩

theorem anchored_routes (C : Core F G) (p : F.E → Tuple W (k+1))
    (hstep : ∀ e, Steps G (p e)) (hx : ∀ e, first (p e) = C.f (.inr (F.src e)))
    (hy : ∀ e, last (p e) = C.f (.inr (F.dst e)))
    (hdis : ∀ u e i, C.f u ≠ inner (p e) i)
    (hinj : Function.Injective (fun z : F.E × Fin k => inner (p z.1) z.2)) : F.Anchored k G := by
  let f : F.Nodes k → W := Sum.elim (fun s => C.f (.inl s))
    (Sum.elim (fun v => C.f (.inr v)) (fun z => inner (p z.1) z.2))
  have hf : Function.Injective f := by
    rintro (s|v|u) (t|w|z) h
    · exact congrArg Sum.inl (Sum.inl.inj (C.f.injective h))
    · nomatch C.f.injective h
    · exact (hdis _ _ _ h).elim
    · nomatch C.f.injective h
    · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj (C.f.injective h))
    · exact (hdis _ _ _ h).elim
    · exact (hdis _ _ _ h.symm).elim
    · exact (hdis _ _ _ h.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (hinj h)
  have hal (e) (i : Fin (k+2)) : f (F.along k e i) = p e i := by
    unfold Frame.along
    split_ifs with h h'
    · have he : i = 0 := Fin.ext h; subst i; exact (hx e).symm
    · change p e ⟨i.val-1+1,_⟩ = p e i; congr 1; apply Fin.ext; simp; omega
    · have he : i = Fin.last (k+1) := Fin.ext (by simp; omega); subst i; exact (hy e).symm
  exact ⟨⟨f,hf⟩,C.adj,fun e i => by change G.Adj (f _) (f _); simp only [hal]; exact hstep e i⟩

def reserve (F : Frame) (k : ℕ) := (2 + Fintype.card F.V) + Fintype.card F.E * k

theorem anchored_robust (C : Core F G) (h : ∀ e, Robust G (k+1) (C.f (.inr (F.src e))) (C.f (.inr (F.dst e))) (reserve F k)) : F.Anchored k G := by
  classical
  let Used (p : Tuple W (k+1)) := univ.image (inner p)
  let good (e : F.E) (q : Tuple W (k+1)) := Valid G q ∧ first q = C.f (.inr (F.src e)) ∧ last q = C.f (.inr (F.dst e))
  have aux (s : Finset F.E) : ∃ p : F.E → Tuple W (k+1), (∀ e ∈ s, good e (p e)) ∧
      (∀ e ∈ s, ∀ i u, inner (p e) i ≠ C.f u) ∧
      (∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → ∀ i i', inner (p e) i ≠ inner (p e') i') := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => C.f (.inl false),by simp⟩
    | @insert e s he ih =>
      obtain ⟨p,hp,hd,hi⟩ := ih
      let T := (univ.image C.f) ∪ (s.biUnion (fun a => Used (p a)))
      have hc : T.card ≤ reserve F k := by
        refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans_eq (by simp)) (card_biUnion_le.trans ?_))
        calc ∑ a ∈ s, (Used (p a)).card ≤ ∑ _a ∈ s, k := sum_le_sum (fun _ _ => card_image_le.trans_eq (by simp))
             _ ≤ Fintype.card F.E * k := by simpa using Nat.mul_le_mul_right k (card_le_univ s)
      obtain ⟨q,hv,hx,hy,hT⟩ := h e T hc
      have havoid (i : Fin k) : inner q i ∉ T := hT ⟨i.val+1,by omega⟩ ⟨by simp,by simp⟩
      have havo (i : Fin k) (u) : inner q i ≠ C.f u := fun eq => havoid i (mem_union_left _ (mem_image.mpr ⟨u,mem_univ _,eq.symm⟩))
      have hsep (a) (ha : a ∈ s) (i i') : inner q i ≠ inner (p a) i' := fun eq => havoid i
        (mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨i',mem_univ _,eq.symm⟩⟩))
      refine ⟨Function.update p e q,?_,?_,?_⟩
      · intro a ha; rcases mem_insert.mp ha with rfl|ha
        · simpa using (show good a q from ⟨hv,hx,hy⟩)
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem ha he)] using hp a ha
      · intro a ha; rcases mem_insert.mp ha with rfl|ha
        · simpa using havo
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem ha he)] using hd a ha
      · intro a ha b hb hn; rcases mem_insert.mp ha with rfl|has <;> rcases mem_insert.mp hb with rfl|hbs
        · contradiction
        · simpa [Function.update_of_ne hn.symm] using hsep b hbs
        · simpa [Function.update_of_ne hn] using fun i j => (hsep a has j i).symm
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem has he),Function.update_of_ne (ne_of_mem_of_not_mem hbs he)] using hi a has b hbs hn
  obtain ⟨p,hp,hd,hi⟩ := aux univ
  refine anchored_routes C p (fun e => (hp e (mem_univ _)).1.2) (fun e => (hp e (mem_univ _)).2.1) (fun e => (hp e (mem_univ _)).2.2)
    (fun u e i => (hd e (mem_univ _) i u).symm) ?_
  rintro ⟨e,i⟩ ⟨a,j⟩ hh
  obtain rfl : e=a := by by_contra he; exact hi e (mem_univ _) a (mem_univ _) he i j hh
  have he := (hp e (mem_univ _)).1.1 hh
  have hei : i = j := Fin.ext (by have := congrArg Fin.val he; change i.val+1 = j.val+1 at this; omega)
  subst j; rfl
end E571.UpperProof
