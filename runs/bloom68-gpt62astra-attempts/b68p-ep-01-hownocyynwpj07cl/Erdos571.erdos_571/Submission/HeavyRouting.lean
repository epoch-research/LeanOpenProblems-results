import Submission.HeavyPaths

/-! Packing edge routes and gluing them to the arms of a terminal scaffold. -/

open SimpleGraph Finset

namespace Erdos571.Work.HeavyAux

variable {W : Type} {G : SimpleGraph W}

/-- A simultaneous packing lemma for given pairs of ends. Ends may be shared;
only the interiors are required to be pairwise disjoint and fresh. -/
theorem pack {E : Type} [Fintype E] {n : ℕ} (x y : E → W) (R : Finset W)
    (fresh : ∀ e (Z : Finset W), Z.card ≤ R.card + Fintype.card E * (n+1) →
      Clean G n (x e) (y e) Z) :
    ∃ p : E → Word W n,
      (∀ e, Route G (p e) ∧ firstV (p e) = x e ∧ lastV (p e) = y e ∧
        ∀ i, InsidePos i → p e i ∉ R) ∧
      ∀ e d i k, InsidePos i → InsidePos k → p e i = p d k → e = d := by
  classical
  have aux (I : Finset E) : ∃ p : E → Word W n,
      (∀ e ∈ I, Route G (p e) ∧ firstV (p e) = x e ∧ lastV (p e) = y e ∧
        ∀ i, InsidePos i → p e i ∉ R) ∧
      ∀ e ∈ I, ∀ d ∈ I, ∀ i k, InsidePos i → InsidePos k → p e i = p d k → e = d := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun e _ => x e, by simp, by simp⟩
    | @insert e I he ih =>
      obtain ⟨p,hp,hsep⟩ := ih
      let used := I.biUnion fun e => univ.image (p e)
      have hused : used.card ≤ Fintype.card E * (n+1) := calc
        _ ≤ I.card * (n+1) := card_biUnion_le_card_mul _ _ _ fun e _ => by
          simpa using (card_image_le (s:=univ) (f:=p e))
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ I)
      obtain ⟨q,hq,hf,hl,hnew⟩ := fresh e (R ∪ used)
        ((card_union_le ..).trans (Nat.add_le_add_left hused _))
      have sep (d : E) (hd : d ∈ I) (i k) (hi : InsidePos i) : q i ≠ p d k := by
        intro h; apply hnew i hi
        rw [h]; exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_image_of_mem _ (mem_univ k)⟩)
      let f (d : E) := if d = e then q else p d
      refine ⟨f, ?_, ?_⟩
      · intro d hd
        rcases mem_insert.mp hd with rfl|hd
        · simpa [f] using And.intro hq (And.intro hf (And.intro hl
            (show ∀ i, InsidePos i → q i ∉ R from fun i hi hm => hnew i hi (mem_union_left _ hm))))
        · have h : d ≠ e := fun h => he (h ▸ hd)
          simpa [f,h] using hp d hd
      · intro b hb d hd i k hi hk eq
        by_cases hbe : b=e <;> by_cases hde : d=e
        · exact hbe.trans hde.symm
        · exact (sep d (mem_of_mem_insert_of_ne hd hde) i k hi (by simpa [f,hbe,hde] using eq)).elim
        · exact (sep b (mem_of_mem_insert_of_ne hb hbe) k i hk (by simpa [f,hbe,hde] using eq.symm)).elim
        · exact hsep b (mem_of_mem_insert_of_ne hb hbe) d (mem_of_mem_insert_of_ne hd hde)
            _ _ hi hk (by simpa [f,hbe,hde] using eq)
  obtain ⟨p,hp,hsep⟩ := aux univ
  exact ⟨p, fun e => hp e (mem_univ _), fun e d => hsep e (mem_univ _) d (mem_univ _)⟩

/-- The short suffixes already routed in the right broom. A suffix includes
its terminal (at position zero) and ends at the original right vertex. The
positions *before* that right vertex occupy the `s` private slots per edge. -/
structure Scaffold (G : SimpleGraph W) (J : Scheme) (s : ℕ) where
  f : AugV J s ↪ W
  attach : ∀ v, G.Adj (f (apex J s (J.side v))) (f (old J s v))
  suf : J.E → Word W s
  steps : ∀ e (i : Fin s), G.Adj (suf e i.castSucc) (suf e i.succ)
  mid_eq : ∀ e (i : Fin s), suf e i.castSucc = f (mid J s e i)
  last_eq : ∀ e, lastV (suf e) = f (old J s (J.dst e))

/-- Even when the length of the arm is zero, its terminal differs from
its edge's source. This is needed for chains with an even number of segments. -/
theorem Scaffold.ends_ne {J : Scheme} {s : ℕ} (A : Scaffold G J s) (e : J.E) :
    A.f (old J s (J.src e)) ≠ firstV (A.suf e) := by
  have h (i : Fin (s+1)) : A.f (old J s (J.src e)) ≠ A.suf e i := by
    induction i using Fin.lastCases with
    | last =>
      change _ ≠ lastV (A.suf e); rw [A.last_eq]
      intro eq
      have he : J.src e = J.dst e := by simpa using A.f.injective eq
      simpa [J.src_side,J.dst_side] using congrArg J.side he
    | cast i => rw [A.mid_eq]; intro eq; cases A.f.injective eq
  exact h 0

/-- Complete a scaffold by routing the common remaining length for every edge.
The cardinality budget reserves the scaffold and all vertices in earlier routes. -/
theorem contains_of_scaffold {J : Scheme} {m s n : ℕ} (hn : n+s=m+1)
    (A : Scaffold G J s)
    (fresh : ∀ e (Z : Finset W), Z.card ≤ Fintype.card (AugV J s) + Fintype.card J.E*(n+1) →
      Clean G n (A.f (old J s (J.src e))) (firstV (A.suf e)) Z) : aug J m ⊑ G := by
  classical
  let R := univ.image A.f
  have hR : R.card ≤ Fintype.card (AugV J s) := by simpa [R] using (card_image_le (s:=univ) (f:=A.f))
  have memR (v) : A.f v ∈ R := mem_image_of_mem _ (mem_univ _)
  obtain ⟨p,hp,hsep⟩ := pack (fun e => A.f (old J s (J.src e))) (fun e => firstV (A.suf e)) R
    (fun e Z hZ => fresh e Z (hZ.trans (Nat.add_le_add_right hR _)))
  let long (e : J.E) := glue hn (p e) (A.suf e)
  let midF (v : J.E × Fin m) := long v.1 v.2.castSucc.succ
  have early (e) (i : Fin m) (hi : i.val+1 < n) :
      midF (e,i) = p e ⟨i.val+1,by omega⟩ := glue_left hn _ _ _ hi.le
  have late (e) (i : Fin m) (hi : n ≤ i.val+1) :
      midF (e,i) = A.f (mid J s e ⟨i.val+1-n,by omega⟩) :=
    (glue_right hn (hp e).2.2.1 i.castSucc.succ hi).trans (A.mid_eq e ⟨i.val+1-n,by omega⟩)
  have away (e) (i : Fin m) (hi : i.val+1 < n) (z) : midF (e,i) ≠ A.f z := by
    rw [early e i hi]; intro eq
    exact (hp e).2.2.2 _ ⟨Nat.succ_pos _,hi⟩ (eq ▸ memR z)
  have hmidF : Function.Injective midF := by
    rintro ⟨e,i⟩ ⟨d,k⟩ eq
    by_cases hi : i.val+1 < n <;> by_cases hk : k.val+1 < n
    · rw [early e i hi,early d k hk] at eq
      obtain rfl := hsep e d _ _ ⟨Nat.succ_pos _,hi⟩ ⟨Nat.succ_pos _,hk⟩ eq
      have hik : i.val+1 = k.val+1 := congrArg (fun t : Fin (n+1) => t.val) ((hp e).1.1 eq)
      have hik' : i=k := Fin.ext (by omega)
      exact Prod.ext rfl hik'
    · rw [late d k (by omega)] at eq; exact (away e i hi _ eq).elim
    · rw [late e i (by omega)] at eq; exact (away d k hk _ eq.symm).elim
    · rw [late e i (by omega), late d k (by omega)] at eq
      have he := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (A.f.injective eq)))
      have hik : i.val+1-n = k.val+1-n := congrArg (fun t : Fin s => t.val) he.2
      have hik' : i=k := Fin.ext (by omega)
      exact Prod.ext he.1 hik'
  have base_sep (z : AugV J s) (hz : ∀ e t, z ≠ mid J s e t) (v) : A.f z ≠ midF v := by
    rcases v with ⟨e,i⟩
    by_cases hi : i.val+1 < n
    · exact (away e i hi _).symm
    · rw [late e i (by omega)]; exact fun he => hz _ _ (A.f.injective he)
  let ap (b : Bool) := A.f (apex J s b)
  let ov (v : J.V) := A.f (old J s v)
  let f : AugV J m ↪ W := ⟨Sum.elim ap (Sum.elim ov midF), by
    apply Function.Injective.sumElim
    · exact A.f.injective.comp Sum.inl_injective
    · apply Function.Injective.sumElim (A.f.injective.comp (Sum.inr_injective.comp Sum.inl_injective)) hmidF
      exact fun _ => base_sep _ (by intros; simp)
    · rintro b (v|v)
      · intro eq; cases A.f.injective eq
      · exact base_sep _ (by intros; simp) _⟩
  have hword (e) (i : Fin (m+2)) : f (pt J m e i) = long e i := by
    refine Fin.cases ?_ (Fin.lastCases ?_ ?_) i
    · exact ((glue_first ..).trans (hp e).2.1).symm
    · rw [show (Fin.last m).succ = Fin.last (m+1) from rfl, pt_last]
      exact ((glue_last hn (hp e).2.2.1).trans (A.last_eq e)).symm
    · intro k; rw [pt_mid]; rfl
  apply aug_contained_of_routing J f (fun v => A.attach v)
  intro e i
  rw [hword,hword]
  exact glue_steps hn (hp e).2.2.1 (hp e).1.2 (A.steps e) i

end Erdos571.Work.HeavyAux
