import Submission.CapturePins

/-! # From seven point patches at independent line anchors to the actual exterior matching

We overprovide one spread triple per line in each patch, and restrict afterwards. In
particular the two degree-two lines do not lose their third switch. -/
namespace E713.Capture
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} {Γ G : SimpleGraph V}

/-- On each line, the point stage supplying the three nonhub slots. -/
def stage : Ln → Fin 3 → Pt := ![![0,1,4], ![2,3,4], ![0,2,5], ![1,3,5],
  ![0,3,6], ![1,2,6], ![4,5,0], ![4,6,0]]
private lemma stage_inj : ∀ (l : Ln), Injective (stage l) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma routing : ∀ p l, (p,l) ∈ flags → ∃ i, stage l i = p ∧ lslot p l = i.succ := by decide

abbrev Patch := Fan ⊕ Ln × Fin 3
private abbrev Site := Ln ⊕ Pt × Patch
private def site : GroupId × Fan → Site
  | (.inl p,q) => .inr (p,.inl q)
  | (.inr l,.inl _) => .inl l
  | (.inr l,.inr (i,j)) => .inr (stage l i,.inr (l,j))
private lemma site_inj : Injective site := by
  rintro ⟨p|l,q⟩ ⟨p'|l',q'⟩ e
  all_goals rcases q with ⟨⟩|⟨i,j⟩ <;> rcases q' with ⟨⟩|⟨i',j'⟩ <;> simp_all [site]
  obtain ⟨h,rfl,_⟩ := e; exact stage_inj _ h

structure PatchEdges (Γ : SimpleGraph V) (t : Ln → V) (p : Pt) (f : Patch → V) : Prop where
  fan : FanEdges Γ (fun q => f (.inl q))
  join : ∀ l, Γ.Adj (f (.inl (terminal (pslot p l)))) (f (.inr (l,0)))
  square : ∀ l (j : Fin 2), Γ.Adj (t l) (f (.inr (l,j.succ))) ∧ Γ.Adj (f (.inr (l,0))) (f (.inr (l,j.succ)))

/-- The forbidden set includes labels of *all* previously placed patches and anchors. -/
theorem central_of_patches (t : Ln ↪ V) (step : ∀ p (T : Finset V), T.card ≤ 300 →
    ∃ f, Injective f ∧ (∀ q, f q ∉ T) ∧ PatchEdges Γ t p f) : Nonempty (Central Γ) := by
  let : Nonempty V := ⟨t 0⟩
  obtain ⟨f,hf,hn,he⟩ := pack (univ.image t) 300 (by simp [card_image_of_injective _ t.injective,Pt,Ln,Fan,Patch])
    (PatchEdges Γ t) step
  let u : Site → V := Sum.elim t (uncurry f)
  have ui : Injective u := by
    rintro (l|⟨p,q⟩) (l'|⟨p',q'⟩) e
    · exact congrArg Sum.inl (t.injective e)
    · exact (hn p' q' (show f p' q' ∈ univ.image t by rw [← (show t l = f p' q' from e)]; simp)).elim
    · exact (hn p q (show f p q ∈ univ.image t by rw [(show f p q = t l' from e)]; simp)).elim
    · exact congrArg Sum.inr (hf (a₁ := (_, _)) (a₂ := (_, _)) e)
  refine ⟨⟨⟨u ∘ site,ui.comp site_inj⟩, ?_, ?_⟩⟩
  · rintro (p|l) i j
    · exact (he p).fan i j
    · exact (he (stage l i)).square l j
  · intro p l h; obtain ⟨i,hi,hl⟩ := routing _ _ h
    rw [hl]; subst p; exact (he _).join l

/-- Assemble one patch from separate choices of the point fan, spread slots and witnesses. -/
lemma patch_of_parts {p : Pt} {t : Ln → V} {T : Finset V} (b : Fan → V) (s : Ln → V) (w : Ln × Fin 2 → V)
    (bi : Injective b) (si : Injective s) (wi : Injective w)
    (bs : ∀ l q, s l ≠ b q) (bw : ∀ j q, w j ≠ b q) (sw : ∀ j l, w j ≠ s l)
    (bt : ∀ q, b q ∉ T) (st : ∀ l, s l ∉ T) (wt : ∀ j, w j ∉ T)
    (fan : FanEdges Γ b) (join : ∀ l, Γ.Adj (b (terminal (pslot p l))) (s l))
    (edges : ∀ l j, Γ.Adj (t l) (w (l,j)) ∧ Γ.Adj (s l) (w (l,j))) :
    ∃ f, Injective f ∧ (∀ q, f q ∉ T) ∧ PatchEdges Γ t p f := by
  let f : Patch → V := Sum.elim b (fun (l,j) => Fin.cases (s l) (fun i => w (l,i)) j)
  have inj : Injective f := by
    rintro (q|⟨l,j⟩) (q'|⟨l',j'⟩) e
    · exact congrArg _ (bi e)
    · cases j' using Fin.cases with
      | zero => exact (bs _ _ e.symm).elim
      | succ i => exact (bw _ _ e.symm).elim
    · cases j using Fin.cases with
      | zero => exact (bs _ _ e).elim
      | succ i => exact (bw _ _ e).elim
    · cases j using Fin.cases <;> cases j' using Fin.cases
      · simp [si e]
      · exact (sw _ _ e.symm).elim
      · exact (sw _ _ e).elim
      · rename_i i j
        exact congrArg (fun q : Ln × Fin 2 => Sum.inr (q.1,q.2.succ)) (wi (a₁ := (l,i)) (a₂ := (l',j)) e)
  refine ⟨f,inj,?_,fan,join,edges⟩
  rintro (q|⟨l,j⟩)
  · exact bt _
  · cases j using Fin.cases
    · exact st _
    · exact wt _

/-- A point fan can be grown one branch at a time at a fixed block `b₀`. Row columns
are the opposite block and the two adjacent labels. -/
lemma fan_of_branches [Nonempty V] (T : Finset V) (b₀ : V) (hb : b₀ ∉ T)
    (big : V → Prop) (bBig : big b₀)
    (step : ∀ K : Finset V, K.card ≤ 10 → ∃ f : Fin 3 → V, Injective f ∧
      (∀ j, f j ∉ T ∪ K) ∧ big (f 0) ∧ ∀ j : Fin 2, Γ.Adj b₀ (f j.succ) ∧ Γ.Adj (f 0) (f j.succ)) :
    ∃ b : Fan → V, Injective b ∧ (∀ q, b q ∉ T) ∧ FanEdges Γ b ∧ ∀ s, big (b (terminal s)) := by
  obtain ⟨g,hg,hF,hP⟩ := pack (I := Fin 3) (J := Fin 3) ({b₀} : Finset V) 10 (by simp)
    (fun _ f => (∀ j, f j ∉ T) ∧ big (f 0) ∧ ∀ j : Fin 2, Γ.Adj b₀ (f j.succ) ∧ Γ.Adj (f 0) (f j.succ)) (by
      intro _ K hk; obtain ⟨f,hi,hn,he⟩ := step K hk
      exact ⟨f,hi,fun j h => hn j (mem_union_right _ h),fun j h => hn j (mem_union_left _ h),he⟩)
  let b : Fan → V := Sum.elim (fun _ => b₀) (uncurry g)
  refine ⟨b,?_,?_,fun i => (hP i).2.2,?_⟩
  · rintro (⟨⟩|⟨i,j⟩) (⟨⟩|⟨k,l⟩) e
    · rfl
    · exact (hF k l (mem_singleton.mpr e.symm)).elim
    · exact (hF i j (mem_singleton.mpr e)).elim
    · exact congrArg Sum.inr (hg (a₁ := (_, _)) (a₂ := (_, _)) e)
  · rintro (⟨⟩|⟨i,j⟩)
    · exact hb
    · exact (hP i).1 j
  · intro s; cases s using Fin.cases with
    | zero => exact bBig
    | succ i => exact (hP i).2.1

lemma branch_of_square {b₀ c x y : V} {big : V → Prop} (T : Finset V)
    (hT : c ∉ T ∧ x ∉ T ∧ y ∉ T) (bc : big c) (xy : x ≠ y)
    (e : Γ.Adj b₀ x ∧ Γ.Adj c x ∧ Γ.Adj b₀ y ∧ Γ.Adj c y) :
    ∃ f : Fin 3 → V, Injective f ∧ (∀ j, f j ∉ T) ∧ big (f 0) ∧ ∀ j : Fin 2,
      Γ.Adj b₀ (f j.succ) ∧ Γ.Adj (f 0) (f j.succ) := by
  refine ⟨![c,x,y], ?_, ?_, bc, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [e.2.1.ne,e.2.2.2.ne,Ne.symm e.2.1.ne,Ne.symm e.2.2.2.ne,Ne.symm xy]
  · intro j; fin_cases j <;> simp_all
  · intro j; fin_cases j <;> simp_all

end
end E713.Capture
