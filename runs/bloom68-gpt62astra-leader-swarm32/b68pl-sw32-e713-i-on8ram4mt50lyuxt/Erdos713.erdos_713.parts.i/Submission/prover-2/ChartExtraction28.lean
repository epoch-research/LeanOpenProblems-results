import Submission.ChartGeometry28

/-! An intercalating chart by coding ordered quadrangles. -/
open SimpleGraph Function Finset
namespace Erdos713.Chart28
variable {V : Type*}
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

/-- A line and three potentially incident direction points. -/
abbrev Frame (V : Type*) := V × (Fin 3 → V)
abbrev Trip (d : ℕ) := Fin d × Fin d × Fin d

def FrameOK (G : SimpleGraph V) (c : Frame V) := ∀ z, G.Adj c.1 (c.2 z)

/-- Valid partial Latin cells. `legs` are three distinct lines through `p`, through each
of the three direction points respectively; their direction-local neighbor codes form `u`. -/
structure Cell {d} (G : SimpleGraph V) (e : V → V → Fin d) (c : Frame V) (u : Fin 3 → Fin d) where
  p : V
  legs : Fin 3 → V
  local_adj : ∀ z, G.Adj (c.2 z) (legs z)
  through : ∀ z, G.Adj p (legs z)
  legs_inj : Injective legs
  proper : ∀ z, p ≠ c.2 z
  codes : ∀ z, e (c.2 z) (legs z) = u z

def Table {d} (G : SimpleGraph V) (e : V→V→Fin d) (c : Frame V) (r v t : Fin d) :=
  Nonempty (Cell G e c ![r,v,t])

private theorem Cell.one_remaining {G : SimpleGraph V} {J : V→V→V} {d} {e : V→V→Fin d} {c} {u v}
    (A : Cell G e c u) (B : Cell G e c v) (hJ : Selects G J) (he : NCode G e) {i j : Fin 3}
    (hij : i≠j) (ei : u i=v i) (ej : u j=v j) (k : Fin 3) : u k=v k := by
  have hlegs (x) (hx : u x=v x) : A.legs x=B.legs x := he (A.local_adj _) (B.local_adj _) <|
    (A.codes x).trans (hx.trans (B.codes x).symm)
  have hp := hJ.recover (A.legs_inj.ne hij) (B.legs_inj.ne hij) (A.through _).symm (A.through _).symm
    (B.through _).symm (B.through _).symm (hlegs _ ei) (hlegs _ ej)
  have hl := hJ.recover (A.proper k) (B.proper k) (A.through _) (A.local_adj _) (B.through _) (B.local_adj _) hp rfl
  rw [← A.codes, ← B.codes, hl]

theorem table_partial {G : SimpleGraph V} {J : V→V→V} {d} {e : V→V→Fin d} (hJ : Selects G J) (he : NCode G e)
    (c : Frame V) : PartialLatin (Table G e c) := by
  refine ⟨fun i j k k' ⟨A⟩ ⟨B⟩ ↦ ?_,fun i j j' k ⟨A⟩ ⟨B⟩ ↦ ?_,fun i i' j k ⟨A⟩ ⟨B⟩ ↦ ?_⟩
  · exact A.one_remaining B hJ he (i:=0) (j:=1) (by decide) rfl rfl 2
  · exact A.one_remaining B hJ he (i:=0) (j:=2) (by decide) rfl rfl 1
  · exact A.one_remaining B hJ he (i:=1) (j:=2) (by decide) rfl rfl 0

private def frameOf (J : V→V→V) (a : Quad V) : Frame V := (apexJoin J a 0,diag J a)
private def localSide : Fin 4 → Fin 3 → Fin 6 := ![![0,1,2], ![0,4,3], ![5,1,3], ![5,4,2]]
private def codeAt {d} (J : V→V→V) (e : V→V→Fin d) (a : Quad V) (k : Fin 4) (z : Fin 3) :=
  e (diag J a z) (side J a (localSide k z))
private def law {d} (J : V→V→V) (e : V→V→Fin d) (a : Quad V) : Trip d :=
  (codeAt J e a 0 0, codeAt J e a 2 0, codeAt J e a 0 1)

private theorem frame_ok {G : SimpleGraph V} {J : V→V→V} {a : Quad V} (hJ : Selects G J)
    (h : Sound G J a) (hc : Collinear G J a) : FrameOK G (frameOf J a) := by
  obtain ⟨l,hl⟩ := hc
  have he : apexJoin J a 0=l := hJ (h.apices_inj.ne (show (0:Fin 3)≠1 by decide)) (hl _) (hl _)
  intro z
  change G.Adj (apexJoin J a 0) (diag J a z)
  rw [he]; exact (hl z).symm

private def cellAt {G : SimpleGraph V} {J : V→V→V} {a : Quad V} {d} (hJ : Selects G J)
    (e : V→V→Fin d) (h : Sound G J a) (k : Fin 4) : Cell G e (frameOf J a) (codeAt J e a k) where
  p := a k
  legs := fun z ↦ side J a (localSide k z)
  local_adj := fun z ↦ h.1.adj hJ z ((show ∀ k z, Apex z (localSide k z) from by decide) k z)
  through := fun z ↦ (h.1.1.1.adj hJ _ ((show ∀ k z, Corn k (localSide k z) from by decide) k z)).symm
  legs_inj := h.1.1.2.comp ((show ∀ k, Injective (localSide k) from by decide) k)
  proper := h.corner_ne_apex hJ k
  codes := fun _ ↦ rfl

private theorem law_succeeds {G : SimpleGraph V} {J : V→V→V} {d} (hJ : Selects G J)
    (e : V→V→Fin d) {a : Quad V} (h : Sound G J a) :
    let v := law J e a; Success (Table G e (frameOf J a)) v.1 v.2.1 v.2.2 := by
  change ∃ _ _ _, _
  refine ⟨codeAt J e a 1 1, codeAt J e a 0 2, codeAt J e a 2 2, ?_, ?_, ?_, ?_⟩
  · exact ⟨(show codeAt J e a 0=![ (law J e a).1,(law J e a).2.2,codeAt J e a 0 2] from by ext i; fin_cases i <;> rfl) ▸ cellAt hJ e h 0⟩
  · exact ⟨(show codeAt J e a 3=![ (law J e a).2.1,codeAt J e a 1 1,codeAt J e a 0 2] from by ext i; fin_cases i <;> rfl) ▸ cellAt hJ e h 3⟩
  · exact ⟨(show codeAt J e a 1=![ (law J e a).1,codeAt J e a 1 1,codeAt J e a 2 2] from by ext i; fin_cases i <;> rfl) ▸ cellAt hJ e h 1⟩
  · exact ⟨(show codeAt J e a 2=![ (law J e a).2.1,(law J e a).2.2,codeAt J e a 2 2] from by ext i; fin_cases i <;> rfl) ▸ cellAt hJ e h 2⟩

private theorem recover_law {G : SimpleGraph V} {J : V→V→V} {d} {e : V→V→Fin d}
    (hJ : Selects G J) (he : NCode G e) {a b : Quad V} (ha : Sound G J a) (hb : Sound G J b)
    (hf : frameOf J a=frameOf J b) (hl : law J e a=law J e b) : a=b := by
  have hz (z : Fin 3) : diag J a z = diag J b z := congrFun (congrArg Prod.snd hf) z
  have get (z : Fin 3) (s : Fin 6) (hi : Apex z s) (hc : e (diag J a z) (side J a s) = e (diag J b z) (side J b s)) :=
    he.recover (ha.1.adj hJ _ hi) (hb.1.adj hJ _ hi) (hz _) hc
  have h₀ := get 0 0 (by decide) (congrArg Prod.fst hl)
  have h₅ := get 0 5 (by decide) (congrArg (fun t ↦ t.2.1) hl)
  have h₁ := get 1 1 (by decide) (congrArg (fun t ↦ t.2.2) hl)
  have corner (k : Fin 4) (s t : Fin 6) (hst : s≠t) (hs : Corn k s) (ht : Corn k t)
      (es : side J a s=side J b s) (et : side J a t=side J b t) : a k=b k :=
    hJ.recover (ha.1.1.2.ne hst) (hb.1.1.2.ne hst) (ha.1.1.1.adj hJ _ hs) (ha.1.1.1.adj hJ _ ht)
      (hb.1.1.1.adj hJ _ hs) (hb.1.1.1.adj hJ _ ht) es et
  have eA := corner 0 0 1 (by decide) (by decide) (by decide) h₀ h₁
  have eC := corner 2 5 1 (by decide) (by decide) (by decide) h₅ h₁
  have side' (k : Fin 4) (z : Fin 3) (s : Fin 6) (hi : Corn k s) (hj : Apex z s) (hk : a k=b k) : side J a s=side J b s :=
    hJ.recover (ha.corner_ne_apex hJ _ _) (hb.corner_ne_apex hJ _ _) (ha.1.1.1.adj hJ _ hi).symm (ha.1.adj hJ _ hj)
      (hb.1.1.1.adj hJ _ hi).symm (hb.1.adj hJ _ hj) hk (hz _)
  have h₂ := side' 0 2 2 (by decide) (by decide) eA
  have h₃ := side' 2 2 3 (by decide) (by decide) eC
  funext k; fin_cases k
  · exact eA
  · exact corner 1 0 3 (by decide) (by decide) (by decide) h₀ h₃
  · exact eC
  · exact corner 3 5 2 (by decide) (by decide) (by decide) h₅ h₂

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {J : V→V→V} {d : ℕ} {e : V→V→Fin d}

private theorem num_frame_le (he : NCode G e) : num (FrameOK G) ≤ Fintype.card V * d^3 := by
  let g (c : Frame V) (z : Fin 3) := e c.1 (c.2 z)
  suffices h : num (FrameOK G) ≤ num (fun _ : V ↦ True) * Fintype.card (Fin 3 → Fin d) by simpa using h
  apply num_aux_encode Prod.fst g (fun _ _ ↦ trivial)
  intro c hc c' hc' h₁ h₂
  exact Prod.ext h₁ (funext fun z ↦ he.recover (hc z) (hc' z) h₁ (congrFun h₂ z))

private theorem num_fiber {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {P : A→Prop} {Q : B→Prop} {F : B→C→Prop} (f : A→B) (g : A→C)
    (hf : ∀ a, P a → Q (f a)) (hg : ∀ a, P a → F (f a) (g a))
    (hi : ∀ a, P a → ∀ b, P b → f a=f b → g a=g b → a=b) :
    num P ≤ ∑ b ∈ obj Q, num (F b) := by
  rw [num, card_eq_sum_card_fiberwise (f:=f) (t:=obj Q) (s:=obj P) (fun a ha ↦ mem_obj.mpr (hf a (mem_obj.mp ha)))]
  apply sum_le_sum
  intro b hb
  apply card_le_card_of_injOn g
  · intro a ha
    obtain ⟨ha',rfl⟩ := mem_filter.mp ha
    exact mem_obj.mpr (hg a (mem_obj.mp ha'))
  · intro a ha a' ha' hgg
    have h := mem_filter.mp ha; have h' := mem_filter.mp ha'
    exact hi a (mem_obj.mp h.1) a' (mem_obj.mp h'.1) (h.2.trans h'.2.symm) hgg

def Scores (E : Fin d→Fin d→Fin d→Prop) := num (fun t : Trip d ↦ Success E t.1 t.2.1 t.2.2)

theorem exists_table [Nonempty V] (hJ : Selects G J) (he : NCode G e) :
    ∃ E : Fin d → Fin d → Fin d → Prop, PartialLatin E ∧
       num (fun a : Quad V ↦ Sound G J a ∧ Collinear G J a) ≤ Fintype.card V*d^3 * Scores E := by
  let S (c : Frame V) := Scores (Table G e c)
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image univ S (Finset.univ_nonempty (α:=Frame V))
  refine ⟨Table G e c,table_partial hJ he c,?_⟩
  have hf := num_fiber (P:= fun a : Quad V ↦ Sound G J a ∧ Collinear G J a) (Q:=FrameOK G)
    (F:=fun c (t : Trip d) ↦ Success (Table G e c) t.1 t.2.1 t.2.2)
    (frameOf J) (law J e) (fun _ h ↦ frame_ok hJ h.1 h.2) (fun _ h ↦ law_succeeds hJ e h.1)
    (fun _ ha _ hb hf hl ↦ recover_law hJ he ha.1 hb.1 hf hl)
  have hsum := Finset.sum_le_card_nsmul (obj (FrameOK G)) S (S c) (fun b _ ↦ hc b (mem_univ b))
  exact hf.trans <| hsum.trans <| Nat.mul_le_mul_right _ (num_frame_le he)

/-- The only remaining geometric exceptional event is equality between a point and a
line label in the *ordinary* graph (e.g. a point and a nonincident side). -/
def Cross (G : SimpleGraph V) (J : V→V→V) (a : Quad V) : Prop :=
    Good G J a ∧ Injective (ln J a) ∧ ∃ i j, pt J a i = ln J a j

theorem exists_chart_with_cross [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (_hG : BaseLinear G) (hf : AvoidNF G) (hd : 0 < d) (hΔ : ∀ v, G.degree v ≤ d) :
    ∀ J : V → V → V, Selects G J → ∃ E : Fin d→Fin d→Fin d→Prop, PartialLatin E ∧
      (Fintype.card V)^4 ≤ Fintype.card V * d^3 * Scores E +
       6*Missing G*(Fintype.card V)^2 + 4*(Fintype.card V)^2*d^3 + 6*Missing G*d^4 + num (Cross G J) := by
  obtain ⟨en,hcode⟩ := exists_ncode G hd hΔ
  intro J hJ
  obtain ⟨E,hE,hlen⟩ := exists_table hJ hcode
  refine ⟨E,hE,?_⟩
  have ht := sound_budget hJ hcode
  have hgel : num (Sound G J) ≤ num (fun a : Quad V ↦ Sound G J a ∧ Collinear G J a) + num (Cross G J) :=
    num_cases fun a ha ↦ (ha.col_or_fold hJ hf).imp (fun hc ↦ ⟨ha,hc⟩) id
  omega

end
end Erdos713.Chart28
