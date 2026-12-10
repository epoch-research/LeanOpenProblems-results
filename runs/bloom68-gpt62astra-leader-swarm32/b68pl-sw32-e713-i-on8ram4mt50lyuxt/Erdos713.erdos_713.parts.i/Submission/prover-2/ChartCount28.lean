import Submission.ChartCore28

/-! Finite loss estimates for quadrangles of a partial plane. -/
open SimpleGraph Function Finset
namespace Erdos713.Chart28
variable {V : Type*}
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

/-- Finite comprehension with a fixed classical decision procedure. -/
def obj {A : Type*} [Fintype A] (P : A → Prop) : Finset A := univ.filter P
@[simp] theorem mem_obj {A : Type*} [Fintype A] {P : A → Prop} {a : A} : a ∈ obj P ↔ P a := by simp [obj]
/-- Count of the elements in a finite domain satisfying the predicate. -/
def num {A : Type*} [Fintype A] (P : A → Prop) : ℕ := (obj P).card
@[simp] theorem num_true {A : Type*} [Fintype A] : num (fun _ : A ↦ True) = Fintype.card A := by simp [num,obj]
theorem num_mono {A : Type*} [Fintype A] {P Q : A → Prop} (h : ∀ a, P a → Q a) : num P ≤ num Q :=
  card_le_card (fun a ha ↦ mem_obj.mpr (h a (mem_obj.mp ha)))
theorem num_or {A : Type*} [Fintype A] (P Q : A → Prop) :
    num (fun a ↦ P a ∨ Q a) ≤ num P + num Q := by
  unfold num
  rw [show obj (fun a ↦ P a ∨ Q a) = obj P ∪ obj Q from by ext; simp]; exact card_union_le _ _
theorem num_cases {A : Type*} [Fintype A] {P Q B : A → Prop}
    (h : ∀ a, P a → Q a ∨ B a) : num P ≤ num Q + num B := (num_mono h).trans (num_or Q B)
theorem num_ex {A I : Type*} [Fintype A] [Fintype I] {P : I → A → Prop} {K}
    (h : ∀ i, num (P i) ≤ K) : num (fun a ↦ ∃ i, P i a) ≤ Fintype.card I * K := by
  unfold num
  refine (card_le_card (t := univ.biUnion (fun i ↦ obj (P i))) ?_).trans (card_biUnion_le.trans ?_)
  · intro x hx
    obtain ⟨i,hi⟩ := mem_obj.mp hx
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_obj.mpr hi⟩
  · simpa [num] using sum_le_card_nsmul univ (fun i ↦ num (P i)) K (fun i _ ↦ h i)
theorem num_encode {A B : Type*} [Fintype A] [Fintype B] {P : A → Prop} (Q : B → Prop)
    (f : A → B) (hf : ∀ a, P a → Q (f a)) (hi : ∀ a, P a → ∀ a', P a' → f a = f a' → a = a') :
    num P ≤ num Q := by
  exact card_le_card_of_injOn f (fun a ha ↦ mem_obj.mpr (hf a (mem_obj.mp ha))) (fun a ha b hb he ↦ hi a (mem_obj.mp ha) b (mem_obj.mp hb) he)
theorem num_prod_left {A B : Type*} [Fintype A] [Fintype B] (P : A → Prop) :
    num (fun z : A × B ↦ P z.1) = num P * Fintype.card B := by
  unfold num
  rw [show obj (fun z : A × B ↦ P z.1) = obj P ×ˢ univ from by ext z; simp]
  simp

theorem num_aux_encode {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {P : A → Prop} {Q : B → Prop} (f : A → B) (g : A → C) (hf : ∀ a, P a → Q (f a))
    (hi : ∀ a, P a → ∀ a', P a' → f a = f a' → g a = g a' → a = a') :
    num P ≤ num Q * Fintype.card C := by
  rw [← num_prod_left Q]
  exact num_encode _ (fun a ↦ (f a,g a)) hf fun a ha b hb hab ↦ hi a ha b hb (congrArg Prod.fst hab) (congrArg Prod.snd hab)

def NCode (G : SimpleGraph V) {d : ℕ} (e : V → V → Fin d) : Prop :=
  ∀ ⦃v w w'⦄, G.Adj v w → G.Adj v w' → e v w = e v w' → w = w'

theorem exists_ncode [Fintype V] (G : SimpleGraph V) {d : ℕ} (hd : 0 < d) (hΔ : ∀ v, G.degree v ≤ d) :
    ∃ e : V → V → Fin d, NCode G e := by
  classical
  let g (v : V) := Fintype.equivFin (G.neighborSet v)
  have bound v : Fintype.card (G.neighborSet v) ≤ d := by rw [G.card_neighborSet_eq_degree]; exact hΔ v
  let e (v w : V) : Fin d := if h : G.Adj v w then Fin.castLE (bound v) (g v ⟨w,h⟩) else ⟨0,hd⟩
  refine ⟨e,?_⟩
  intro v w w' hv hv' he
  simp only [e, dif_pos hv, dif_pos hv'] at he
  have he' : (g v ⟨w,hv⟩).val = (g v ⟨w',hv'⟩).val := congrArg (fun (i : Fin d) ↦ i.val) he
  exact congrArg Subtype.val <| (g v).injective <| Fin.ext he'

theorem NCode.recover {G : SimpleGraph V} {d e} (he : NCode G (d:=d) e)
    {v w v' w'} (hv : G.Adj v w) (hv' : G.Adj v' w') (h : v=v') (h' : e v w = e v' w') : w=w' := by
  subst v'; exact he hv hv' h'

theorem Selects.recover {G : SimpleGraph V} {J} (h : Selects G J) {x1 x2 x1' x2' z z'}
    (h12 : x1 ≠ x2) (h12' : x1' ≠ x2')
    (ha : G.Adj x1 z) (hb : G.Adj x2 z) (ha' : G.Adj x1' z') (hb' : G.Adj x2' z')
    (e1 : x1=x1') (e2 : x2=x2') : z=z' := by
  rw [← h h12 ha hb, ← h h12' ha' hb', e1, e2]

/-- Six sides in lexicographic order of their two corner indices. -/
def lo : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def hi : Fin 6 → Fin 4 := ![1,2,3,2,3,3]
def front : Fin 3 → Fin 6 := ![0,1,2]
def back : Fin 3 → Fin 6 := ![5,4,3]
def iLo : Fin 3 → Fin 3 := ![0,0,1]
def iHi : Fin 3 → Fin 3 := ![1,2,2]

theorem side_eq (J : V → V → V) (a : Quad V) (s : Fin 6) :
    side J a s = J (a (lo s)) (a (hi s)) := by fin_cases s <;> rfl

theorem diag_eq (J : V → V → V) (a : Quad V) (p : Fin 3) :
    diag J a p = J (side J a (front p)) (side J a (back p)) := by fin_cases p <;> rfl

def SoundSides (G : SimpleGraph V) (a : Quad V) : Prop := ∀ s, HasJoin G (a (lo s)) (a (hi s))

def SoundFrame (G : SimpleGraph V) (J : V → V → V) (a : Quad V) : Prop := SoundSides G a ∧ Injective (side J a)

def SoundDiag (G : SimpleGraph V) (J : V → V → V) (a : Quad V) : Prop :=
  SoundFrame G J a ∧ ∀ p, HasJoin G (side J a (front p)) (side J a (back p))

def Sound (G : SimpleGraph V) (J : V → V → V) (a : Quad V) : Prop :=
 SoundDiag G J a ∧ ∀ p:Fin 3, HasJoin G (diag J a (iLo p)) (diag J a (iHi p))

theorem SoundSides.adj {G : SimpleGraph V} {a : Quad V} (h : SoundSides G a) {J} (hJ : Selects G J)
    (s : Fin 6) {i} (hi : i = lo s ∨ i = Chart28.hi s) : G.Adj (side J a s) (a i) := by
  rw [side_eq]
  have hh := hJ.adj (h s)
  rcases hi with rfl|rfl
  · exact hh.1.symm
  · exact hh.2.symm

theorem SoundDiag.adj {G : SimpleGraph V} {a : Quad V} {J} (h : SoundDiag G J a) (hJ : Selects G J)
    (p : Fin 3) {s : Fin 6} (hs : s = front p ∨ s = back p) : G.Adj (diag J a p) (side J a s) := by
  rw [diag_eq]
  have hh := hJ.adj (h.2 p)
  rcases hs with rfl|rfl
  · exact hh.1.symm
  · exact hh.2.symm

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {J : V → V → V}

def Missing (G : SimpleGraph V) := num (fun p : V×V ↦ ¬HasJoin G p.1 p.2)

private def spare0 : Fin 6 → Fin 4 := ![2,1,1,0,0,0]
private def spare1 : Fin 6 → Fin 4 := ![3,3,2,3,2,1]

private theorem bad_side_le (s : Fin 6) :
    num (fun a : Quad V ↦ ¬ HasJoin G (a (lo s)) (a (hi s))) ≤ Missing G * (Fintype.card V)^2 := by
  let f (a : Quad V) := (a (lo s),a (hi s))
  let g (a : Quad V) := (a (spare0 s),a (spare1 s))
  have h : num (fun a : Quad V ↦ ¬HasJoin G (a (lo s)) (a (hi s))) ≤ num (fun p : V×V ↦ ¬HasJoin G p.1 p.2) * Fintype.card (V×V) := by
    apply num_aux_encode (Q:=fun p : V×V ↦ ¬HasJoin G p.1 p.2) f g (fun _ h ↦ h)
    intro a ha b hb h₁ h₂
    funext i
    have hc : ∀ s : Fin 6, ∀ i : Fin 4, i=lo s ∨ i=hi s ∨ i=spare0 s ∨ i=spare1 s := by decide
    rcases hc s i with rfl | rfl | rfl | rfl
    · exact congrArg Prod.fst h₁
    · exact congrArg Prod.snd h₁
    · exact congrArg Prod.fst h₂
    · exact congrArg Prod.snd h₂
  simpa [Missing, pow_two] using h

private def colThree (G : SimpleGraph V) (k : Fin 4) (a : Quad V) :=
  ∃ l : V, ∀ i : Fin 4, i ≠ k → G.Adj l (a i)

private theorem sides_eq_imp_col {G : SimpleGraph V} {J} (hJ : Selects G J) {a : Quad V}
    (h : SoundSides G a) (hn : ¬ Injective (side J a)) : ∃ k, colThree G k a := by
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨s,t,he,hst⟩ := hn
  have hc : ∀ s t : Fin 6, s≠t → ∃ k : Fin 4, ∀ j : Fin 4, j≠k →
      (j=lo s ∨ j=hi s) ∨ (j=lo t ∨ j=hi t) := by decide
  obtain ⟨k,hk⟩ := hc s t hst
  refine ⟨k, side J a s, fun i hi ↦ ?_⟩
  rcases hk i hi with ha|hb
  · exact h.adj hJ _ ha
  · rw [he]; exact h.adj hJ _ hb

private theorem num_colThree {d} {e : V → V → Fin d} (he : NCode G e) (k : Fin 4) :
    num (colThree G k) ≤ (Fintype.card V)^2 * d^3 := by
  have hc (l : V) : num (fun a : Quad V ↦ ∀ i : Fin 4, i≠k → G.Adj l (a i)) ≤ Fintype.card V * d^3 := by
    let f (a : Quad V) := a k
    let g (a : Quad V) (j : Fin 3) := e l (a (k.succAbove j))
    have hh : num (fun a : Quad V ↦ ∀ i : Fin 4, i≠k → G.Adj l (a i)) ≤ num (fun _ : V ↦ True) * Fintype.card (Fin 3 → Fin d) := by
      refine num_aux_encode f g (fun _ _ ↦ trivial) ?_
      intro a ha b hb hf hg
      funext i
      rcases (show ∀ k i : Fin 4, i=k ∨ ∃ t : Fin 3, i=k.succAbove t from by decide) k i with rfl|⟨t,rfl⟩
      · exact hf
      · exact he (ha _ (k.succAbove_ne _)) (hb _ (k.succAbove_ne _)) (congrFun hg t)
    simpa using hh
  change num (fun a : Quad V ↦ ∃ l : V, ∀ i, i ≠ k → G.Adj l (a i)) ≤ _
  simpa [pow_two, mul_assoc] using (num_ex hc)

private def owner (p : Fin 3) (i : Fin 4) : Fin 6 :=
  if i=lo (front p) ∨ i=hi (front p) then front p else back p

private theorem bad_diag_le {J} (hJ : Selects G J) {d} {e : V→V→Fin d} (he : NCode G e) (p : Fin 3) :
    num (fun a : Quad V ↦ SoundFrame G J a ∧ ¬HasJoin G (side J a (front p)) (side J a (back p))) ≤ Missing G * d^4 := by
  let f (a : Quad V) := (side J a (front p),side J a (back p))
  let g (a : Quad V) (i : Fin 4) := e (side J a (owner p i)) (a i)
  refine (num_aux_encode (Q:=fun z : V×V ↦ ¬HasJoin G z.1 z.2) f g (fun a ha ↦ ha.2) ?_).trans ?_
  · intro a ha b hb hf hg
    funext i
    have inc : ∀ p i, i=lo (owner p i) ∨ i=hi (owner p i) := by decide
    apply he.recover (ha.1.1.adj hJ _ (inc p i)) (hb.1.1.adj hJ _ (inc p i)) _ (congrFun hg i)
    rcases (show ∀ p i, owner p i=front p ∨ owner p i=back p from by decide) p i with h|h
    · rw [h]; exact congrArg Prod.fst hf
    · rw [h]; exact congrArg Prod.snd hf
  · simp [Missing]

private def along (p : Fin 3) : Fin 2 → Fin 3 := ![iLo p,iHi p]
private def arm (p : Fin 3) : Fin 2 → Fin 6 := ![front p,back p]
private def arm4 (p : Fin 3) (t : Fin 2×Fin 2) : Fin 6 := arm (along p t.1) t.2

private theorem bad_join_le {J} (hJ : Selects G J) {d} {e : V→V→Fin d} (he : NCode G e) (p : Fin 3) :
    num (fun a : Quad V ↦ SoundDiag G J a ∧ ¬HasJoin G (diag J a (iLo p)) (diag J a (iHi p))) ≤ Missing G * d^4 := by
  let f (a : Quad V) := (diag J a (iLo p),diag J a (iHi p))
  let g (a : Quad V) (t : Fin 2 × Fin 2) := e (diag J a (along p t.1)) (side J a (arm4 p t))
  refine (num_aux_encode (Q:=fun z : V×V ↦ ¬HasJoin G z.1 z.2) f g (fun a ha ↦ ha.2) ?_).trans ?_
  · intro a ha b hb hf hg
    have eqD (k : Fin 2) : diag J a (along p k) = diag J b (along p k) := by
      fin_cases k
      · exact congrArg Prod.fst hf
      · exact congrArg Prod.snd hf
    have eqS (t : Fin 2×Fin 2) : side J a (arm4 p t) = side J b (arm4 p t) := by
      have inc : ∀ p t, arm4 p t=front (along p t.1) ∨ arm4 p t=back (along p t.1) := by decide
      exact he.recover (ha.1.adj hJ _ (inc p t)) (hb.1.adj hJ _ (inc p t)) (eqD _) (congrFun hg t)
    have cross : ∀ p i, ∃ t u, arm4 p t ≠ arm4 p u ∧ (i=lo (arm4 p t) ∨ i=hi (arm4 p t)) ∧
       (i=lo (arm4 p u) ∨ i=hi (arm4 p u)) := by decide
    funext i
    obtain ⟨t,u,hne,ht,hu⟩ := cross p i
    exact hJ.recover (ha.1.1.2.ne hne) (hb.1.1.2.ne hne) (ha.1.1.1.adj hJ _ ht) (ha.1.1.1.adj hJ _ hu)
      (hb.1.1.1.adj hJ _ ht) (hb.1.1.1.adj hJ _ hu) (eqS _) (eqS _)
  · simp [Missing]

/-- Finite budget of incomplete quadrangle records. `d` bounds every incidence degree. -/
theorem sound_budget {J} (hJ : Selects G J) {d} {e : V→V→Fin d} (he : NCode G e) :
    (Fintype.card V)^4 ≤ num (Sound G J) + 6 * Missing G * (Fintype.card V)^2 +
      4 * (Fintype.card V)^2 * d^3 + 6 * Missing G * d^4 := by
  have s₁ : (Fintype.card V)^4 ≤ num (SoundSides G) + 6* (Missing G*(Fintype.card V)^2) := by
    have h := num_cases (P:=fun _ : Quad V ↦ True) (Q:=SoundSides G)
       (B:=fun a ↦ ∃ s, ¬ HasJoin G (a (lo s)) (a (hi s))) (fun _ _ ↦ Classical.or_iff_not_imp_left.mpr (by simp [SoundSides]))
    have ht := (num_ex (bad_side_le (G:=G)))
    simpa [Quad] using h.trans (Nat.add_le_add_left ht _)
  have s₂ : num (SoundSides G) ≤ num (SoundFrame G J) + 4 * ((Fintype.card V)^2*d^3) := by
    have h := num_cases (P:=SoundSides G) (Q:=SoundFrame G J) (B:=fun a ↦ ∃ k, colThree G k a) (fun a ha ↦ by
      by_cases hi : Injective (side J a)
      · exact Or.inl ⟨ha,hi⟩
      · exact Or.inr (sides_eq_imp_col hJ ha hi))
    simpa using h.trans (Nat.add_le_add_left (num_ex (num_colThree he)) _)
  have s₃ : num (SoundFrame G J) ≤ num (SoundDiag G J) + 3 * (Missing G * d^4) := by
    have h := num_cases (P:=SoundFrame G J) (Q:=SoundDiag G J) (B:=fun a ↦ ∃ p:Fin 3, SoundFrame G J a ∧ ¬HasJoin G (side J a (front p)) (side J a (back p))) (fun a ha ↦ by
      by_cases hw : ∀ p, HasJoin G (side J a (front p)) (side J a (back p))
      · exact Or.inl ⟨ha,hw⟩
      · push Not at hw; obtain ⟨p,hp⟩ := hw; exact Or.inr ⟨p,ha,hp⟩)
    simpa using h.trans (Nat.add_le_add_left (num_ex (bad_diag_le hJ he)) _)
  have s₄ : num (SoundDiag G J) ≤ num (Sound G J) + 3 * (Missing G * d^4) := by
    have h := num_cases (P:=SoundDiag G J) (Q:=Sound G J) (B:=fun a ↦ ∃ p:Fin 3, SoundDiag G J a ∧ ¬HasJoin G (diag J a (iLo p)) (diag J a (iHi p))) (fun a ha ↦ by
      by_cases hw : ∀ p, HasJoin G (diag J a (iLo p)) (diag J a (iHi p))
      · exact Or.inl ⟨ha,hw⟩
      · push Not at hw; obtain ⟨p,hp⟩ := hw; exact Or.inr ⟨p,ha,hp⟩)
    simpa using h.trans (Nat.add_le_add_left (num_ex (bad_join_le hJ he)) _)
  nlinarith only [s₁,s₂,s₃,s₄]

end
end Erdos713.Chart28
