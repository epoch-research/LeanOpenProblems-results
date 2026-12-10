import Submission.Proof.WindowMovieSurface

/-! Obtain the fixed rosters and both films from a real relative wall. Only
one sheet perturbation and issue pool is used per component per sign. -/
namespace Research104.WindowMovie
noncomputable section
open Finset MvPolynomial VerticalCut FiberSweep
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000
variable {A J : Type*} [Fintype A] [Fintype J]

structure Reels (P : Paths J) (f : A → Graph) (H : A×A → Finset ℂ) (d L D : ℕ) where
  E : A → Finset ℂ
  price : ∀ g,(E g).card≤2*d*(L+L*D)+D
  regular : ∀ j g,(∀ s,P.x j s∉E g) → ∀ s,(f g).den.eval (P.x j s)≠0
  act : Bool → J → Finset A
  den : ∀ b j (g : act b j) (u : P.Dom j),(f g.val).den.eval (P.x j u)≠0
  cover : ∀ j (i h : A) (u : P.Dom j), (∀ s,P.x j s∉E i) → (∀ s,P.x j s∉E h) →
    (f i).val (P.x j u)=(f h).val (P.x j u) → ∃ b,i∈act b j ∧ h∈act b j
  film : ∀ b,Film P (act b) f H (4*d*(2*L+10)^3)

theorem make_reels (P : Paths J) (f : A → Graph) (H : A×A → Finset ℂ) (q : PP) (p : VerticalCut.P4) {D L : ℕ}
    (hit : ∀ i j x, i≠j → (f i).Hit (f j) x → x∈H (i,j)) (hd : ∀ i,bounded (f i) D)
    (nd : ∀ i,(f i).den≠0) (dist : ∀ i j,i≠j → (f i).Distinct (f j)) (contained : ∀ i,containedOver q p (f i))
    (onq : ∀ j s, eval (xy (P.x j s)) q=0) (dp : p.totalDegree≤L) (dq : 0<q.totalDegree)
    (model : Nonempty J → Irreducible (complexify q) ∧ Set.Infinite {x : ℂ | eval (xy x) q=0} ∧
      ∃ x y,eval (xy x) q=0 ∧ eval (point x y) p≠0) : Nonempty (Reels P f H q.totalDegree L D) := by
  cases isEmpty_or_nonempty J with
  | inl emp =>
    exact ⟨⟨fun _ ↦ ∅,by simp,fun j ↦ isEmptyElim j,fun _ j ↦ isEmptyElim j,fun _ j ↦ isEmptyElim j,fun j ↦ isEmptyElim j,fun _ ↦
      ⟨fun j ↦ isEmptyElim j,fun j ↦ isEmptyElim j,fun j ↦ isEmptyElim j,fun j ↦ isEmptyElim j,by simp⟩⟩⟩
  | inr non =>
    obtain ⟨ir,inf,x₀,y₀,xq,yp⟩ := model non
    obtain ⟨Q,iq,qd,bq,read⟩ := split_equation q ir inf
    obtain ⟨c,k,E,sc,oks,sep⟩ := cartesian_cuts Q p f iq qd bq (inf.mono fun x hx ↦ (read x).mpr hx) dp
      ⟨x₀,y₀.re,y₀.im,(read x₀).mpr xq,yp⟩ hd nd dist (fun i x hx ↦ contained i x ((read x).mp hx))
    obtain ⟨a,nz,mon⟩ := monic_chart q dq
    let b := baseFrame a
    have cb : Continuous b := by change Continuous (fun z : ℂ ↦ ((-(a 1)*z.re+a 0*z.im)/_,(a 0*z.re+a 1*z.im)/_)); fun_prop
    have bi : Function.Injective b := by
      intro x y e; have eq (j : Fin 2) := (base_read nz x 0 0 j).symm.trans ((congrArg (fun v ↦ eval (Polar.frame v 0 0) (changeBase a j)) e).trans (base_read nz y 0 0 j)); exact Complex.ext (eq 0) (eq 1)
    let q' := aeval (changeBase a) q
    have d' : q'.totalDegree≤q.totalDegree := linear_degree _ (fun j ↦ by fin_cases j <;> apply (totalDegree_add ..).trans <;> apply max_le <;> apply (totalDegree_mul ..).trans <;> simp) _
    have oq (j) (s : P.Dom j) (u v : ℝ) : eval (Polar.frame (b (P.x j s)) u v) q'=0 := by
      change eval _ (eval₂ C (changeBase a) q)=0; rw [←eval_assoc,show ⇑(eval (Polar.frame _ u v)) ∘ changeBase a=xy (P.x j s) from funext (base_read nz _ u v)]; exact onq j s
    let raw (i : A) (x : ℂ) := (((f i).val x).im-c*((f i).val x).re,((f i).val x).re)
    have rr (i h : A) (x) : raw i x=raw h x ↔ (f i).val x=(f h).val x := by
      constructor
      · intro e; obtain ⟨e1,e2⟩ := Prod.mk.inj e; exact Complex.ext e2 (by linarith only [e1,congrArg (c*·) e2])
      · intro e; simp only [raw,e]
    let ok (j : J) (i : A) := ∀ s,P.x j s∉E i
    have test (j i) (hi : ok j i) (s : P.Dom j) := (oks i).2.2 _ (hi s) ((read _).mpr (onq j s))
    have cv (j i) (hi : ok j i) : Continuous ((f i).val ∘ P.x j) :=
      ((f i).num.continuous.comp (P.cont j)).div ((f i).den.continuous.comp (P.cont j)) (fun s ↦ (test j i hi s).1)
    have cy (j i) (hi : ok j i) : Continuous ((raw i) ∘ P.x j) :=
      ((Complex.continuous_im.comp (cv j i hi)).sub (continuous_const.mul (Complex.continuous_re.comp (cv j i hi)))).prodMk (Complex.continuous_re.comp (cv j i hi))
    let ray (i : A) (x : ℂ) := rayPoint x ((f i).val x) c
    let p₀ := straighten c p
    let signed (v : Bool) := if v then p₀ else -p₀
    let act (v : Bool) (j : J) := univ.filter (fun i ↦ ok j i ∧ ∀ s,0<(Polar.profile (ray i (P.x j s)) (signed v)).coeff (k i))
    have mem (v j i) : i∈act v j ↔ ok j i ∧ ∀ s,0<(Polar.profile (ray i (P.x j s)) (signed v)).coeff (k i) := by simp [act]
    have has (j i) (hi : ok j i) : ∃ v,i∈act v j := by
      have cr : Continuous (ray i ∘ P.x j) := by
        apply continuous_pi; intro u; fin_cases u
        · exact Complex.continuous_re.comp (P.cont j)
        · exact Complex.continuous_im.comp (P.cont j)
        · exact (cy j i hi).fst
        · exact (cy j i hi).snd
      let : PreconnectedSpace (P.Dom j) := Subtype.preconnectedSpace isPreconnected_Icc
      obtain ⟨P',hP,_,lead⟩ := signed_clip _ cr p₀ (k i) (fun s ↦ (test j i hi s).2)
      rcases mem_insert.mp hP with rfl|h
      · exact ⟨true,(mem ..).mpr ⟨hi,lead⟩⟩
      · obtain rfl := mem_singleton.mp h; exact ⟨false,(mem ..).mpr ⟨hi,lead⟩⟩
    obtain ⟨ε,ep,gap⟩ := no_false raw (fun i x ↦ atBase x Q=0 ∧ (f i).den.eval x≠0) sc (fun i h x ne hi hh ↦ sep i h x ne hi.1 hi.2 hh.2)
    refine ⟨⟨E,fun i ↦ (oks i).2.1,fun j i hi s ↦ (test j i hi s).1,act,fun v j g s ↦ (test j g.val ((mem ..).mp g.property).1 s).1,?_,?_⟩⟩
    · intro j i h s hi hh e; obtain ⟨v,hv⟩ := has j i hi; obtain ⟨w,hw⟩ := has j h hh
      have er : ray i (P.x j s)=ray h (P.x j s) := by simp only [ray,e]
      have ki := (test j i hi s).2; change First (k i) (Polar.profile (ray i _) p₀) at ki; rw [er] at ki
      have eq := ki.unique (test j h hh s).2
      have vpos := ((mem ..).mp hv).2 s; rw [er,eq] at vpos
      have wpos := ((mem ..).mp hw).2 s
      have vw : v=w := by cases v <;> cases w <;> first | rfl | simp [signed] at vpos wpos; linarith
      exact ⟨v,hv,vw ▸ hw⟩
    · intro v
      have lim : (signed v).totalDegree≤L := by cases v <;> simpa [signed,p₀] using (straighten_degree c p).trans dp
      apply Nonempty.some (signed_film P (act v) f H hit b cb bi raw (fun j g ↦ cy j g.val ((mem ..).mp g.property).1)
        (fun j g s ↦ (test j g.val ((mem ..).mp g.property).1 s).1) rr ε ep (fun j i h s ↦ gap i.val h.val _
          ⟨(read _).mpr (onq ..),(test j i.val ((mem ..).mp i.property).1 s).1⟩ ⟨(read _).mpr (onq ..),(test j h.val ((mem ..).mp h.property).1 s).1⟩)
        (aeval (fourChange a) (signed v)) q' dq d' mon ((four_degree ..).trans lim) oq k (fun i ↦ (oks i).1) ?_)
      intro j i s; dsimp only; rw [profile_change nz]; change (∀ h<k i.val,(Polar.profile (ray i.val _) (signed v)).coeff h=0) ∧ _
      refine ⟨?_,((mem ..).mp i.property).2 s⟩; have h := (test j i.val ((mem ..).mp i.property).1 s).2.2
      cases v <;> simpa [signed,ray,p₀] using h
end
end Research104.WindowMovie
