import Submission.SceneFamily14

/-! The actual packet gives polynomial identities and separations in the generic seed field,
by two direct germ computations. Vanishing in just the eventual chosen copy would *not*
suffice. Simultaneous finiteness of the coordinate tests transfers ray distinctness, even
if no particular minor is nonzero on every geometric copy. -/
namespace Erdos101.SceneFamily14
open Classical Filter MvPolynomial Matrix Erdos101.TemplatePrep14
open scoped Matrix
noncomputable section

variable {K : ℕ} (G : Family K)

def wedge {F:Type*} [CommRing F] (u v : Fin 3 → F) (a b : Fin 3) := u a*v b-u b*v a

def vol {F:Type*} [CommRing F] (u v w : Fin 3 → F) :=
  u 0*(v 1*w 2-v 2*w 1) - u 1*(v 0*w 2-v 2*w 0) + u 2*(v 0*w 1-v 1*w 0)

lemma vol_dot {F:Type*} [CommRing F] (u v w : Fin 3→F) : vol u v w = u ⬝ᵥ v ⨯₃ w := by
  simp [vol,dotProduct,Fin.sum_univ_succ,cross_apply]; ring

lemma vol_map {F H:Type*} [CommRing F] [CommRing H] (φ:F→+*H) (u v w:Fin 3→F) :
    vol (φ∘u) (φ∘v) (φ∘w) = φ (vol u v w) := by simp [vol]

lemma vol_scale {F : Type*} [CommRing F] (a b:F) (u v w:Fin 3→F) :
    vol u (fun i=>a*v i) (fun i=>b*w i) = (a*b)*vol u v w := by dsimp [vol]; ring

lemma affine_sep {u v : EuclideanSpace ℝ (Fin 2)} (h:u≠v) :
    ∃ i j, wedge (hom u) (hom v) i j ≠ 0 := by
  by_contra! h0
  apply h; apply PiLp.ext; intro j; fin_cases j
  · simpa [wedge,hom,sub_eq_zero] using h0 0 2
  · simpa [wedge,hom,sub_eq_zero] using h0 1 2

variable {n m} (B : Panel K n m)

lemma Panel.volume_true (c:Fin m) (e:B.E) (i j:Fin 3) :
    vol (hom (B.static (B.pin e))) (hom (B.moving (c,B.row i e))) (hom (B.moving (c,B.row j e)))=0 := by
  rw [vol_dot]
  exact dot_cross_collinear (B.line c e) (Or.inr ⟨i,rfl⟩) (Or.inr ⟨j,rfl⟩) (Or.inl rfl)

lemma Panel.separate_true (c:Fin m) (e:B.E) {i j:Fin 3} (h:i≠j) : ∃ d f,
    wedge (hom (B.moving (c,B.row i e))) (hom (B.moving (c,B.row j e))) d f ≠ 0 :=
  affine_sep fun hh => h (B.row_inj e (congrArg Prod.snd (B.moving.injective hh)))

abbrev Space (l : Filter ℕ) := Germ l ℂ
abbrev Family.Rows := ∀i,(G.scene i).R
abbrev Family.Events := ∀i,(G.scene i).E
abbrev Family.Hubs := ∀i,(G.scene i).A

def Family.slot (j : Fin 3) (e:G.Events) : G.Rows := fun i => (G.scene i).row j (e i)
def Family.tag (e:G.Events) : G.Hubs := fun i => (G.scene i).pin (e i)

def Family.copyIndex (t i : ℕ) : Fin (G.m i) :=
  if h : t < G.m i then ⟨t,h⟩ else ⟨0,by have := G.copies i; omega⟩

def Family.point (t i:ℕ) (r:(G.scene i).R) := (G.scene i).moving (G.copyIndex t i,r)
def Family.values (x:G.Rows) (t i:ℕ) (j:Fin 3) := eval (G.Seed i t) (G.Poly x j i)

lemma Family.scale_legal (x:G.Rows) (t i:ℕ) (hi:t < G.m i) :
    ∃ r:ℂ, r≠0 ∧ ∀j, G.values x t i j = r * (hom (G.point t i (x i)) j:ℂ) := by
  simpa only [Family.point,Family.copyIndex,Family.values,Family.Seed,Family.Poly,rowPoly,seedPad,
    dif_pos hi] using (G.scene i).chart.val_eq (x i) ⟨t,hi⟩

def Family.hubVec (l : Filter ℕ) (a:G.Hubs) (j:Fin 3) : Space l :=
  Germ.ofFun fun i => (hom ((G.scene i).static (a i)) j:ℂ)

def Family.valGerm (l:Filter ℕ) (t:ℕ) (x:G.Rows) (j:Fin 3) : Space l :=
  Germ.ofFun fun i => G.values x t i j

def Family.rayGerm (l:Filter ℕ) (t:ℕ) (x:G.Rows) (j:Fin 3) : Space l :=
  Germ.ofFun fun i => (hom (G.point t i (x i)) j:ℂ)

/-- On any fixed genuine copy the inner spatial germs retain their actual real rays. All
unary scales lie in the spatial unit group. Illegal tails outside `Fin(m i)` are harmless. -/
theorem Family.germ_scale (l : Filter ℕ) (hl:l≤atTop) (t:ℕ) (x:G.Rows) :
    ∃ u : (Space l)ˣ, ∀j, G.valGerm l t x j = (u:Space l)*G.rayGerm l t x j := by
  classical
  let z (i:ℕ) : ℂ := if hi:t < G.m i then (G.scale_legal x t i hi).choose else 1
  have hu (i:ℕ) : IsUnit (z i) := by
    by_cases hi:t < G.m i
    · exact isUnit_iff_ne_zero.mpr (by simpa [z,hi] using (G.scale_legal x t i hi).choose_spec.1)
    · simp [z,hi]
  let v : (ℕ→ℂ)ˣ := Pi.isUnit_iff.mpr hu |>.unit
  let u := Units.map (Germ.coeMulHom l) v
  refine ⟨u,?_⟩
  intro j
  have hv : (v : ℕ→ℂ) = z := IsUnit.unit_spec _
  have hx : (u:Space l) = Germ.ofFun z := congrArg Germ.ofFun hv
  rw [hx]
  apply Germ.coe_eq.mpr
  filter_upwards [(G.numbers.mono_left hl).eventually (eventually_gt_atTop t)] with i hi
  exact (show G.values x t i j = z i * (hom (G.point t i (x i)) j:ℂ) by
    simpa only [z,dif_pos hi] using (G.scale_legal x t i hi).choose_spec.2 j)

abbrev Family.raw (l w:Filter ℕ) (x:G.Rows) (j:Fin 3) : Germ w (Space l) := Germ.ofFun fun t => G.valGerm l t x j

def Family.stat (l w:Filter ℕ) (a:G.Hubs) (j:Fin 3) : Germ w (Space l) := Germ.const (G.hubVec l a j)

private theorem Family.vol_legal (e:G.Events) (a b:Fin 3) (t i:ℕ) (hi:t < G.m i) :
    vol (fun j => (hom ((G.scene i).static ((G.tag e) i)) j:ℂ))
      (G.values (G.slot a e) t i) (G.values (G.slot b e) t i) = 0 := by
  obtain ⟨r,_,hr⟩ := G.scale_legal (G.slot a e) t i hi
  obtain ⟨v,_,hv⟩ := G.scale_legal (G.slot b e) t i hi
  rw [funext hr,funext hv,vol_scale]
  have hz := (G.scene i).volume_true (G.copyIndex t i) (e i) a b
  change _ * vol (Complex.ofRealHom ∘ _) (Complex.ofRealHom ∘ _) (Complex.ofRealHom ∘ _) = 0
  rw [vol_map]; dsimp only [Family.point,Family.tag,Family.slot]; rw [hz,map_zero,mul_zero]

/-- All pairs on each marked line remain genuinely collinear after both germ operations. -/
theorem Family.raw_volume (l w : Filter ℕ) (hl:l≤atTop) (e:G.Events) (a b:Fin 3) :
    vol (G.stat l w (G.tag e)) (G.raw l w (G.slot a e)) (G.raw l w (G.slot b e)) = 0 := by
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall; intro t
  apply Germ.coe_eq.mpr
  filter_upwards [(G.numbers.mono_left hl).eventually (eventually_gt_atTop t)] with i hi
  exact G.vol_legal e a b t i hi

private theorem Family.wedge_legal (e:G.Events) {a b:Fin 3} (hab:a≠b) (t i:ℕ) (hi:t < G.m i) :
    ∃ d f, wedge (G.values (G.slot a e) t i) (G.values (G.slot b e) t i) d f ≠ 0 := by
  obtain ⟨r,hr0,hr⟩ := G.scale_legal (G.slot a e) t i hi
  obtain ⟨s,hs0,hs⟩ := G.scale_legal (G.slot b e) t i hi
  obtain ⟨d,f,hn⟩ := (G.scene i).separate_true (G.copyIndex t i) (e i) hab
  refine ⟨d,f,?_⟩
  simp only [wedge,hr,hs]
  have hmul := mul_ne_zero (mul_ne_zero hr0 hs0) (Complex.ofReal_ne_zero.mpr hn)
  push_cast [wedge] at hmul
  convert hmul using 1 <;> dsimp [Family.point,Family.slot] <;> ring

/-- No common nonzero minor need be fixed in advance across all faithful copies. If all
minors vanished in the iterated germ, their finite intersection would vanish on a real copy. -/
theorem Family.raw_separate (l w : Filter ℕ) [NeBot l] [NeBot w] (hl:l≤atTop) (e:G.Events)
    {a b:Fin 3} (hab:a≠b) : ∃d f, wedge (G.raw l w (G.slot a e)) (G.raw l w (G.slot b e)) d f ≠0 := by
  classical
  by_contra! hzero
  have H (d f : Fin 3) : ∀ᶠ t in w, wedge (G.valGerm l t (G.slot a e)) (G.valGerm l t (G.slot b e)) d f = 0 :=
    Germ.coe_eq.mp (hzero d f)
  have HA := (eventually_all.mpr fun d => eventually_all.mpr (H d)).exists
  obtain ⟨t,ht⟩ := HA
  have H' (d f : Fin 3) : ∀ᶠ i in l, wedge (G.values (G.slot a e) t i) (G.values (G.slot b e) t i) d f = 0 :=
    Germ.coe_eq.mp (ht d f)
  have HI := eventually_all.mpr fun d => eventually_all.mpr (H' d)
  obtain ⟨i,hi,hi0⟩ := (HI.and ((G.numbers.mono_left hl).eventually (eventually_gt_atTop t))).exists
  obtain ⟨d,f,hn⟩ := G.wedge_legal e hab t i hi0
  exact hn (hi d f)
/-- The exact profile in an arbitrary embedded seed field.  The two comparison equalities
are the standard semiring and evaluation identities (`coe_eval_seed`, `generic_chart` for
the concrete canonical seed). No collinearity or nonproportionality over that field is
assumed. -/
theorem Family.seed_profile (l w : Filter ℕ) [NeBot l] [NeBot w] (hl:l≤atTop)
    {D : Type*} [Field D] (φ : D →+* Germ w (Space l)) (κ : Space l →+* D)
    (hκ : ∀x, φ (κ x) = Germ.const x) (q : G.Rows→Fin 3→D)
    (hq : ∀x j,φ (q x j)=G.raw l w x j) :
    (∀e:G.Events, ∀a b, vol (κ ∘ G.hubVec l (G.tag e)) (q (G.slot a e)) (q (G.slot b e))=0) ∧
    ∀e:G.Events, ∀a b, a≠b → ∃d f,q (G.slot a e) d*q (G.slot b e) f≠q (G.slot a e) f*q (G.slot b e) d := by
  constructor
  · intro e a b
    apply φ.injective
    have eq := congrArg (fun s => vol s (G.raw l w (G.slot a e)) (G.raw l w (G.slot b e)))
      (funext (fun i => hκ (G.hubVec l (G.tag e) i)))
    rw [map_zero,←vol_map]
    change vol (fun i=>φ (κ (G.hubVec l (G.tag e) i))) (fun j=>φ (q (G.slot a e) j)) (fun j=>φ (q (G.slot b e) j))=0
    simp only [hq]
    exact eq.trans (G.raw_volume l w hl e a b)
  · intro e a b hab
    obtain ⟨d,f,hn⟩ := G.raw_separate l w hl e hab
    refine ⟨d,f,fun he => hn (sub_eq_zero.mpr ?_)⟩
    simpa only [map_mul,hq] using congrArg φ he

@[simp] lemma Family.hub_last (l : Filter ℕ) (c:G.Hubs) : G.hubVec l c 2 = 1 := rfl

theorem Family.hub_eq (l:Filter ℕ) (c:G.Hubs) :
    G.hubVec l c = ![Germ.ofFun (fun i => ((G.scene i).static (c i) 0 : ℂ)),
      Germ.ofFun (fun i => ((G.scene i).static (c i) 1 : ℂ)),1] := by funext i; fin_cases i <;> rfl

/-- An arbitrary further change to the function-curve field (even a change of constants)
preserves the computed geometric register from the seed model. This variant names exactly
the static abscissa and ordinate binders used by the moving-pencil and visiting modules. -/
theorem Family.curve_profile (l w : Filter ℕ) [NeBot l] [NeBot w] (hl:l≤atTop)
    {D F : Type*} [Field D] [Field F] (φ : D →+* Germ w (Space l)) (κ : Space l →+* D)
    (hκ : ∀x, φ (κ x) = Germ.const x) (q : G.Rows→Fin 3→D)
    (hq : ∀x j,φ (q x j)=G.raw l w x j) (ψ : D→+* F) :
    (∀e:G.Events, ∀a b, let A := G.hubVec l (G.tag e)
      vol ![ψ (κ (A 0)),ψ (κ (A 1)),1] (ψ ∘ q (G.slot a e)) (ψ ∘ q (G.slot b e)) = 0) ∧
    ∀e:G.Events, ∀a b, a≠b → ∃d f,
      ψ (q (G.slot a e) d)*ψ (q (G.slot b e) f) ≠ ψ (q (G.slot a e) f)*ψ (q (G.slot b e) d) := by
  obtain ⟨hz,hs⟩ := G.seed_profile l w hl φ κ hκ q hq
  constructor
  · intro e a b; dsimp only
    have ha : ![ψ (κ (G.hubVec l (G.tag e) 0)),ψ (κ (G.hubVec l (G.tag e) 1)),1] =
        ψ ∘ (κ ∘ G.hubVec l (G.tag e)) := by funext j; fin_cases j <;> simp [Function.comp_def]
    rw [ha,vol_map,hz,map_zero]
  · intro e a b hab; obtain ⟨d,f,hn⟩ := hs e a b hab
    refine ⟨d,f,?_⟩; rw [←map_mul,←map_mul]; exact ψ.injective.ne hn

/-- Converting evaluation in any chosen copy of the canonical polynomial chart into the
actual normalized real rays, exactly f398's unit-scaled specialization hypothesis. -/
theorem Family.copy_profile (l : Filter ℕ) (hl:l≤atTop) {T : Type*} [CommRing T] (t:ℕ)
    (e:T→+*Space l) (q:G.Rows→Fin 3→T) (hq:∀x j,e (q x j)=G.valGerm l t x j) :
    ∀x,∃u:(Space l)ˣ,∀j,e (q x j) = (u:Space l)* Germ.ofFun (fun i=> (hom (G.point t i (x i)) j:ℂ)) := by
  intro x; obtain ⟨u,h⟩ := G.germ_scale l hl t x
  exact ⟨u,fun j => (hq x j).trans (h j)⟩
end
end Erdos101.SceneFamily14
#print axioms Erdos101.SceneFamily14.Family.curve_profile
#print axioms Erdos101.SceneFamily14.Family.copy_profile
