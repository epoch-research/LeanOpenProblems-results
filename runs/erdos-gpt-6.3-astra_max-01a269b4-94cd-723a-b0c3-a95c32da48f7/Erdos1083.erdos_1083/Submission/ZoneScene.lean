import Submission.Stage
/-! # The zone move at a generic edge of hyperplane type -/
noncomputable section
namespace Erdos1083
open Module Filter

variable {K I E : Type} [Field K] [Fintype I] {F : Subfield K}
    {B : LinearMap.BilinForm K (I → K)} {A D P L X : Plane I K}

private lemma no_section (hb : BOver F B) (hs : B.IsSymm) (hnd : B.Nondegenerate)
    (c : Core F X A) (hh : hull F X = ann B D)
    (hl : L ≤ ann B A) (ha : Disjoint A L) (hd : Disjoint D L)
    {z u : I → K} (hz : z ∈ X ⊓ L) (hz' : z ≠ 0) (hu : u ∈ L) (hu' : u ≠ 0)
    (ho : Over F u) : B u z ≠ 0 := by
  intro he
  have hzA : z ∉ A := fun h => hz' (Submodule.disjoint_def.mp ha _ h hz.2)
  have huX : Perp B (Submodule.span K {u}) X := by
    change Submodule.span K {u} ≤ ann B X
    rw [← c.plus hz.1 hzA,Submodule.span_singleton_le_iff_mem,ann_sup]
    exact ⟨hl hu, (Submodule.span_singleton_le_iff_mem _ (LinearMap.ker (B u))).mpr he⟩
  have hl' : Perp B (hull F X) (Submodule.span K {u}) :=
    hull_le ((DefOver.line ho).ann hb) (huX.swap hs)
  have huD : u ∈ ann B (ann B D) := by
    rw [← hh]; exact (hl'.swap hs) _ (Submodule.mem_span_singleton_self u)
  rw [ann_ann hnd hs] at huD
  exact hu' (Submodule.disjoint_def.mp hd _ huD hu)

omit [Fintype I] in
private lemma cutpoint (c : Core F X A) (hs : X ≤ A ⊔ P) :
    ∃ z : I → K, z ∈ X ⊓ P ∧ z ≠ 0 := by
  have he : A ⊔ P ⊓ X = X := by rw [← sup_inf_assoc_of_le _ c.2.1,inf_eq_right.mpr hs]
  have hn : X ⊓ P ≠ ⊥ := by
    intro h0
    rw [inf_comm, h0,sup_bot_eq] at he
    have hd := c.2.2
    rw [he] at hd; omega
  exact (X ⊓ P : Plane I K).ne_bot_iff.mp hn

variable {Q : LinearMap.BilinForm ℝ (I → ℝ)} {α β : E → Plane I ℝ}
    {d a b : ℕ} {U : Ultrafilter ℕ} {s : ℕ → Finset E} {V : Ultrafilter (ℕ × E)}

private lemma ul_point (W : ℕ → Plane I ℝ) {v : I → Star V}
    (hv : v ∈ up V α ⊓ fixedP V W) (hv' : sform V Q v v < 0) :
    ∃ z : ℕ → Plane I ℝ → I → ℝ, ∀ᶠ j in (V : Filter (ℕ × E)),
      z j.1 (α j.2) ∈ α j.2 ⊓ W j.1 ∧ Q (z j.1 (α j.2)) (z j.1 (α j.2)) = -1 := by
  let p := fun (k : ℕ) (X : Plane I ℝ) (x : I → ℝ) => x ∈ X ⊓ W k ∧ Q x x = -1
  refine ⟨fun k X => Classical.epsilon (p k X),?_⟩
  obtain ⟨u,rfl⟩ := vec_exists v
  have h₁ := (mem_ul ..).mp hv.1
  have h₂ := (mem_ul ..).mp hv.2
  rw [sform_apply] at hv'
  have h₃ := (star_lt V (fun j => Q (u j) (u j)) 0).mp hv'
  filter_upwards [h₁,h₂,h₃] with j hj₁ hj₂ hj₃
  change Q (u j) (u j) < 0 at hj₃
  let r := Real.sqrt (-Q (u j) (u j))
  have hr : r^2 = -Q (u j) (u j) := Real.sq_sqrt (by linarith)
  have hne : r ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  apply Classical.epsilon_spec (p := p j.1 (α j.2))
  refine ⟨r⁻¹ • u j, ⟨Submodule.smul_mem _ _ hj₁,Submodule.smul_mem _ _ hj₂⟩,?_⟩
  rw [Q.smul_left, Q.smul_right]
  field_simp
  linarith

private lemma ul_right (H W : ℕ → Plane I ℝ) (h : Core (base V) (up V β) (fixedP V H))
    (hx : up V β ≤ fixedP V H ⊔ fixedP V W) (hd : Disjoint (fixedP V H) (fixedP V W)) :
    ∃ w : ℕ → Plane I ℝ → I → ℝ, ∀ᶠ j in (V : Filter (ℕ × E)),
      w j.1 (β j.2) ∈ β j.2 ⊓ W j.1 ∧ w j.1 (β j.2) ≠ 0 ∧
      H j.1 ⊔ Submodule.span ℝ {w j.1 (β j.2)} = β j.2 := by
  let p := fun (k : ℕ) (Y : Plane I ℝ) (w : I → ℝ) =>
    w ∈ Y ⊓ W k ∧ w ≠ 0 ∧ H k ⊔ Submodule.span ℝ {w} = Y
  refine ⟨fun k Y => Classical.epsilon (p k Y),?_⟩
  obtain ⟨w,hw,hne⟩ := cutpoint h hx
  have hW : w ∉ fixedP V H := fun hz => hne (Submodule.disjoint_def.mp hd w hz hw.2)
  have he := h.plus hw.1 hW
  obtain ⟨u,rfl⟩ := vec_exists w
  have e : ulPlane V (fun j => Submodule.span ℝ {u j}) = Submodule.span (Star V) {vec V u} := by
    simpa only [Set.range_const] using ul_span V (fun j (_ : Unit) => u j)
  unfold fixedP up at he
  rw [← e, ← ul_sup, ul_eq] at he
  filter_upwards [(mem_ul ..).mp hw.1,(mem_ul ..).mp hw.2,
    Ultrafilter.eventually_not.mpr (mt (vec_zero ..).mpr hne),he] with j hj₁ hj₂ hj₃ hj₄
  exact Classical.epsilon_spec (p := p j.1 (β j.2)) ⟨u j,⟨hj₁,hj₂⟩,hj₃,hj₄⟩

private lemma no_dark {n : ℕ} {G H W : Plane I (Star V)} {x y : Finset (Star V)}
    (hs : Split Q d) (h : Ridge (base V) (sform V Q) G H (up V α) (up V β) x y d a b)
    (st : Stage (sform V Q) G H W (up V α) (up V β) d a b)
    (U : ℕ → Plane I ℝ) (hU : W = fixedP V U)
    {z : ℕ × E → I → ℝ} {w : I → Star V}
    (hz : vec V z ∈ up V α ⊓ W) (hz' : sform V Q (vec V z) (vec V z) = -1)
    (hw : w ∈ up V β ⊓ W) (hw' : w ≠ 0)
    (v : ℕ → Fin (n+1) → I → ℝ)
    (hv : ∀ᶠ j in (V : Filter (ℕ × E)), Dark n Q (U j.1) (v j.1) ∧ Inside n (v j.1) (z j)) : False := by
  subst W
  obtain ⟨M,hm,hi,hd⟩ := hs.fixed V
  obtain ⟨_,_,_,_,_,_,_,hwH,hH,hwG,hG,hnd⟩ := st
  obtain ⟨t,ht⟩ := (hv.mono (fun _ hh => hh.2)).choice
  let r := fun j : ℕ × E => v j.1
  apply h.no_cone hm hi hd (ul_base V U) hwH hH hwG hG hnd hz hz' hw hw'
    (fun i => vec V (fun j => r j i)) (vec V t)
  · exact fun i => base_vec V (fun k => v k i)
  · exact fun i => (mem_ul ..).mpr (hv.mono fun _ he => he.1.1 i)
  · exact fun i => (star_le V 0 (fun j => t j i)).mpr (ht.mono fun _ he => he.1 i)
  · rw [← vec_sum, vec_eq]; exact ht.mono fun _ he => he.2
  · intro c hc
    obtain ⟨t',rfl⟩ := vec_exists c
    rw [← vec_sum, sform_apply]
    apply (star_le V _ 0).mpr
    have htz := eventually_all.mpr (fun i => (star_le V 0 (fun j => t' j i)).mp (hc i))
    exact (hv.and htz).mono fun j he => he.1.1.2 _ he.2

variable {G H W : Plane I (Star V)}

/-- On a band of sharp hyperplane edges, every fixed nonpositive simplex
is negligible. A cutting relative to the quadric therefore saves a full
power on the left. -/
lemma Scene.zone (r : Scene Q α β U s V d a b) (hab : a < b)
    (hG : DefOver (base V) G) (hH : DefOver (base V) H) (hW : DefOver (base V) W)
    (st : Stage (sform V Q) G H W (up V α) (up V β) d a b)
    {v : I → Star V} (hv : v ∈ up V α ⊓ W) (hv' : sform V Q v v < 0) :
    Move α β U s V (a+b-1) 0 (a+b-2) := by
  obtain ⟨g,rfl⟩ := ul_of_def hG
  obtain ⟨l,rfl⟩ := ul_of_def hH
  obtain ⟨p,rfl⟩ := ul_of_def hW
  obtain ⟨S,hS,reg⟩ := r.band
  obtain ⟨x,y,tt⟩ := reg V r.edge hS
  have h := st.ridge tt hab hG hH
  have ha := h.ha
  have h0 := st.2.2.2.2.2.2.2
  obtain ⟨z,hz⟩ := ul_point (α := α) (Q := Q) (V := V) p hv hv'
  obtain ⟨w,hw⟩ := ul_right l p h.hy ((le_hull _ _).trans (h.yhull.trans h0.2.1.symm).le) h0.1
  have hWdim : finrank (Star V) (fixedP V p) = a + b + 1 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (fixedP V l) (fixedP V p)
    rw [h0.2.1, h0.1.eq_bot, finrank_bot] at e
    have := h.dim; have := h.ad; have := h.bd; have := h.gdim; have := h.hdim
    have := ann_finrank h.nd (fixedP V g)
    unfold fixedP at this e ⊢
    omega
  let T : Set (ℕ × E) := {j | j ∈ S ∧ Stage Q (g j.1) (l j.1) (p j.1) (α j.2) (β j.2) d a b ∧
    z j.1 (α j.2) ∈ α j.2 ⊓ p j.1 ∧ Q (z j.1 (α j.2)) (z j.1 (α j.2)) = -1 ∧
    w j.1 (β j.2) ∈ β j.2 ⊓ p j.1 ∧ w j.1 (β j.2) ≠ 0 ∧
    l j.1 ⊔ Submodule.span ℝ {w j.1 (β j.2)} = β j.2 ∧
    finrank ℝ (p j.1) = a+b+1 ∧ Perp Q (β j.2) (α j.2)}
  have hT : T ∈ (V : Filter (ℕ × E)) := by
    filter_upwards [hS,(ul_stage ..).mp st,hz,hw,(ul_dim ..).mp hWdim,
      (ul_perp ..).mp (h.edge.swap h.sym)] with j hj hst h1 h2 h3 h4
    exact ⟨hj,hst,h1.1,h1.2,h2.1,h2.2.1,h2.2.2,h3,h4⟩
  let Z := fun j : ℕ × E => z j.1 (α j.2)
  let R := fun j : ℕ × E => w j.1 (β j.2)
  have live (V' : Ultrafilter (ℕ × E)) (hV : Wide U s V') (hT' : T ∈ (V' : Filter (ℕ × E))) :
      (∃ x' y', Ridge (base V') (sform V' Q) (fixedP V' g) (fixedP V' l)
        (up V' α) (up V' β) x' y' d a b) ∧
      Stage (sform V' Q) (fixedP V' g) (fixedP V' l) (fixedP V' p) (up V' α) (up V' β) d a b ∧
      vec V' Z ∈ up V' α ⊓ fixedP V' p ∧ sform V' Q (vec V' Z) (vec V' Z) = -1 ∧
      vec V' R ∈ up V' β ⊓ fixedP V' p ∧ vec V' R ≠ 0 := by
    have htv : ∀ᶠ j in (V' : Filter (ℕ × E)), j ∈ T := hT'
    have st' := (ul_stage V' Q (fun j => g j.1) (fun j => l j.1) (fun j => p j.1)
      (fun j => α j.2) (fun j => β j.2)).mpr (htv.mono fun _ he => he.2.1)
    obtain ⟨x',y',t'⟩ := reg V' hV (mem_of_superset hT' (fun _ he => he.1))
    refine ⟨⟨x',y',st'.ridge t' hab (ul_base V' g) (ul_base V' l)⟩,st',?_,?_,?_,?_⟩
    · exact ⟨(mem_ul ..).mpr (htv.mono fun _ he => he.2.2.1.1),
        (mem_ul ..).mpr (htv.mono fun _ he => he.2.2.1.2)⟩
    · rw [sform_apply]
      exact (star_eq V' _ (fun _ => -1)).mpr (htv.mono fun _ he => he.2.2.2.1)
    · exact ⟨(mem_ul ..).mpr (htv.mono fun _ he => he.2.2.2.2.1.1),
        (mem_ul ..).mpr (htv.mono fun _ he => he.2.2.2.2.1.2)⟩
    · rw [Ne,vec_zero,← Ultrafilter.eventually_not]
      exact htv.mono fun _ he => he.2.2.2.2.2.1
  apply move_zone (n := a+b) (by omega) r.many Q r.space.sym p z w T hT
  · intro k e he
    obtain ⟨_,hstage,hz',hzq,hw',hwq,_,hd,hpr⟩ := he
    exact ⟨hd,hstage.2.2.2.2.2.2.2.2.2.2.2,hz'.2,hzq,hw'.2,hwq,hpr _ hw'.1 _ hz'.1⟩
  · intro k e f he hf eq
    have H := he.2.2.2.2.2.2.1
    have J := hf.2.2.2.2.2.2.1
    change l k ⊔ Submodule.span ℝ {w k (β e)} = β e at H
    rw [eq] at H
    exact H.symm.trans J
  · intro V' hV ht u hu
    obtain ⟨⟨_,_,t⟩,st',hz',hzq,hw',hwq⟩ := live V' hV ht
    obtain ⟨_,_,_,_,_,_,_,dH,eH,dG,eG,_⟩ := st'
    let f := fun j : ℕ × E => u j.1
    have hf : vec V' f ∈ fixedP V' p := (mem_ul ..).mpr (hu.mono fun _ he => he.1)
    have hf' : vec V' f ≠ 0 := mt (vec_zero ..).mp
      (Ultrafilter.eventually_not.mp (hu.mono fun _ he => he.2))
    have hx : vec V' Z ≠ 0 := by intro e; simp [e] at hzq
    have n₁ := no_section t.form t.sym t.nd t.gx t.xhull (le_sup_right.trans eH.le)
      dG dH hz' hx hf hf' (base_vec V' u)
    have n₂ := no_section t.form t.sym t.nd t.hy t.yhull (le_sup_right.trans eG.le)
      dH dG hw' hwq hf hf' (base_vec V' u)
    rw [Ne,sform_apply,star_zero,← Ultrafilter.eventually_not] at n₁ n₂
    exact ⟨n₁,n₂⟩
  · intro V' hV ht u hu
    obtain ⟨⟨_,_,t⟩,st',hz',hzq,hw',hwq⟩ := live V' hV ht
    exact no_dark r.space t st' p rfl hz' hzq hw' hwq u hu

end Erdos1083
