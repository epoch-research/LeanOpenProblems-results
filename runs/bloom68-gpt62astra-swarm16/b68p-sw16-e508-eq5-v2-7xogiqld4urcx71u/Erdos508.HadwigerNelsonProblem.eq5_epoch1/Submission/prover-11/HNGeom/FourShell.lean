import Submission.HNGeom.FourMonodromy
import Submission.Tangent.Arc

/-! Excluding an induced quadrilateral by angular transport at a four-colour junction. -/
namespace HNFour
open Set Filter Topology Complex Metric
open HN508.Tangent
noncomputable section

private local instance : Nontrivial Circle := ⟨⟨-1,1,Circle.neg_ne_self _⟩⟩

/-- Transfer local circle information to its ambient norm-one version. -/
lemma on_circle {u : Circle} {P : ℂ → Prop} (h : ∀ᶠ v : Circle in 𝓝 u, P v) :
    ∀ᶠ z in 𝓝 (u:ℂ), ‖z‖=1 → P z := by
  have h' := (eventually_nhds_subtype_iff (sphere (0:ℂ) 1) u P).mp h
  simpa only [mem_sphere_zero_iff_norm] using eventually_nhdsWithin_iff.mp h'

private lemma choose_other {Y : Set Circle} (ho : IsOpen Y) (hn : Y.Nonempty) (z : Circle) :
    ∃ y ∈ Y, y ≠ z ∧ y ≠ -z := by
  classical
  obtain ⟨v,hv⟩ := hn
  obtain ⟨y,hy,hm⟩ := (infinite_of_mem_nhds v (ho.mem_nhds hv)).exists_notMem_finset {z,-z}
  exact ⟨y,hy,by simpa using hm⟩

/-- In a product of two open arcs, non-parallel translates are dense;
therefore a closed colour covering all regular sums covers every limiting sum. -/
lemma all_sums {x : ℂ} {X Y : Set Circle} (hY : IsOpen Y) {F : Set ℂ} (hF : IsClosed F)
    (hs : ∀ u∈X, ∀ v∈Y, v≠u → v≠-u → x+(u:ℂ)+v∈F) :
    ∀ u∈closure X, ∀ v∈closure Y, x+(u:ℂ)+v∈F := by
  have hh {u : Circle} (hu : u∈X) : MapsTo (fun v : Circle => x+(u:ℂ)+v) Y F := by
    intro v hv
    by_contra hex
    let W := (fun t : Circle => x+(u:ℂ)+t) ⁻¹' Fᶜ
    have hw : IsOpen W := hF.isOpen_compl.preimage (continuous_const.add continuous_subtype_val)
    obtain ⟨t,ht,ht'⟩ := choose_other (hw.inter hY) ⟨v,hex,hv⟩ u
    exact ht.1 (hs u hu t ht.2 ht'.1 ht'.2)
  have ht : MapsTo (fun p : Circle × Circle => x+(p.1:ℂ)+p.2) (X ×ˢ Y) F :=
    fun ⟨_,_⟩ h => hh h.1 h.2
  have k := ht.closure ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).add
    (continuous_subtype_val.comp continuous_snd))
  rw [closure_prod_eq,hF.closure_eq] at k
  exact fun u hu v hv => k (x := (u,v)) ⟨hu,hv⟩

/-- If an entire product X+Y lies in the regular closed colour F, chords
of the closed X-shell cannot have length one. -/
lemma shell_gap {x : ℂ} {X Y : Set Circle} {A : Set ℂ} (hA : IsOpen A)
    (hf : ∀ p∈A, ∀ q∈A, ‖p-q‖≠1) (hy : IsOpen Y) (hyn : Y.Nonempty)
    (hsum : ∀ a ∈ X, ∀ b ∈ Y, x+(a:ℂ)+b∈closure A)
    {a b : Circle} (ha : a∈X) (hb : b∈X) : ‖(a:ℂ)-b‖≠1 := by
  intro e
  let d : Circle := ⟨(a:ℂ)-b,mem_sphere_zero_iff_norm.mpr e⟩
  obtain ⟨v,hv,hv1,hv2⟩ := choose_other hy hyn d
  have h1 : (d:ℂ) ≠ (v:ℂ) := fun h => hv1 (Circle.ext h.symm)
  have h2 : (d:ℂ) ≠ -(v:ℂ) := fun h => hv2 (Circle.ext (by simpa using congrArg Neg.neg h.symm))
  have harc : ∀ᶠ t:Circle in 𝓝 v, x+(b:ℂ)+t∈closure A :=
    Filter.Eventually.mono (hy.mem_nhds hv) (fun t ht => hsum b hb t ht)
  have hh := arc_sum_not_mem hA hf (Circle.norm_coe v) (Circle.norm_coe d) h1 h2 (on_circle harc)
  exact hh (by change x+(b:ℂ)+v+((a:ℂ)-b)∈closure A; rw [show x+(b:ℂ)+v+((a:ℂ)-b) = x+(a:ℂ)+v by ring]; exact hsum a ha v hv)

private def rootRaw : ℂ := ⟨1/2,Real.sqrt 3/2⟩
private lemma r2 : rootRaw^2 = rootRaw-1 := by
  apply Complex.ext <;> norm_num [pow_two, rootRaw, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
private lemma r3 : rootRaw^3 = -1 := by linear_combination (rootRaw+1)*r2
private lemma norm_rootRaw : ‖rootRaw‖ = 1 := by
  have := congrArg norm r3
  rw [norm_pow,norm_neg,norm_one] at this
  nlinarith [sq_nonneg (‖rootRaw‖-1),sq_nonneg (‖rootRaw‖+1),norm_nonneg rootRaw]
private def w : Circle := ⟨rootRaw,mem_sphere_zero_iff_norm.mpr norm_rootRaw⟩
private lemma w3 : w^3 = -1 := Circle.ext (show rootRaw^3= -1 from r3)
private lemma w6 : w^6 = 1 := by
  apply Circle.ext; change rootRaw^6=1; rw [show 6=3*2 by decide,pow_mul,r3]; norm_num
private lemma chord_len (v : Circle) : ‖(w*v:Circle)-(v:ℂ)‖ = 1 := by
  change ‖rootRaw*(v:ℂ)-v‖ = 1
  rw [← sub_one_mul, norm_mul, ← r2, norm_pow, norm_rootRaw, Circle.norm_coe]; norm_num
private lemma not_skew_self (v : Circle) : (w*v:ℂ)-(v:ℂ) ≠ v := by
  intro h
  have : (rootRaw-2)*(v:ℂ)=0 := by change rootRaw*(v:ℂ)-v=v at h; linear_combination h
  have hz := (mul_eq_zero.mp this).resolve_right (Circle.coe_ne_zero v)
  have h2 := congrArg Complex.re (sub_eq_zero.mp hz)
  norm_num [rootRaw] at h2
private lemma not_skew_neg (v : Circle) : (w*v:ℂ)-(v:ℂ) ≠ -(v:ℂ) := by
  intro h
  have : ((w*v:Circle):ℂ) = 0 := by rw [Circle.coe_mul]; linear_combination h
  exact Circle.coe_ne_zero _ this
private def R (i : Fin 6) : Circle → Circle := (w ^ i.val * ·)
private lemma R1 (t : Circle) (i : Fin 6) : R (i+1) t = w * R i t := by
  fin_cases i <;> norm_num [R, Fin.add_def, ←mul_assoc, ←pow_succ', w6]; simp [pow_two]
private lemma Rshift (t : Circle) (i : Fin 6) : R i (R 1 t) = R (i+1) t := by
  rw [R1]; change w^i.val*(w^1*t)=w*(w^i.val*t); rw [pow_one]; ac_rfl
private lemma R3 (t : Circle) (i : Fin 6) : R (i+3) t = -R i t := by
  have h : i+3 = ((i+1)+1)+1 := by omega
  rw [h,R1,R1,R1,←mul_assoc,←mul_assoc]; simp [←pow_succ,←pow_two,w3]

/-- Closed palette of a point. -/
def P (O : Fin 5 → Set ℂ) (z : ℂ) : Finset (Fin 5) := by
  classical exact Finset.univ.filter fun i => z ∈ closure (O i)
@[simp] lemma mem_P {O : Fin 5 → Set ℂ} {z : ℂ} {i : Fin 5} : i∈P O z ↔ z∈closure (O i) := by
  classical simp [P]

/-- Definitional alias for the maximal-graph compatibility on a pair. -/
def Compat (O : Fin 5 → Set ℂ) (x : ℂ) (a b : Fin 5) : Prop :=
  ∀ u : ℂ, ‖u‖=1 → ∃ k : Fin 5, k≠a ∧ k≠b ∧ x+u∈closure (O k)

private def box (O : Fin 5 → Set ℂ) (x : ℂ) (s : Finset (Fin 5)) :=
  {v : Circle | P O (x+(v:ℂ)) ⊆ s}
private lemma open_palette (O : Fin 5 → Set ℂ) (s : Finset (Fin 5)) : IsOpen {z | P O z ⊆ s} := by
  let V := ⋃ i ∈ (↑s : Set (Fin 5))ᶜ, closure (O i)
  have hV : IsClosed V := (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closure
  have eq : {z | P O z ⊆ s} = Vᶜ := by
    ext z
    change (P O z ⊆ s) ↔ ¬ z ∈ ⋃ i ∈ (↑s : Set (Fin 5))ᶜ, closure (O i)
    simp only [mem_iUnion₂, not_exists, Set.mem_compl_iff, Finset.mem_coe]
    constructor
    · intro h i hi hi'; exact hi (h (mem_P.mpr hi'))
    · intro h i hi; by_contra hnot; exact h i hnot (mem_P.mp hi)
  rw [eq]; exact hV.isOpen_compl
private lemma box_open (O : Fin 5 → Set ℂ) (x : ℂ) (s : Finset (Fin 5)) : IsOpen (box O x s) :=
  (open_palette O s).preimage (continuous_const.add continuous_subtype_val)

private lemma box_nonempty {O : Fin 5 → Set ℂ} {x : ℂ} {a b : Fin 5}
    (h : ¬Compat O x a b) : (box O x {a,b}).Nonempty := by
  classical
  unfold Compat at h
  push Not at h
  obtain ⟨u,hu,hu'⟩ := h
  refine ⟨⟨u,mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton]; by_contra! hn
  exact hu' i hn.1 hn.2 (mem_P.mp hi)

private lemma singleton_impossible {O : Fin 5 → Set ℂ} {x : ℂ} (v : Circle) {i : Fin 5}
    (ho : IsOpen (O i)) (hf : ∀ p∈O i, ∀ q∈O i, ‖p-q‖≠1)
    (hc : ∀ p, ∃ j, p ∈ closure (O j)) (hix : i∈P O x) : ¬ (P O (x+v) ⊆ {i}) := by
  intro hs
  have hev : ∀ᶠ y in 𝓝 x, P O (y+v) ⊆ {i} :=
    (show Continuous (fun y:ℂ=>y+(v:ℂ)) by fun_prop).continuousAt ((open_palette O {i}).mem_nhds hs)
  obtain ⟨y,hy,hyO⟩ := mem_closure_iff_nhds.mp (mem_P.mp hix) _ hev
  obtain ⟨j,hj⟩ := hc (y+v)
  have e : j=i := Finset.mem_singleton.mp (hy (mem_P.mpr hj))
  exact closed_open_unit ho hf (e ▸ hj) hyO (by simpa using Circle.norm_coe v)

private lemma full_pair {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hf : ∀ i, ∀ p∈O i, ∀ q∈O i, ‖p-q‖≠1) (hc : ∀ p, ∃ i, p∈closure (O i))
    {x : ℂ} {A : Finset (Fin 5)} (hA : A.card=2) (ha : A⊆P O x) {v : Circle} (hv : v∈box O x A) :
    P O (x+v)=A := by
  classical
  change P O (x+v)⊆A at hv
  apply Finset.eq_of_subset_of_card_le hv
  by_contra! h
  have h' : (P O (x+v)).card ≤ 1 := by omega
  obtain ⟨j,hj⟩ := hc (x+v)
  have hj' := mem_P.mpr hj
  exact singleton_impossible v (ho j) (hf j) hc (ha (hv hj'))
    (fun i hi => Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp h' hi hj'))

private lemma forbid_sum {O : Fin 5 → Set ℂ} (ho : ∀i, IsOpen (O i))
    (hf : ∀ i, ∀ p∈O i, ∀ q∈O i, ‖p-q‖≠1) (hc : ∀ p, ∃ i, p∈closure (O i))
    {x : ℂ} {A : Finset (Fin 5)} (hA : A.card=2) (ha : A⊆P O x) {v u : Circle}
    (hu : u∈box O x A) (hv1 : v≠u) (hv2 : v≠-u) : Disjoint A (P O (x+u+v)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hip
  have hr : ∀ᶠ y : Circle in 𝓝 u, x+(y:ℂ)∈closure (O i) := by
    filter_upwards [(box_open O x A).mem_nhds hu] with y hy
    exact mem_P.mp ((full_pair ho hf hc hA ha hy).symm ▸ hi)
  exact arc_sum_not_mem (ho i) (hf i) (Circle.norm_coe u) (Circle.norm_coe v)
    (fun h=>hv1 (Circle.ext h)) (fun h=>hv2 (Circle.ext h)) (on_circle hr) (mem_P.mp hip)

private lemma not_E_adjacent {O : Fin 5 → Set ℂ} {e : Fin 5} (ho : IsOpen (O e))
    (hf : ∀ p∈O e, ∀ q∈O e, ‖p-q‖≠1) (x : ℂ) {t : Circle}
    (ht : t∈interior {v:Circle | e∈P O (x+v)}) : e∉P O (x+ w*t) := by
  have ha : ∀ᶠ v : Circle in 𝓝 t, x+(v:ℂ)∈closure (O e) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with v hv
    exact mem_P.mp hv
  have hh := arc_sum_not_mem ho hf (Circle.norm_coe t) (chord_len t) (not_skew_self t) (not_skew_neg t) (on_circle ha)
  simpa only [mem_P,add_sub_cancel_left,add_add_sub_cancel,Circle.coe_mul] using hh

private lemma classify {p A B : Finset (Fin 5)} {e : Fin 5} (hp : p.card≤2)
    (hpart : ∀k, k∈A ∨ k∈B ∨ k=e)
    (hcross : ∀a∈A, ∀b∈B, ¬ p⊆{a,b}) : p⊆A ∨ p⊆B ∨ e∈p := by
  classical
  by_contra! h
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp h.1
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp h.2.1
  have hir : i∈A := by rcases hpart i with h|h|rfl; exact h; contradiction; exact False.elim (h.2.2 hi)
  have hjr : j∈B := by rcases hpart j with h|h|rfl; contradiction; exact h; exact False.elim (h.2.2 hj)
  have hij : i ≠ j := by intro he; exact hi' (he ▸ hjr)
  have hsub : ({i,j} : Finset _) ⊆ p := by simpa [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hi hj
  have eq : ({i,j} : Finset _) = p := Finset.eq_of_subset_of_card_le hsub (by simpa [hij] using hp)
  exact hcross i hir j hjr eq.symm.subset

private lemma core {O : Fin 5 → Set ℂ} (ho : ∀i, IsOpen (O i))
    (hf : ∀i, ∀p∈O i, ∀q∈O i, ‖p-q‖≠1) (hc : ∀ p, ∃i, p∈closure (O i))
    {x : ℂ} (rare : Dense {t:Circle | (P O (x+t)).card≤2})
    {A B : Finset (Fin 5)} {e : Fin 5} (hA : A.card=2) (hB : B.card=2)
    (ha : A⊆P O x) (hb : B⊆P O x) (he : e∉P O x)
    (hpart : ∀k, k∈A ∨ k∈B ∨ k=e) (hcross : ∀a∈A, ∀b∈B, Compat O x a b)
    (hnA : (box O x A).Nonempty) (hnB : (box O x B).Nonempty) : False := by
  classical
  let X := box O x A
  let Y := box O x B
  have hX := box_open O x A
  have hY := box_open O x B
  have H : ∀u∈closure X, ∀v∈closure Y, x+(u:ℂ)+v∈closure (O e) := by
    apply all_sums hY isClosed_closure
    intro u hu v hv n1 n2
    have H1 := forbid_sum ho hf hc hA ha hu n1 n2
    have H2 := forbid_sum ho hf hc hB hb hv n1.symm (fun h=>n2 (neg_eq_iff_eq_neg.mp h.symm))
    rw [add_right_comm] at H2
    obtain ⟨k,hk⟩ := hc (x+(u:ℂ)+v)
    obtain h|h|rfl := hpart k
    · exact False.elim (Finset.disjoint_left.mp H1 h (mem_P.mpr hk))
    · exact False.elim (Finset.disjoint_left.mp H2 h (mem_P.mpr hk))
    · exact hk
  have gapX {a b : Circle} (ha' : a∈closure X) (hb' : b∈closure X) : ‖(a:ℂ)-b‖≠1 :=
    shell_gap (ho e) (hf e) hY hnB (fun u hu v hv=>H u hu v (subset_closure hv)) ha' hb'
  have gapY {a b : Circle} (ha' : a∈closure Y) (hb' : b∈closure Y) : ‖(a:ℂ)-b‖≠1 :=
    shell_gap (ho e) (hf e) hX hnA (fun u hu v hv=>by rw [add_right_comm]; exact H v (subset_closure hv) u hu) ha' hb'
  have sep {t : Circle} (ht : t∈closure X) : -t∉closure Y := by
    intro hy
    have hh := H t ht _ hy
    apply he; simpa using hh
  have sep' {t : Circle} (ht : t∈closure Y) : -t∉closure X := by
    intro hx; exact sep hx (by simpa using ht)
  let S := {t : Circle | e ∈ P O (x+t)}
  have hS : IsClosed S := by
    convert (isClosed_closure (s:=O e)).preimage (continuous_const.add continuous_subtype_val : Continuous (fun t:Circle=>x+(t:ℂ))) using 1
    ext t; simp [S]; rfl
  let G := (X ∪ Y) ∪ interior S
  have hG : IsOpen G := (hX.union hY).union isOpen_interior
  have hD : Dense G := by
    have dr : Dense (interior S ∪ Sᶜ) := by
      intro t; rw [closure_union,closure_compl]
      by_cases h : t∈interior S
      · exact Or.inl (subset_closure h)
      · exact Or.inr h
    apply (rare.inter_of_isOpen_right dr (isOpen_interior.union hS.isOpen_compl)).mono
    intro t ht
    have hposs := classify ht.1 hpart (fun i hi j hj sub=>by
      obtain ⟨k,hi',hj',hk⟩ := hcross i hi j hj t (Circle.norm_coe t)
      simpa [hi',hj'] using sub (mem_P.mpr hk))
    obtain H|H|H := hposs
    · exact Or.inl (Or.inl H)
    · exact Or.inl (Or.inr H)
    · exact Or.inr (ht.2.resolve_right (fun n=>n H))
  have dom : Dense (⋂ i : Fin 6, R i ⁻¹' G) := dense_iInter_of_isOpen
    (fun i=>hG.preimage (continuous_const.mul continuous_id))
    (fun i=>hD.preimage (Homeomorph.mulLeft (w^i.val)).isOpenMap)
  let code (v : Circle) : Fin 3 := if v∈X then 0 else if v∈Y then 1 else 2
  have c0 {v} (h : code v=0) : v∈X := by
    by_contra hn; by_cases h' : v∈Y <;> simp [code,hn,h'] at h
  have c1 {v} (h : code v=1) : v∈Y := by
    by_contra hn; by_cases h' : v∈X <;> simp [code,hn,h'] at h
  have c2 {v} (h : code v=2) (hg : v∈G) : v∈interior S := by
    rcases hg with ((h'|h')|hh)
    · simp [code,h'] at h
    · by_cases H':v∈X <;> simp [code,h',H'] at h
    · exact hh
  have gx {t : Circle} (ht : t∈closure X) : w*t∉closure X :=
    fun H' => gapX H' ht (chord_len t)
  have gy {t : Circle} (ht : t∈closure Y) : w*t∉closure Y :=
    fun H' => gapY H' ht (chord_len t)
  apply HNMonodromy.no_shell_states R (fun i=>continuous_const.mul continuous_id) Rshift
    (closure X) (closure Y) isClosed_closure isClosed_closure
    (fun t i ht=>by rw [R1]; exact gx ht) (fun t i ht=>by rw [R1]; exact gy ht)
    (fun t i ht=>by rw [R3]; exact sep ht) (fun t i ht=>by rw [R3]; exact sep' ht)
  apply dom.mono
  intro t ht
  have Hdom (i : Fin 6) : R i t∈G := mem_iInter.mp ht i
  refine ⟨(fun i=>code (R i t)), (fun i h=>?_),(fun i=>⟨(fun h=>subset_closure (c0 h)), (fun h=>subset_closure (c1 h))⟩)⟩
  change code (R i t)=code (R (i+1) t) at h
  rcases (show code (R i t)=0 ∨ code (R i t)=1 ∨ code (R i t)=2 by omega) with e0|e1|e2
  · exact gx (subset_closure (c0 e0)) (by rw [←R1]; exact subset_closure (c0 (h.symm.trans e0)))
  · exact gy (subset_closure (c1 e1)) (by rw [←R1]; exact subset_closure (c1 (h.symm.trans e1)))
  · have bad := not_E_adjacent (ho e) (hf e) x (c2 e2 (Hdom i))
    have good := interior_subset (c2 (h.symm.trans e2) (Hdom _))
    rw [R1] at good; exact bad good

private lemma compat_swap {O : Fin 5 → Set ℂ} {x : ℂ} {a b : Fin 5} (h : Compat O x a b) : Compat O x b a := by
  intro u hu; obtain ⟨k,hk,hk',hkm⟩ := h u hu; exact ⟨k,hk',hk,hkm⟩

/-- Every cycle of four distinct active hues has an active diagonal. -/
theorem chord {O : Fin 5 → Set ℂ} (ho : ∀i, IsOpen (O i))
    (hf : ∀i, ∀p∈O i, ∀q∈O i, ‖p-q‖≠1) (hc : ∀ p, ∃i, p∈closure (O i))
    (x : ℂ) (h4 : (P O x).card≤4) (rare : Dense {t:Circle | (P O (x+t)).card≤2})
    {a b c d : Fin 5} (ha : a∈P O x) (hb : b∈P O x) (hc' : c∈P O x) (hd : d∈P O x)
    (hn : [a,b,c,d].Nodup) (h₀ : Compat O x a b) (h₁ : Compat O x b c)
    (h₂ : Compat O x c d) (h₃ : Compat O x d a) : Compat O x a c ∨ Compat O x b d := by
  classical
  by_contra! nc
  have hdist : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by simpa [List.nodup_cons,and_assoc] using hn
  rcases hdist with ⟨ab,ac,ad,bc,bd,cd⟩
  let A : Finset (Fin 5) := {a,c}
  let B : Finset (Fin 5) := {b,d}
  have hA : A.card=2 := by simp [A,ac]
  have hB : B.card=2 := by simp [B,bd]
  have hax : A⊆P O x := by simpa [A,Finset.insert_subset_iff] using And.intro ha hc'
  have hbx : B⊆P O x := by simpa [B,Finset.insert_subset_iff] using And.intro hb hd
  have hAB : Disjoint A B := by simp [A,B,ab.symm,ad.symm,bc,cd.symm]
  obtain ⟨e,_,he⟩ := (Finset.exists_mem_notMem_of_card_lt_card
    (show (P O x).card < (Finset.univ : Finset (Fin 5)).card by simpa using (show (P O x).card<5 by omega)))
  have he' : e∉A∪B := fun h=>he (Finset.union_subset hax hbx h)
  have sz : (A∪B).card=4 := by rw [Finset.card_union_of_disjoint hAB,hA,hB]
  have all : insert e (A∪B) = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [he',sz])
  have hpart (k) : k∈A ∨ k∈B ∨ k=e := by
    have hh : k∈insert e (A∪B) := all.symm ▸ Finset.mem_univ k
    simp only [Finset.mem_insert,Finset.mem_union] at hh; tauto
  apply core ho hf hc rare hA hB hax hbx he hpart _ (box_nonempty nc.1) (box_nonempty nc.2)
  intro i hi j hj
  simp only [A,Finset.mem_insert,Finset.mem_singleton] at hi
  simp only [B,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact h₀
  · exact compat_swap h₃
  · exact compat_swap h₁
  · exact h₂

end
end HNFour
#print axioms HNFour.chord
