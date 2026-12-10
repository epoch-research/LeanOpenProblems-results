import Submission.RankGrid

/-! # A degree bound on the number of discrete product-blocks hit by a real algebraic curve -/
noncomputable section
open Finset Polynomial Set Filter Topology Classical
namespace Erdos104.RankGrid

section bivariate
variable {K : Type*} [Field K] {G : K[X][X]}
private abbrev πr := algebraMap K[X] (RatFunc K)
/-- The bad fiber locator. -/
def loc (G : K[X][X]) := G.leadingCoeff * G.resultant G.derivative

lemma loc_ne [CharZero K] (hi : Irreducible (G.map πr)) : loc G ≠ 0 := by
  have hg : G≠0 := by rintro rfl; simp at hi
  apply mul_ne_zero (leadingCoeff_ne_zero.mpr hg)
  intro hz
  have hr := resultant_ne_zero (G.map πr) (derivative (G.map πr)) hi.separable
  apply hr
  rw [derivative_map,natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K),natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K),resultant_map_map,hz,map_zero]

private lemma res_le {f g : K[X][X]} {d : ℕ} (m n : ℕ) (hf : ∀i, (f.coeff i).natDegree≤d)
    (hg : ∀i, (g.coeff i).natDegree≤d) : (f.resultant g m n).natDegree ≤ (m+n)*d := by
  classical
  have entry (i j : Fin (m+n)) : ((f.sylvester g m n) i j).natDegree≤d := by
    induction j using Fin.addCases with
    | left j => simp only [sylvester,Matrix.of_apply,Fin.addCases_left]; split_ifs <;> simp [hg]
    | right j => simp only [sylvester,Matrix.of_apply,Fin.addCases_right]; split_ifs <;> simp [hf]
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le; intro σ _
  refine (natDegree_smul_le ..).trans ((natDegree_prod_le _ _).trans ?_)
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun (x : Fin (m+n)) (_ : x ∈ Finset.univ) => entry (σ x) x))

lemma loc_degree (g : K[X][X]) {d e : ℕ} (hy : g.natDegree=e) (hx : ∀i,(g.coeff i).natDegree≤d) :
    (loc g).natDegree ≤ d+(e+(e-1))*d := by
  have hD i : (g.derivative.coeff i).natDegree ≤ d := by
    rw [coeff_derivative,← Nat.cast_succ]
    exact natDegree_mul_le.trans (by simpa only [natDegree_natCast,add_zero] using hx (i+1))
  refine natDegree_mul_le.trans (Nat.add_le_add (hx _) ((res_le _ _ hx hD).trans ?_))
  apply Nat.mul_le_mul_right _; rw [← hy]; exact Nat.add_le_add_left (natDegree_derivative_le _) _

lemma swap_coeff {K:Type*} [CommRing K] (p:K[X][X]) (m n:ℕ) : ((Bivariate.swap p).coeff m).coeff n = (p.coeff n).coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q h H => simp only [map_add,coeff_add,h,H]
  | monomial j l =>
    induction l using Polynomial.induction_on' with
    | add p q h H => simpa only [map_add,coeff_add] using congrArg₂ HAdd.hAdd h H
    | monomial k u =>
      rw [Bivariate.swap_monomial_monomial]; simp [coeff_monomial]; split_ifs <;> simp_all [coeff_monomial]

end bivariate

private lemma eval_cont (p : ℝ[X][X]) : Continuous fun ξ : ℝ × ℝ => p.evalEval ξ.1 ξ.2 := by
  induction p using Polynomial.induction_on' with
  | add _ _ h H => simp only [evalEval_add]; exact h.add H
  | monomial k g =>
    simp only [evalEval,eval_monomial,eval_mul,eval_pow,eval_C]
    exact (g.continuous.comp continuous_fst).mul (continuous_snd.pow _)

private theorem critical_or_boundary (p : ℝ[X][X]) {a b c d x y : ℝ}
    (hx : x∈Set.Icc a b) (hy : y∈Set.Icc c d) (hh : p.evalEval x y=0) :
    (∃ y'∈Set.Icc c d, p.evalEval a y'=0) ∨ (∃ x'∈Set.Icc a b,p.evalEval x' c=0) ∨
    (∃ x'∈Set.Icc a b,p.evalEval x' d=0) ∨ (∃ x'∈Set.Icc a b, ∃y',p.evalEval x' y'=0 ∧ p.derivative.evalEval x' y'=0) := by
  let Q := (Set.Icc a b ×ˢ Set.Icc c d) ∩ {v : ℝ × ℝ | p.evalEval v.1 v.2=0}
  have hcomp : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq (eval_cont p) continuous_const)
  obtain ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hz⟩,hmin⟩ := hcomp.exists_isMinOn (by exact ⟨(x,y),⟨hx,hy⟩,hh⟩) continuous_fst.continuousOn
  change u∈Set.Icc a b at hu; change v∈Set.Icc c d at hv; change p.evalEval u v=0 at hz
  by_cases h : a=u; · exact Or.inl ⟨v,hv,h ▸ hz⟩
  have hau : a<u := lt_of_le_of_ne hu.1 h
  by_cases h : c=v; · exact Or.inr (Or.inl ⟨u,hu,h ▸ hz⟩)
  have hcv : c<v := lt_of_le_of_ne hv.1 h
  by_cases h : v=d; · exact Or.inr (Or.inr (Or.inl ⟨u,hu,h ▸ hz⟩))
  have hvd : v<d := lt_of_le_of_ne hv.2 h
  refine Or.inr (Or.inr (Or.inr ⟨u,hu,v,hz,?_⟩))
  let f := p.map (evalRingHom u)
  have hf : f.eval v=0 := (map_evalRingHom_eval ..).trans hz
  rw [← map_evalRingHom_eval, ← derivative_map, ← Polynomial.deriv]
  change deriv (fun t => f.eval t) v = 0
  by_cases h : ∀t∈Set.Icc c d, 0≤f.eval t
  · exact (show IsMinOn (fun t => f.eval t) (Set.Icc c d) v from fun t ht => (show f.eval v≤f.eval t from hf.symm ▸ h t ht)).isLocalMin (Icc_mem_nhds hcv hvd) |>.deriv_eq_zero
  by_cases H : ∀t∈Set.Icc c d, f.eval t≤0
  · exact (show IsMaxOn (fun t => f.eval t) (Set.Icc c d) v from fun t ht => (show f.eval t≤f.eval v from hf.symm ▸ H t ht)).isLocalMax (Icc_mem_nhds hcv hvd) |>.deriv_eq_zero
  push Not at h H
  obtain ⟨l,hl,hl'⟩ := h; obtain ⟨r,hr,hr'⟩ := H
  rw [show f = _ from rfl,map_evalRingHom_eval] at hl' hr'
  have hev : ∀ᶠ z:ℝ in 𝓝 u, a<z ∧ p.evalEval z l<0 ∧ 0<p.evalEval z r := by
    filter_upwards [eventually_gt_nhds hau, ((p.eval (C l)).continuous.continuousAt.eventually_lt continuousAt_const hl'),
      (continuousAt_const.eventually_lt (p.eval (C r)).continuous.continuousAt hr')] with z h1 h2 h3; exact ⟨h1,h2,h3⟩
  obtain ⟨z,hzu,haz,hn,hp⟩ := hev.exists_lt
  have hzcont : Continuous (p.evalEval z) := by simpa only [← map_evalRingHom_eval] using (p.map (evalRingHom z)).continuous
  obtain ⟨t,ht,h0⟩ := intermediate_value_uIcc hzcont.continuousOn ((Set.mem_uIcc).mpr (Or.inl ⟨hn.le,hp.le⟩))
  have hm := hmin (a:=(z,t)) (show (z,t) ∈ Q from ⟨⟨⟨haz.le,hzu.le.trans hu.2⟩,Set.uIcc_subset_Icc hl hr ht⟩,h0⟩)
  exact False.elim (hzu.not_ge hm)

variable {A : Finset ℝ} {b:ℕ} (G : Axis A b)
private def interval (i:ℕ) := Set.Icc (G.lo i) (G.hi i)
private def cells (p : ℝ[X][X]) := (G.I ×ˢ G.I).filter fun ij => ∃ x∈interval G ij.1, ∃y∈interval G ij.2,p.evalEval x y=0

private def bands (S : Finset ℝ) := G.I.filter (fun i => ∃ x∈S,x∈interval G i)
private lemma bands_card (S : Finset ℝ) : (bands G S).card ≤ S.card := by
  classical
  let T := bands G S
  choose f hf hI using (fun (i : ℕ) (hi : i∈T) => (mem_filter.mp hi).2)
  apply card_le_card_of_injOn (fun i => if hi:i∈T then f i hi else 0) (t:=S)
  · intro i hi; change i∈T at hi; dsimp only; rw [dif_pos hi]; exact hf i hi
  · intro i hi j hj h; change i∈T at hi; change j∈T at hj; dsimp only at h; rw [dif_pos hi,dif_pos hj] at h
    exact G.unique_bin (mem_filter.mp hi).1 (mem_filter.mp hj).1 (hI i hi) (h.symm ▸ hI j hj)

private def walls (B : ℕ→Finset ℝ) := (G.I ×ˢ G.I).filter fun ij => ij.2∈bands G (B ij.1)
private lemma walls_card (B : ℕ→Finset ℝ) {d : ℕ} (h : ∀i,(B i).card≤d) : (walls G B).card ≤ G.I.card*d := by
  classical
  have hmem (ij) (hj : ij∈walls G B) : ij.1∈G.I := (mem_product.mp (mem_filter.mp hj).1).1
  apply (card_le_mul_card_image_of_maps_to hmem d (fun i hi => ?_)).trans (le_of_eq (Nat.mul_comm ..))
  apply (card_le_card_of_injOn Prod.snd (t:=bands G (B i)) ?_ ?_).trans ((bands_card G _).trans (h i))
  · intro x hx; obtain ⟨hx,hh⟩ := mem_filter.mp hx; exact hh ▸ (mem_filter.mp hx).2
  · intro x hx y hy h; exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h

private lemma eval_swap (p:ℝ[X][X]) (x y : ℝ) : (Bivariate.swap p).evalEval y x=p.evalEval x y := by
  induction p using Polynomial.induction_on' with
  | add _ _ h H => simp only [map_add,evalEval_add,h,H]
  | monomial j l =>
    induction l using Polynomial.induction_on' with
    | add p q h H => simp only [map_add,evalEval_add,h,H]
    | monomial k u => rw [Bivariate.swap_monomial_monomial]; simp only [evalEval,eval_monomial,eval_mul,eval_pow,eval_C]; ring

private lemma spec_ne (p:ℝ[X][X]) (hp:Irreducible p) (hd:p.natDegree≠0) (x:ℝ) : p.map (evalRingHom x) ≠ 0 := by
  intro he
  have hdv : C (X-C x) ∣ p := by
    rw [C_dvd_iff_dvd_coeff]; intro k; apply dvd_iff_isRoot.mpr
    have hh := congrArg (fun g:ℝ[X] => g.coeff k) he
    simpa only [IsRoot.def,coeff_map,coe_evalRingHom,coeff_zero] using hh
  have h := (isPrimitive_iff_isUnit_of_C_dvd.mp (hp.isPrimitive hd) _ hdv)
  have := natDegree_eq_zero_of_isUnit h; simp at this

lemma deg_coeff (p:ℝ[X][X]) (i:ℕ) : (p.coeff i).natDegree≤(Bivariate.swap p).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro n hn; rw [← swap_coeff,coeff_eq_zero_of_natDegree_lt hn,coeff_zero]

private def dx (p:ℝ[X][X]) := (Bivariate.swap p).natDegree
private def sx (p:ℝ[X][X]) := p.natDegree+dx p
private lemma sx_mul {p q:ℝ[X][X]} (hp:p≠0) (hq:q≠0) : sx (p*q)=sx p+sx q := by
  unfold sx dx; rw [map_mul,natDegree_mul hp hq,natDegree_mul (by simpa only [map_zero] using Bivariate.swap.injective.ne hp) (by simpa only [map_zero] using Bivariate.swap.injective.ne hq)]; omega

private lemma sx_pos {p : ℝ[X][X]} (hp:Irreducible p) : 0<sx p := by
  by_contra! hn; have hy : p.natDegree=0 := by unfold sx at hn; omega
  have hx : (p.coeff 0).natDegree=0 := by have H := deg_coeff p 0; change _≤dx p at H; unfold sx at hn; omega
  have h : p = C (C ((p.coeff 0).coeff 0)) := (eq_C_of_natDegree_eq_zero hy).trans (congrArg C (eq_C_of_natDegree_eq_zero hx))
  have h0 : (p.coeff 0).coeff 0 ≠ 0 := by intro e; rw [e,map_zero,map_zero] at h; exact hp.ne_zero h
  exact hp.not_isUnit (h ▸ isUnit_C.mpr (isUnit_C.mpr h0.isUnit))

private lemma dx_le {p:ℝ[X][X]} {D:ℕ} (h : ∀i,(p.coeff i).natDegree≤D) : dx p≤D := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro n hn; ext k; rw [swap_coeff,coeff_eq_zero_of_natDegree_lt ((h k).trans_lt hn),coeff_zero]

private lemma cardinal_swap {α β:Type*} (T:Finset (α×β)) [DecidableEq α] [DecidableEq β] : (T.image Prod.swap).card=T.card := card_image_iff.mpr Prod.swap_injective.injOn

private lemma cells_flip (p:ℝ[X][X]) : (cells G p).card=(cells G (Bivariate.swap p)).card := by
  classical
  rw [← cardinal_swap (cells G p)]
  congr 1; ext ⟨i,j⟩; simp only [Finset.mem_image,Prod.exists,Prod.swap_prod_mk,Prod.mk.injEq,cells,mem_filter,mem_product,eval_swap]
  constructor
  · rintro ⟨a,b,⟨⟨ha,hb⟩,x,hx,y,hy,h⟩,rfl,rfl⟩; exact ⟨⟨hb,ha⟩,y,hy,x,hx,h⟩
  · rintro ⟨⟨hi,hj⟩,x,hx,y,hy,h⟩; exact ⟨j,i,⟨⟨hj,hi⟩,y,hy,x,hx,h⟩,rfl,rfl⟩

private lemma column_root {p:ℝ[X][X]} (h:p≠0) (hy:p.natDegree=0) : (cells G p).card≤G.I.card * dx p := by
  let f := p.coeff 0
  have he : p=C f := eq_C_of_natDegree_eq_zero hy
  have hf : f ≠ 0 := by intro e; rw [he,e,map_zero] at h; exact h rfl
  have H : cells G p ⊆ bands G f.roots.toFinset ×ˢ G.I := by
    intro v hv; obtain ⟨hI,x,hx,y,hy,hh⟩ := mem_filter.mp hv
    obtain ⟨hi,hj⟩ := mem_product.mp hI
    rw [he,evalEval_C] at hh
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hi,x,Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hh),hx⟩,hj⟩
  apply (Finset.card_le_card H).trans; rw [card_product,mul_comm]
  exact Nat.mul_le_mul_left _ ((bands_card G _).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg_coeff p 0))))

private lemma critical_loc {p:ℝ[X][X]} (hy:p.natDegree≠0) {x y : ℝ} (hf:p.evalEval x y=0) (hg:p.derivative.evalEval x y=0) : (loc p).eval x=0 := by
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant p p.derivative le_rfl le_rfl (Or.inl hy)
  have h := congrArg (evalEval x y) he
  simp only [evalEval_add,evalEval_mul,hf,hg,zero_mul,add_zero,evalEval_C] at h
  unfold loc; rw [eval_mul,←h,mul_zero]

private lemma irred_cells {p:ℝ[X][X]} (hp:Irreducible p) (D:ℕ) (hD:sx p≤D) : (cells G p).card≤G.I.card*(4*D+2*D^2) := by
  classical
  have hy' : p.natDegree≤D := (Nat.le_add_right ..).trans hD
  have hx' : dx p≤D := (Nat.le_add_left ..).trans hD
  have hle : D ≤ 4*D+2*D^2 := by omega
  by_cases hy:p.natDegree=0
  · exact (column_root G hp.ne_zero hy).trans (Nat.mul_le_mul_left _ (hx'.trans hle))
  have hp' : Irreducible (Bivariate.swap p) := (MulEquiv.irreducible_iff Bivariate.swap).mpr hp
  by_cases hx:dx p=0
  · rw [cells_flip]; refine (column_root G hp'.ne_zero hx).trans (Nat.mul_le_mul_left _ ?_)
    change (Bivariate.swap (Bivariate.swap p)).natDegree ≤ _; rw [Bivariate.swap_swap_apply]; exact hy'.trans hle
  let roots (f:ℝ[X][X]) (x:ℝ) := (f.map (evalRingHom x)).roots.toFinset
  have hcard f x : (roots f x).card≤f.natDegree := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  have hroot {f:ℝ[X][X]} (h:Irreducible f) (hy:f.natDegree≠0) (x y:ℝ) (H:f.evalEval x y=0) : y∈roots f x :=
    Multiset.mem_toFinset.mpr ((mem_roots (spec_ne f h hy x)).mpr ((map_evalRingHom_eval ..).trans H))
  let W := walls G (fun i => roots p (G.lo i))
  let Yl := walls G (fun i => roots (Bivariate.swap p) (G.lo i))
  let Yu := walls G (fun i => roots (Bivariate.swap p) (G.hi i))
  let Q := loc p
  have hQ : Q≠0 := loc_ne ((hp.isPrimitive hy).irreducible_iff_irreducible_map_fraction_map.mp hp)
  let Z := bands G Q.roots.toFinset ×ˢ G.I
  have hW : W.card≤G.I.card*D := walls_card G _ (fun _ => (hcard ..).trans hy')
  have hYl : (Yl.image Prod.swap).card≤G.I.card*D := by rw [cardinal_swap]; exact walls_card G _ (fun _ => (hcard ..).trans hx')
  have hYu : (Yu.image Prod.swap).card≤G.I.card*D := by rw [cardinal_swap]; exact walls_card G _ (fun _ => (hcard ..).trans hx')
  have hdeg : Q.natDegree ≤ D+(D+D)*D := by
    refine (loc_degree p rfl (fun i => (deg_coeff p i).trans hx')).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _); omega
  have hZ : Z.card≤G.I.card*(D+(D+D)*D) := by rw [Finset.card_product,mul_comm]; exact Nat.mul_le_mul_left _ ((bands_card G _).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg)))
  have hsub : cells G p ⊆ W ∪ Yl.image Prod.swap ∪ Yu.image Prod.swap ∪ Z := by
    rintro ⟨i,j⟩ h; obtain ⟨hI,x,hx',y,hy',h⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hI
    simp only [Finset.mem_union]; rcases critical_or_boundary p hx' hy' h with ⟨y,hy0,hw⟩|⟨x,hx0,hw⟩|⟨x,hx0,hw⟩|⟨x,hx0,y,hf,hg⟩
    · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hI,mem_filter.mpr ⟨hj,y,hroot hp hy _ _ hw,hy0⟩⟩)))
    · exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,mem_filter.mpr ⟨hi,x,hroot hp' hx _ _ ((eval_swap ..).trans hw),hx0⟩⟩,rfl⟩)))
    · exact Or.inl (Or.inr (mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,mem_filter.mpr ⟨hi,x,hroot hp' hx _ _ ((eval_swap ..).trans hw),hx0⟩⟩,rfl⟩))
    · exact Or.inr (mem_product.mpr ⟨mem_filter.mpr ⟨hi,x,Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (critical_loc hy hf hg)),hx0⟩,hj⟩)
  refine (Finset.card_le_card hsub).trans (Finset.card_union_le _ _ |>.trans ?_)
  have h12 := Finset.card_union_le W (Yl.image Prod.swap)
  have h123 := Finset.card_union_le (W∪Yl.image Prod.swap) (Yu.image Prod.swap)
  rw [show G.I.card*(4*D+2*D^2)=G.I.card*D+G.I.card*D+G.I.card*D+G.I.card*(D+(D+D)*D) by ring]; omega

/-- Every nonzero bounded-bidegree real polynomial touches linearly many product blocks.
Only closed supporting intervals and their mutual disjointness matter. -/
theorem touch_bound (D:ℕ) {p:ℝ[X][X]} (hp:p≠0) (hy:p.natDegree≤D) (hx:∀i,(p.coeff i).natDegree≤D) :
    ((G.I ×ˢ G.I).filter (fun ij => ∃ x∈Set.Icc (G.lo ij.1) (G.hi ij.1), ∃y∈Set.Icc (G.lo ij.2) (G.hi ij.2),p.evalEval x y=0)).card ≤
      G.I.card*(4*(D+D)+2*(D+D)^2)*(D+D) := by
  classical
  let C := G.I.card*(4*(D+D)+2*(D+D)^2)
  have H (p:ℝ[X][X]) : p≠0 → sx p≤D+D → (cells G p).card ≤ C*sx p := by
    induction p using WfDvdMonoid.induction_on_irreducible with
    | zero => tauto
    | unit z hz =>
      intro _ _; have H : cells G z = ∅ := eq_empty_iff_forall_notMem.mpr (fun v hv => by
        obtain ⟨_,x,_,y,_,h⟩ := mem_filter.mp hv
        exact (hz.map (evalEvalRingHom x y)).ne_zero h)
      simp [H]
    | mul q f hq hf ih =>
      intro _ hD; rw [sx_mul hf.ne_zero hq] at hD ⊢
      have hsub : cells G (f*q) ⊆ cells G f ∪ cells G q := by
        intro v hv; obtain ⟨hi,x,hx,y,hy,h⟩ := mem_filter.mp hv
        rw [evalEval_mul,mul_eq_zero] at h; exact mem_union.mpr (h.imp (fun h => mem_filter.mpr ⟨hi,x,hx,y,hy,h⟩) (fun h => mem_filter.mpr ⟨hi,x,hx,y,hy,h⟩))
      have Hf : (cells G f).card≤C := irred_cells G hf (D+D) (by omega)
      rw [Nat.mul_add]; exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (Hf.trans (Nat.le_mul_of_pos_right _ (sx_pos hf))) (ih hq (by omega))))
  exact (H p hp (Nat.add_le_add hy (dx_le hx))).trans (Nat.mul_le_mul_left _ (Nat.add_le_add hy (dx_le hx)))

end Erdos104.RankGrid
