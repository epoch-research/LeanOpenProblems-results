import Submission.HamLinear

/-! # Finite polynomial ham-sandwich bisection -/

namespace Erdos104.HamBisect

open HamLinear Finset Matrix Polynomial Filter
open scoped Classical Topology
noncomputable section

variable {I : Type*}

def deform (f : I → ℕ → ℝ) (tag : I → ℝ) (t : ℝ) : I → ℕ → ℝ :=
  fun s j => t*(tag s)^j+f s j

/-- A single moment-curve perturbation makes all of the finitely many tested minors
nonsingular, for all but finitely many values of the deformation parameter. -/
theorem generic_deform [Fintype I] (f : I → ℕ → ℝ) (tag : I → ℝ) (hi : Function.Injective tag)
    (n : ℕ) : ∀ᶠ t in cofinite, GP (deform f tag t) n := by
  classical
  have step (k : ℕ) (h : Fin k → I) (hh : Function.Injective h) :
      ∀ᶠ t in cofinite, (frame (deform f tag t) h).det ≠ 0 := by
    let A := vandermonde (fun i => tag (h i))
    let B := frame f h
    let M := (X : ℝ[X]) • A.map C + B.map C
    have hn : M.det ≠ 0 := by
      intro hzero
      have hlead := coeff_det_X_add_C_card A B
      change M.det.coeff (Fintype.card (Fin k)) = A.det at hlead
      rw [hzero,coeff_zero] at hlead
      exact (det_vandermonde_ne_zero_iff.mpr (hi.comp hh)) hlead.symm
    have hf := M.det.finite_setOf_isRoot hn
    have hev : ∀ᶠ t in cofinite, ¬ M.det.IsRoot t := hf.compl_mem_cofinite
    filter_upwards [hev] with t ht
    have hm : (evalRingHom t).mapMatrix M = frame (deform f tag t) h := by
      ext i j; simp [M,A,B,frame,HamLinear.row,deform]
    rw [←hm,←RingHom.map_det]; exact ht
  have H (k : Fin (n+1)) (h : Fin (k:ℕ) → I) : ∀ᶠ t in cofinite, Function.Injective h →
      (frame (deform f tag t) h).det ≠ 0 := by
    by_cases hh : Function.Injective h
    · filter_upwards [step _ h hh] with _ ha; exact fun _ => ha
    · simp [hh]
  have H' := Filter.eventually_all.mpr (fun k => Filter.eventually_all.mpr (H k))
  filter_upwards [H'] with t ht
  exact fun k hk => ht ⟨k,by omega⟩

def pos [Fintype I] (f : I → ℝ) := (univ.filter (fun i => 0 < f i)).card

def weak [Fintype I] (f : I → ℝ) : Prop :=
  2 * pos f ≤ Fintype.card I ∧ 2 * pos (-f) ≤ Fintype.card I

lemma sg_as_int (z : ℝ) : sg z = (if 0<z then 1 else 0) - (if z<0 then 1 else 0) := by
  by_cases hn : z < 0
  · simp [sg,hn,not_lt.mpr hn.le]
  · by_cases hp : 0 < z
    · simp [sg,hn,hp,hp.ne']
    · have : z=0 := by linarith
      simp [this]

lemma weak_of_sum [Fintype I] (f : I → ℝ) (h : ∑ i, sg (f i)=0) : weak f := by
  classical
  simp_rw [sg_as_int,Finset.sum_sub_distrib,Finset.sum_boole,sub_eq_zero] at h
  have hn : pos (-f) = pos f := by dsimp only [pos]; simp only [Pi.neg_apply,neg_pos]; exact_mod_cast h.symm
  let P := univ.filter (fun i => 0 < f i)
  let N := univ.filter (fun i => 0 < (-f) i)
  have hd : Disjoint P N := by
    rw [disjoint_left]; intro a ha hb
    have hp := (mem_filter.mp ha).2
    have hq := (mem_filter.mp hb).2
    change 0 < f a at hp
    change 0 < -f a at hq
    linarith
  have hb : pos f + pos (-f) ≤ Fintype.card I := (card_union_of_disjoint hd).symm.le.trans (card_le_univ _)
  exact ⟨by omega,by omega⟩

lemma weak_smul [Fintype I] {u : ℝ} (hu : 0 < u) {f : I → ℝ} (h : weak f) : weak (u • f) := by
  simpa [weak,pos,Pi.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left hu, mul_neg_iff,hu,not_lt.mpr hu.le] using h

private theorem isClosed_half {Y : Type*} [TopologicalSpace Y] [Fintype I] (f : I → Y → ℝ)
    (hf : ∀ i, Continuous (f i)) : IsClosed {y | 2*pos (fun i => f i y) ≤ Fintype.card I} := by
  rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]; intro y hy
  have he : ∀ᶠ b in 𝓝 y, ∀ i, 0 < f i y → 0 < f i b := by
    rw [Filter.eventually_all]; intro i
    by_cases hi : 0 < f i y
    · filter_upwards [((isOpen_lt continuous_const (hf i)).mem_nhds hi)] with _ h; exact fun _ => h
    · simp [hi]
  filter_upwards [he] with b hb
  have hc : pos (fun i => f i y) ≤ pos (fun i => f i b) :=
    card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i, hb i (mem_filter.mp hi).2⟩)
  exact fun h => hy (le_trans (Nat.mul_le_mul_left 2 hc) h)

private theorem isClosed_weak {Y : Type*} [TopologicalSpace Y] [Fintype I] (f : I → Y → ℝ)
    (hf : ∀ i, Continuous (f i)) : IsClosed {y | weak (fun i => f i y)} :=
  (isClosed_half f hf).inter (isClosed_half (fun i y => -(f i y)) (fun i => (hf i).neg))

/-- General-position hypotheses can be dropped by specializing from a moment-curve
perturbation on a compact sphere of normals. Strict counts can only decrease. -/
theorem weak_odd (n : ℕ) {A : Fin n → Type*} [∀r, Fintype (A r)] [∀r, DecidableEq (A r)]
    (f : (i : Σ r,A r) → ℕ → ℝ) (hodd : ∀ r, Odd (Fintype.card (A r))) :
    ∃ w : Fin (n+1) → ℝ, w ≠ 0 ∧ ∀ r, weak (fun a : A r => HamLinear.row f (n+1) ⟨r,a⟩ ⬝ᵥ w) := by
  classical
  let tag (i : Σ r,A r) : ℝ := ((Fintype.equivFin _ i).val : ℝ)
  have hi : Function.Injective tag := by
    intro i j he; apply (Fintype.equivFin _).injective; apply Fin.ext; dsimp [tag] at he; exact_mod_cast he
  let W := Metric.sphere (0 : Fin (n+1) → ℝ) 1
  let val (r : Fin n) (a : A r) (y : ℝ × W) := HamLinear.row (deform f tag y.1) (n+1) ⟨r,a⟩ ⬝ᵥ y.2.val
  have hc (r : Fin n) (a : A r) : Continuous (val r a) := by
    unfold val HamLinear.row deform dotProduct
    apply continuous_finset_sum; intro i _
    exact ((continuous_fst.mul continuous_const).add continuous_const).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  let S : Set (ℝ × W) := {y | ∀ r, weak (fun a => val r a y)}
  have hs : IsClosed S := by
    change IsClosed {y | ∀ r, weak (fun a => val r a y)}
    simpa only [←Set.setOf_forall] using isClosed_iInter (fun r => isClosed_weak (val r) (hc r))
  have hproj := isClosedMap_fst_of_compactSpace S hs
  have hg : (0 : ℝ) ∈ Prod.fst '' S := by
    apply hproj.mem_of_tendsto (f := id) (b := 𝓝[≠] (0:ℝ)) (tendsto_id'.mpr nhdsWithin_le_nhds)
    filter_upwards [(generic_deform f tag hi (n+1)).filter_mono (nhdsNE_le_cofinite (0:ℝ))] with t ht
    obtain ⟨w,hw,hbal⟩ := generic_hyperplane n _ ht
      (fun r (a : A r) => (⟨r,a⟩ : Sigma A)) (fun r => sigma_mk_injective) (fun _ _ _ _ => congrArg Sigma.fst) hodd
    let c := ‖w‖⁻¹
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hc' : 0 < c := inv_pos.mpr hnorm
    have hw' : c • w ∈ W := by
      change dist (c • w) 0 = 1; rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hc'.le]
      exact inv_mul_cancel₀ hnorm.ne'
    refine ⟨(t,⟨_,hw'⟩),?_,rfl⟩; intro r
    change weak (fun a => _ ⬝ᵥ (c • w))
    convert weak_smul hc' (weak_of_sum _ (hbal r)) using 1
    funext a; rw [Pi.smul_apply,dotProduct_smul]
  obtain ⟨⟨t,w⟩,hw,eq⟩ := hg
  change t=0 at eq; subst t
  refine ⟨w,?_,?_⟩
  · intro h; have hh := w.property; change dist _ _ = 1 at hh; simp [h] at hh
  · intro r
    have hz : deform f tag 0 = f := by funext s j; simp [deform]
    have H := hw r
    change weak (fun a : A r => HamLinear.row (deform f tag 0) (n+1) ⟨r,a⟩ ⬝ᵥ w.val) at H
    simpa only [hz] using H

/-- Duplicate each label and add a single zero. This makes an odd sample without
altering the bisection condition on the original data. -/
private def pad {A B : Type*} [Zero B] (f : A → B) (i : Option (A × Bool)) :=
  i.elim 0 (fun s => f s.1)

private lemma pos_pad [Fintype I] (f : I → ℝ) : pos (pad f) = 2 * pos f := by
  dsimp only [pos]
  rw [Finset.card_filter,Finset.card_filter,Fintype.sum_option]
  simp only [pad,Option.elim_none,lt_irrefl,if_false,zero_add,Option.elim_some,Fintype.sum_prod_type,
    sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,two_mul,sum_add_distrib]
  rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; rw [Fintype.sum_bool]; by_cases hh : 0 < f i <;> simp [hh]

/-- The discrete polynomial-method ham sandwich in its linear feature form.
Labels in one list or across lists may coincide, and a list may be empty. -/
theorem hyperplane (n : ℕ) {A : Fin n → Type*} [∀r, Fintype (A r)]
    (f : ∀ r, A r → (Fin (n+1) → ℝ)) : ∃ w : Fin (n+1) → ℝ, w ≠ 0 ∧
      ∀ r, weak (fun a : A r => f r a ⬝ᵥ w) := by
  classical
  let B (r : Fin n) := Option (A r × Bool)
  letI (r : Fin n) : Fintype (B r) := inferInstanceAs (Fintype (Option (A r × Bool)))
  let g (s : Sigma B) (j : ℕ) : ℝ := if h : j < n+1 then pad (f s.1) s.2 ⟨j,h⟩ else 0
  have hg (r : Fin n) : Odd (Fintype.card (B r)) := by
    dsimp [B]; simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
    exact ⟨Fintype.card (A r),by ring⟩
  obtain ⟨w,h1,h2⟩ := weak_odd n g hg
  refine ⟨w,h1,fun r => ?_⟩
  let m (a : A r) := f r a ⬝ᵥ w
  have heq : (fun s : B r => HamLinear.row g (n+1) ⟨r,s⟩ ⬝ᵥ w) = pad m := by
    funext s; cases s with
    | none => simp [HamLinear.row,g,pad,dotProduct]
    | some s =>
      change (∑ j : Fin (n+1), (if h : j.val < n+1 then f r s.1 ⟨j.val,h⟩ else 0)*w j) = _
      change (∑ j : Fin (n+1), (if h : j.val < n+1 then f r s.1 ⟨j.val,h⟩ else 0)*w j) = ∑ j, f r s.1 j*w j
      exact sum_congr rfl (fun j _ => by rw [dif_pos j.isLt])
  have h := h2 r; rw [heq] at h
  have hneg : -(pad m) = pad (-m) := by funext s; cases s <;> simp [pad]
  simp only [weak,hneg,pos_pad] at h
  have hn : Fintype.card (B r) = 2*Fintype.card (A r)+1 := by simp [B,mul_comm]
  change 2 * pos m ≤ _ ∧ 2 * pos (-m) ≤ _
  change 2*(2*pos m) ≤ Fintype.card (B r) ∧ 2*(2*pos (-m)) ≤ Fintype.card (B r) at h
  rw [hn] at h
  constructor <;> omega

/-- Any prescribed set of `n+1` different monomials can be used as the features
that bisect `n` finite rosters of arbitrary points. -/
theorem monomial_bisection {σ : Type*} (n : ℕ) {A : Fin n → Type*} [∀ r, Fintype (A r)]
    (x : ∀ r, A r → σ → ℝ) (e : Fin (n+1) ↪ (σ →₀ ℕ)) :
    ∃ P : MvPolynomial σ ℝ, P ≠ 0 ∧
      P.totalDegree ≤ univ.sup (fun j => (e j).sum (fun _ k => k)) ∧
      ∀ r, weak (fun a : A r => MvPolynomial.eval (x r a) P) := by
  classical
  let f (r : Fin n) (a : A r) (j : Fin (n+1)) := (e j).prod (fun i d => x r a i ^ d)
  obtain ⟨w,hw,hb⟩ := hyperplane n f
  let P : MvPolynomial σ ℝ := ∑ j, MvPolynomial.monomial (e j) (w j)
  have hc (j : Fin (n+1)) : MvPolynomial.coeff (e j) P = w j := by
    simp [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,e.injective.eq_iff]
  refine ⟨P,fun hz => hw (funext (fun j => ?_)),?_,?_⟩
  · simpa [hz] using (hc j).symm
  · apply (MvPolynomial.totalDegree_finset_sum ..).trans
    exact Finset.sup_mono_fun (fun i _ => MvPolynomial.totalDegree_monomial_le ..)
  intro r; simpa only [P,MvPolynomial.eval_sum,MvPolynomial.eval_monomial,f,dotProduct,mul_comm] using hb r

/-- Planar polynomial bisection with both strict side counts at most half each
of `n` finite point lists. There are `(d+1)²` box monomials of total degree `≤2d`.
No general position or disjointness assumption, and zeros are allowed. -/
theorem planar_bisection {V : Type*} (n d : ℕ) (hbox : n+1 ≤ (d+1)^2)
    (S : Fin n → Finset V) (p : V → Fin 2 → ℝ) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 2*d ∧ ∀ r,
      2*((S r).filter (fun a => 0 < MvPolynomial.eval (p a) P)).card ≤ (S r).card ∧
      2*((S r).filter (fun a => MvPolynomial.eval (p a) P < 0)).card ≤ (S r).card := by
  classical
  obtain ⟨m : Fin (n+1) ↪ Fin (d+1) × Fin (d+1)⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (n+1)) (β := Fin (d+1) × Fin (d+1))
    (by simpa [sq] using hbox)
  let e (i : Fin (n+1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![((m i).1 : ℕ),((m i).2 : ℕ)]
  have h0 (i : Fin (n+1)) : e i 0 = (m i).1 := by simp [e]
  have h1 (i : Fin (n+1)) : e i 1 = (m i).2 := by simp [e]
  have hi : Function.Injective e := by
    intro i j he; apply m.injective; apply Prod.ext <;> apply Fin.ext
    · simpa only [h0] using DFunLike.congr_fun he 0
    · simpa only [h1] using DFunLike.congr_fun he 1
  have hd (i : Fin (n+1)) : (e i).sum (fun _ k => k) ≤ 2*d := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two,h0,h1]
    have hA := (m i).1.isLt; have hB := (m i).2.isLt; omega
  obtain ⟨P,hp,hD,hs⟩ := monomial_bisection n (fun r (a : S r) => p a.val) ⟨e,hi⟩
  refine ⟨P,hp,hD.trans (Finset.sup_le (fun i _ => hd i)),fun r => ?_⟩
  have H := hs r
  simp only [weak,pos,Pi.neg_apply,neg_pos,card_filter,sum_coe_sort,Fintype.card_coe] at H ⊢
  rw [←sum_coe_sort (S r) (fun a => if 0 < MvPolynomial.eval (p a) P then (1:ℕ) else 0),
      ←sum_coe_sort (S r) (fun a => if MvPolynomial.eval (p a) P < 0 then (1:ℕ) else 0)]
  exact H

end
end Erdos104.HamBisect
