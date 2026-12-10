import FormalConjecturesUtil

/-! Finite ratio-space gluing without an ambient finite-dimensional, countable,
or archimedean hypothesis. A uniformly finite-dimensional ratio presentation
on each finite subcatalog implies one presentation on the entire catalog. -/
namespace Erdos101.RatioGlue12
open Submodule Module

noncomputable section
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- `x` is a ratio of two elements of `V`, with nonzero denominator. -/
def Ratio (V : Submodule k F) (x : F) : Prop := ∃ b∈V, b≠0 ∧ x*b∈V

/-- The squarefree products obtained by selecting any of the given list's
positions. `1` is included even for an empty list. -/
def squareFree : List F → Finset F
  | [] => {1}
  | a :: l => by classical exact squareFree l ∪ (squareFree l).image (a*·)

/-- No arbitrary field elements enter the final numerator/denominator
space: it is spanned by squarefree monomials in selected original labels. -/
def window (k : Type*) [Field k] [Algebra k F] (l : List F) := span k (squareFree l : Set F)

@[simp] theorem window_nil : window k ([] : List F) = k ∙ (1 : F) := by simp [window,squareFree]

theorem window_cons (a : F) (l : List F) : window k (a::l) = window k l ⊔ (window k l).map (LinearMap.mulLeft k a) := by
  classical
  unfold window
  rw [Submodule.map_span,squareFree,Finset.coe_union,Finset.coe_image,Submodule.span_union]; rfl

theorem window_one (l : List F) : (1:F) ∈ window k l := by
  induction l with
  | nil => rw [window_nil]; exact Submodule.subset_span (Set.mem_singleton (1:F))
  | cons a l ih => rw [window_cons]; exact (le_sup_left : window k l ≤ window k l ⊔ (window k l).map (LinearMap.mulLeft k a)) ih

instance windowFinite (l : List F) : FiniteDimensional k (window k l) :=
  Module.Finite.span_of_finite _ (squareFree l).finite_toSet

/-- The product-degree bound is componentwise (`n+1` possible exponents on
each of `d` variables), allowing a wholly elementary counting argument. -/
def monomial {d n : ℕ} (w : Fin d → F) (e : Fin d → Fin (n+1)) := ∏ i, w i ^ (e i).val

def powerBox (k : Type*) [Field k] [Algebra k F] {d : ℕ} (w : Fin d → F) (n : ℕ) :=
  span k (Set.range (monomial (n:=n) w))

private theorem mon_step {d n : ℕ} (w : Fin d→F) (i : Fin d) (e : Fin d→Fin (n+1)) :
    w i * monomial w e ∈ powerBox k w (n+1) := by
  classical
  let t (j : Fin d) : Fin (n+1+1) := ⟨(e j).val + if j=i then 1 else 0, by
    have := (e j).isLt
    split <;> omega⟩
  apply Submodule.subset_span
  refine ⟨t,?_⟩
  have hi : (∏ j, w j ^ (if j=i then 1 else 0 : ℕ)) = w i := by
    simp
  simp only [monomial,t,pow_add,Finset.prod_mul_distrib,hi,mul_comm]

private theorem linear_step {d n : ℕ} (w : Fin d→F) {a z : F} (ha : a∈span k (Set.range w))
    (hz : z∈powerBox k w n) : a*z ∈ powerBox k w (n+1) := by
  apply Submodule.span_induction₂ (p:=fun a z _ _ => a*z∈powerBox k w (n+1)) _ _ _ _ _ _ _ ha hz
  · rintro _ _ ⟨i,rfl⟩ ⟨e,rfl⟩; apply mon_step
  · intros; simp
  · intros; simp
  · intro a b z _ _ _ h g; simpa only [add_mul] using (powerBox k w (n+1)).add_mem h g
  · intro a b z _ _ _ h g; simpa only [mul_add] using (powerBox k w (n+1)).add_mem h g
  · intro c a b _ _ h; simpa only [smul_mul_assoc] using (powerBox k w (n+1)).smul_mem c h
  · intro c a b _ _ h; simpa only [mul_smul_comm] using (powerBox k w (n+1)).smul_mem c h

/-- Simultaneously clear the denominators for every element of the entire
squarefree-product span by the same nonzero scalar. -/
theorem clear {d : ℕ} (w : Fin d→F) (l : List F) (h : ∀ x∈l, Ratio (span k (Set.range w)) x) :
    ∃ b : F, b≠0 ∧ ∀ z∈window k l, b*z∈powerBox k w l.length := by
  induction l with
  | nil =>
    refine ⟨1,one_ne_zero,?_⟩
    intro z hz; rw [window_nil,Submodule.mem_span_singleton] at hz
    obtain ⟨u,rfl⟩ := hz
    simp only [one_mul,List.length_nil]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨fun _ => (0:Fin 1),by simp [monomial]⟩
  | cons a l ih =>
    obtain ⟨b,hb,hh⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨c,hc,hc0,hc'⟩ := h a (by simp)
    refine ⟨c*b,mul_ne_zero hc0 hb,?_⟩
    intro z hz; rw [window_cons] at hz
    obtain ⟨s,hs,_,⟨t,ht,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    have h1 := linear_step w hc (hh s hs)
    have h2 := linear_step w hc' (hh t ht)
    convert (powerBox k w (l.length+1)).add_mem h1 h2 using 1 <;> (simp [LinearMap.mulLeft_apply]; try ring)

instance boxFinite {d n : ℕ} (w : Fin d→F) : FiniteDimensional k (powerBox k w n) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

private theorem box_bound {d n : ℕ} (w : Fin d→F) : finrank k (powerBox k w n) ≤ (n+1)^d := by
  classical
  have h := finrank_span_le_card (R:=k) (Set.range (monomial (n:=n) w))
  have H := Fintype.card_range_le (monomial (n:=n) w)
  rw [Set.toFinset_card] at h
  convert! h.trans H using 1; simp

/-- If a candidate list itself fits any `d`-dimensional local ratio
realization, its squarefree-product span has polynomial, not exponential,
dimension. This is independent of the ambient field's transcendence degree. -/
theorem poly_bound {d : ℕ} (l : List F) (W : Submodule k F) [FiniteDimensional k W]
    (hd : finrank k W≤d) (hr : ∀ x∈l, Ratio W x) : finrank k (window k l)≤(l.length+1)^d := by
  let b := Module.finBasis k W
  let w := W.subtype ∘ b
  have hw : span k (Set.range w) = W := by rw [show Set.range w=W.subtype '' Set.range (⇑b) from Set.range_comp ..,
    ←Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  obtain ⟨c,hc,h⟩ := clear w l (hw ▸ hr)
  let f := LinearMap.mulLeft k c
  have hmap : (window k l).map f ≤ powerBox k w l.length := by rintro _ ⟨z,hz,rfl⟩; exact h _ hz
  exact ((window k l).equivMapOfInjective f (mul_right_injective₀ hc)).finrank_eq.le.trans <|
    (Submodule.finrank_mono hmap).trans <| (box_bound w).trans (Nat.pow_le_pow_right (by omega) hd)

/-- A single further input coordinate outside `V/V` doubles the span of
partial products. The empty product ensures that zero itself is not missed. -/
theorem double (l : List F) (a : F) (h : ¬Ratio (window k l) a) :
    finrank k (window k (a::l)) = 2*finrank k (window k l) := by
  let V := window k l
  have ha : a≠0 := by
    intro hh; apply h; exact ⟨1,window_one _,one_ne_zero,hh ▸ by simp⟩
  let f := LinearMap.mulLeft k a
  have hf : Function.Injective f := mul_right_injective₀ ha
  have he := V.equivMapOfInjective f hf
  let _ := he.finiteDimensional
  have dis : V ⊓ V.map f=⊥ := eq_bot_iff.mpr (by
    rintro x ⟨h1,⟨t,ht,rfl⟩⟩
    by_cases h0 : t=0
    · simp [h0]
    · exact (h ⟨t,ht,h0,h1⟩).elim)
  have dim := V.finrank_sup_add_finrank_inf_eq (V.map f)
  rw [dis,finrank_bot,add_zero,←he.finrank_eq] at dim
  rw [window_cons,two_mul]; exact dim

/-- The precise local hypothesis: every finite subcatalog lies in the
ratio set of a possibly unrelated subspace of dimension bounded by `d`. -/
def Local (k : Type*) [Field k] [Algebra k F] (d : ℕ) (A : Set F) : Prop :=
  ∀ S : Finset F, (↑S : Set F)⊆A → ∃ W : Submodule k F, ∃ _hf : FiniteDimensional k W,
    finrank k W≤d ∧ ∀x∈S, Ratio W x

/-- Exhaustion may be eventual separately at each label and need not be
nested: a whole finite set is eventually included by filter intersection. -/
theorem local_of_windows {I : Type*} {f : Filter I} [f.NeBot] {d : ℕ} {A : Set F} (C : I→Set F)
    (inc : ∀ x∈A, ∀ᶠ j in f, x∈C j) (rat : ∀ᶠ j in f, ∃ W : Submodule k F, ∃ _hf : FiniteDimensional k W,
      finrank k W≤d ∧ ∀x∈C j,Ratio W x) : Local k d A := by
  intro S hS
  have h := Filter.eventually_all_finset S |>.mpr (fun x hx => inc x (hS hx))
  obtain ⟨j,hj,W,hW,hD,hw⟩ := (h.and rat).exists
  exact ⟨W,hW,hD,fun x hx => hw x (hj x hx)⟩

theorem Local.bound {d : ℕ} {A : Set F} (H : Local k d A) (l : List F) (hA : ∀a∈l,a∈A) :
    finrank k (window k l) ≤ (l.length+1)^d := by
  classical
  obtain ⟨W,hW,hD,hh⟩ := H l.toFinset (fun _ h => hA _ (List.mem_toFinset.mp h))
  exact poly_bound l W hD (fun a ha => hh a (List.mem_toFinset.mpr ha))

/-- Any exponent for which `2^s` has overtaken `(s+1)^d` is a valid
uniform stopping bound. The selected elements can be taken from `A` itself. -/
theorem glue {d s : ℕ} (hs : (s+1)^d<2^s) {A : Set F} (H : Local k d A) :
    ∃ l : List F, l.length<s ∧ (∀a∈l,a∈A) ∧ ∀x∈A, Ratio (window k l) x := by
  classical
  by_contra h
  have grow (l : List F) (hL : l.length<s) (hA : ∀a∈l, a∈A) : ∃x∈A,¬ Ratio (window k l) x := by
    by_contra! hh
    exact h ⟨l,hL,hA,hh⟩
  have obtainList : ∀ j : ℕ, j ≤ s → ∃ l : List F, l.length=j ∧ (∀a∈l,a∈A) ∧ finrank k (window k l)=2^j := by
    intro j
    induction j with
    | zero =>
      intro _; refine ⟨[],rfl,by simp,?_⟩
      rw [window_nil,finrank_span_singleton (one_ne_zero : (1:F)≠0),pow_zero]
    | succ j ih =>
      intro hj
      obtain ⟨l,eq,hin,dim⟩ := ih (by omega)
      obtain ⟨x,hx,hr⟩ := grow l (by omega) hin
      exact ⟨x::l,by simp [eq],by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro hx hin,
        by rw [double _ _ hr,dim,pow_succ,mul_comm]⟩
  obtain ⟨l,e,hi,hd⟩ := obtainList s le_rfl
  have hh := H.bound l hi
  rw [e,hd] at hh; exact hs.not_ge hh

theorem exists_stop (d : ℕ) : ∃ s : ℕ, (s+1)^d<2^s := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt d (show 1<(2:ℝ) by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)).exists
  change (((n+1:ℕ):ℝ)^d / (2:ℝ)^(n+1))<1/2 at hn
  have ha := (div_lt_iff₀ (show (0:ℝ)<2^(n+1) by positivity)).mp hn
  rw [pow_succ] at ha
  have hb : (((n+1:ℕ):ℝ)^d)<(2:ℝ)^n := by linarith
  exact ⟨n,by exact_mod_cast hb⟩

/-- Global gluing (uniform bound independent of the base and extension
fields). The displayed span is genuinely generated by one finite tuple in
the catalog. In particular the theorem does not rely on compactness of any
varying Grassmannian or invariant choice of a frame. -/
theorem uniform (d : ℕ) : ∃ s : ℕ, ∀ A : Set F, Local k d A →
    ∃ l : List F, l.length<s ∧ (∀a∈l,a∈A) ∧
      ∀x∈A, ∃ p∈window k l, ∃ q∈window k l, q≠0 ∧ x=p/q := by
  obtain ⟨s,hs⟩ := exists_stop d; refine ⟨s,?_⟩; intro A h
  obtain ⟨l,hl,hm,H⟩ := glue hs h
  refine ⟨l,hl,hm,?_⟩
  intro x hx; obtain ⟨b,hb,hb0,h1⟩ := H x hx
  exact ⟨x*b,h1,b,hb,hb0,by simp [hb0]⟩

end
end Erdos101.RatioGlue12
