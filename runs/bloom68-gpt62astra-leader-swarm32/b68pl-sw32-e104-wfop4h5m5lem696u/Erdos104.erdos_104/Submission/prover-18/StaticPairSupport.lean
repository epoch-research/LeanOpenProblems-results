import Submission.MovingStatic
import Submission.SingleCarrier

/-! # Dense true double hits of a bilinear support
In the moving-midpoint and single-discriminant alternatives, keep the actual
subset of records (without replacing any center or third site) and use a single
coefficient order `1,z,w,zw` over the original site field.
-/
noncomputable section
open Finset MvPolynomial
namespace Erdos104.PairedSupport
open CarrierBridge StaticCarriers ReflectedCarriers MovingStatic SingleCarrier
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {I B C : Type*}

/-- The coefficient order is constant, first coordinate, its conjugate, product. -/
def form (σ : L ≃+* L) (d : Fin 4 → L) (z : L) : L :=
  d 0 + d 1 * z + d 2 * σ z + d 3 * z * σ z

def PairOn (W : Finset I) (σ : L ≃+* L) (d : Fin 4 → L) (a b : I → L) : Prop :=
  ∀ i ∈ W, form σ d (a i)=0 ∧ form σ d (b i)=0

/-- The same form and same pair of roles work for all true records of `W`. -/
def Supported (W : Finset I) (σ : L ≃+* L) (a b c : I → L) : Prop :=
  ∃ d : Fin 4 → L, d ≠ 0 ∧ (PairOn W σ d a b ∨ PairOn W σ d a c ∨ PairOn W σ d b c)

private lemma share_pair [DecidableEq L] (W : Finset I) (a b : I → L) (σ : L ≃+* L)
    (h : Share σ (W.image a) (W.image b)) : ∃ d : Fin 4 → L, d ≠ 0 ∧ PairOn W σ d a b := by
  obtain ⟨l,_,j,h⟩ := h
  let d : Fin 4 → L := ![-j,-l,1,0]
  refine ⟨d,fun h0 => one_ne_zero (congrFun h0 2), fun e he => ?_⟩
  have eval0 (z : L) (hz : σ z=l*z+j) : form σ d z = 0 := by simp [d,form,hz]
  exact ⟨eval0 _ (h _ <| Or.inl (mem_image_of_mem _ he)),eval0 _ (h _ <| Or.inr (mem_image_of_mem _ he))⟩

/-- The single-square alternative, now on the common literal coefficient schema. -/
theorem single [DecidableEq k] [DecidableEq B] (E : Finset I) (A : I → Fin 2 → k) (b : I → B) (z : B → Fin 2 → L)
    {D : ℕ} (σ₀ : k ≃+* k) (hσ₀ : Function.Involutive σ₀) (σ : L ≃+* L)
    (compat : ∀ x, algebraMap k L (σ₀ x) = σ (algebraMap k L x))
    (har : ∀ i∈E, A i 1=σ₀ (A i 0)) (hbr : ∀ i∈E, z (b i) 1=σ (z (b i) 0))
    (u : B → Entry k D) (hw : ∀ t, (u t).val.degreeOf 1≤1)
    {n J κ r : ℕ} (hJ : 0<J) (hκ : 0<κ) (hr : r=2*J*κ) (hbig : 4*r^2*D^2<n)
    (ha : (E.image A).card≤n) (hb : (E.image b).card≤n) (hd : n^2≤J*E.card)
    (hu : ∀ e∈E, eval (A e) (u (b e)).val=0 ∧ eval₂ (algebraMap k L) (z (b e)) (u (b e)).val=0)
    (hab : ∀ x y, (E.filter (fun i => A i=x ∧ b i=y)).card≤κ) :
    ∃ W ⊆ E, n^2 ≤ 8*J*r*W.card ∧ ∃ d : Fin 4 → L, d≠0 ∧
      PairOn W σ d (fun i => algebraMap k L (A i 0)) (fun i => z (b i) 0) := by
  obtain ⟨W,hWE,hsize,c,hc,hcW⟩ := single_square E A b z σ₀ hσ₀ har u hw hJ hκ hr hbig ha hb hd hu hab
  let ι := algebraMap k L
  refine ⟨W,hWE,hsize,ι ∘ c,fun h => hc <| funext (fun i => ι.injective (by simpa [Function.comp] using congrFun h i)),fun i hi => ?_⟩
  have h1 : ι (eval (A i) (word c))=0 := by rw [(hcW i hi).1,map_zero]
  have h2 := (hcW i hi).2
  constructor
  · simpa [form,Function.comp,word,har i (hWE hi),compat,ι] using h1
  · simpa [form,Function.comp,eval₂_word,hbr i (hWE hi),ι] using h2

private theorem sep_abscissa [DecidableEq k] (W : Finset I) (A : I → Fin 2 → k) (σ : L ≃+* L)
    (hn : 1 < (W.image A).card) (hr : ∀ i∈W, algebraMap k L (A i 1) = σ (algebraMap k L (A i 0))) :
    ∃ x∈W.image A, ∃ y∈W.image A, x 0 ≠ y 0 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  refine ⟨x,hx,y,hy,fun he => hxy <| funext (fun j => ?_)⟩
  fin_cases j
  · exact he
  · obtain ⟨i,hi,hi'⟩ := mem_image.mp hx
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hy
    subst x; subst y
    exact (algebraMap k L).injective ((hr i hi).trans ((congrArg (fun a => σ (algebraMap k L a)) he).trans (hr j hj).symm))

/-- The moving-midpoint alternative. The row polynomials need only be associated
on the extracted sublist; neither complete reflection invariance nor a common
carrier is an input. `x` and `y` are the true first coordinates of mutable sites.
`X,Y` below are their three allowed partners, not additional free marks. -/
theorem moving [DecidableEq k] [DecidableEq B] [DecidableEq C] [CharZero L] [IsAlgClosed k]
    (E : Finset I) (A : I → Fin 2 → k) (b : I → B) (c : I → C) (x : B → L) (y : C → L)
    (σ : L ≃+* L) (hσ : Function.Involutive σ) (s : Fin 2 → L) (hs : ∀ i, s i∉Set.range (algebraMap k L))
    (v t : L) (ht : t≠0) (t₁ t₂ : Partner)
    (har : ∀ i∈E, algebraMap k L (A i 1)=σ (algebraMap k L (A i 0)))
    (hx : Set.InjOn x ↑(E.image b)) (hy : Set.InjOn y ↑(E.image c))
    (hvb : ∀ i∈E, x (b i)≠v) (hvc : ∀ i∈E, y (c i)≠v)
    {D : ℕ} (u : B → Entry k D) (w : C → Entry k D) (hD : 2≤D)
    {n J κ r : ℕ} (hJ : 0<J) (hκ : 0<κ) (hr : r=2*J*κ) (hbig : 4*r^2*D^2<n)
    (ha : (E.image A).card≤n) (hb : (E.image b).card≤n) (hc : (E.image c).card≤n) (hd : n^2≤J*E.card)
    (hmem : ∀ e∈E, eval (A e) (u (b e)).val=0 ∧ eval (A e) (w (c e)).val=0)
    (hab : ∀ a b₀, (E.filter (fun i => A i=a ∧ b i=b₀)).card≤κ)
    (hac : ∀ a c₀, (E.filter (fun i => A i=a ∧ c i=c₀)).card≤κ)
    (hpair : let X := fun z => ![z,mate σ (s 1) v t t₁ z]; let Y := fun z => ![z,mate σ (s 1) v t t₂ z];
      ∀ i∈E, eval₂ (algebraMap k L) (X (x (b i))) (u (b i)).val=0 ∧
        eval₂ (algebraMap k L) (s-X (x (b i))) (u (b i)).val=0 ∧
        eval₂ (algebraMap k L) (Y (y (c i))) (w (c i)).val=0) :
    ∃ W ⊆ E, n^2≤8*J*r*W.card ∧ Supported W σ (fun i => algebraMap k L (A i 0)) (x ∘ b) (y ∘ c) := by
  classical
  obtain ⟨p,W,hWE,hW,hAc,hBc,hCc,hh⟩ := extract E A b c u w hJ hκ hr hbig ha hb hc hd hmem hab hac
  let ι := algebraMap k L
  let X (z : L) : Fin 2 → L := ![z,mate σ (s 1) v t t₁ z]
  let Y (z : L) : Fin 2 → L := ![z,mate σ (s 1) v t t₂ z]
  have Hp (i) (hi : i ∈ E) := hpair i hi
  change ∀ i, i∈E → eval₂ ι (X (x (b i))) (u (b i)).val=0 ∧ eval₂ ι (s-X (x (b i))) (u (b i)).val=0 ∧ eval₂ ι (Y (y (c i))) (w (c i)).val=0 at Hp
  have hD' : 4 ≤ D^2 := Nat.pow_le_pow_left hD 2
  have hsep := sep_abscissa W A σ (by omega) (fun i hi => har i (hWE hi))
  have haP (z) (hz : z∈W.image A) : eval z p.val=0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz; exact (hh i hi).1
  have hxp : Set.InjOn x ↑(W.image b) := hx.mono (image_subset_image hWE)
  have hyp : Set.InjOn y ↑(W.image c) := hy.mono (image_subset_image hWE)
  have hxX : Set.InjOn (X ∘ x) ↑(W.image b) := fun _ h₁ _ h₂ he => hxp h₁ h₂ (congrFun he 0)
  have hbP (z) (hz : z∈W.image b) : Associated (u z).val p.val := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz; exact (hh i hi).2.1
  obtain ⟨l,hl,j,hon⟩ := line_of_motion p (W.image A) hAc haP hsep (W.image b) hBc (fun z => (u z).val) hbP s hs (X ∘ x) hxX (by
    intro z hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    simpa only [Function.comp_apply,MvPolynomial.eval_map] using And.intro (Hp i (hWE hi)).1 (Hp i (hWE hi)).2.1)
  let q := MvPolynomial.map ι p.val
  let a (i : I) := ι (A i 0)
  have hAeval (z) (hz : z∈W.image a) : eval ![z,σ z] q = 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have heq : ![a i,σ (a i)] = ι ∘ A i := by
      ext j; fin_cases j
      · rfl
      · exact (har i (hWE hi)).symm
    rw [heq,← MvPolynomial.map_eval, (hh i hi).1,map_zero]
  have hBeval (z) (hz : z∈W.image (x ∘ b)) : eval (X z) q=0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    apply transfer (hh i hi).2.1
    rw [MvPolynomial.eval_map]; exact (Hp i (hWE hi)).1
  have hCeval (z) (hz : z∈W.image (y ∘ c)) : eval (Y z) q=0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    apply transfer (hh i hi).2.2
    rw [MvPolynomial.eval_map]; exact (Hp i (hWE hi)).2.2
  have hB' : 4 < (W.image (x ∘ b)).card := by
    rw [← image_image, card_image_of_injOn hxp]; omega
  have hC' : 4 < (W.image (y ∘ c)).card := by
    rw [← image_image,card_image_of_injOn hyp]; omega
  have hh' := partners q σ hσ (W.image a) (W.image (x ∘ b)) (W.image (y ∘ c)) ⟨ι l,(map_ne_zero ι).2 hl,ι j,hon⟩
    (h := s 1) (v := v) ht t₁ t₂ (fun hv => by obtain ⟨i,hi,hi'⟩ := mem_image.mp hv; exact hvb i (hWE hi) hi')
    (fun hv => by obtain ⟨i,hi,hi'⟩ := mem_image.mp hv; exact hvc i (hWE hi) hi') hAeval hBeval hCeval
  refine ⟨W,hWE,hW,?_⟩
  rcases hh' with h|h|h|h|h
  · omega
  · omega
  · obtain ⟨d,hd,hp⟩ := share_pair _ _ _ _ h; exact ⟨d,hd,Or.inl hp⟩
  · obtain ⟨d,hd,hp⟩ := share_pair _ _ _ _ h; exact ⟨d,hd,Or.inr (Or.inl hp)⟩
  · obtain ⟨d,hd,hp⟩ := share_pair _ _ _ _ h; exact ⟨d,hd,Or.inr (Or.inr hp)⟩

end Erdos104.PairedSupport
