import Submission.ForkVisit22

/-! # Specializing the missing-pivot gain obstruction

The two evaluations of an expression ring below need not be related by any map
between the two fields.  Vanishing at the generic point just implies vanishing
at the chosen realized copy.  A chart for a tagged edge may be selected *after*
specialization; only its denominator at that copy has to be nonzero. -/

namespace Erdos101.ForkSpec22
open Erdos101.ForkVisit22 TauCeti
open scoped BigOperators

variable {R k F K : Type*} [CommRing R] [Field k] [Field F] [Algebra k F] [Field K]

structure Spec (R F K : Type*) [CommRing R] [Field F] [Field K] where
  gen : R →+* F
  copy : R →+* K
  zeros : ∀ z, gen z = 0 → copy z = 0

structure Fraction (R : Type*) where
  n : R
  d : R

def Fraction.eval {A : Type*} [Field A] (p : Fraction R) (φ : R →+* A) : A := φ p.n / φ p.d

def Fraction.quot (p q : Fraction R) : Fraction R := ⟨p.n*q.d,p.d*q.n⟩

def Fraction.Good {A : Type*} [Field A] (p : Fraction R) (φ : R →+* A) : Prop := φ p.n ≠ 0 ∧ φ p.d ≠ 0

theorem Fraction.Good.generic {p : Fraction R} {S : Spec R F K} (h : p.Good S.copy) : p.Good S.gen :=
  ⟨fun hz => h.1 (S.zeros _ hz), fun hz => h.2 (S.zeros _ hz)⟩

theorem Fraction.Good.quot {A : Type*} [Field A] (φ : R →+* A) {p q : Fraction R}
    (h : p.Good φ) (h' : q.Good φ) : (p.quot q).Good φ := by
  dsimp [Fraction.quot,Good]; simp only [map_mul]; exact ⟨mul_ne_zero h.1 h'.2, mul_ne_zero h.2 h'.1⟩

theorem Fraction.eval_quot {A : Type*} [Field A] (φ : R →+* A) (p q : Fraction R) :
    (p.quot q).eval φ = p.eval φ / q.eval φ := by
  simp only [eval,quot,map_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]; ring

/-- Equality between any two generic gain expressions persists at the chosen copy,
provided both expressions are defined there. -/
theorem Spec.descend (S : Spec R F K) {p q : Fraction R} (hp : p.Good S.copy) (hq : q.Good S.copy)
    (he : p.eval S.gen = q.eval S.gen) : p.eval S.copy = q.eval S.copy := by
  rw [Fraction.eval,Fraction.eval,div_eq_div_iff hp.generic.2 hq.generic.2] at he
  rw [Fraction.eval,Fraction.eval,div_eq_div_iff hp.2 hq.2]
  have hz : S.gen (p.n*q.d-q.n*p.d) = 0 := by simp only [map_sub,map_mul,sub_eq_zero]; exact he
  simpa only [map_sub,map_mul,sub_eq_zero] using S.zeros _ hz

/-- Transfer the catalog size by picking one realized representative of each
occupied generic class. No cardinality hypothesis on the path family is made. -/
theorem transfer_catalog {A B X : Type*} (f : X → A) (g : X → B) (S : Finset A)
    (hs : ∀ x, f x ∈ S) (h : ∀ x y, f x = f y → g x = g y) :
    ∃ T : Finset B, T.card ≤ S.card ∧ ∀ x, g x ∈ T := by
  classical
  let U := S.filter (fun a => ∃ x, f x=a)
  let r (a : U) : X := (Finset.mem_filter.mp a.2).2.choose
  have hr (a : U) : f (r a)=a := (Finset.mem_filter.mp a.2).2.choose_spec
  refine ⟨U.attach.image (fun a => g (r a)), ?_, fun x => ?_⟩
  · have hu : U.attach.card ≤ S.card := by simpa only [Finset.card_attach] using Finset.card_filter_le S (fun a => ∃x,f x=a)
    exact Finset.card_image_le.trans hu
  · let a : U := ⟨f x, Finset.mem_filter.mpr ⟨hs x,x,rfl⟩⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,h _ _ (hr a)⟩

def minor {A : Type*} [CommRing A] (a u : V A) (i j : Fin 3) : A := a i * u j - a j * u i

def det3 {A : Type*} [CommRing A] (a u v : V A) : A :=
  a 0*(u 1*v 2 - u 2*v 1) - a 1*(u 0*v 2-u 2*v 0) + a 2*(u 0*v 1-u 1*v 0)

theorem det3_secant {A : Type*} [CommRing A] {a u v : V A} (h : det3 a u v = 0) (i j t : Fin 3) :
    minor a v i j*u t - minor a u i j*v t = (v j*u i-v i*u j)*a t := by
  dsimp [det3] at h
  dsimp [minor]
  fin_cases i <;> fin_cases j <;> fin_cases t <;> dsimp <;> first | ring1 | linear_combination (norm := ring1) h | linear_combination (norm := ring1) -h

variable {U W E : Type*}

/-- A bipartite missing-pivot subfamily in a homogeneous seeded motion. All
F-valued data are obtained by `gen`, all realized copy data by `copy`. `g e`
is the gain in the ORIGINAL realized lifts; `leftScale/rightScale` records
the possibly different scalings of the homogeneous seed expressions. -/
structure Motion (R k F K U W E : Type*) [CommRing R] [Field k] [Field F] [Algebra k F] [Field K] where
  spec : Spec R F K
  left : E → U
  right : E → W
  u : U → V R
  v : W → V R
  a : E → V R
  pivot : E → V k
  constant : ∀ e i, spec.gen (a e i) = algebraMap k F (pivot e i)
  incident : ∀ e, det3 (spec.gen ∘ a e) (spec.gen ∘ u (left e)) (spec.gen ∘ v (right e)) = 0
  nonlinear : ∀ x, LinearIndependent k (spec.gen ∘ u x)
  missing : ∀ e (P : Place k F), Miss P (pivot e) (spec.gen ∘ u (left e)) ∧ Miss P (pivot e) (spec.gen ∘ v (right e))
  g : E → Kˣ
  leftScale : U → Kˣ
  rightScale : W → Kˣ
  realized : ∀ e, ∃ b : K, ∀ t, spec.copy (u (left e) t) -
    (leftScale (left e) / rightScale (right e) * g e : Kˣ).val * spec.copy (v (right e) t) = b * spec.copy (a e t)
  separated : ∀ e, ∃ i j, spec.copy (minor (a e) (v (right e)) i j) ≠ 0

namespace Motion
variable (M : Motion R k F K U W E)

/-- Every edge has a fixed chart gain, defined BOTH at the generic motion and
the chosen actual copy. No generic coordinate may vanish if the chosen copy
requires it to be nonzero. -/
theorem chart (e : E) : ∃ p : Fraction R, p.Good M.spec.copy ∧
    p.eval M.spec.copy = ↑(M.leftScale (M.left e) / M.rightScale (M.right e) * M.g e) ∧
    ∃ b : F, ∀ t, M.spec.gen (M.u (M.left e) t) - p.eval M.spec.gen*M.spec.gen (M.v (M.right e) t) =
      b*algebraMap k F (M.pivot e t) := by
  classical
  obtain ⟨i,j,hd⟩ := M.separated e
  let a := M.a e; let v := M.v (M.right e); let u := M.u (M.left e)
  let p : Fraction R := ⟨minor a u i j, minor a v i j⟩
  let G : Kˣ := M.leftScale (M.left e) / M.rightScale (M.right e) * M.g e
  obtain ⟨c,hc⟩ := M.realized e
  have hval : M.spec.copy p.n = ↑G * M.spec.copy p.d := by
    change M.spec.copy (minor a u i j) = _*M.spec.copy (minor a v i j)
    simp only [minor,map_sub,map_mul,a,u,v,G]
    linear_combination M.spec.copy (M.a e i) * hc j - M.spec.copy (M.a e j) * hc i
  have good : p.Good M.spec.copy := ⟨hval ▸ mul_ne_zero G.ne_zero hd,hd⟩
  refine ⟨p,good,(div_eq_iff hd).mpr hval, (M.spec.gen (v j*u i-v i*u j)) / M.spec.gen p.d, fun t => ?_⟩
  have hdet := det3_secant (M.incident e) i j t
  have hgen := good.generic.2
  rw [← M.constant]
  change M.spec.gen (u t) - (M.spec.gen p.n / M.spec.gen p.d) * M.spec.gen (v t) = _
  field_simp [hgen]
  dsimp [p,minor]; simp only [map_sub,map_mul]
  simpa only [minor,a,v,u,Function.comp_apply,mul_comm _ (M.spec.gen (M.u (M.left e) t)),
    mul_comm _ (M.spec.gen (M.v (M.right e) t))] using hdet

/-- A middle vertex of an oriented two-edge path (edges may coincide). -/
abbrev Via (x y : U) := {z : E × E // M.left z.1 = x ∧ M.left z.2 = y ∧ M.right z.1 = M.right z.2}

/-- The ORIGINAL, realized gains (not the expression scales) on every two-step
path have a catalog of at most three, simultaneously for all endpoint pairs. -/
theorem catalog (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (x y : U) :
    ∃ T : Finset Kˣ, T.card ≤ 3 ∧ ∀ z : M.Via x y, M.g z.val.1 / M.g z.val.2 ∈ T := by
  classical
  choose p hp hs b hb using M.chart
  let g (e : E) : Fˣ := Units.mk0 _ (div_ne_zero (hp e).generic.1 (hp e).generic.2)
  have hg (e : E) : (g e : F) = (p e).eval M.spec.gen := rfl
  let fr (z : M.Via x y) := (p z.val.1).quot (p z.val.2)
  have ok (z : M.Via x y) : (fr z).Good M.spec.copy := (hp _).quot _ (hp _)
  obtain ⟨S,hS,hmem⟩ := fork_catalog hF hex (M.spec.gen ∘ M.u x) (M.spec.gen ∘ M.u y) (M.nonlinear x)
  have hgen (z : M.Via x y) : (fr z).eval M.spec.gen ∈ S := by
    obtain ⟨⟨e,f⟩,he,hf,hv⟩ := z; dsimp only at he hf hv; subst x y
    let P : Fork k (M.spec.gen ∘ M.u (M.left e)) (M.spec.gen ∘ M.u (M.left f)) := {
      v := M.spec.gen ∘ M.v (M.right e), A := M.pivot e, B := M.pivot f, g := g e, h := (g f)⁻¹,
      α := b e, β := -(b f/(g f : F)), first := hb e,
      second := by
        intro i; have h := hb f i; change M.spec.gen (M.v (M.right e) i) - ((g f)⁻¹ : Fˣ).val * M.spec.gen (M.u (M.left f) i) = _
        rw [hv,Units.val_inv_eq_inv_val]; rw [← hg] at h; field_simp [(g f).ne_zero]
        linear_combination -h,
      missed := by intro P; exact ⟨(M.missing e P).1,(M.missing e P).2,hv ▸ (M.missing f P).2,(M.missing f P).1⟩ }
    simpa only [fr,Fraction.eval_quot,Fork.gain,P,Units.val_inv_eq_inv_val,hg,div_eq_mul_inv] using hmem P
  have hsp (z : M.Via x y) : (fr z).eval M.spec.copy =
      (M.leftScale x / M.leftScale y : Kˣ).val * (M.g z.val.1 / M.g z.val.2 : Kˣ).val := by
    have h1 := z.2.1; have h2 := z.2.2.1; have hj := z.2.2.2
    simp only [fr,Fraction.eval_quot,hs,Units.val_mul,Units.val_div_eq_div_val,h1,h2,hj]
    field_simp
  obtain ⟨T,hT,H⟩ := transfer_catalog (fun z : M.Via x y => (fr z).eval M.spec.gen)
    (fun z => M.g z.val.1 / M.g z.val.2) S hgen (fun r s h => by
      have eq := M.spec.descend (ok r) (ok s) h
      rw [hsp,hsp] at eq
      exact Units.ext (mul_left_cancel₀ (Units.ne_zero _) eq))
  exact ⟨T,hT.trans hS,H⟩

end Motion
open Finset in
private theorem dominant {G : Type*} [One G] [DecidableEq G] (A : Finset E) (T : Finset G) (f : E → G) {D : ℕ}
    (h : ∀ e∈A, f e∈T) (ht : T.card ≤ D) :
    ∃ z : G, A.card ≤ D * (A.filter fun e => f e = z).card := by
  classical
  by_cases ha : A.Nonempty
  · obtain ⟨e,he⟩ := ha
    obtain ⟨z,-,hz⟩ := exists_max_image T (fun z => (A.filter (fun e => f e=z)).card) ⟨f e,h e he⟩
    refine ⟨z,?_⟩
    calc
      A.card = ∑ y∈T, (A.filter fun e => f e=y).card := card_eq_sum_card_fiberwise h
      _ ≤ ∑ _∈T, (A.filter fun e => f e=z).card := sum_le_sum hz
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (A.filter fun e => f e=z).card ht
  · exact ⟨1,by simp [Finset.not_nonempty_iff_eq_empty.mp ha]⟩

/-- A finite endpoint-pair ratio catalog forces a product decomposition on a
dense set of actual edges.  Applies to arbitrary group-valued gains. -/
theorem dense_product {G : Type*} [Group G] [DecidableEq U] [DecidableEq W]
    (A : Finset E) (l : E → U) (r : E → W) (g : E → G) {D : ℕ}
    (pair : Set.InjOn (fun e => (l e,r e)) A)
    (cat : ∀ x w, ∃ S : Finset G, S.card ≤ D ∧ ∀ e∈A, ∀ f∈A, l e=x → l f=w → r e=r f → g e/g f∈S) :
    ∃ (a : U → G) (b : W → G) (T : Finset E), T ⊆ A ∧
      A.card^2 ≤ D*(A.image l).card*(A.image r).card*T.card ∧ ∀ e∈T, g e=a (l e)*b (r e) := by
  classical
  by_cases ha : A.Nonempty
  case neg => exact ⟨1,1,∅,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp ha],by simp⟩
  let X := A.image l; let Y := A.image r
  let B (v : W) := A.filter (fun e => r e=v)
  let N (v : W) := (B v).image l
  have hN (v : W) : (N v).card = (B v).card :=
    Finset.card_image_of_injOn (fun e he f hf H => pair (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1
      (Prod.ext H ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)))
  have sub (v : W) : N v ⊆ X := Finset.image_subset_image (Finset.filter_subset _ _)
  let S (x : U) := A.filter (fun e => x∈N (r e))
  have hxl : ∀ e∈A, l e∈X := fun _ h => Finset.mem_image_of_mem _ h
  have hyr : ∀ e∈A, r e∈Y := fun _ h => Finset.mem_image_of_mem _ h
  have hlink : ∑ x∈X, (S x).card = ∑ v∈Y, (B v).card^2 := by
    calc
      ∑ x∈X, (S x).card = ∑ e∈A, (N (r e)).card := by
        simp_rw [S,Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro e _
        rw [← Finset.card_filter]
        congr 1; ext x; simpa only [Finset.mem_filter,and_iff_right_iff_imp] using sub (r e) (x:=x)
      _ = ∑ v∈Y, ∑ e∈B v, (B (r e)).card := by simp_rw [hN]; exact (Finset.sum_fiberwise_of_maps_to hyr _).symm
      _ = ∑ v∈Y, (B v).card^2 := by
        apply Finset.sum_congr rfl; intro v _; trans ∑ _e∈B v, (B v).card
        · exact Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2])
        · simp [pow_two]
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image X (fun z => (S z).card) (ha.image _)
  have hsize : A.card^2 ≤ Y.card*(X.card*(S w).card) := by
    calc
      A.card^2 = (∑ v∈Y, (B v).card)^2 := by rw [← Finset.card_eq_sum_card_fiberwise hyr]
      _ ≤ Y.card*∑ v∈Y, (B v).card^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ Y.card*∑ _∈X, (S w).card := by rw [← hlink]; exact Nat.mul_le_mul_left _ (Finset.sum_le_sum hw)
      _ = _ := by simp
  let b (v : W) : G := if H : ∃e∈A, l e=w ∧ r e=v then g H.choose else 1
  have pick (e) (he : e∈S w) : ∃ f∈A, l f=w ∧ r e=r f ∧ b (r e)=g f := by
    obtain ⟨f,hf,hfw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2
    obtain ⟨hf,hrf⟩ := Finset.mem_filter.mp hf
    have H : ∃f∈A, l f=w ∧ r f=r e := ⟨f,hf,hfw,hrf⟩
    exact ⟨H.choose,H.choose_spec.1,H.choose_spec.2.1,H.choose_spec.2.2.symm,by simp [b,H]⟩
  let u (e : E) : G := g e/b (r e)
  let V (x : U) := (S w).filter fun e => l e=x
  have bin (x : U) : ∃ z : G, (V x).card ≤ D * ((V x).filter fun e => u e=z).card := by
    obtain ⟨C,hC,hh⟩ := cat x w
    refine dominant (V x) C u (fun e he => ?_) hC
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    obtain ⟨f,hf,hl,hr,H⟩ := pick e he
    simpa only [u,H] using hh e (Finset.mem_filter.mp he).1 f hf hx hl hr
  choose a hbin using bin
  let T := (S w).filter fun e => u e=a (l e)
  have hsum : (S w).card ≤ D*T.card := by
    have hv : (S w).card = ∑ x∈X, (V x).card := Finset.card_eq_sum_card_fiberwise (fun e he => hxl e (Finset.mem_filter.mp he).1)
    have ht : T.card = ∑ x∈X, (T.filter fun e => l e=x).card := Finset.card_eq_sum_card_fiberwise
      (fun e he => hxl e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
    rw [hv,ht,Finset.mul_sum]; apply Finset.sum_le_sum; intro x _
    have H : (V x).filter (fun e => u e=a x) = T.filter (fun e => l e=x) := by
      ext e; simp only [V,T,Finset.mem_filter]; grind
    simpa only [H] using hbin x
  refine ⟨a,b,T,(Finset.filter_subset ..).trans (Finset.filter_subset ..), ?_, fun e he => ?_⟩
  · calc A.card^2 ≤ _ := hsize
         _ ≤ Y.card*(X.card*(D*T.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)
         _ = _ := by dsimp only [X,Y]; ring
  · have H := congrArg (fun z => z*b (r e)) (Finset.mem_filter.mp he).2
    simpa only [u,div_mul_cancel] using H

/-- An obstruction to a finite profile is always witnessed by just `D+1`
two-edge paths, using the same pair of endpoints. -/
theorem paths_of_large_image {G : Type*} [Group G] (A : Finset E) (l : E → U) (r : E → W) (g : E → G)
    {x y : U} {D : ℕ} (hlarge : ¬∃ S : Finset G, S.card ≤ D ∧ ∀e∈A, ∀f∈A,
      l e=x → l f=y → r e=r f → g e/g f∈S) :
    ∃ z : Fin (D+1) → E × E,
      (∀ j, (z j).1 ∈ A ∧ (z j).2 ∈ A ∧ l (z j).1=x ∧ l (z j).2=y ∧ r (z j).1=r (z j).2) ∧
      Function.Injective (fun j => g (z j).1 / g (z j).2) := by
  classical
  let B := (A×ˢA).filter (fun p => l p.1=x ∧ l p.2=y ∧ r p.1=r p.2)
  let v (z : E × E) := g z.1/g z.2
  let S := B.image v
  have hd : D+1 ≤ S.card := by
    by_contra! hh
    exact hlarge ⟨S,by omega,fun e he f hf hx hy hr => Finset.mem_image.mpr
      ⟨(e,f),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he,hf⟩,hx,hy,hr⟩,rfl⟩⟩
  obtain ⟨T,hT,cT⟩ := Finset.exists_subset_card_eq hd
  let y : Fin (D+1) ≃ T := Fintype.equivOfCardEq (by simpa using cT.symm)
  have hv (j : Fin (D+1)) : ∃ z∈B, v z=(y j).val := Finset.mem_image.mp (hT (y j).property)
  choose z hC hv using hv
  refine ⟨z,fun j => ?_,fun i j eq => y.injective (Subtype.ext (by simpa only [← hv] using eq))⟩
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp (hC j)
  exact ⟨(Finset.mem_product.mp hm).1,(Finset.mem_product.mp hm).2,hp⟩

open Filter in
/-- Round a single specialized copy in the spatial germ field back to actual
gains in finite templates. Only an eventual relation identifying two endpoint
labels needs to be respected by the encoding, not conversely. The local edge
and endpoint types can depend on the spatial index. -/
theorem Motion.round_product {I : Type*} (L : Ultrafilter I)
    (M : Motion R k F ((L : Filter I).Germ K) U W E) (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ε α β : I → Type*} [∀i, Nonempty (ε i)] [∀i, DecidableEq (α i)] [∀i, DecidableEq (β i)]
    (A : ∀i, Finset (ε i)) (l : ∀i, ε i → α i) (r : ∀i, ε i → β i) (g : ∀i, ε i → Kˣ)
    (lift : ∀ z : (∀ i, ε i), (∀ᶠ i in L, z i∈A i) → E)
    (hl : ∀ a b ha hb, (∀ᶠ i in L, l i (a i)=l i (b i)) → M.left (lift a ha)=M.left (lift b hb))
    (hr : ∀ a b ha hb, (∀ᶠ i in L, r i (a i)=r i (b i)) → M.right (lift a ha)=M.right (lift b hb))
    (hg : ∀ a ha, (M.g (lift a ha) : (L : Filter I).Germ K)=Germ.ofFun (fun i => (g i (a i) : K)))
    (pair : ∀ᶠ i in L, Set.InjOn (fun e => (l i e,r i e)) (A i)) :
    ∀ᶠ i in L, ∃ (a : α i → Kˣ) (b : β i → Kˣ) (T : Finset (ε i)), T ⊆ A i ∧
      (A i).card^2 ≤ 3*((A i).image (l i)).card*((A i).image (r i)).card*T.card ∧
      ∀ e∈T, g i e=a (l i e)*b (r i e) := by
  classical
  let prof (i : I) := ∀ x y : α i, ∃ S : Finset Kˣ, S.card ≤ 3 ∧ ∀e∈A i, ∀f∈A i,
    l i e=x → l i f=y → r i e=r i f → g i e/g i f∈S
  suffices hprof : ∀ᶠ i in L, prof i by
    filter_upwards [hprof,pair] with i h hi using dense_product _ _ _ _ hi h
  by_contra h
  have hfail := Ultrafilter.frequently_iff_eventually.mp (Filter.not_eventually.mp h)
  let legal (i : I) (z : Fin 4 → ε i × ε i) := (∀ j,
      (z j).1∈A i ∧ (z j).2∈A i ∧ l i (z j).1=l i (z 0).1 ∧ l i (z j).2=l i (z 0).2 ∧ r i (z j).1=r i (z j).2) ∧
      Function.Injective (fun j => g i (z j).1/g i (z j).2)
  have bad : ∀ᶠ i in L, ∃ z, legal i z := by
    filter_upwards [hfail] with i hi
    change ¬ ∀ x y, _ at hi
    obtain ⟨x,hx⟩ := Classical.not_forall.mp hi
    obtain ⟨y,hy⟩ := Classical.not_forall.mp hx
    obtain ⟨z,hj,hz⟩ := paths_of_large_image (A i) (l i) (r i) (g i) hy
    exact ⟨z,fun j => ⟨(hj j).1,(hj j).2.1,(hj j).2.2.1.trans (hj 0).2.2.1.symm,
      (hj j).2.2.2.1.trans (hj 0).2.2.2.1.symm,(hj j).2.2.2.2⟩,hz⟩
  let z (i : I) := if H : ∃ z, legal i z then H.choose else Classical.arbitrary _
  have H : ∀ᶠ i in L, legal i (z i) := bad.mono fun i hi => by simpa only [z,dif_pos hi] using hi.choose_spec
  let a (j : Fin 4) (i : I) := (z i j).1
  let b (j : Fin 4) (i : I) := (z i j).2
  have ha (j) : ∀ᶠ i in L, a j i∈A i := H.mono fun _ h => (h.1 j).1
  have hb (j) : ∀ᶠ i in L, b j i∈A i := H.mono fun _ h => (h.1 j).2.1
  let X (j) := lift (a j) (ha j); let Y (j) := lift (b j) (hb j)
  let Z (j : Fin 4) : M.Via (M.left (X 0)) (M.left (Y 0)) := ⟨(X j,Y j),
    hl _ _ _ _ (H.mono fun _ h => (h.1 j).2.2.1), hl _ _ _ _ (H.mono fun _ h => (h.1 j).2.2.2.1),
    hr _ _ _ _ (H.mono fun _ h => (h.1 j).2.2.2.2)⟩
  obtain ⟨S,hS,hM⟩ := M.catalog hF hex (M.left (X 0)) (M.left (Y 0))
  have hmap : ∀ j∈(Finset.univ : Finset (Fin 4)), M.g (X j)/M.g (Y j)∈S := fun j _ => hM (Z j)
  obtain ⟨s,_,t,_,hne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (show S.card < (Finset.univ : Finset (Fin 4)).card by simpa using Nat.lt_succ_of_le hS) hmap
  have eq' := congrArg Units.val eq
  simp only [Units.val_div_eq_div_val,X,Y,hg] at eq'
  have eq'' : (fun i => (g i (a s i) : K)/(g i (b s i) : K)) =ᶠ[(L : Filter I)]
      (fun i => (g i (a t i) : K)/(g i (b t i) : K)) := Germ.coe_eq.mp eq'
  obtain ⟨i,hi,hq⟩ := (H.and eq'').exists
  apply hne; apply hi.2; apply Units.ext; simpa only [Units.val_div_eq_div_val,a,b] using hq

end Erdos101.ForkSpec22
#print axioms Erdos101.ForkSpec22.Motion.catalog
#print axioms Erdos101.ForkSpec22.dense_product
#print axioms Erdos101.ForkSpec22.Motion.round_product
