import FormalConjecturesUtil

/-! Sampling concrete bounded-capacity child centers and actual sites. -/
namespace Erdos101.PeelGeom17
open Finset

/-- Ternary geometry can have very large unused residue fibers. Assign
valid bounded colors only where a fiber is small, arbitrarily elsewhere. -/
lemma masked_code {P Q : Type*} [Fintype P] (g : P → Q) [∀ q, Fintype {p // g p=q}]
    {K : ℕ} (hK : 0 < K) : ∃ f : P → Fin K, ∀ x y, g x = g y →
      Fintype.card {p // g p=g x} ≤ K → f x=f y → x=y := by
  classical
  let code (q : Q) (p : {x // g x=q}) : Fin K :=
    if h : Fintype.card {x // g x=q} ≤ K then
      Fin.castLE h (Fintype.equivFin _ p) else ⟨0,hK⟩
  let f (x : P) := code (g x) ⟨x,rfl⟩
  have hdef (x : P) (q : Q) (he : g x=q) : f x = code q ⟨x,he⟩ := by subst q; rfl
  refine ⟨f,?_⟩
  intro x y eq sm hx
  rw [hdef y _ eq.symm, hdef x _ rfl] at hx
  simp only [code,dif_pos sm,Fin.castLE_inj] at hx
  exact congrArg Subtype.val ((Fintype.equivFin _).injective hx)

/-- Uniform simultaneous thinning from a bounded key vector: if the same
keys force actual-label equality over a shared image, maximize one key fiber. -/
lemma largest_key {E B : Type*} [Fintype B] [Nonempty B] (A : Finset E) (key : E → B) :
    ∃ S ⊆ A, A.card ≤ Fintype.card B * S.card ∧ ∀ x ∈ S, ∀ y ∈ S, key x=key y := by
  classical
  obtain ⟨b,_,hm⟩ := univ.exists_max_image (fun c => (A.filter fun e => key e=c).card) univ_nonempty
  let S := A.filter fun e => key e=b
  refine ⟨S,filter_subset _ _,?_,fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  simpa [Nat.mul_comm] using card_le_mul_card_image_of_maps_to (s := A) (t := univ) (f := key)
    (fun _ _ => mem_univ _) S.card (fun z hz => hm z hz)

/-- If a site occurs on an event, all four of its full cell catalogs are
nonempty; hence every catalog size is at most the product of all sizes. -/
lemma one_le_prod {I : Type*} [Fintype I] (n : I → ℕ) (h : ∀ i, 0 < n i) (i : I) : n i ≤ ∏ j, n j := by
  classical
  rw [← mul_prod_erase univ _ (mem_univ i)]
  exact Nat.le_mul_of_pos_right _ <| Finset.prod_pos fun j _ => h j

/-- For distinct-center sampling, a genuine pair-injective event set has at
most the full product of site-list sizes at a given child. This enlarged
bound suffices whenever (the square root of) that product is bounded. -/
lemma center_count {I E C : Type*} [Fintype I] [Fintype E] [DecidableEq C]
    (P : I → Type*) [∀ i, DecidableEq (P i)] (pt : (i:I) → E → P i) (c : E → C)
    (R : (i:I) → C → Finset (P i)) (hit : ∀ i e, pt i e ∈ R i (c e))
    (inj : Function.Injective (fun e i => pt i e)) (z : C) :
    Fintype.card {e // c e=z} ≤ ∏ i, (R i z).card := by
  classical
  let f (e : {e // c e=z}) (i : I) : R i z := ⟨pt i e, by simpa [←e.property] using hit i e⟩
  have hf : Function.Injective f := by
    intro e e' he; apply Subtype.ext; apply inj; funext i
    exact congrArg Subtype.val (congrFun he i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf

/-- Concrete child extraction. `R i z` is the full set of parent sites
whose limiting geometry is incident to `z`, NOT just the participating
sites in the child. Families can have arbitrarily many duplicates outside
the selected children. `geom` names the limiting geometry of an actual site. -/
theorem bounded_children {I E C : Type*} [Fintype I] [Fintype E] [DecidableEq C]
    (P Q : I → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]
    (pt : (i:I) → E → P i) (c : E → C) (geom : (i:I) → P i → Q i)
    (R : (i:I) → C → Finset (P i)) (hit : ∀ i e, pt i e ∈ R i (c e))
    (fiber : ∀ i e p, geom i p = geom i (pt i e) → p ∈ R i (c e))
    (inj : Function.Injective (fun e i => pt i e)) (A : Finset E) (B : ℝ)
    (small : ∀ e ∈ A, Real.sqrt ((∏ i, (R i (c e)).card : ℕ) : ℝ) ≤ B) :
    ∃ S ⊆ A, A.card ≤ (⌈B^2⌉₊+1)^(Fintype.card I+1)*S.card ∧ Set.InjOn c S ∧
      ∀ i, ∀ x ∈ S, ∀ y ∈ S, geom i (pt i x)=geom i (pt i y) → pt i x=pt i y := by
  classical
  let K := ⌈B^2⌉₊+1
  have hK : 0 < K := Nat.succ_pos _
  have prod_le {e} (he : e ∈ A) : ∏ i, (R i (c e)).card ≤ K := by
    have t := small e he
    let r := (∏ i, (R i (c e)).card : ℕ)
    have hr : ((r:ℝ)) ≤ B^2 := by
      calc _ = (Real.sqrt (r:ℝ))^2 := (Real.sq_sqrt (Nat.cast_nonneg r)).symm
           _ ≤ B^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) t 2
    have ht := hr.trans (Nat.le_ceil (B^2))
    have : r ≤ ⌈B^2⌉₊ := by exact_mod_cast ht
    exact this.trans (Nat.le_succ _)
  have sz (i : I) {e : E} (he : e ∈ A) : Fintype.card {p // geom i p = geom i (pt i e)} ≤ K := by
    let f (p : {p // geom i p = geom i (pt i e)}) : R i (c e) := ⟨p.val,fiber i e p.val p.property⟩
    have hf : Function.Injective f := by intro p q h; exact Subtype.ext (congrArg (Subtype.val : R i (c e) → P i) h)
    have b : Fintype.card {p // geom i p = geom i (pt i e)} ≤ (R i (c e)).card := by
      simpa using Fintype.card_le_of_injective f hf
    exact (b.trans (one_le_prod (fun j => (R j (c e)).card)
      (fun j => Finset.card_pos.mpr ⟨_,hit j e⟩) i)).trans (prod_le he)
  choose fc hc using masked_code c hK
  choose fs hs using fun i => masked_code (geom i) hK
  let key (e : E) : Fin K × (I → Fin K) := (fc e,fun i => fs i (pt i e))
  have : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  obtain ⟨S,hS,hlen,hsame⟩ := largest_key A key
  refine ⟨S,hS,?_, ?_, ?_⟩
  · simpa [key,K,pow_succ,Nat.mul_comm] using hlen
  · intro x hx y hy hxy
    exact hc x y hxy ((center_count P pt c R hit inj (c x)).trans (prod_le (hS hx)))
      (congrArg Prod.fst (hsame x hx y hy))
  · intro i x hx y hy hxy
    exact hs i _ _ hxy (sz i (hS hx)) (congrFun (congrArg Prod.snd (hsame x hx y hy)) i)

/-- Convert the small-child *sum of counts* into a concrete set of events
before simultaneous representative selection. -/
lemma small_card {C E : Type*} [Fintype C] [Fintype E] [DecidableEq C]
    (c : E → C) (cap : C → ℝ) (B : ℝ) :
    (univ.filter (fun e => cap (c e) ≤ B)).card =
      ∑ z : C, if cap z ≤ B then Fintype.card {e // c e=z} else 0 := by
  classical
  let A := univ.filter fun e => cap (c e) ≤ B
  have h : A.card = ∑ z : C, (A.filter fun e => c e=z).card :=
    card_eq_sum_card_fiberwise (f := c) (s := A) (t := univ) (fun _ _ => mem_univ _)
  rw [← show A = univ.filter (fun e => cap (c e) ≤ B) from rfl,h]
  apply sum_congr rfl; intro z _
  by_cases hz : cap z ≤ B
  · rw [if_pos hz, Fintype.card_subtype]
    congr 1; ext e; simp only [A,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun he => ⟨he ▸ hz,he⟩⟩
  · rw [if_neg hz,card_eq_zero]; ext e
    simp only [A,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    rintro ⟨h₁,h₂⟩; exact hz (h₂ ▸ h₁)

/-- Positive density on normalized four-slot volume implies uniform
comparability to the square of the largest individual part, e.g. required
when the synchronized one-carrier theorem counts labels by a single `n`. -/
lemma part_balance {d m V n a b c : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m) (hV : 0 ≤ V)
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (norm : V^2 = n*a*b*c) (dense : d*V ≤ m) (ab : m ≤ a*b) (bc : m ≤ b*c) (ac : m ≤ a*c) :
    d^3*n^2 ≤ V := by
  have hsq := pow_le_pow_left₀ (mul_nonneg hd hV) dense 2
  rw [mul_pow,norm] at hsq
  have step (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
      (h : d^2*(n*u*v*w) ≤ m^2) (huv : m ≤ u*v) (huw : m ≤ u*w) : d^2*n ≤ u := by
    have hh := mul_le_mul huv huw hm (mul_nonneg hu.le hv.le)
    have hh' : (d^2*n)*(u*v*w) ≤ u*(u*v*w) := by nlinarith only [hh,h]
    exact le_of_mul_le_mul_right hh' (mul_pos (mul_pos hu hv) hw)
  have xa := step a b c ha hb hc hsq ab ac
  have xb := step b a c hb ha hc (by nlinarith only [hsq]) (by simpa [mul_comm] using ab) bc
  have xc := step c a b hc ha hb (by nlinarith only [hsq]) (by simpa [mul_comm] using ac) (by simpa [mul_comm] using bc)
  have H := mul_nonneg (sq_nonneg d) hn.le
  have bound := mul_le_mul (mul_le_mul xa xb H ha.le) xc H (mul_nonneg ha.le hb.le)
  have hh : (d^3*n^2)^2 ≤ V^2 := by rw [norm]; nlinarith only [mul_le_mul_of_nonneg_left bound hn.le]
  exact (le_abs_self _).trans ((abs_le_of_sq_le_sq hh hV))

end Erdos101.PeelGeom17
