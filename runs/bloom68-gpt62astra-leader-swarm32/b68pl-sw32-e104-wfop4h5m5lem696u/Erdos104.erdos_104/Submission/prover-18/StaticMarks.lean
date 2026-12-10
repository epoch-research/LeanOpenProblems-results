import Submission.SevenFiber

/-! # Finite cleaning in the literal-static argument

All counts below are for the original marked incidences, not for an auxiliary arrangement.
The input can be any subset of the mark set, and the constants do not depend on a row.
-/

noncomputable section
open Finset
namespace Erdos104.StaticMarks

variable {ι β γ T : Type*}

open Classical in
/-- Sum the local cap over a finite target, without a divisibility loss. -/
lemma count_le (E : Finset ι) (lab : ι → β) (t : Finset β) (m : ℕ)
    (hs : ∀e∈E,lab e∈t) (h : ∀x∈t, (E.filter (fun e => lab e=x)).card ≤ m) :
    E.card ≤ m * t.card := by
  calc E.card = ∑x∈t,(E.filter (fun e => lab e=x)).card := card_eq_sum_card_fiberwise hs
       _ ≤ ∑_x∈t,m := sum_le_sum h
       _ = m*t.card := by simp [Nat.mul_comm]

open Classical in
/-- Only linearly many marked centers can also hit a *different* alternative supplied
by their own moving endpoint label.  The alternative needs no field-of-definition data. -/
theorem bad_alt_le {F : Type*} [Field F] (E : Finset ι) (b : ι → β)
    (p alt : β → F×F) (q : ι → F×F) (hq : (E:Set ι).InjOn q)
    (hp : ∀e∈E, SevenFiber.Circle (p (b e)) (q e)) :
    (E.filter fun e => p (b e) ≠ alt (b e) ∧ SevenFiber.Circle (alt (b e)) (q e)).card ≤
      2*(E.image b).card := by
  classical
  let S := E.filter (fun e => p (b e) ≠ alt (b e) ∧ SevenFiber.Circle (alt (b e)) (q e))
  apply count_le S b _ 2 (fun _ he => mem_image_of_mem b (mem_filter.mp he).1)
  intro u _
  by_contra! big
  obtain ⟨e₁,e₂,e₃,h₁,h₂,h₃,h₁₂,h₁₃,h₂₃⟩ := two_lt_card_iff.mp big
  have each {e} (he : e∈S.filter (fun e => b e=u)) : e∈E ∧ p u≠alt u ∧
      SevenFiber.Circle (p u) (q e) ∧ SevenFiber.Circle (alt u) (q e) := by
    obtain ⟨hs,hb⟩ := mem_filter.mp he
    rw [← hb]
    change e∈E.filter _ at hs
    obtain ⟨hm,hn,ha⟩ := mem_filter.mp hs
    exact ⟨hm,hn,hp _ hm,ha⟩
  have H₁ := each h₁
  have H₂ := each h₂
  have H₃ := each h₃
  rcases SevenFiber.circle_pair H₁.2.1 H₁.2.2 H₂.2.2 H₃.2.2 with e|e|e
  · exact h₁₂ (hq H₁.1 H₂.1 e)
  · exact h₁₃ (hq H₁.1 H₃.1 e)
  · exact h₂₃ (hq H₂.1 H₃.1 e)

open Classical in
/-- Native form in the two role coordinates rather than their combined tuple. -/
theorem alternate (E : Finset ι) (b : ι → β) {F : Type*} [Field F]
    (z w z' w' : β → F) (Z W : ι → F) (hq : (E:Set ι).InjOn Z)
    (hh : ∀e∈E,(z (b e)-Z e)*(w (b e)-W e)=1) :
    (E.filter fun e => z (b e) ≠ z' (b e) ∧ (z' (b e)-Z e)*(w' (b e)-W e)=1).card ≤
      2*(E.image b).card := by
  have hflip (x y z w : F) : (z-x)*(w-y)=(x-z)*(y-w) := by ring
  have h := bad_alt_le E b (fun i => (z i,w i)) (fun i => (z' i,w' i)) (fun e => (Z e,W e))
    (fun _ he _ hf v => hq he hf (congrArg Prod.fst v))
    (fun e he => by change (_-_) * (_-_) = 1; rw [hflip]; exact hh e he)
  refine (card_le_card (fun e he => ?_)).trans h
  obtain ⟨hm,hn,hi⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨hm,fun v => hn (congrArg Prod.fst v),?_⟩
  change (_-_) * (_-_) = 1
  rw [hflip]; exact hi

open Classical in
/-- Cap on one pair of endpoint labels among the true marks. -/
def Cap (E : Finset ι) (b : ι → β) (c : ι → γ) (μ : ℕ) : Prop :=
  ∀ u v, (E.filter fun e => b e=u ∧ c e=v).card ≤ μ

open Classical in
lemma Cap.mono {U E : Finset ι} (sub : U⊆E) {b : ι → β} {c : ι → γ} {μ}
    (H : Cap E b c μ) : Cap U b c μ := fun u v =>
  (card_le_card (filter_subset_filter _ sub)).trans (H u v)

open Classical in
lemma rect {E : Finset ι} {b : ι → β} {c : ι → γ} {μ} (H : Cap E b c μ)
    (B : Finset β) (C : Finset γ) (hb : ∀ e∈E, b e∈B) (hc : ∀ e∈E, c e∈C) :
    E.card ≤ μ*B.card*C.card := by
  calc E.card ≤ μ * (B ×ˢ C).card := count_le E (fun e => (b e,c e)) (B×ˢ C) μ
         (fun e he => mem_product.mpr ⟨hb e he,hc e he⟩) <|
         fun ⟨u,v⟩ _ => by simpa [Prod.mk.injEq] using H u v
       _ = _ := by rw [card_product,mul_assoc]

open Classical in
/-- If the two unary colors agree along every mark then one of their common colors retains a
quadratic subfamily. The `J² μ` loss is uniform, with no bound on the number of colors. -/
theorem block (E : Finset ι) (b : ι → β) (c : ι → γ) (u : β → T) (v : γ → T)
    {n J μ : ℕ} (hn : 0<n) (hb : (E.image b).card ≤ n) (hc : (E.image c).card ≤ n)
    (hcap : Cap E b c μ) (hd : n^2 ≤ J*E.card) (hit : ∀e∈E, u (b e)=v (c e)) :
    ∃ t, ∃W⊆E, n^2 ≤ J^2*μ*W.card ∧ ∀e∈W, u (b e)=t ∧ v (c e)=t := by
  classical
  let C := E.image (fun e => u (b e))
  let W (t : T) := E.filter (fun e => u (b e)=t)
  let B (t : T) := (E.image b).filter (fun x => u x=t)
  let A (t : T) := (E.image c).filter (fun x => v x=t)
  have hE : E.Nonempty := card_pos.mp (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hd; omega)
  obtain ⟨t,_,ht⟩ := C.exists_max_image (fun l => (W l).card) (hE.image _)
  refine ⟨t,W t,filter_subset ..,?_,?_⟩
  · have hW (l : T) : (W l).card ≤ μ*(B l).card*(A l).card := by
      apply rect (hcap.mono (filter_subset ..))
      · intro e he
        obtain ⟨hm,hg⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_image_of_mem b hm,hg⟩
      · intro e he
        obtain ⟨hm,hg⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_image_of_mem c hm,(hit e hm).symm.trans hg⟩
    have H := sum_sq_le_sum_mul_sum_of_sq_le_mul (R:=ℕ) C (r:=fun l => (W l).card)
      (f:=fun l => ((W t).card*μ)*(B l).card) (g:=fun l => (A l).card)
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun l hl => by
        calc (W l).card ^ 2 = (W l).card*(W l).card := sq _
             _ ≤ (W t).card*(μ*(B l).card*(A l).card) := Nat.mul_le_mul (ht l hl) (hW l)
             _ = _ := by ring)
    have hev : E.card = ∑ l∈C,(W l).card := card_eq_sum_card_image _ _
    have hB : ∑ l∈C,(B l).card ≤ n := by
      exact (sum_card_fiberwise_eq_card_filter (E.image b) C u).le.trans ((card_filter_le ..).trans hb)
    have hA : ∑ l∈C,(A l).card ≤ n := by
      exact (sum_card_fiberwise_eq_card_filter (E.image c) C v).le.trans ((card_filter_le ..).trans hc)
    rw [← hev,← mul_sum] at H
    apply Nat.le_of_mul_le_mul_right (c:=n^2) _ (pow_pos hn 2)
    calc n^2 * n^2 ≤ (J*E.card)^2 := by simpa only [sq (J*E.card)] using Nat.mul_le_mul hd hd
         _ = J^2 * E.card^2 := mul_pow ..
         _ ≤ J^2 * (((W t).card*μ*n)*n) := Nat.mul_le_mul_left _
           (H.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hB) hA))
         _ = _ := by ring
  · intro e he
    obtain ⟨hm,hg⟩ := mem_filter.mp he
    exact ⟨hg,(hit e hm).symm.trans hg⟩

open Classical in
/-- Proper points cannot have the same shifted square except when they form one fixed
antipodal pair. Each abscissa on the left therefore permits just one on the right. -/
lemma bad_sq {F : Type*} [Field F] (E : Finset ι) (x y : ι → F) (o : F) {μ : ℕ}
    (cap : Cap E x y μ) (diff : ∀ e∈E, x e ≠ y e) :
    (E.filter fun e => (x e-o)^2=(y e-o)^2).card ≤ μ*(E.image x).card := by
  classical
  let S := E.filter fun e => (x e-o)^2=(y e-o)^2
  apply count_le S x _ _ (fun _ he => mem_image_of_mem x (mem_filter.mp he).1)
  intro u _
  apply (card_le_card _).trans (cap u (2*o-u))
  intro e he
  obtain ⟨hs,hu⟩ := mem_filter.mp he
  obtain ⟨hm,heq⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨hm,hu,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h|h
  · exact (diff e hm (sub_left_inj.mp h)).elim
  · linear_combination -hu - h * (-1)

lemma eq_of_cyclic {α : Type*} (f : Fin 3 → α) (h : ∀ i, f i ≠ f (i+1)) :
    Function.Injective f := by
  intro i j eqn
  have h₀ : f 0 ≠ f 1 := h 0
  have h₁ : f 1 ≠ f 2 := h 1
  have h₂ : f 2 ≠ f 0 := h 2
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h₀ eqn).elim | exact (h₁ eqn).elim | exact (h₂ eqn).elim | exact (h₀ eqn.symm).elim | exact (h₁ eqn.symm).elim | exact (h₂ eqn.symm).elim

open Classical in
/-- Remove all lift collisions for all three roles in one operation. -/
theorem clean {F : Type*} [Field F] (E : Finset ι) (x : Fin 3 → ι → F) (o : F) {n μ}
    (size : ∀ r, (E.image (x r)).card ≤ n) (cap : ∀ r s, r≠s → Cap E (x r) (x s) μ)
    (diff : ∀ e∈E,Function.Injective (fun r => x r e)) :
    ∃ M⊆E, E.card ≤ M.card+3*μ*n ∧ ∀ e∈M, Function.Injective (fun r => (x r e-o)^2) := by
  classical
  let S (r : Fin 3) := E.filter fun e => (x r e-o)^2=(x (r+1) e-o)^2
  let U := univ.biUnion S
  refine ⟨E\U,sdiff_subset,?_,?_⟩
  · have hS (r : Fin 3) : (S r).card ≤ μ*n := by
      have hr : r≠r+1 := by fin_cases r <;> decide
      exact (bad_sq E _ _ o (cap _ _ hr) (fun e he eq => hr (diff e he eq))).trans (Nat.mul_le_mul_left μ (size r))
    have hU : U.card ≤ 3*μ*n := calc
      _ ≤ ∑ r,(S r).card := card_biUnion_le
      _ ≤ ∑ _r : Fin 3, μ*n := sum_le_sum (fun r _ => hS r)
      _ = _ := by simp [Nat.mul_assoc]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hU _)
  · intro e he
    apply eq_of_cyclic
    intro r hh
    exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨(mem_sdiff.mp he).1,hh⟩⟩)

open Classical in
/-- Combined common-midpoint selection and lift guards. The color `T` may encode *both*
midpoint coordinates, and `o` extracts its first coordinate. -/
theorem clean_block {F : Type*} [Field F] (E : Finset ι) (x : Fin 3 → ι → F)
    (b : ι → β) (c : ι → γ) (u : β → T) (v : γ → T) (o : T → F) {n J μ : ℕ}
    (hn : 0<n) (hlarge : 6*J^2*μ^2 ≤ n) (size : ∀r, (E.image (x r)).card≤n)
    (hb : (E.image b).card ≤ n) (hc : (E.image c).card ≤ n)
    (hcap : Cap E b c μ) (hd : n^2 ≤ J*E.card) (hit : ∀e∈E, u (b e)=v (c e))
    (cap : ∀ r s, r≠s → Cap E (x r) (x s) μ) (diff : ∀e∈E, Function.Injective (fun r => x r e)) :
    ∃ t, ∃ M⊆E, n^2 ≤ (2*J^2*μ)*M.card ∧ ∀e∈M, u (b e)=t ∧ v (c e)=t ∧
      Function.Injective (fun r => (x r e-o t)^2) := by
  obtain ⟨t,W,hW,hcard,htag⟩ := block E b c u v hn hb hc hcap hd hit
  obtain ⟨M,hM,hs,hproper⟩ := clean W x (o t)
    (fun r => (card_le_card ((image_mono _) hW)).trans (size r))
    (fun r s h => (cap r s h).mono hW) (fun e he => diff e (hW he))
  refine ⟨t,M,hM.trans hW,?_,fun e he => ⟨(htag _ (hM he)).1,(htag _ (hM he)).2,hproper e he⟩⟩
  have hm := hcard.trans (Nat.mul_le_mul_left (J^2*μ) hs)
  have hl := Nat.mul_le_mul_right n hlarge
  nlinarith only [hm, hl]

open Classical in
/-- The native pair caps required above come directly from the split unit equations. -/
lemma circle_cap {F : Type*} [Field F] (E : Finset ι) (x y : ι → F) (bar : F → F)
    (q : ι → F×F) (hq : (E:Set ι).InjOn q) (hx : ∀e∈E,SevenFiber.Circle (x e,bar (x e)) (q e))
    (hy : ∀e∈E,SevenFiber.Circle (y e,bar (y e)) (q e)) (hxy : ∀e∈E,x e≠y e) : Cap E x y 2 := by
  intro u v
  by_contra! h
  obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := two_lt_card_iff.mp h
  have hits {e} (h : e∈E.filter (fun e => x e=u ∧ y e=v)) : e∈E ∧ u≠v ∧
      SevenFiber.Circle (u,bar u) (q e) ∧ SevenFiber.Circle (v,bar v) (q e) := by
    obtain ⟨he,hu,hv⟩ := mem_filter.mp h
    rw [←hu,←hv]
    exact ⟨he,hxy _ he,hx _ he,hy _ he⟩
  have a := hits hi
  have b := hits hj
  have c := hits hl
  have hne : (u,bar u) ≠ (v,bar v) := fun h => a.2.1 (congrArg Prod.fst h)
  rcases SevenFiber.circle_pair hne a.2.2 b.2.2 c.2.2 with h|h|h
  · exact hij (hq a.1 b.1 h)
  · exact hil (hq a.1 c.1 h)
  · exact hjl (hq b.1 c.1 h)

/-- Norm shorthand that only needs the given ring homomorphism. -/
def UnitAt {F : Type*} [Field F] (bar : F →+* F) (z q : F) : Prop := (z-q)*bar (z-q)=1

open Classical in
/-- The exact common-sum and lifted-square guards needed by the dense coherent two-frame
specialization.  The additional incidence is supplied in its unshifted flip form, while the
conclusion supplies the shifted fourth unit equation on precisely the retained marks. -/
theorem observed {F : Type*} [Field F] [CharZero F] (bar : F →+* F)
    (E : Finset ι) (x : Fin 3 → ι → F) (q : ι → F) (b' c' : F → F) {n J : ℕ}
    (hn : 0<n) (hlarge : 24*J^2≤n) (size : ∀r,(E.image (x r)).card≤n) (hd : n^2≤J*E.card)
    (hq : (E:Set ι).InjOn q) (diff : ∀ e∈E, Function.Injective (fun r => x r e))
    (hit : ∀e∈E, ∀r, UnitAt bar (x r e) (q e))
    (hs : ∀e∈E, x 1 e+b' (x 1 e)=x 2 e+c' (x 2 e))
    (h₄ : ∀e∈E, UnitAt bar (x 0 e + x 2 e - b' (x 1 e)) (q e)) :
    ∃ s, ∃ M⊆E, n^2≤4*J^2*M.card ∧ ∀e∈M,
      x 1 e+b' (x 1 e)=s ∧ x 2 e+c' (x 2 e)=s ∧
      Function.Injective (fun r => (x r e-s/2)^2) ∧
      (∀r,UnitAt bar (x r e-s/2) (q e-s/2)) ∧
      UnitAt bar ((x 0 e-s/2)+(x 1 e-s/2)+(x 2 e-s/2)) (q e-s/2) := by
  have hgeom (r : Fin 3) (e) (he : e∈E) : SevenFiber.Circle (x r e,bar (x r e)) (q e,bar (q e)) := by
    have hh := hit e he r
    unfold UnitAt at hh
    rw [map_sub] at hh
    change (q e-x r e)*(bar (q e)-bar (x r e))=1
    linear_combination hh
  have cap (r s : Fin 3) (hrs : r≠s) : Cap E (x r) (x s) 2 := circle_cap E _ _ bar _
    (fun _ he _ hf eq => hq he hf (congrArg Prod.fst eq)) (hgeom r) (hgeom s) (fun e he H => hrs (diff e he H))
  obtain ⟨s,M,hM,hm,H⟩ := clean_block E x (x 1) (x 2) (fun z => z+b' z) (fun z => z+c' z)
    (fun t => t/2) hn (by nlinarith only [hlarge]) size (size 1) (size 2) (cap 1 2 (by decide)) hd hs cap diff
  refine ⟨s,M,hM,by nlinarith only [hm],?_⟩
  intro e he
  obtain ⟨h₁,h₂,h₃⟩ := H e he
  refine ⟨h₁,h₂,h₃,fun r => ?_,?_⟩
  · simpa only [UnitAt,sub_sub_sub_cancel_right] using hit e (hM he) r
  · have eq : ((x 0 e-s/2)+(x 1 e-s/2)+(x 2 e-s/2))-(q e-s/2) =
        (x 0 e+x 2 e-b' (x 1 e))-q e := by linear_combination h₁
    simpa only [UnitAt,eq] using h₄ e (hM he)

/-- If the midpoint belongs to the ground field, square separation is still possible
for each moving abscissa; hence both coherent frames can be genuinely different. -/
lemma translated_sq_trans {k F : Type*} [Field k] [Field F] [Algebra k F]
    {z : F} (hz : Transcendental k z) (h : k) : Transcendental k ((z-algebraMap k F h)^2) := by
  intro ha
  have h₁ := IsAlgebraic.of_pow (by decide : 0<2) ha
  have h₂ := h₁.add (isAlgebraic_algebraMap (R:=k) (A:=F) h)
  exact hz (by simpa only [sub_add_cancel] using h₂)

end Erdos104.StaticMarks
