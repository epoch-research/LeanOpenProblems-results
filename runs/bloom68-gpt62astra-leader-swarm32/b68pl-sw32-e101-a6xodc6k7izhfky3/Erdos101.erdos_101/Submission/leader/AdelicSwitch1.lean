import Submission.AnchorSwitch1
import Submission.ShiftTree5

/-! AdelicSwitch1 -/
namespace Erdos101.AdelicSwitch1
open Finset NumberField AnchorSwitch1
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private lemma complete {A Z : Type*} [Fintype A] [Nonempty A] (X : A → Z) (h : Z → Z → ℤ)
    (hs : ∀ p q, h p q = h q p)
    (ht : ∀ ⦃p q r⦄, p ≠ q → q ≠ r → p ≠ r → min (h p q) (h q r) ≤ h p r) :
    ∃ D : Heights A, ∀ ⦃a b⦄, X a ≠ X b → D.h a b = h (X a) (X b) := by
  classical
  obtain ⟨p,_,hp⟩ := univ.exists_max_image (fun p : A × A => h (X p.1) (X p.2)) univ_nonempty
  let m := h (X p.1) (X p.2)
  let d (a b : A) := if X a = X b then m else h (X a) (X b)
  have hm a b : d a b ≤ m := by
    dsimp only [d]; split_ifs; rfl; exact hp (a,b) (mem_univ _)
  refine ⟨⟨d,(fun a b => by by_cases hc : X a = X b; simp [d,hc]; simp [d,hc,Ne.symm hc,hs (X a) (X b)]),?_⟩,?_⟩
  · intro a b c
    by_cases h1 : X a = X b
    · simpa only [d,h1,ite_true] using (min_le_right m (d b c))
    by_cases h2 : X b = X c
    · simpa only [d,h2,ite_true] using (min_le_left (d a c) m)
    by_cases h3 : X a = X c
    · rw [show d a c = m by simp [d,h3]]; exact (min_le_left ..).trans (hm _ _)
    · simpa only [d,if_neg h1,if_neg h2,if_neg h3] using ht h1 h2 h3
  · intro a b hab; simp [d,hab]

def gainK {K : Type*} [Field K] (x : Fin 4 → K) (j : Fin 4) : K :=
  (x 0 - x j) / (x 1 - x j)

structure Web (K A E : Type*) [Field K] where
  X : A → K
  row : Fin 4 → E → A
  pair (i j : Fin 4) : i ≠ j → Function.Injective fun e => (row i e,row j e)
  sep (e : E) : Function.Injective fun i => X (row i e)
  shape : K
  common (e : E) : gainK (fun i => X (row i e)) 2 / gainK (fun i => X (row i e)) 3 = shape

namespace Web
variable {K A E : Type*} [Field K] (W : Web K A E)

def gain (e : E) : K := gainK (fun i => W.X (W.row i e)) 2

def hol (a b c d : E) : K := W.gain a * W.gain d / (W.gain b * W.gain c)

structure Square (a b c d : E) : Prop where
  top : W.row 0 a = W.row 0 b
  bottom : W.row 0 c = W.row 0 d
  left : W.row 1 a = W.row 1 c
  right : W.row 1 b = W.row 1 d

private lemma gnz (e : E) {j : Fin 4} (h0 : 0 ≠ j) (h1 : 1 ≠ j) :
    gainK (fun i => W.X (W.row i e)) j ≠ 0 := div_ne_zero (sub_ne_zero.mpr ((W.sep e).ne h0)) (sub_ne_zero.mpr ((W.sep e).ne h1))

lemma gain_ne_zero (e : E) : W.gain e ≠ 0 := W.gnz _ (by decide) (by decide)

lemma hol_ne_zero (a b c d : E) : W.hol a b c d ≠ 0 :=
  div_ne_zero (mul_ne_zero (W.gain_ne_zero _) (W.gain_ne_zero _)) (mul_ne_zero (W.gain_ne_zero _) (W.gain_ne_zero _))

end Web

private def ord {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) : ℤ := -WithZero.log (v x)

private lemma ord_div {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord v (x/y) = ord v x - ord v y := by simp only [ord,map_div₀,WithZero.log_div (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy)]; omega

private lemma ord_mul {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord v (x*y) = ord v x + ord v y := by simp [ord,map_mul,WithZero.log_mul (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy),add_comm]

private lemma val_heights {K A : Type*} [Field K] [Fintype A] [Nonempty A] (X : A → K) (v : Valuation K (WithZero (Multiplicative ℤ))) :
    ∃ D : Heights A, ∀ ⦃a b⦄, X a ≠ X b → D.h a b = ord v (X a - X b) := by
  apply complete X (fun a b => ord v (a-b))
  · intro p q; change -WithZero.log (v (p-q)) = -WithZero.log (v (q-p)); rw [← neg_sub p q, v.map_neg]
  · intro p q r hpq hqr hpr
    have h := v.map_add (p-q) (q-r)
    rw [sub_add_sub_cancel] at h
    have hn {a b : K} (h : a ≠ b) := v.ne_zero_iff.mpr (sub_ne_zero.mpr h)
    rcases le_total (v (p-q)) (v (q-r)) with h' | h'
    · rw [max_eq_right h'] at h
      apply (min_le_right ..).trans
      exact neg_le_neg ((WithZero.log_le_log (hn hpr) (hn hqr)).mpr h)
    · rw [max_eq_left h'] at h
      apply (min_le_left ..).trans
      exact neg_le_neg ((WithZero.log_le_log (hn hpr) (hn hpq)).mpr h)

namespace Web
variable {K A E : Type*} [Field K] [Fintype A] [Nonempty A] (W : Web K A E)

def shrink (δ : ℝ) := (δ/(540*256))^6

private abbrev Dense (A : Type*) [Fintype A] (s : Finset E) (δ : ℝ) := δ * (Fintype.card A : ℝ)^2 ≤ s.card
private abbrev Good (W : Web K A E) (s : Finset E) (P : K → Prop) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, W.Square a b c d → P (W.hol a b c d)

private lemma finite_step [NumberField K] (p : FinitePlace K) (S : Finset E) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hdS : Dense A S δ) : ∃ T ⊆ S, Dense A T (shrink δ) ∧ W.Good T (fun x => p x = 1) := by
  let v := p.maximalIdeal.valuation K
  obtain ⟨D,hD⟩ := val_heights W.X v
  have hdg (e : E) (j : Fin 4) (hj : 0 ≠ j) (hj' : 1 ≠ j) :
      D.gain (W.row 0 e) (W.row 1 e) (W.row j e) = ord v (gainK (fun i => W.X (W.row i e)) j) := by
    dsimp only [Heights.gain,gainK]
    rw [hD ((W.sep e).ne hj), hD ((W.sep e).ne hj'), ord_div v (sub_ne_zero.mpr ((W.sep e).ne hj)) (sub_ne_zero.mpr ((W.sep e).ne hj'))]
  obtain ⟨T,hTS,hT,F,G,hh⟩ := AnchorSwitch1.switch D (W.row 0) (W.row 1) (W.row 2) (W.row 3) S (ord v W.shape)
    (fun e _ => by rw [hdg e 2 (by decide) (by decide),hdg e 3 (by decide) (by decide),←ord_div v (W.gnz e (by decide) (by decide)) (W.gnz e (by decide) (by decide)),W.common])
    (W.pair 0 2 (by decide)) (W.pair 1 2 (by decide)) (W.pair 0 3 (by decide)) (W.pair 1 3 (by decide)) (W.pair 2 3 (by decide)) hd hd1 hdS
  refine ⟨T,hTS,?_,?_⟩
  · apply le_trans _ hT
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left hd.le (by norm_num) (by norm_num)
  · intro a ha b hb c hc d hd' rect
    have this (e) (he : e ∈ T) : ord v (W.gain e) = F (W.row 0 e) - G (W.row 1 e) :=
      (hdg _ 2 (by decide) (by decide)).symm.trans (hh _ he)
    have hv0 : ord v (W.hol a b c d) = 0 := by
      rw [hol,ord_div v (mul_ne_zero (W.gain_ne_zero _) (W.gain_ne_zero _)) (mul_ne_zero (W.gain_ne_zero _) (W.gain_ne_zero _)),ord_mul v (W.gain_ne_zero _) (W.gain_ne_zero _),ord_mul v (W.gain_ne_zero _) (W.gain_ne_zero _),this _ ha,this _ hb,this _ hc,this _ hd', rect.top,rect.bottom,rect.left,rect.right]; omega
    have hlog : WithZero.log (v (W.hol a b c d)) = 0 := by simpa only [ord,neg_eq_zero] using hv0
    have hv1 := WithZero.exp_log (v.ne_zero_iff.mpr (W.hol_ne_zero a b c d))
    rw [hlog,WithZero.exp_zero] at hv1
    rw [←p.norm_embedding_eq,FinitePlace.norm_embedding',show p.maximalIdeal.valuation K (W.hol a b c d) = 1 from hv1.symm]; simp


private lemma arch_step (p : InfinitePlace K) (S : Finset E) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hdS : Dense A S δ) : ∃ T ⊆ S, Dense A T (shrink δ) ∧ W.Good T (fun x => p x ≤ (32:ℝ)^(16:ℕ)) := by
  let X : A → ℂ := fun a => p.embedding (W.X a)
  let z (e : E) (i : Fin 4) := X (W.row i e)
  have hsep (e) : Function.Injective (z e) := p.embedding.injective.comp (W.sep e)
  have hshape e : ShiftTree.shape (z e) = p.embedding W.shape := by
    simpa [ShiftTree.shape,z,X,gainK] using congrArg p.embedding (W.common e)
  obtain ⟨s,n,R,hRS,hm,htree,hpad⟩ := ShiftTree.exact_tree_shape S z (Real.logb 32 ‖p.embedding W.shape‖)
    (fun _ _ => hsep _) (fun e _ => by rw [hshape])
  obtain ⟨D,hD⟩ := complete X (ShiftTree.depth s) (ShiftTree.depth_comm _) (@fun _ _ _ hxy hyz hxz => ShiftTree.depth_min_le hxy hyz hxz)
  have hc (e) {i j : Fin 4} (hi : i ≠ j) : D.h (W.row i e) (W.row j e) = ShiftTree.depth s (z e i) (z e j) := hD ((hsep e).ne hi)
  have hRD : Dense A R (δ/540) := by
    have hm' : (S.card : ℝ) ≤ 540 * R.card := by exact_mod_cast hm
    dsimp only [Dense] at *; linarith only [hm', hdS]
  obtain ⟨T,hTR,hT,F,G,hsplit⟩ := AnchorSwitch1.switch D (W.row 0) (W.row 1) (W.row 2) (W.row 3) R n
    (fun e he => by simpa only [Heights.gain,hc e (by decide : (0:Fin 4)≠2),hc e (by decide : (1:Fin 4)≠2),hc e (by decide : (0:Fin 4)≠3),hc e (by decide : (1:Fin 4)≠3),ShiftTree.treeShape] using htree e he)
    (W.pair 0 2 (by decide)) (W.pair 1 2 (by decide)) (W.pair 0 3 (by decide)) (W.pair 1 3 (by decide)) (W.pair 2 3 (by decide)) (by positivity) (by linarith) hRD
  refine ⟨T,hTR.trans hRS,?_,?_⟩
  · simpa only [shrink,div_div] using hT
  · intro a ha b hb c hce d hd' rect
    have htag (e) (he : e ∈ T) : |((F (W.row 0 e):ℤ):ℝ) - (G (W.row 1 e):ℝ) + Real.logb 32 (p (W.gain e))| ≤ 4 := by
      have h1 := abs_le.mp (hpad e (hTR he) 0 2 (by decide))
      have h2 := abs_le.mp (hpad e (hTR he) 1 2 (by decide))
      have h3 := hsplit e he
      simp only [Heights.gain,hc e (by decide : (0:Fin 4)≠2),hc e (by decide : (1:Fin 4)≠2)] at h3
      have hlog : Real.logb 32 (p (W.gain e)) = Real.logb 32 ‖z e 0 - z e 2‖ - Real.logb 32 ‖z e 1-z e 2‖ := by
        rw [←p.norm_embedding_eq, gain, gainK, map_div₀,map_sub,map_sub,norm_div]
        exact Real.logb_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hsep e).ne (by decide))))
          (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hsep e).ne (by decide))))
      rw [hlog,←Int.cast_sub, ←h3, Int.cast_sub]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hn (e : E) : p (W.gain e) ≠ 0 := (map_ne_zero p).mpr (W.gain_ne_zero e)
    have hpos : 0 < p (W.hol a b c d) := p.val.pos_iff.mpr (W.hol_ne_zero a b c d)
    have hg := abs_le.mp (htag a ha)
    have hi := abs_le.mp (htag b hb)
    have hj := abs_le.mp (htag c hce)
    have hk := abs_le.mp (htag d hd')
    rw [rect.top,rect.left] at hg; rw [rect.bottom] at hj; rw [rect.right] at hi
    have hbnd : Real.logb 32 (p (W.hol a b c d)) ≤ (16:ℕ) := by
      rw [hol,map_div₀,map_mul,map_mul,Real.logb_div (mul_ne_zero (hn _) (hn _)) (mul_ne_zero (hn _) (hn _)),Real.logb_mul (hn _) (hn _), Real.logb_mul (hn _) (hn _)]; norm_num; linarith
    exact_mod_cast (Real.logb_le_iff_le_rpow (by norm_num : 1<(32:ℝ)) hpos).mp hbnd

private lemma iter_mem {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (m : ℕ) :
    0 < shrink^[m] δ ∧ shrink^[m] δ ≤ 1 := by
  induction m with
  | zero => exact ⟨hd,hd1⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']; dsimp only [shrink]
    obtain ⟨h0,h1⟩ := ih
    exact ⟨by positivity,pow_le_one₀ (by positivity) (by norm_num; linarith)⟩

omit [Nonempty A] in
private lemma passes {I : Type*} (P : I → K → Prop) (L : Finset I) (S : Finset E)
    (step : ∀ i, ∀ R ⊆ S, ∀ σ : ℝ, 0 < σ → σ ≤ 1 → Dense A R σ →
      ∃ T ⊆ R, Dense A T (shrink σ) ∧ W.Good T (P i))
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hS : Dense A S δ) :
    ∃ T ⊆ S, Dense A T (shrink^[L.card] δ) ∧ ∀ i ∈ L, W.Good T (P i) := by
  classical
  induction L using Finset.induction with
  | empty => exact ⟨S,Subset.rfl,hS, by simp⟩
  | @insert i L hi ih =>
    obtain ⟨R,hRS,hm,hR⟩ := ih
    obtain ⟨h0,h1⟩ := iter_mem hd hd1 L.card
    obtain ⟨T,hTR,hTm,hT⟩ := step i R hRS _ h0 h1 hm
    refine ⟨T,hTR.trans hRS,by rwa [card_insert_of_notMem hi,Function.iterate_succ_apply'],?_⟩
    intro j hj; rcases mem_insert.mp hj with rfl|hj
    · exact hT
    · exact fun _ ha _ hb _ hc _ hd hq => hR j hj _ (hTR ha) _ (hTR hb) _ (hTR hc) _ (hTR hd) hq

variable [NumberField K]

def catalogue (K : Type*) [Field K] [NumberField K] : Finset K :=
  (NumberField.finite_setOfPred_mulHeight₁_le K (∏ v : InfinitePlace K, (((32:ℝ)^(16:ℕ))^v.mult))).toFinset

private lemma member {x : K} (hf : ∀ v : FinitePlace K, v x ≤ 1)
    (ha : ∀ v : InfinitePlace K, v x ≤ (32:ℝ)^(16:ℕ)) : x ∈ catalogue K := by
  have hp : (∏ᶠ v : FinitePlace K, max (v x) 1) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v => max_eq_right (hf v)
  simp only [catalogue,Set.Finite.mem_toFinset,Set.mem_ofPred_eq, NumberField.mulHeight₁_eq, hp, mul_one]
  apply prod_le_prod (fun _ _ => by positivity)
  exact fun v _ => pow_le_pow_left₀ (by positivity) (max_le (ha v) (by norm_num)) _

theorem terminal (S : Finset E) (P : Finset (FinitePlace K))
    (hSunit : ∀ p : FinitePlace K, p ∉ P → ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        W.Square a b c d → p (W.hol a b c d) ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hS : δ*(Fintype.card A : ℝ)^2 ≤ S.card) :
    ∃ T ⊆ S, (shrink^[P.card + Fintype.card (InfinitePlace K)] δ)*(Fintype.card A : ℝ)^2 ≤ T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, W.Square a b c d → W.hol a b c d ∈ catalogue K := by
  classical
  let Pr : FinitePlace K ⊕ InfinitePlace K → K → Prop := Sum.elim (fun v x => v x = 1) (fun v x => v x ≤ (32:ℝ)^(16:ℕ))
  obtain ⟨T,hTS,hTm,all⟩ := W.passes Pr (P.disjSum (univ : Finset (InfinitePlace K))) S
    (fun i R _ σ h0 h1 hR => by cases i with
      | inl p => exact W.finite_step p R h0 h1 hR
      | inr p => exact W.arch_step p R h0 h1 hR) hd hd1 hS
  refine ⟨T,hTS,?_,?_⟩
  · simpa only [card_disjSum,card_univ] using hTm
  · intro a ha b hb c hc d he sq
    apply member
    · intro v; by_cases hv : v ∈ P
      · have h := all (Sum.inl v) (by simpa using hv) a ha b hb c hc d he sq
        exact le_of_eq h
      · exact hSunit v hv a (hTS ha) b (hTS hb) c (hTS hc) d (hTS he) sq
    · intro v; exact all (Sum.inr v) (by simp) a ha b hb c hc d he sq

theorem retained_pos {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (m : ℕ) : 0 < shrink^[m] δ := (iter_mem hd hd1 _).1

private lemma star (S : Finset E) (x y : E → A) (hp : Function.Injective fun e => (x e,y e))
    {σ : ℝ} (h0 : 0 ≤ σ) (hm : Dense A S σ) :
    ∃ q : A, ∃ T ⊆ S, Dense A T (σ^2) ∧ ∀ e ∈ T, ∃ i ∈ S, x i = x e ∧ y i = q := by
  classical
  let fiber (a : A) := S.filter (fun e => x e = a)
  let d (a : A) := (fiber a).card
  let around (q : A) := S.filter (fun e => q ∈ (fiber (x e)).image y)
  have hcnt (e : E) : ((fiber (x e)).image y).card = d (x e) := by
    apply Finset.card_image_of_injOn
    intro i hi j hj h; exact hp (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h)
  have hsum : ∑ q : A, (around q).card = ∑ a : A, (d a)^2 := calc
    _ = ∑ e ∈ S, d (x e) := by
      dsimp only [around]; simp_rw [card_filter]; rw [sum_comm]
      apply sum_congr rfl; intro e he
      simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,hcnt]
    _ = ∑ a : A, ∑ e ∈ fiber a, d (x e) := (sum_fiberwise S x _).symm
    _ = _ := by
      apply sum_congr rfl; intro a _
      rw [show (∑ e ∈ fiber a, d (x e)) = ∑ _e ∈ fiber a, d a from sum_congr rfl fun e he => congrArg d (mem_filter.mp he).2]
      simp only [sum_const,nsmul_eq_mul,sq,d,Nat.cast_id]
  have ha : ∑ a : A, d a = S.card := (card_eq_sum_card_fiberwise (s:=S) (f:=x) (t:=univ) (fun _ _ => mem_univ _)).symm
  obtain ⟨q,_,hq⟩ := univ.exists_max_image (fun q : A => (around q).card) univ_nonempty
  have h1 : S.card^2 ≤ Fintype.card A * (∑ a : A, (d a)^2) := by
    simpa [ha] using Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : A => 1) d
  have h2 : (∑ a : A, (d a)^2) ≤ Fintype.card A * (around q).card := by
    rw [←hsum]; simpa using Finset.sum_le_sum hq
  refine ⟨q,around q,filter_subset ..,?_,?_⟩
  · have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    have hs : (S.card:ℝ)^2 ≤ (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) * (around q).card) := by
      exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
    dsimp only [Dense] at hm ⊢
    have hsq := pow_le_pow_left₀ (by positivity) hm 2
    apply le_of_mul_le_mul_right (a:=((Fintype.card A : ℝ)^2)) _ (sq_pos_of_pos hn)
    calc
      _ = (σ * (Fintype.card A:ℝ)^2)^2 := by ring
      _ ≤ _ := hsq.trans hs
      _ = _ := by ring
  · intro e he; obtain ⟨i,hi,hy⟩ := mem_image.mp (mem_filter.mp he).2
    exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,hy⟩

theorem flat_of_catalogue (S : Finset E) (B : Finset K) {σ : ℝ} (h0 : 0 < σ)
    (hm : σ*(Fintype.card A:ℝ)^2 ≤ S.card)
    (hB : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, W.Square a b c d → W.hol a b c d ∈ B) :
    ∃ U ⊆ S, σ^4*(Fintype.card A : ℝ)^2 ≤ (B.card : ℝ)*U.card ∧
      ∃ F G : A → K, (∀ i, F i ≠ 0) ∧ (∀ i, G i ≠ 0) ∧ ∀ e ∈ U, W.gain e = F (W.row 0 e) * G (W.row 1 e) := by
  classical
  obtain ⟨q,V,hVS,hVm,hV⟩ := star S (W.row 1) (W.row 0) (W.pair 1 0 (by decide)) h0.le hm
  obtain ⟨r,R,hRV,hRm,hR⟩ := star V (W.row 0) (W.row 1) (W.pair 0 1 (by decide)) (sq_nonneg _) hVm
  let occ (i j : A) := ∃ e ∈ S, (W.row 0 e,W.row 1 e) = (i,j)
  let wt (i j : A) : K := if h : occ i j then W.gain h.choose else 1
  have wn i j : wt i j ≠ 0 := by dsimp only [wt]; split_ifs; exact W.gain_ne_zero _; exact one_ne_zero
  have ww e (he : e ∈ S) : wt (W.row 0 e) (W.row 1 e) = W.gain e := by
    have h : occ (W.row 0 e) (W.row 1 e) := ⟨e,he,rfl⟩
    dsimp only [wt]; rw [dif_pos h]; exact congrArg _ ((W.pair 0 1 (by decide)) h.choose_spec.2)
  let z e := W.gain e * wt q r / (wt (W.row 0 e) r * wt q (W.row 1 e))
  have hz e (he : e ∈ R) : z e ∈ B := by
    obtain ⟨i,hi,hiu,hir⟩ := hR e he
    obtain ⟨j,hj,hjw,hjq⟩ := hV e (hRV he)
    obtain ⟨k,hk,hkw,hkq⟩ := hV i hi
    have hi' := ww i (hVS hi); rw [hiu,hir] at hi'
    have hj' := ww j hj; rw [hjq,hjw] at hj'
    have hk' := ww k hk; rw [hkq,hkw,hir] at hk'
    have sq : W.Square e i j k := ⟨hiu.symm,hjq.trans hkq.symm,hjw.symm,hkw.symm⟩
    simpa only [hol,z,hi',hj',hk'] using hB e (hVS (hRV he)) i (hVS hi) j hj k hk sq
  have hR0 : R.Nonempty := by
    by_contra! hem; have hN : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    dsimp only [Dense] at hRm; simp only [hem,card_empty,Nat.cast_zero] at hRm
    exact not_le_of_gt (by positivity) hRm
  let J := R.image z
  obtain ⟨a,ha,ham⟩ := J.exists_max_image (fun t => (R.filter fun e => z e = t).card) (image_nonempty.mpr hR0)
  let U := R.filter fun e => z e = a
  have ha0 : a ≠ 0 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact div_ne_zero (mul_ne_zero (W.gain_ne_zero _) (wn _ _)) (mul_ne_zero (wn _ _) (wn _ _))
  have hJ : J ⊆ B := by intro j hj; obtain ⟨e,he,rfl⟩ := mem_image.mp hj; exact hz _ he
  have hcnt : R.card ≤ B.card * U.card := calc
    _ = ∑ t ∈ J,(R.filter fun e => z e = t).card := card_eq_sum_card_fiberwise (fun e he => mem_image_of_mem z he)
    _ ≤ ∑ _t ∈ J, U.card := sum_le_sum ham
    _ = J.card * U.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hJ)
  refine ⟨U,(filter_subset ..).trans (hRV.trans hVS),?_,fun i => a*wt i r/(wt q r),fun j => wt q j,
      fun _ => div_ne_zero (mul_ne_zero ha0 (wn _ _)) (wn _ _),wn q,?_⟩
  · exact (show σ^4*(Fintype.card A:ℝ)^2 ≤ R.card by convert hRm using 1; ring).trans (by exact_mod_cast hcnt)
  · intro e he; have hz' := (mem_filter.mp he).2
    dsimp only [z] at hz'
    field_simp [wn] at hz' ⊢; linear_combination hz'

theorem flat (S : Finset E) (P : Finset (FinitePlace K))
    (hSunit : ∀ p : FinitePlace K, p ∉ P → ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        W.Square a b c d → p (W.hol a b c d) ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hS : δ*(Fintype.card A : ℝ)^2 ≤ S.card) :
    ∃ U ⊆ S, (shrink^[P.card + Fintype.card (InfinitePlace K)] δ)^4 * (Fintype.card A:ℝ)^2 ≤
      ((catalogue K).card:ℝ) * U.card ∧
      ∃ F G : A → K, (∀ i, F i ≠ 0) ∧ (∀ i, G i ≠ 0) ∧ ∀ e ∈ U, W.gain e = F (W.row 0 e) * G (W.row 1 e) := by
  obtain ⟨T,hT,hm,hc⟩ := W.terminal S P hSunit hd hd1 hS
  obtain ⟨U,hU,h⟩ := W.flat_of_catalogue T (catalogue K) (retained_pos hd hd1 _) hm hc
  exact ⟨U,hU.trans hT,h⟩

end Web
end
end Erdos101.AdelicSwitch1
