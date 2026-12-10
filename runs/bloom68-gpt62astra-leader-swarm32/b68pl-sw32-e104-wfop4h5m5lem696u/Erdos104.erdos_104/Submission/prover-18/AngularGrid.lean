import Submission.GridIncidence

/-! # Incidences of complex fractional-linear graphs on a unit-circle grid

A single real Cayley chart suffices after deleting at most two points per graph.
The chart gives a nonzero real bilinear equation, possibly singular. Splitting by
the sign of its denominator covers every finite trace by three monotone chains.
Pairwise intersections are counted on the original complex graphs, not on the
(possibly larger) real zero sets.
-/

namespace Erdos104.AngularGrid

noncomputable section

open Finset

/-- A normalized complex fractional-linear graph code. -/
@[ext] structure MobCode where
  a : ℂ
  b : ℂ
  c : ℂ
  deriving DecidableEq

def MobCode.Rel (h : MobCode) (x y : ℂ) : Prop := (x + h.b) * y = h.a * x - h.c

open Classical in
def trace (A : Finset ℂ) (h : MobCode) : Finset (ℂ × ℂ) :=
  (A ×ˢ A).filter (fun p ↦ h.Rel p.1 p.2)

lemma mem_trace {A : Finset ℂ} {h : MobCode} {p : ℂ × ℂ} :
    p ∈ trace A h ↔ p ∈ A ×ˢ A ∧ h.Rel p.1 p.2 := by classical exact mem_filter

lemma MobCode.rel_right_unique {h : MobCode} (hd : h.a*h.b+h.c ≠ 0) {x y z : ℂ}
    (hy : h.Rel x y) (hz : h.Rel x z) : y = z := by
  unfold MobCode.Rel at hy hz
  have hn : x+h.b ≠ 0 := by
    intro he
    apply hd
    linear_combination hy - (y-h.a)*he
  exact mul_left_cancel₀ hn (hy.trans hz.symm)

lemma MobCode.rel_left_unique {h : MobCode} (hd : h.a*h.b+h.c ≠ 0) {x y z : ℂ}
    (hx : h.Rel x z) (hy : h.Rel y z) : x = y := by
  unfold MobCode.Rel at hx hy
  have hn : z-h.a ≠ 0 := by
    intro he
    apply hd
    linear_combination hx - (x+h.b)*he
  have he : (x-y)*(z-h.a) = 0 := by linear_combination hx - hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)

private lemma roots_card_le_two {a b c : ℂ} (hn : (a,b,c) ≠ (0,0,0))
    (S : Finset ℂ) (hS : ∀ x ∈ S, a*x^2+b*x+c=0) : S.card ≤ 2 := by
  classical
  let P : Polynomial ℂ := Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c
  have hP : P ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : Polynomial ℂ ↦ z.eval 0) h
    have h1 := congrArg (fun z : Polynomial ℂ ↦ z.eval 1) h
    have h2 := congrArg (fun z : Polynomial ℂ ↦ z.eval (-1)) h
    simp [P] at h0 h1 h2
    have ha : a=0 := by linear_combination (h1+h2)/2 - h0
    have hb : b=0 := by linear_combination (h1-h2)/2
    exact hn (by simp [ha,hb,h0])
  calc
    _ ≤ P.roots.toFinset.card := by
      apply card_le_card
      intro x hx
      simpa [Polynomial.mem_roots hP, Polynomial.IsRoot, P] using hS x hx
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ ≤ _ := Polynomial.natDegree_quadratic_le

/-- Distinct normalized graphs have at most two common points if the first graph
is nonsingular. The points need not be on the unit circle. -/
lemma rel_inter_card_le (S : Finset (ℂ × ℂ)) {h k : MobCode} (hne : h ≠ k)
    (hd : h.a*h.b+h.c ≠ 0) (hS : ∀ p ∈ S, h.Rel p.1 p.2 ∧ k.Rel p.1 p.2) :
    S.card ≤ 2 := by
  classical
  have hij : Set.InjOn Prod.fst (S : Set (ℂ × ℂ)) := by
    intro p hp q hq he
    exact Prod.ext he (MobCode.rel_right_unique hd ((hS p hp).1) (he ▸ (hS q hq).1))
  rw [← card_image_of_injOn hij]
  let A := h.a-k.a
  let B := h.a*k.b-k.a*h.b+k.c-h.c
  let C := k.c*h.b-h.c*k.b
  have hn : (A,B,C) ≠ (0,0,0) := by
    intro hz
    have ha : h.a=k.a := sub_eq_zero.mp (congrArg Prod.fst hz : A = 0)
    have hb : h.a*k.b-k.a*h.b+k.c-h.c=0 := congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.1) hz
    have hc : k.c*h.b-h.c*k.b=0 := congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.2) hz
    rw [← ha] at hb
    have he : (h.a*h.b+h.c)*(h.b-k.b)=0 := by linear_combination hc - h.b*hb
    have heb : h.b=k.b := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)
    rw [← heb] at hb
    exact hne (MobCode.ext ha heb (by linear_combination -hb))
  apply roots_card_le_two hn _
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hh,hk⟩ := hS p hp
  unfold MobCode.Rel at hh hk
  dsimp [A,B,C]
  linear_combination (p.1+h.b)*hk - (p.1+k.b)*hh

/-- Cayley parametrization of the circle away from `-1`. -/
private def cayley (t : ℝ) : ℂ := (1 + Complex.I*t) / (1 - Complex.I*t)

private def coord (z : ℂ) : ℝ := z.im / (1+z.re)

private lemma cayley_denom (t : ℝ) : (1 - Complex.I*t : ℂ) ≠ 0 := by
  intro hz
  simpa using congrArg Complex.re hz

private lemma cayley_inj : Function.Injective cayley := by
  intro t u he
  have h := (div_eq_div_iff (cayley_denom t) (cayley_denom u)).mp he
  have h' : Complex.I*((t:ℂ)-(u:ℂ)) = 0 := by linear_combination h/2
  exact Complex.ofReal_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left Complex.I_ne_zero))

private lemma cayley_coord {z : ℂ} (hu : ‖z‖ = 1) (hz : z ≠ -1) : cayley (coord z) = z := by
  have hs : z.re*z.re+z.im*z.im = 1 := by
    simpa [Complex.normSq_apply, hu] using Complex.normSq_eq_norm_sq z
  have hn : 1+z.re ≠ 0 := by
    intro he
    have hr : z.re = -1 := by linarith
    rw [hr] at hs
    exact hz (Complex.ext (by simpa using hr) (by simp; nlinarith))
  apply (div_eq_iff (cayley_denom _)).mpr
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
    unfold coord
    field_simp [hn]
    nlinarith only [hs]
  · simp [Complex.mul_re, Complex.mul_im]
    unfold coord
    field_simp [hn]
    ring

/-- Clearing both Cayley denominators gives a *nonzero* complex bilinear equation.
Its four unscaled coefficients sum to `4`, independently of the graph code. -/
private lemma complex_equation (h : MobCode) :
    ∃ l m n r : ℂ, ¬ (l=0 ∧ m=0 ∧ n=0 ∧ r=0) ∧
      ∀ t s : ℝ, h.Rel (cayley t) (cayley s) → (l*t+n)*s+m*t+r = 0 := by
  let l := Complex.I^2*(1-h.b+h.a+h.c)
  let m := Complex.I*(1-h.b-h.a-h.c)
  let n := Complex.I*(1+h.b+h.a-h.c)
  let r := 1+h.b-h.a+h.c
  refine ⟨l,m,n,r,?_,?_⟩
  · rintro ⟨h1,h2,h3,h4⟩
    have e1 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 Complex.I_ne_zero)
    have e2 := (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
    have e3 := (mul_eq_zero.mp h3).resolve_left Complex.I_ne_zero
    dsimp [r] at h4
    have : (4 : ℂ) = 0 := by linear_combination e1 + e2 + e3 + h4
    norm_num at this
  · intro t s he
    unfold MobCode.Rel cayley at he
    field_simp [cayley_denom] at he
    dsimp [l,m,n,r]
    linear_combination he

/-- Use the real part unless it vanishes identically, in which case the imaginary
part is a nonzero equation. Only containment of the complex trace is needed. -/
private lemma real_equation (h : MobCode) :
    ∃ l m n r : ℝ, ¬ (l=0 ∧ m=0 ∧ n=0 ∧ r=0) ∧
      ∀ t s : ℝ, h.Rel (cayley t) (cayley s) → (l*t+n)*s+m*t+r = 0 := by
  obtain ⟨l,m,n,r,hn,he⟩ := complex_equation h
  by_cases hr : l.re=0 ∧ m.re=0 ∧ n.re=0 ∧ r.re=0
  · refine ⟨l.im,m.im,n.im,r.im,?_,?_⟩
    · rintro ⟨hl,hm,hn',hr'⟩
      exact hn ⟨Complex.ext hr.1 hl, Complex.ext hr.2.1 hm,
        Complex.ext hr.2.2.1 hn', Complex.ext hr.2.2.2 hr'⟩
    · intro t s H
      simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im (he t s H)
  · refine ⟨l.re,m.re,n.re,r.re,hr,?_⟩
    intro t s H
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.re (he t s H)

private def rank (A : Finset ℝ) (x : ℝ) := (A.filter (·<x)).card

private lemma rank_mono (A : Finset ℝ) {x y : ℝ} (h : x≤y) : rank A x ≤ rank A y := by
  apply card_le_card
  intro p hp; obtain ⟨hp,hlt⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,hlt.trans_le h⟩

private lemma rank_strict {A : Finset ℝ} {x y : ℝ} (hx : x∈A) (h : x<y) :
    rank A x < rank A y := by
  apply card_lt_card
  refine ssubset_iff.mpr ⟨x, by simp, ?_⟩
  intro p hp
  rcases mem_insert.mp hp with rfl|hp
  · exact mem_filter.mpr ⟨hx,h⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans h⟩

private lemma rank_lt_card {A : Finset ℝ} {x : ℝ} (hx : x∈A) : rank A x < A.card := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x,hx,by simp⟩

private def encode (A : Finset ℝ) (p : ℝ × ℝ) := (rank A p.1, rank A p.2)

private lemma encode_inj (A : Finset ℝ) : Set.InjOn (encode A) ((A ×ˢ A : Finset _) : Set _) := by
  intro p hp q hq heq
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  dsimp [encode] at h1 h2
  apply Prod.ext
  · rcases lt_trichotomy p.1 q.1 with h|h|h
    · exact ((rank_strict (mem_product.mp hp).1 h).ne h1).elim
    · exact h
    · exact ((rank_strict (mem_product.mp hq).1 h).ne h1.symm).elim
  · rcases lt_trichotomy p.2 q.2 with h|h|h
    · exact ((rank_strict (mem_product.mp hp).2 h).ne h2).elim
    · exact h
    · exact ((rank_strict (mem_product.mp hq).2 h).ne h2.symm).elim

/-- On a side of the denominator's zero, the determinant controls the order of
all pairs in the trace, even if the determinant is zero. -/
private lemma bilinear_side_chain (A : Finset ℝ) (S : Finset (ℝ × ℝ)) {l m n r : ℝ}
    (hS : ∀ p ∈ S, (l*p.1+n)*p.2+m*p.1+r=0)
    (hpos : ∀ p ∈ S, ∀ q ∈ S, 0 < (l*p.1+n)*(l*q.1+n)) :
    gridChain (S.image (encode A)) := by
  have he (p : ℝ × ℝ) (hp : p ∈ S) (q : ℝ × ℝ) (hq : q ∈ S) :
      (l*p.1+n)*(l*q.1+n)*(q.2-p.2) = (l*r-m*n)*(q.1-p.1) := by
    linear_combination (l*p.1+n)*(hS q hq) - (l*q.1+n)*(hS p hp)
  rcases le_total 0 (l*r-m*n) with hd | hd
  · have hm (p : ℝ × ℝ) (hp : p ∈ S) (q : ℝ × ℝ) (hq : q ∈ S) (hxy : p.1 ≤ q.1) :
        p.2 ≤ q.2 := by
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (hpos p hp q hq)
      rw [he p hp q hq]
      exact mul_nonneg hd (sub_nonneg.mpr hxy)
    left
    intro i hi j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    rcases le_total p.1 q.1 with h | h
    · exact Or.inl ⟨rank_mono A h, rank_mono A (hm p hp q hq h)⟩
    · exact Or.inr ⟨rank_mono A h, rank_mono A (hm q hq p hp h)⟩
  · have hm (p : ℝ × ℝ) (hp : p ∈ S) (q : ℝ × ℝ) (hq : q ∈ S) (hxy : p.1 ≤ q.1) :
        q.2 ≤ p.2 := by
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_right _ (hpos p hp q hq)
      rw [he p hp q hq]
      exact mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr hxy)
    right
    intro i hi j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    rcases le_total p.1 q.1 with h | h
    · exact Or.inl ⟨rank_mono A h, rank_mono A (hm p hp q hq h)⟩
    · exact Or.inr ⟨rank_mono A h, rank_mono A (hm q hq p hp h)⟩

/-- At a zero of the denominator, both affine forms in the first coordinate
vanish. Unless the whole equation is zero, all these points lie on one vertical line. -/
private lemma bilinear_zero_chain (A : Finset ℝ) (S : Finset (ℝ × ℝ)) {l m n r : ℝ}
    (hn : ¬ (l=0 ∧ m=0 ∧ n=0 ∧ r=0)) (hS : ∀ p ∈ S, (l*p.1+n)*p.2+m*p.1+r=0)
    (hz : ∀ p ∈ S, l*p.1+n=0) : gridChain (S.image (encode A)) := by
  have hx (p : ℝ × ℝ) (hp : p ∈ S) (q : ℝ × ℝ) (hq : q ∈ S) : p.1=q.1 := by
    by_contra hne
    have e1 := hz p hp
    have e2 := hz q hq
    have e3 := hS p hp
    have e4 := hS q hq
    rw [e1,zero_mul,zero_add] at e3
    rw [e2,zero_mul,zero_add] at e4
    have el : l*(p.1-q.1)=0 := by linear_combination e1-e2
    have em : m*(p.1-q.1)=0 := by linear_combination e3-e4
    have hl := (mul_eq_zero.mp el).resolve_right (sub_ne_zero.mpr hne)
    have hm := (mul_eq_zero.mp em).resolve_right (sub_ne_zero.mpr hne)
    exact hn ⟨hl,hm,by simpa [hl] using e1,by simpa [hm] using e3⟩
  left
  intro i hi j hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  have he := congrArg (rank A) (hx p hp q hq)
  rcases le_total p.2 q.2 with h | h
  · exact Or.inl ⟨he.le,rank_mono A h⟩
  · exact Or.inr ⟨he.ge,rank_mono A h⟩

private lemma bilinear_chain_cover (A : Finset ℝ) (T : Finset (ℝ × ℝ)) {l m n r : ℝ}
    (hn : ¬ (l=0 ∧ m=0 ∧ n=0 ∧ r=0)) (hT : ∀ p ∈ T, (l*p.1+n)*p.2+m*p.1+r=0) :
    ∃ U : Finset (Finset (ℕ × ℕ)), U.card ≤ 3 ∧ (T.image (encode A)) ⊆ U.biUnion id ∧
      ∀ S ∈ U, S ⊆ T.image (encode A) ∧ gridChain S := by
  classical
  let P := T.filter fun p ↦ 0 < l*p.1+n
  let N := T.filter fun p ↦ l*p.1+n < 0
  let Z := T.filter fun p ↦ l*p.1+n = 0
  let e := encode A
  refine ⟨{P.image e,N.image e,Z.image e}, Finset.card_le_three, ?_, ?_⟩
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    rcases lt_trichotomy (l*p.1+n) 0 with h | h | h
    · exact mem_biUnion.mpr ⟨N.image e,by simp,mem_image_of_mem _ (mem_filter.mpr ⟨hp,h⟩)⟩
    · exact mem_biUnion.mpr ⟨Z.image e,by simp,mem_image_of_mem _ (mem_filter.mpr ⟨hp,h⟩)⟩
    · exact mem_biUnion.mpr ⟨P.image e,by simp,mem_image_of_mem _ (mem_filter.mpr ⟨hp,h⟩)⟩
  · intro S hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · refine ⟨image_subset_image (filter_subset _ _), bilinear_side_chain A P
        (fun p hp ↦ hT p (mem_filter.mp hp).1)
        (fun p hp q hq ↦ mul_pos (mem_filter.mp hp).2 (mem_filter.mp hq).2)⟩
    · refine ⟨image_subset_image (filter_subset _ _), bilinear_side_chain A N
        (fun p hp ↦ hT p (mem_filter.mp hp).1)
        (fun p hp q hq ↦ mul_pos_of_neg_of_neg (mem_filter.mp hp).2 (mem_filter.mp hq).2)⟩
    · refine ⟨image_subset_image (filter_subset _ _), bilinear_zero_chain A Z hn ?_ ?_⟩
      · exact fun p hp ↦ hT p (mem_filter.mp hp).1
      · exact fun p hp ↦ (mem_filter.mp hp).2

private def chartPair (p : ℝ × ℝ) : ℂ × ℂ := (cayley p.1,cayley p.2)

private lemma chartPair_inj : Function.Injective chartPair := fun _ _ he ↦
  Prod.ext (cayley_inj (congrArg Prod.fst he)) (cayley_inj (congrArg Prod.snd he))

open Classical in
private def chartTrace (B : Finset ℝ) (h : MobCode) : Finset (ℝ × ℝ) :=
  (B ×ˢ B).filter (fun p ↦ h.Rel (cayley p.1) (cayley p.2))

private lemma mem_chartTrace {B : Finset ℝ} {h : MobCode} {p : ℝ × ℝ} :
    p ∈ chartTrace B h ↔ p ∈ B ×ˢ B ∧ h.Rel (cayley p.1) (cayley p.2) := by
  classical exact mem_filter

private lemma chart_inter_card_le (B : Finset ℝ) {h k : MobCode} (hne : h ≠ k)
    (hd : h.a*h.b+h.c ≠ 0) : ((chartTrace B h) ∩ (chartTrace B k)).card ≤ 2 := by
  classical
  rw [← card_image_of_injective _ chartPair_inj]
  apply rel_inter_card_le _ hne hd
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact ⟨(mem_chartTrace.mp (mem_inter.mp hp).1).2,(mem_chartTrace.mp (mem_inter.mp hp).2).2⟩

private lemma sum_chartTrace_bound (B : Finset ℝ) (H : Finset MobCode) (b : ℕ) (hb : 0 < b)
    (hd : ∀ h ∈ H, h.a*h.b+h.c ≠ 0) :
    ∑ h ∈ H, (chartTrace B h).card ≤ H.card * (3 * (2 * (B.card/b+1))) * 2 +
      (B.card/b+1)^2 * (2^(b^2)*b^2) := by
  classical
  let T (h : MobCode) := (chartTrace B h).image (encode B)
  have hcount (h : MobCode) : (chartTrace B h).card = (T h).card :=
    (card_image_of_injOn ((encode_inj B).mono (fun _ hp ↦ (mem_chartTrace.mp hp).1))).symm
  simp_rw [hcount]
  apply gridIncidence_rank_bound B.card b hb H T 2 3
  · intro h _ i hi; obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_chartTrace.mp hp).1
    exact ⟨rank_lt_card h1,rank_lt_card h2⟩
  · intro h _
    obtain ⟨l,m,n,r,hn,he⟩ := real_equation h
    exact bilinear_chain_cover B (chartTrace B h) hn (fun p hp ↦ he _ _ (mem_chartTrace.mp hp).2)
  · intro h hh k _ hne
    let S := chartTrace B h ∩ chartTrace B k
    have hsub : T h ∩ T k ⊆ S.image (encode B) := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
      obtain ⟨q,hq,heq⟩ := mem_image.mp h2
      obtain rfl := encode_inj B (mem_chartTrace.mp hq).1 (mem_chartTrace.mp hp).1 heq
      exact mem_image_of_mem _ (mem_inter.mpr ⟨hp,hq⟩)
    exact (card_le_card hsub).trans (card_image_le.trans (chart_inter_card_le B hne (hd h hh)))

/-- The Cayley chart drops at most one point in the exceptional row and one point
in the exceptional column. Using `A.image coord` is safe even when `-1 ∈ A`. -/
private lemma trace_le_chart (A : Finset ℂ) (h : MobCode) (hA : ∀ z ∈ A, ‖z‖ = 1)
    (hd : h.a*h.b+h.c ≠ 0) : (trace A h).card ≤ 2 + (chartTrace (A.image coord) h).card := by
  classical
  let X := (trace A h).filter fun p ↦ p.1 = -1
  let Y := (trace A h).filter fun p ↦ p.2 = -1
  let T := chartTrace (A.image coord) h
  have hX : X.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro p q hp hq
    obtain ⟨hp,hp1⟩ := mem_filter.mp hp
    obtain ⟨hq,hq1⟩ := mem_filter.mp hq
    have he : p.1=q.1 := hp1.trans hq1.symm
    exact Prod.ext he (MobCode.rel_right_unique hd (mem_trace.mp hp).2 (he ▸ (mem_trace.mp hq).2))
  have hY : Y.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro p q hp hq
    obtain ⟨hp,hp2⟩ := mem_filter.mp hp
    obtain ⟨hq,hq2⟩ := mem_filter.mp hq
    have he : p.2=q.2 := hp2.trans hq2.symm
    exact Prod.ext (MobCode.rel_left_unique hd (mem_trace.mp hp).2 (he ▸ (mem_trace.mp hq).2)) he
  have hsub : trace A h ⊆ X ∪ Y ∪ T.image chartPair := by
    intro p hp
    by_cases hx : p.1 = -1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hx⟩))
    by_cases hy : p.2 = -1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hy⟩))
    obtain ⟨hprod,hr⟩ := mem_trace.mp hp
    obtain ⟨hp1,hp2⟩ := mem_product.mp hprod
    have ex := cayley_coord (hA p.1 hp1) hx
    have ey := cayley_coord (hA p.2 hp2) hy
    have hc : (coord p.1,coord p.2) ∈ T := mem_chartTrace.mpr
      ⟨mem_product.mpr ⟨mem_image_of_mem _ hp1,mem_image_of_mem _ hp2⟩,by simpa [ex,ey] using hr⟩
    exact mem_union_right _ (mem_image.mpr ⟨_,hc,Prod.ext ex ey⟩)
  calc
    _ ≤ (X ∪ Y ∪ T.image chartPair).card := card_le_card hsub
    _ ≤ X.card + Y.card + (T.image chartPair).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ 2 + T.card := Nat.add_le_add (by omega) card_image_le

/-- Grid incidence bound for normalized complex fractional-linear graphs on a unit-circle
Cartesian grid. The pole cost, chain count, and intersection bound are `2`, `3`, and `2`. -/
theorem sum_trace_bound (A : Finset ℂ) (H : Finset MobCode) (b : ℕ) (hb : 0 < b)
    (hA : ∀ z ∈ A, ‖z‖ = 1) (hd : ∀ h ∈ H, h.a*h.b+h.c ≠ 0) :
    ∑ h ∈ H, (trace A h).card ≤ 2 * H.card + H.card * (3 * (2 * (A.card/b+1))) * 2 +
      (A.card/b+1)^2 * (2^(b^2)*b^2) := by
  classical
  let B := A.image coord
  have hB : B.card ≤ A.card := card_image_le
  calc
    _ ≤ ∑ h ∈ H, (2 + (chartTrace B h).card) := sum_le_sum fun h hh ↦ trace_le_chart A h hA (hd h hh)
    _ = 2 * H.card + ∑ h ∈ H, (chartTrace B h).card := by simp [sum_add_distrib,Nat.mul_comm]
    _ ≤ 2 * H.card + (H.card * (3 * (2 * (B.card/b+1))) * 2 + (B.card/b+1)^2 * (2^(b^2)*b^2)) :=
      Nat.add_le_add_left (sum_chartTrace_bound B H b hb hd) _
    _ ≤ _ := by simp only [Nat.add_assoc]; gcongr

open Filter Asymptotics in
/-- Sequence-level subcubic incidence bound for at most `n` sites and `n²` codes. -/
theorem sum_trace_isLittleO (A : ℕ → Finset ℂ) (H : ℕ → Finset MobCode)
    (hA : ∀ n, (A n).card ≤ n) (hH : ∀ n, (H n).card ≤ n^2)
    (hu : ∀ n, ∀ z ∈ A n, ‖z‖ = 1) (hd : ∀ n, ∀ h ∈ H n, h.a*h.b+h.c ≠ 0) :
    (fun n ↦ ((∑ h ∈ H n, (trace (A n) h).card : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)^3) := by
  apply isLittleO_gridIncidence _ 2 4 1
  intro n b hb
  calc
    _ ≤ 2 * n^2 + n^2 * (3 * (2 * (n/b+1))) * 2 + (n/b+1)^2 * (2^(b^2)*b^2) := by
      apply (sum_trace_bound (A n) (H n) b hb (hu n) (hd n)).trans
      gcongr <;> first | exact hH n | exact hA n
    _ ≤ _ := by
      apply Nat.add_le_add_right
      nlinarith only [Nat.zero_le (n^2), Nat.zero_le (n^2*(n/b))]

end

end Erdos104.AngularGrid
