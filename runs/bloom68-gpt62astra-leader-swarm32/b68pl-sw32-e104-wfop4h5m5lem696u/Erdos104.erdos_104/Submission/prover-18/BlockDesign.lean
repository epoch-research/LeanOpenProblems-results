import FormalConjecturesUtil

/-! # A real design rank bound for row vectors with two-dimensional site blocks

We regularize by pairing two independent owned rows at every site, and
use a scalar log-determinant potential to find simultaneous block whitening
and row norm bounds. -/

noncomputable section
namespace Erdos104.BlockDesign
open Finset Real

section Perturb
variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma sum_coord_update (f : E → ℝ → ℝ) (x : E → ℝ) (e : E) (s : ℝ) :
    ∑ j, f j (Function.update x e s j) = f e s + ∑ j ∈ univ.erase e, f j (x j) := by
  rw [← Finset.add_sum_erase univ _ (mem_univ e), Function.update_self]
  congr 1; apply Finset.sum_congr rfl; intro j hj; rw [Function.update_of_ne (mem_erase.mp hj).1]

private lemma coord_sum_deriv (f : E → ℝ → ℝ) (g : E → ℝ → ℝ)
    (df : ∀ j s, HasDerivAt (f j) (g j s) s) (x : E → ℝ) (e : E) :
    HasDerivAt (fun s => ∑ j, f j (Function.update x e s j)) (g e (x e)) (x e) := by
  simp_rw [sum_coord_update]
  exact (df e _).add_const _

/-- A bounded-below differentiable function on a finite real coordinate
space has a point where each partial derivative is at most one. -/
theorem partials_le_one (F : (E → ℝ) → ℝ) (G : (E → ℝ) → E → ℝ)
    (hF : Continuous F) (lower : ∃ c, ∀ x, c ≤ F x)
    (hG : ∀ x e, HasDerivAt (fun s => F (Function.update x e s)) (G x e) (x e)) :
    ∃ x, ∀ e, G x e ≤ 1 := by
  rcases lower with ⟨c,hc⟩
  let p (s : ℝ) := Real.sqrt (1+s^2)
  have pder (s : ℝ) : HasDerivAt p (s / p s) s := by
    have hs : 0 < 1+s^2 := by positivity
    have h := ((hasDerivAt_id s).pow 2).const_add 1
    exact ((Real.hasDerivAt_sqrt hs.ne').comp s h).congr_deriv (by dsimp [p]; ring)
  have pbound (s : ℝ) : |s| ≤ p s := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  let F' (x : E → ℝ) := F x + ∑ e, p (x e)
  have hcont : Continuous F' := by dsimp [F',p]; fun_prop
  have hbound : Bornology.IsBounded {x | F' x ≤ F' 0} := by
    apply isBounded_iff_forall_norm_le.2
    have hs0 : 0 ≤ F' 0-c := by
      change 0 ≤ F 0 + (∑ e : E, p ((0:E→ℝ) e))-c
      have h := hc 0; have h2 : 0 ≤ ∑ e : E, p ((0:E→ℝ) e) := sum_nonneg fun _ _ => Real.sqrt_nonneg _; linarith
    refine ⟨F' 0-c,fun x hx => (pi_norm_le_iff_of_nonneg hs0).2 (fun i => ?_)⟩
    change F x + (∑ e, p (x e)) ≤ F' 0 at hx
    rw [Real.norm_eq_abs]
    have h1 := single_le_sum (s := univ) (f := fun e => p (x e)) (fun _ _ => Real.sqrt_nonneg _) (mem_univ i)
    linarith [pbound (x i),hc x]
  obtain ⟨x,hx⟩ := hcont.exists_forall_le_of_isBounded 0 hbound
  refine ⟨x,fun i => ?_⟩
  have hloc : IsLocalMin (fun s => F' (Function.update x i s)) (x i) := by
    rw [IsLocalMin]; filter_upwards [] with s; simpa using hx (Function.update x i s)
  have h := hloc.hasDerivAt_eq_zero ((hG x i).add
    (coord_sum_deriv (fun _ : E => p) (fun _ s => s/p s) (fun _ => pder) x i))
  have hpos : 0 < p (x i) := Real.sqrt_pos.2 (by positivity)
  have hl : -1 ≤ x i / p (x i) := (le_div_iff₀ hpos).2 (by linarith [neg_abs_le (x i),pbound (x i)])
  linarith
end Perturb

section Gram
variable {E : Type*} [Fintype E]

/-- Weighted Gram entries of two vectors; `Δ` is their Gram determinant. -/
def dot (t a b : E → ℝ) : ℝ := ∑ e, exp (t e)*a e*b e
def Δ (t a b : E → ℝ) : ℝ := dot t a a * dot t b b - (dot t a b)^2
def cross (a b : E → ℝ) (e f : E) := a e*b f-a f*b e

theorem gram_double (t a b : E → ℝ) :
    ∑ e, ∑ f, exp (t e+t f) * (cross a b e f)^2 = 2*Δ t a b := by
  calc
    _ = ∑ e, ∑ f, ((exp (t e)*a e*a e)*(exp (t f)*b f*b f) +
        (exp (t e)*b e*b e)*(exp (t f)*a f*a f) -
        (2*(exp (t e)*a e*b e))*(exp (t f)*a f*b f)) := by
      apply sum_congr rfl; intro e _; apply sum_congr rfl; intro f _; rw [exp_add]; unfold cross; ring
    _ = _ := by
      simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul, Δ,dot]; ring

theorem gram_pair_le (t a b : E → ℝ) (e f : E) :
    exp (t e+t f)* (cross a b e f)^2 ≤ 2*Δ t a b := by
  rw [← gram_double]
  refine (single_le_sum (s := univ) (f := fun j => exp (t e+t j)*(cross a b e j)^2)
      (fun _ _ => by positivity) (mem_univ f)).trans ?_
  exact single_le_sum (s := univ) (f := fun i => ∑ j, exp (t i+t j)*(cross a b i j)^2)
    (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ e)

theorem gram_pos_of_cross (t a b : E → ℝ) {e f : E} (h : cross a b e f ≠ 0) :
    0 < Δ t a b := by
  have hp : 0 < exp (t e+t f) * (cross a b e f)^2 := mul_pos (exp_pos _) (sq_pos_of_ne_zero h)
  linarith [gram_pair_le t a b e f]

variable [DecidableEq E]

lemma dot_deriv (t a b : E → ℝ) (e : E) :
    HasDerivAt (fun s => dot (Function.update t e s) a b) (exp (t e)*a e*b e) (t e) :=
  coord_sum_deriv (fun i s => exp s*a i*b i) (fun i s => exp s*a i*b i)
    (fun _ s => ((hasDerivAt_exp s).mul_const _).mul_const _) t e

/-- The log-determinant directional derivative is the leverage score of
that pair of columns in the normalized row. -/
def leverage (t a b : E → ℝ) (e : E) : ℝ := exp (t e) *
    (dot t b b*(a e)^2 + dot t a a*(b e)^2 - 2*dot t a b*(a e)*(b e)) / Δ t a b

theorem log_gram_deriv (t a b : E → ℝ) (e : E) (hp : 0 < Δ t a b) :
    HasDerivAt (fun s => log (Δ (Function.update t e s) a b)) (leverage t a b e) (t e) := by
  have h := ((dot_deriv t a a e).mul (dot_deriv t b b e)).sub ((dot_deriv t a b e).pow 2)
  simp only [Function.update_eq_self] at h
  have hp' : Δ (Function.update t e (t e)) a b ≠ 0 := by simpa using hp.ne'
  exact (h.log hp').congr_deriv (by dsimp [leverage,Δ]; rw [Function.update_eq_self]; ring)
end Gram

abbrev Row (I P : Type*) := I × P × Bool

section Scale
variable {I P : Type*} [Fintype I] [Fintype P] [Nonempty P]

structure Family (I P : Type*) where
  a : I → Row I P → ℝ
  b : I → Row I P → ℝ
  independent : ∀ i p, cross (a i) (b i) (i,p,true) (i,p,false) ≠ 0

namespace Family
variable (s : Family I P)

/-- Positivity uses only the sublist of independent pairs owned by `i`,
not the smallest singular value of any minor. -/
lemma delta_pos (t : Row I P → ℝ) (i : I) : 0 < Δ t (s.a i) (s.b i) :=
  gram_pos_of_cross _ _ _ (s.independent i (Classical.arbitrary P))

def potential (t : Row I P → ℝ) : ℝ :=
  Fintype.card P * (∑ i, log (Δ t (s.a i) (s.b i))) - ∑ e, t e

lemma potential_lower : ∃ c, ∀ t, c ≤ s.potential t := by
  classical
  let low (i : I) (j : P) := log ((cross (s.a i) (s.b i) (i,j,true) (i,j,false))^2) - log 2
  have hind (t : Row I P → ℝ) (i : I) (j : P) :
      low i j + (t (i,j,true)+t (i,j,false)) ≤ log (Δ t (s.a i) (s.b i)) := by
    have hd := s.delta_pos t i
    have hc : 0 < (cross (s.a i) (s.b i) (i,j,true) (i,j,false))^2 := sq_pos_of_ne_zero (s.independent i j)
    have h := log_le_log (mul_pos (exp_pos _) hc) (gram_pair_le t (s.a i) (s.b i) (i,j,true) (i,j,false))
    rw [log_mul (exp_pos _).ne' hc.ne', log_exp, log_mul (by norm_num) hd.ne'] at h
    dsimp [low]; linarith
  refine ⟨∑ i,∑ j, low i j,fun t => ?_⟩
  have hh := sum_le_sum (s := (univ:Finset I)) fun i _ => sum_le_sum (s := (univ:Finset P)) fun j _ => hind t i j
  rw [potential,le_sub_iff_add_le]
  simpa only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_sum] using hh

/-- Simultaneously small row scores. This imposes no metric hypotheses on
the entries whatsoever (in particular no quantitative angle separation). -/
theorem scale_scores : ∃ t : Row I P → ℝ, ∀ e,
    Fintype.card P * (∑ i, leverage t (s.a i) (s.b i) e) ≤ 2 := by
  classical
  have co : Continuous s.potential := by
    unfold potential; apply Continuous.sub
    · apply Continuous.const_mul; apply continuous_finsetSum; intro i _
      exact Continuous.log (by unfold Δ dot; fun_prop) (fun t => (s.delta_pos t i).ne')
    · fun_prop
  obtain ⟨t, ht⟩ := partials_le_one s.potential
    (fun t e => Fintype.card P * (∑ i, leverage t (s.a i) (s.b i) e)-1) co s.potential_lower
    (by intro t e
        have h := HasDerivAt.fun_sum (u := (univ:Finset I))
          (fun i _ => log_gram_deriv t (s.a i) (s.b i) e (s.delta_pos t i))
        exact (h.const_mul _).sub (coord_sum_deriv (fun _ : Row I P => id) (fun _ _ => 1) (fun _ s => hasDerivAt_id s) t e))
  exact ⟨t,fun e => by linarith [ht e]⟩
end Family
end Scale

section Whiten
variable {E : Type*} [Fintype E] (t a b c d : E → ℝ)

lemma dot_comm : dot t a b = dot t b a := by
  unfold dot; apply sum_congr rfl; intros; ring

lemma dot_combo (u v : ℝ) :
    dot t a (fun e => u*b e - v*c e) = u*dot t a b - v*dot t a c := by
  simp [dot,mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intros; ring

def residual (e : E) : ℝ := dot t a a * b e - dot t a b * a e

lemma dot_residual : dot t a (residual t a b)=0 := by unfold residual; rw [dot_combo]; ring

lemma residual_sq : dot t (residual t a b) (residual t a b) = dot t a a * Δ t a b := by
  change dot t (residual t a b) (fun e => _-_) = _
  rw [dot_combo,dot_comm t (residual t a b) a,dot_residual, mul_zero,sub_zero,
    dot_comm t (residual t a b) b]
  change _*dot t b (fun e => _-_) = _
  rw [dot_combo,dot_comm t b a,Δ]; ring

lemma first_pos {t a b : E → ℝ} (h : 0 < Δ t a b) : 0 < dot t a a := by
  have h0 (u : E → ℝ) : 0 ≤ dot t u u := sum_nonneg fun i _ => by
    rw [mul_assoc,← sq]; positivity
  rcases (h0 a).eq_or_lt with he|he
  · unfold Δ at h; rw [← he,zero_mul,zero_sub] at h; linarith [sq_nonneg (dot t a b)]
  · exact he

/-- Unit normalization after the common row weight. -/
def normalized (e : E) : ℝ := sqrt (exp (t e)) * a e / sqrt (dot t a a)

lemma norm_inner : ∑ e, normalized t a e * normalized t b e =
    dot t a b / (sqrt (dot t a a)*sqrt (dot t b b)) := by
  rw [dot, sum_div]; apply sum_congr rfl; intro e _
  dsimp [normalized]; rw [div_mul_div_comm]
  congr 1
  linear_combination a e*b e*(sq_sqrt (exp_pos (t e)).le)

lemma normalized_unit {t a : E → ℝ} (hp : 0 < dot t a a) :
    ∑ e, normalized t a e * normalized t a e = 1 := by
  rw [norm_inner,← sq,sq_sqrt hp.le,div_self hp.ne']

lemma normalized_sq (e : E) (hp : 0 ≤ dot t a a) :
    (normalized t a e)^2 = exp (t e) * (a e)^2 / dot t a a := by
  dsimp [normalized]; rw [div_pow,mul_pow,sq_sqrt (exp_pos _).le,sq_sqrt hp]

lemma norm_energy (e : E) (hp : 0 < Δ t a b) :
    (normalized t a e)^2 + (normalized t (residual t a b) e)^2 = leverage t a b e := by
  have hu : 0 < dot t a a := first_pos hp
  rw [normalized_sq t a e hu.le,normalized_sq t _ e (by rw [residual_sq]; exact (mul_pos hu hp).le),residual_sq,leverage,residual]
  field_simp [hu.ne',hp.ne']; rw [Δ]; ring
end Whiten

section ColumnScale
variable {I P : Type*} [Fintype I] [Fintype P] [Nonempty P]
namespace Family
variable (s : Family I P)

abbrev raw : Matrix (Row I P) (I × Bool) ℝ := fun e c => if c.2 then s.b c.1 e else s.a c.1 e

def scaled (t : Row I P → ℝ) : Matrix (Row I P) (I × Bool) ℝ := fun e c =>
    if c.2 then normalized t (residual t (s.a c.1) (s.b c.1)) e else normalized t (s.a c.1) e

lemma column_gram (t : Row I P → ℝ) (i : I) (x y : Bool) :
    ∑ e, s.scaled t e (i,x)*s.scaled t e (i,y) = if x=y then 1 else 0 := by
  have hd := s.delta_pos t i
  have ha := first_pos hd
  have hb : 0 < dot t (residual t (s.a i) (s.b i)) (residual t (s.a i) (s.b i)) :=
    by rw [residual_sq]; exact mul_pos ha hd
  cases x <;> cases y <;> simp only [scaled, Bool.true_eq_false, Bool.false_eq_true,↓reduceIte]
  · exact normalized_unit ha
  · rw [norm_inner,dot_residual,zero_div]
  · rw [norm_inner,dot_comm,dot_residual,zero_div]
  · exact normalized_unit hb

lemma bounded_rows : ∃ t : Row I P → ℝ, ∀ e,
    Fintype.card P * (∑ c : I × Bool, (s.scaled t e c)^2) ≤ 2 := by
  obtain ⟨t,ht⟩ := s.scale_scores
  refine ⟨t,fun e => ?_⟩
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool,scaled,↓reduceIte,Bool.false_eq_true]
  simpa only [add_comm (normalized _ (residual _ _ _) e ^ 2),norm_energy _ _ _ _ (s.delta_pos t _)] using ht e

omit [Nonempty P] in
lemma rank_scaled_le (t : Row I P → ℝ) : (s.scaled t).rank ≤ s.raw.rank := by
  classical
  let D := Matrix.diagonal (fun e => sqrt (exp (t e)))
  let F (i : I) := sqrt (dot t (s.a i) (s.a i))
  let G (i : I) := sqrt (dot t (residual t (s.a i) (s.b i)) (residual t (s.a i) (s.b i)))
  let T : Matrix (I × Bool) (I × Bool) ℝ := fun ⟨i,u⟩ ⟨j,v⟩ =>
    if i=j then (if v then ((if u then dot t (s.a j) (s.a j) else - dot t (s.a j) (s.b j))/G j)
    else ((if u then 0 else 1)/F j)) else 0
  have h : s.scaled t = D*s.raw*T := by
    ext e c; rcases c with ⟨i,z⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    cases z <;> simp [T,scaled,raw,D,F,G,Matrix.diagonal_mul,mul_ite,
      ite_mul,normalized,residual,div_eq_mul_inv] ; ring
  rw [h]; exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)

end Family
end ColumnScale

section GramRank
open Matrix Unitary
open scoped Matrix
variable {E C : Type*} [Fintype E] [Fintype C] [DecidableEq C]

theorem loss_le_gram (B : Matrix E C ℝ) : (Fintype.card C : ℝ) ≤ B.rank +
    ∑ i, ∑ j, (((1:Matrix C C ℝ)-Bᵀ*B) i j)^2 := by
  classical
  let H := Bᵀ*B
  have hh : H.IsHermitian := by simpa [H] using isHermitian_conjTranspose_mul_self B
  let evl := hh.eigenvalues
  have hRank : B.rank = (univ.filter (fun j => evl j ≠ 0)).card := by
    rw [← rank_transpose_mul_self B,← Fintype.card_subtype]; exact hh.rank_eq_card_non_zero_eigs
  have heig : (Fintype.card C : ℝ) ≤ B.rank + ∑ i, (1-evl i)^2 := by
    rw [hRank,← sum_boole (R:=ℝ),← sum_add_distrib]
    calc (Fintype.card C : ℝ) = ∑ _ : C, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by by_cases h : evl i=0 <;> simp [h,sq_nonneg]
  apply heig.trans_eq; congr 1
  let φ := conjStarAlgAut ℝ _ (star hh.eigenvectorUnitary)
  have hdiag : φ (1-H) = diagonal (fun i => (1:ℝ)-evl i) := by
    rw [map_sub,map_one,show φ H = diagonal evl from hh.conjStarAlgAut_star_eigenvectorUnitary, ← diagonal_one,diagonal_sub]
  have htrace : (φ ((1-H)^2)).trace = ((1-H)^2).trace := by
    simp only [φ,conjStarAlgAut_apply]; rw [trace_mul_cycle]; simp
  rw [map_pow,hdiag,diagonal_pow,trace_diagonal] at htrace
  refine htrace.trans ?_
  rw [sq]; change (∑ i,∑ j,(1-H) i j*(1-H) j i) = _
  have hs : (1-H).IsHermitian := isHermitian_one.sub hh
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  change _ = ((1-H) i j)^2
  rw [show (1-H) j i=(1-H) i j by simpa using hs.apply i j,sq]

omit [Fintype C] [DecidableEq C] in
private lemma pair_bound {B : Matrix E C ℝ} (S : Finset E) (c d : C) (K : ℕ)
    (h0 : ∀ e, e ∉ S → B e c * B e d = 0) (hcard : S.card ≤ K) :
    ((Bᵀ*B) c d)^2 ≤ K*∑ e, (B e c)^2*(B e d)^2 := by
  rw [mul_apply]; simp only [transpose_apply]
  have hs : ∑ e ∈ S,B e c*B e d = ∑ e,B e c*B e d :=
    sum_subset (subset_univ _) (fun e _ h => h0 e h)
  rw [← hs]
  calc
    _ ≤ (S.card:ℝ)*∑ e ∈ S, (B e c*B e d)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (K:ℝ)*∑ e, (B e c*B e d)^2 := by
      apply mul_le_mul (by exact_mod_cast hcard)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => sq_nonneg _))
        (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by simp_rw [mul_pow]

theorem loss_le_rows (B : Matrix E C ℝ) (K : ℕ)
    (h : ∀ i j, (Bᵀ*B) i j = (1:Matrix C C ℝ) i j ∨ (i≠j ∧
      ∃ S : Finset E, S.card ≤ K ∧ ∀ e, e∉S → B e i*B e j=0)) :
    (Fintype.card C : ℝ) ≤ B.rank + K*∑ e, (∑ i, (B e i)^2)^2 := by
  apply (loss_le_gram B).trans; apply add_le_add_right
  calc
    (∑ i,∑ j, (((1:Matrix C C ℝ)-Bᵀ*B) i j)^2) ≤ ∑ i,∑ j, (K:ℝ)*∑ e,(B e i)^2*(B e j)^2 := by
      apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
      rcases h i j with he|⟨hne,S,hcard,hs⟩
      · rw [Matrix.sub_apply,he,sub_self,zero_pow (by decide: 2≠0)]; positivity
      · rw [Matrix.sub_apply,one_apply_ne hne,zero_sub,neg_sq]; exact pair_bound S i j K hs hcard
    _ = ∑ e, ∑ i,∑ j, (K:ℝ)*((B e i)^2*(B e j)^2) := by
      simp_rw [mul_sum]; calc
        _ = ∑ i, ∑ e,∑ j, (K:ℝ)*((B e i)^2*(B e j)^2) := by
          apply sum_congr rfl; intro i _; exact sum_comm
        _ = _ := sum_comm
    _ = _ := by simp_rw [sq (∑ _, _),sum_mul,mul_sum]
end GramRank

section Finish
variable {I P : Type*} [Fintype I] [Fintype P] [Nonempty P]
namespace Family
open scoped Matrix
variable (s : Family I P)

def active (i : I) (e : Row I P) : Prop := s.a i e ≠ 0 ∨ s.b i e ≠ 0

omit [Fintype I] [Fintype P] [Nonempty P] in
lemma active_raw {i : I} {e : Row I P} : s.active i e ↔ s.raw e (i,false) ≠ 0 ∨ s.raw e (i,true) ≠ 0 := by
  rfl

omit [Nonempty P] in
lemma scaled_zero (t : Row I P → ℝ) (i : I) (e : Row I P) (h : ¬s.active i e) (v : Bool) :
    s.scaled t e (i,v) = 0 := by
  simp only [active, not_or,not_not] at h; cases v <;> simp [scaled,residual,normalized,h]

/-- Design rank loss for real `1 × 2` site blocks. Every site has `card P`
independent pairs of owned row blocks, and any two sites appear together
on at most `K` rows in total, counted with all row duplications. -/
theorem rank_bound (K : ℕ) (cap : ∀ i j, i≠j → ∃ M : Finset (Row I P), M.card ≤ K ∧
    ∀ e, s.active i e → s.active j e → e ∈ M) :
    2*(Fintype.card I : ℝ) ≤ s.raw.rank + 8*K*Fintype.card I/Fintype.card P := by
  classical
  obtain ⟨t,ht⟩ := s.bounded_rows
  have h := loss_le_rows (s.scaled t) K (by
    rintro ⟨i,v⟩ ⟨j,w⟩
    by_cases hij : i=j
    · subst j; left; rw [Matrix.mul_apply, Matrix.one_apply]
      simpa only [Matrix.transpose_apply,Prod.mk.injEq,true_and,eq_self] using s.column_gram t i v w
    · right; obtain ⟨M,hm,hm'⟩ := cap i j hij
      refine ⟨fun e => hij (Prod.mk.inj e).1,M,hm,fun e he => ?_⟩
      by_cases h1 : s.active i e
      · rw [s.scaled_zero t _ _ (fun h2 => he (hm' e h1 h2)),mul_zero]
      · rw [s.scaled_zero t _ _ h1,zero_mul])
  have hp : (0:ℝ)<Fintype.card P := by exact_mod_cast Fintype.card_pos
  have he : ∑ e, (∑ i, (s.scaled t e i)^2)^2 ≤ 8*Fintype.card I/Fintype.card P := by
    calc
      _ ≤ ∑ _e : Row I P, (2/(Fintype.card P:ℝ))^2 := by
        apply sum_le_sum; intro e _
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) ((le_div_iff₀ hp).2 (by simpa only [mul_comm] using ht e)) _
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,Row,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
                  field_simp; ring
  have hr : ((s.scaled t).rank : ℝ) ≤ s.raw.rank := by exact_mod_cast s.rank_scaled_le t
  calc
    _ = (Fintype.card (I×Bool):ℝ) := by simp [Fintype.card_prod]; ring
    _ ≤ _ := h
    _ ≤ s.raw.rank + (K:ℝ)*(8*Fintype.card I/Fintype.card P) := add_le_add hr (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by ring
end Family
end Finish

/-- From a pool with bounded incompatible classes, choose disjoint ordered
compatible pairs. Surplus of size `m` handles the final greedy step. -/
theorem disjoint_pairs {R : Type*} (rel : R → R → Prop) (ne_of_rel : ∀ p q, rel p q → p≠q)
    (m k : ℕ) (S : Finset R) (hS : 2*k+m ≤ S.card)
    (hbad : ∀ i ∈ S, ∃ B : Finset R, B.card ≤ m ∧ ∀ j ∈ S, ¬rel i j → j ∈ B) :
    ∃ η : Fin k × Bool → R, Function.Injective η ∧ (∀ x, η x ∈ S) ∧
      ∀ j, rel (η (j,true)) (η (j,false)) := by
  classical
  induction k generalizing S with
  | zero =>
    exact ⟨fun x => x.1.elim0,fun x => x.1.elim0,fun x => x.1.elim0,fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := card_pos.1 (show 0 < S.card by omega)
    obtain ⟨B,hB,hbp⟩ := hbad p hp
    obtain ⟨q,hq,hqm⟩ := exists_mem_notMem_of_card_lt_card (show B.card<S.card by omega)
    have hpq : rel p q := by by_contra hn; exact hqm (hbp q hq hn)
    have hpne := ne_of_rel p q hpq
    let T := (S.erase p).erase q
    have qt : q ∈ S.erase p := mem_erase.mpr ⟨hpne.symm,hq⟩
    have hTS : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    obtain ⟨g,hin,hm,hg⟩ := ih T (by dsimp [T]; rw [card_erase_of_mem qt,card_erase_of_mem hp]; omega)
      (fun i hi => by obtain ⟨Z,hz,hu⟩ := hbad i (hTS hi); exact ⟨Z,hz,fun j hj => hu j (hTS hj)⟩)
    let add : Fin (k+1)×Bool → R := fun x => Fin.cases (fun b => cond b p q) (fun j b => g (j,b)) x.1 x.2
    have np (x) : g x ≠ p := (mem_erase.mp (mem_erase.mp (hm x)).2).1
    have nq (x) : g x ≠ q := (mem_erase.mp (hm x)).1
    refine ⟨add,?_,?_,?_⟩
    · rintro ⟨i,b⟩ ⟨j,c⟩ he
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => cases b <;> cases c <;> simp_all [add]
        | succ j => cases b <;> simp [add] at he <;> exact (by first | exact np _ he.symm | exact nq _ he.symm : False).elim
      | succ i =>
        induction j using Fin.cases with
        | zero => cases c <;> simp [add] at he <;> exact (by first | exact np _ he | exact nq _ he : False).elim
        | succ j =>
          have hj := hin (show g (i,b) = g (j,c) from he)
          cases hj; rfl
    · rintro ⟨i,b⟩; induction i using Fin.cases with
      | zero => cases b <;> simp [add,hp,hq]
      | succ i => exact hTS (hm _)
    · intro j; induction j using Fin.cases with
      | zero => exact hpq
      | succ j => exact hg j

/-- Rank lower bound for the original unreplicated matrix. Rows have at
most `q` supported sites, and distinct sites share at most `K` rows.
A pool may include zero entries; the last hypothesis bounds the number of
partners with vanishing oriented `2 × 2` minor at each local row.
No uniform lower bound on the nonzero minors is needed. -/
theorem design_rank {R I : Type*} [Fintype I] (M : Matrix R (I × Bool) ℝ)
    (pool : I → Finset R) (q K m k : ℕ) (hk : 0<k)
    (nz : ∀ e i, M e (i,false) ≠ 0 ∨ M e (i,true) ≠ 0 → e ∈ pool i)
    (row_cap : ∀ e, ∃ O : Finset I, O.card ≤ q ∧ ∀ i, e ∈ pool i → i ∈ O)
    (pair_cap : ∀ i j, i≠j → ∃ T : Finset R, T.card ≤ K ∧ ∀ e ∈ pool i, e ∈ pool j → e ∈ T)
    (density : ∀ i, 2*k + m ≤ (pool i).card)
    (nonparallel : ∀ i, ∀ e ∈ pool i, ∃ S : Finset R, S.card ≤ m ∧ ∀ f ∈ pool i,
      M e (i,false)*M f (i,true) - M f (i,false)*M e (i,true) = 0 → f ∈ S) :
    2*(Fintype.card I:ℝ) ≤ M.rank + 8*(q*K)*Fintype.card I/k := by
  classical
  have h (i : I) := disjoint_pairs (fun e f => M e (i,false)*M f (i,true) - M f (i,false)*M e (i,true) ≠ 0)
    (fun e f he hef => he (by rw [hef,sub_self])) m k (pool i) (density i)
    (fun e he => by simpa only [not_not] using nonparallel i e he)
  choose g hg hpool hdet using h
  let φ : Row I (Fin k) → R := fun x => g x.1 x.2
  let F : Family I (Fin k) := {
    a := fun i e => M (φ e) (i,false)
    b := fun i e => M (φ e) (i,true)
    independent := hdet }
  have hf (i : I) {e : Row I (Fin k)} (he : F.active i e) : φ e ∈ pool i := nz _ _ he
  have hmult (e : R) : (univ.filter (fun x => φ x=e)).card ≤ q := by
    obtain ⟨O,hO,hO'⟩ := row_cap e
    apply le_trans (card_le_card_of_injOn Prod.fst (t:=O) ?_ ?_) hO
    · rintro ⟨i,j,b⟩ hx; apply hO'
      rw [← (mem_filter.mp hx).2]; exact hpool _ _
    · rintro ⟨i,w⟩ hi ⟨j,z⟩ hj (hij:i=j); subst j
      exact Prod.ext rfl (hg i (((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm))
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hh := F.rank_bound (q*K) (by
    intro i j hij
    obtain ⟨T,hcard,ht⟩ := pair_cap i j hij
    refine ⟨univ.filter (fun x => φ x ∈ T),?_,fun e he he' => mem_filter.mpr ⟨mem_univ _,ht _ (hf i he) (hf j he')⟩⟩
    rw [← sum_card_fiberwise_eq_card_filter]
    exact (sum_le_sum (fun u _ => hmult u)).trans (by simpa [mul_comm] using Nat.mul_le_mul_right q hcard))
  have hR : F.raw.rank ≤ M.rank := by
    calc
      _ = (M.submatrix φ id).rank := by congr 1; ext e u; rcases u with ⟨i,(_|_)⟩ <;> rfl
      _ ≤ _ := Matrix.rank_submatrix_le ..
  rw [Fintype.card_fin] at hh
  push_cast at hh
  linarith [show (F.raw.rank:ℝ) ≤ M.rank by exact_mod_cast hR]

end Erdos104.BlockDesign
