import Submission.DiameterSpecialize

/-! # Separated Taylor copies at a shared coordinate

A formal shift in degree one at one endpoint, and in degree two at the other,
keeps every mobile new coordinate of one role from colliding with the mate's
corresponding coordinate. Two left shifts and three right shifts cannot all
have split distance four. -/

noncomputable section
namespace Erdos104.DiagonalCopies

open Erdos104.DiameterAffine Erdos104.SquareTaylor Erdos104.DiameterSpecialize
open PowerSeries IntermediateField
open scoped PowerSeries TensorProduct IntermediateField
universe u
variable {k : Type u} [Field k]

/-- Two distinct split circles of the same nonzero squared radius do not share three points. -/
theorem no_boxes {F : Type*} [Field F] {r : F} (hr : r ≠ 0) {a b c d : F}
    (hab : a ≠ c ∨ b ≠ d) (p q : Fin 3 → F) (hpq : Function.Injective fun i => (p i,q i))
    (h : ∀ i, (a-p i)*(b-q i) = r) (g : ∀ i, (c-p i)*(d-q i) = r) : False := by
  have hp (i) : a - p i ≠ 0 := left_ne_zero_of_mul ((h i).trans_ne hr)
  have hq (i) : b - q i ≠ 0 := right_ne_zero_of_mul ((h i).trans_ne hr)
  have hb : d-b ≠ 0 := by
    intro he
    obtain rfl := sub_eq_zero.mp he
    obtain rfl := (mul_left_inj' (hq 0)).mp ((h 0).trans (g 0).symm) |> sub_left_inj.mp
    simp at hab
  have pinj : Function.Injective p := by
    intro i j hh
    have hd := (h i).trans (h j).symm
    rw [hh, mul_right_inj' (hp j), sub_right_inj] at hd
    exact hpq (Prod.ext hh hd)
  have eqn (i) : (c-p i)*((d-b)*(a-p i)+r) - r*(a-p i) = 0 := by
    linear_combination (a-p i) * (g i) - (c-p i) * (h i)
  have add (i j : Fin 3) (hne : i ≠ j) : p i + p j - a - c = 0 := by
    apply (mul_eq_zero.mp (show (p i-p j)*(d-b)*(p i+p j-a-c)=0 by
      linear_combination eqn i - eqn j)).resolve_left
    exact mul_ne_zero (sub_ne_zero.mpr (pinj.ne hne)) hb
  have h12 : p 1 = p 2 := by linear_combination add 0 1 (by decide) - add 0 2 (by decide)
  exact (by decide : (1 : Fin 3) ≠ 2) (pinj h12)

private theorem active_derivation [CharZero k] {E : Type u} [Field E] [Algebra k E]
    {x X Y : E} (hx : Transcendental k x) (hi : AlgebraicIndependent k ![X,Y]) :
    ∃ D : Derivation k E E, D x = 0 ∧ (D X ≠ 0 ∨ D Y ≠ 0) ∧
      (D X = 0 → Univariate k x X) ∧ (D Y = 0 → Univariate k x Y) := by
  have move (z : E) (hn : ¬ Univariate k x z) : ∃ D : Derivation k E E, D x = 0 ∧ D z = 1 := by
    obtain ⟨D,hD⟩ := exists_derivation ((pair_iff hx).mpr hn) ![0,1]
    exact ⟨D,hD 0,hD 1⟩
  by_cases hX : Univariate k x X
  · have hY : ¬ Univariate k x Y := by
      intro hY
      obtain ⟨D,hD⟩ := exists_derivation hi ![1,0]
      obtain ⟨T,hT⟩ := exists_derivation hi ![0,1]
      obtain ⟨m,_,hm⟩ := exists_slope hX
      obtain ⟨n,_,hn⟩ := exists_slope hY
      have h0 : n ≠ 0 := by intro he; simpa [he,show T Y = 1 from hT 1] using hn T
      have h1 : D x = 0 := (mul_eq_zero.mp ((hn D).symm.trans (hD 1))).resolve_left h0
      simpa [h1,show D X = 1 from hD 0] using hm D
    obtain ⟨D,hd,hm⟩ := move _ hY
    exact ⟨D,hd,Or.inr (hm.trans_ne one_ne_zero),fun _ => hX,fun hh => False.elim (one_ne_zero (hm.symm.trans hh))⟩
  obtain ⟨D,hd,hm⟩ := move _ hX
  by_cases hy : D Y = 0
  · by_cases hY : Univariate k x Y
    · exact ⟨D,hd,Or.inl (hm.trans_ne one_ne_zero),fun hh => False.elim (one_ne_zero (hm.symm.trans hh)),fun _ => hY⟩
    obtain ⟨T,td,tm⟩ := move _ hY
    by_cases tx : T X = 0
    · refine ⟨D+T,by simp [hd,td],Or.inl (by simp [hm,tx]),?_,?_⟩ <;> simp [hm,tx,hy,tm]
    · exact ⟨T,td,Or.inl tx,fun hh => (tx hh).elim,fun hh => False.elim (one_ne_zero (tm.symm.trans hh))⟩
  · exact ⟨D,hd,Or.inr hy,fun hh => False.elim (one_ne_zero (hm.symm.trans hh)),fun hh => (hy hh).elim⟩

private theorem shared_embedding {E L : Type u} [Field E] [Field L] [Algebra k E] [Algebra k L]
    {x : E} {u : L} (hx : Transcendental k x) (hu : Transcendental k u) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (e : E →ₐ[k] K) (l : L →ₐ[k] K), e x = l u := by
  let j := k⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  let q := k⟮u⟯.val.comp (RatFunc.algEquivOfTranscendental u hu).toAlgHom
  obtain ⟨K,hK,ha,e,l,he⟩ := amalgamate j q
  refine ⟨K,hK,ha,e,l,?_⟩
  have hh : j RatFunc.X = x := RatFunc.algEquivOfTranscendental_X x hx
  have hg : q RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u hu
  simpa only [hh,hg] using he RatFunc.X

section Jets
variable [CharZero k] {E L K : Type u} [Field E] [Field L] [Field K] [Algebra k E] [Algebra k L]
  [Algebra k K] (e : E →ₐ[k] K) (l : L →ₐ[k] K) (D : Derivation k E E) (T : Derivation k L L)

private abbrev seriesFraction (K : Type*) [Field K] := FractionRing K⟦X⟧
private abbrev jt (m : ℕ) : E →ₐ[k] K⟦X⟧ := taylorAlgHom e (m • D)
private abbrev jt2 (n : ℕ) : L →ₐ[k] K⟦X⟧ := ((expand (R := K) 2 (by decide)).restrictScalars k).comp
  (taylorAlgHom l (n • T))
private abbrev left (m : ℕ) : E →ₐ[k] seriesFraction K :=
  (IsScalarTower.toAlgHom k K⟦X⟧ (seriesFraction K)).comp (jt e D m)
private abbrev right (n : ℕ) : L →ₐ[k] seriesFraction K :=
  (IsScalarTower.toAlgHom k K⟦X⟧ (seriesFraction K)).comp (jt2 l T n)

private lemma c1 (m : ℕ) (z : E) : coeff 1 (jt e D m z) = m * e (D z) := by
  simp [jt, nsmul_eq_mul]
private lemma c2 (n : ℕ) (z : L) : coeff 2 (jt2 l T n z) = n * l (T z) := by
  change coeff (2*1) (expand 2 (by decide) _) = _
  rw [coeff_expand_mul]; simp [nsmul_eq_mul]
private lemma c1r (n : ℕ) (z : L) : coeff 1 (jt2 l T n z) = 0 :=
  coeff_expand_of_not_dvd 2 (by decide) _ (by decide)

private lemma split_ne {z : E} {w : L} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : D z ≠ 0 ∨ T w ≠ 0) : left e D m z ≠ right l T n w := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  intro he
  have eqn : jt e D m z = jt2 l T n w := IsFractionRing.injective K⟦X⟧ (seriesFraction K) he
  have hh := congrArg (coeff 1) eqn
  rw [c1, c1r, mul_eq_zero] at hh
  have hz : D z = 0 := (map_eq_zero_iff e e.injective).mp (hh.resolve_left (Nat.cast_ne_zero.mpr hm))
  rcases h with h | h
  · exact h hz
  have hz' : (m • D) z = 0 := by simp [hz]
  have he₂ := congrArg (coeff 2) eqn
  rw [c2, jt, taylorAlgHom_of_deriv_zero e _ hz', coeff_C_of_ne_zero (by decide)] at he₂
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn : (n:K) ≠ 0) ((map_ne_zero l).mpr h)) he₂.symm

private lemma left_pair_inj {z w : E} (h : D z ≠ 0 ∨ D w ≠ 0) :
    Function.Injective fun m : ℕ => (left e D m z, left e D m w) := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  have H (a : E) (ha : D a ≠ 0) : Function.Injective fun m : ℕ => left e D m a := by
    intro m n hh
    have eqn : jt e D m a = jt e D n a := IsFractionRing.injective K⟦X⟧ (seriesFraction K) hh
    have hd := congrArg (coeff 1) eqn
    simp only [c1, mul_left_inj' ((map_ne_zero e).mpr ha), Nat.cast_inj] at hd
    exact hd
  exact fun _ _ he => h.elim (fun h => H z h (congrArg Prod.fst he)) (fun h => H w h (congrArg Prod.snd he))

private lemma right_pair_inj {z w : L} (h : T z ≠ 0 ∨ T w ≠ 0) :
    Function.Injective fun m : ℕ => (right l T m z, right l T m w) := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  have H (a : L) (ha : T a ≠ 0) : Function.Injective fun m : ℕ => right l T m a := by
    intro m n hh
    have eqn : jt2 l T m a = jt2 l T n a := IsFractionRing.injective K⟦X⟧ (seriesFraction K) hh
    have hd := congrArg (coeff 2) eqn
    simp only [c2, mul_left_inj' ((map_ne_zero l).mpr ha), Nat.cast_inj] at hd
    exact hd
  exact fun _ _ he => h.elim (fun h => H z h (congrArg Prod.fst he)) (fun h => H w h (congrArg Prod.snd he))

private lemma same_old {x : E} {u : L} (h : e x = l u) (hd : D x = 0) (ht : T u = 0) (m n : ℕ) :
    left e D m x = right l T n u := by
  apply congrArg (algebraMap K⟦X⟧ (seriesFraction K))
  change taylorAlgHom e (m • D) x = expand 2 (by decide) (taylorAlgHom l (n • T) u)
  rw [taylorAlgHom_of_deriv_zero e _ (by simp [hd]), taylorAlgHom_of_deriv_zero l _ (by simp [ht]),
    expand_C, h]
end Jets

/-- At an old split coordinate collision, at least one *paired* fresh coordinate is
algebraic over the old input on both endpoint fields. -/
theorem diagonal_choice [CharZero k] {E L : Type u} [Field E] [Field L] [Algebra k E] [Algebra k L]
    {x X Y : E} {u U V : L} (hx : Transcendental k x) (hu : Transcendental k u)
    (hi : AlgebraicIndependent k ![X,Y]) (hj : AlgebraicIndependent k ![U,V])
    (test : ∀ (K : Type u) [Field K] [Algebra k K] (e : E →ₐ[k] K) (l : L →ₐ[k] K),
      e x = l u → disc (splitD (e X) (e Y) (l U) (l V)) = 0) :
    (Univariate k x X ∧ Univariate k u U) ∨ (Univariate k x Y ∧ Univariate k u V) := by
  by_contra hn
  obtain ⟨K,hK,haK,e,l,he⟩ := shared_embedding hx hu
  obtain ⟨D,hd,hm,hp,hq⟩ := active_derivation hx hi
  obtain ⟨T,ht,hn',htp,htq⟩ := active_derivation hu hj
  have hX : D X ≠ 0 ∨ T U ≠ 0 := not_and_or.mp fun h => hn (.inl ⟨hp h.1,htp h.2⟩)
  have hY : D Y ≠ 0 ∨ T V ≠ 0 := not_and_or.mp fun h => hn (.inr ⟨hq h.1,htq h.2⟩)
  have H (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
      splitD (left e D m X) (left e D m Y) (right l T n U) (right l T n V) = 4 := by
    have H := disc_splitD_eq_zero_iff.mp (test (seriesFraction K) (left e D m) (right l T n)
      (same_old e l D T he hd ht m n))
    exact (H.resolve_left (split_ne e l D T hm hn hX)).resolve_left (split_ne e l D T hm hn hY)
  have hnL : left e D 1 X ≠ left e D 2 X ∨ left e D 1 Y ≠ left e D 2 Y := by
    exact not_and_or.mp fun h => (by decide : (1:ℕ) ≠ 2) (left_pair_inj e D hm (Prod.ext h.1 h.2))
  let : CharZero (seriesFraction K) := Algebra.charZero_of_charZero k _
  apply no_boxes (r := (4:seriesFraction K)) (by norm_num) hnL
    (fun j => right l T (j.val+1) U) (fun j => right l T (j.val+1) V)
  · intro i j h
    exact Fin.ext (Nat.add_right_cancel ((right_pair_inj l T hn') h))
  · intro i; exact H 1 (i.val+1) (by decide) (Nat.succ_ne_zero _)
  · intro i; exact H 2 (i.val+1) (by decide) (Nat.succ_ne_zero _)

end Erdos104.DiagonalCopies
