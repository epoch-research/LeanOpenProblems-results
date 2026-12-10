import FormalConjecturesUtil

/-! # Affine carriers invariant by different point reflections

In split planar coordinates `(z,w)`, applying two point reflections translates by
the difference of the two reflection sums. An irreducible algebraic carrier through
a point then contains the whole translation line and must equal it. For points on
the real form, the reciprocal correction to a line has bounded intersection.
-/

namespace Erdos104.ReflectedCarriers
open Polynomial
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K]

/-- Invariance under the point reflection with coordinate sum `(az,aw)`. -/
def Reflects (P : K[X][Y]) (az aw : K) : Prop :=
  ∀ z w : K, P.evalEval z w = 0 → P.evalEval (az-z) (aw-w) = 0

/-- Restrict a carrier to an affine line through one of its points. -/
theorem line_of_translates [CharZero K] (P : K[X][Y]) (hP : Irreducible P)
    (a b v s : K) (hv : v ≠ 0)
    (ht : ∀ n : ℕ, P.evalEval (a+n*v) (b+n*s) = 0) :
    ∀ z w, P.evalEval z w = 0 ↔ w = b + s/v*(z-a) := by
  let L : K[X] := C b + C (s/v) * (X - C a)
  have hL (z : K) : L.eval z = b + s/v*(z-a) := by simp [L]
  have hf (n : ℕ) : L.eval (a+n*v) = b+n*s := by
    rw [hL]; field_simp; ring
  have hi : Function.Injective (fun n : ℕ => a+n*v) := by
    intro n m h
    have hh : (n:K)*v = (m:K)*v := add_left_cancel h
    exact Nat.cast_injective (mul_right_cancel₀ hv hh)
  have hres : P.eval L = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    change (P.eval L).eval (a+n*v) = 0
    rw [show (P.eval L).eval (a+n*v) = P.evalEval (a+n*v) (L.eval (a+n*v)) by
      exact (eval₂_at_apply (p := P) (evalRingHom _) L).symm.trans
        (congrFun (eval₂_evalRingHom _) (L.eval (a+n*v)) |> fun h => congrFun h P)]
    rw [hf,ht]
  have hd : (Y - C L) ∣ P := dvd_iff_isRoot.mpr hres
  have hdas := (irreducible_X_sub_C L).associated_of_dvd hP hd
  intro z w
  have h₁ := evalEval_dvd z w hdas.dvd
  have h₂ := evalEval_dvd z w hdas.symm.dvd
  simp only [evalEval_sub, evalEval_X, evalEval_C,hL] at h₁ h₂
  constructor
  · intro he
    rw [he,zero_dvd_iff] at h₂
    exact sub_eq_zero.mp h₂
  · intro he
    rw [he,sub_self,zero_dvd_iff] at h₁
    simpa [he] using h₁

/-- Two genuine distinct point-reflection symmetries suffice; no bounded-degree or
smoothness hypotheses on the irreducible polynomial are needed. -/
theorem line_of_reflections [CharZero K] {P : K[X][Y]} (hP : Irreducible P) {a b : K}
    (hp : P.evalEval a b = 0) {s t s' t' : K} (h : s ≠ s')
    (h₁ : Reflects P s t) (h₂ : Reflects P s' t') :
    ∀ z w, P.evalEval z w = 0 ↔ w = b + (t'-t)/(s'-s)*(z-a) := by
  apply line_of_translates P hP a b _ _ (sub_ne_zero.mpr h.symm)
  intro n
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    have hstep := h₂ _ _ (h₁ _ _ ih)
    push_cast
    convert hstep using 2 <;> ring

/-- A quadratic anti-rational fixed-point test, in cleared form. The constant
coefficient of the degree-four eliminant is `-(σ B) * c^2`, never zero. -/
theorem anti_reciprocal_card (σ : K ≃+* K) (hσ : Function.Involutive σ) (S : Finset K)
    {A B c : K} (hB : B ≠ 0) (hc : c ≠ 0)
    (h : ∀ u ∈ S, u*σ u = A*u+B*u^2+c) : S.card ≤ 4 := by
  let Q : K[X] := C A*X+C B*X^2+C c
  let P : K[X] := X^2*Q - C (σ A)*X*Q - C (σ B)*Q^2 - C (σ c)*X^2
  have hp : P ≠ 0 := by
    intro hP
    have h0 := congrArg (eval 0) hP
    simp [P,Q,hB,hc] at h0
  have hdeg : P.natDegree ≤ 4 := by unfold P Q; compute_degree
  apply (card_le_degree_of_subset_roots (p := P) ?_).trans hdeg
  intro u hu
  rw [mem_roots hp]
  have h0 := h u hu
  have h1 : σ u*u=σ A*σ u + σ B*(σ u)^2+σ c := by
    simpa only [map_mul,map_add,map_pow,hσ u] using congrArg σ h0
  change P.eval u = 0
  simp only [P,Q,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,← h0]
  linear_combination u^2 * h1

/-- The three possible partners of the coordinate of a simple discriminant zero. -/
inductive Partner where
  | actual | reflected | corrected

def mate (σ : K ≃+* K) (h v c : K) (k : Partner) (z : K) : K :=
  match k with
  | .actual => σ z
  | .reflected => h-σ z
  | .corrected => h-σ z+c/(z-v)

private theorem corrected_card (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (S : Finset K) {L J h v c : K} (hL : L ≠ 0) (hc : c ≠ 0) (hv : v ∉ S)
    (hf : ∀ z ∈ S, mate σ h v c .corrected z = L*z+J) : S.card ≤ 4 := by
  classical
  let T := S.image (· - v)
  have hT : T.card = S.card := Finset.card_image_of_injective _ (fun x y (h : x-v=y-v) => sub_left_inj.mp h)
  rw [← hT]
  apply anti_reciprocal_card σ hσ T (A := h-J-L*v-σ v) (B := -L) (c := c) (neg_ne_zero.mpr hL) hc
  intro u hu
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  rw [map_sub]
  have h0 := hf z hz
  change h-σ z+c/(z-v)=L*z+J at h0
  have h1 : z-v ≠ 0 := sub_ne_zero.mpr (fun he => hv (he ▸ hz))
  field_simp [h1] at h0
  linear_combination -h0

theorem carrier_types (σ : K ≃+* K) (hσ : Function.Involutive σ) (B₀ C₀ : Finset K)
    {L J h v c : K} (hL : L ≠ 0) (hc : c ≠ 0) (k₁ k₂ : Partner) (hv₁ : v ∉ B₀) (hv₂ : v ∉ C₀)
    (hb : ∀ z ∈ B₀, mate σ h v c k₁ z = L*z+J) (hd : ∀ z ∈ C₀, mate σ h v c k₂ z = L*z+J) :
    B₀.card ≤ 4 ∨ C₀.card ≤ 4 ∨
      (∀ z ∈ B₀, σ z = L*z+J) ∨ (∀ z ∈ C₀, σ z = L*z+J) ∨
      ((∀ z ∈ B₀, σ z = -L*z+(h-J)) ∧ (∀ z ∈ C₀, σ z = -L*z+(h-J))) := by
  cases k₁ with
  | actual => exact Or.inr (Or.inr (Or.inl hb))
  | corrected => exact Or.inl (corrected_card σ hσ B₀ hL hc hv₁ hb)
  | reflected =>
    cases k₂ with
    | actual => exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
    | corrected => exact Or.inr (Or.inl (corrected_card σ hσ C₀ hL hc hv₂ hd))
    | reflected =>
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_,?_⟩)))
      · intro z hz
        have hh := hb z hz
        dsimp [mate] at hh
        linear_combination -hh
      · intro z hz
        have hh := hd z hz
        dsimp [mate] at hh
        linear_combination -hh

section Real
open scoped ComplexConjugate

/-- The real form `w = conj z` of any nonconstant affine graph `w = l*z+j` is
collinear, including the empty/singleton cases. -/
theorem collinear_graph (S : Set ℂ) {l j : ℂ} (hl : l ≠ 0)
    (hg : ∀ z ∈ S, conj z = l*z+j) : Collinear ℝ S := by
  rcases S.eq_empty_or_nonempty with he|⟨a,ha⟩
  · subst S; exact collinear_empty ..
  by_cases hx : ∃ b ∈ S, b ≠ a
  · obtain ⟨b,hb,hba⟩ := hx
    apply (collinear_iff_of_mem ha).mpr
    refine ⟨b-a,fun z hz => ?_⟩
    have hdiff (p : ℂ) (hp : p ∈ S) : conj (p-a) = l*(p-a) := by
      rw [map_sub,hg p hp,hg a ha]; ring
    have hr : conj ((z-a)/(b-a)) = (z-a)/(b-a) := by
      rw [map_div₀,hdiff z hz,hdiff b hb]
      field_simp
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hr
    refine ⟨r,?_⟩
    change z = r • (b-a) + a
    rw [Complex.real_smul,← hr,div_mul_cancel₀ _ (sub_ne_zero.mpr hba),sub_add_cancel]
  · apply (collinear_singleton ℝ a).subset
    intro z hz
    exact Set.mem_singleton_iff.mpr (by by_contra h; exact hx ⟨z,hz,h⟩)

/-- Moving-midpoint alternative for three real site roles. If the same irreducible
carrier has the two different reflection symmetries and captures the indicated partner
of every site, either one nonstatic role has at most four sites, or two entire roles
are on one real affine line. -/
theorem two_roles_on_line {P : ℂ[X][Y]} (hP : Irreducible P) {a b : ℂ}
    (hp : P.evalEval a b = 0) {s t s' t' : ℂ} (hs : s ≠ s') (ht : t ≠ t')
    (h₁ : Reflects P s t) (h₂ : Reflects P s' t') (A₀ B₀ C₀ : Finset ℂ)
    {h v c : ℂ} (hc : c ≠ 0) (k₁ k₂ : Partner) (hv₁ : v ∉ B₀) (hv₂ : v ∉ C₀)
    (ha : ∀ z ∈ A₀, P.evalEval z (conj z) = 0)
    (hb : ∀ z ∈ B₀, P.evalEval z (mate (starRingAut : RingAut ℂ) h v c k₁ z) = 0)
    (hd : ∀ z ∈ C₀, P.evalEval z (mate (starRingAut : RingAut ℂ) h v c k₂ z) = 0) :
    B₀.card ≤ 4 ∨ C₀.card ≤ 4 ∨ Collinear ℝ (↑A₀ ∪ ↑B₀ : Set ℂ) ∨
      Collinear ℝ (↑A₀ ∪ ↑C₀ : Set ℂ) ∨ Collinear ℝ (↑B₀ ∪ ↑C₀ : Set ℂ) := by
  let l := (t'-t)/(s'-s)
  let j := b-l*a
  have hl : l ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht.symm) (sub_ne_zero.mpr hs.symm)
  have on (z w : ℂ) (hh : P.evalEval z w = 0) : w = l*z+j := by
    have hg := (line_of_reflections hP hp hs h₁ h₂ z w).mp hh
    dsimp [l,j]; linear_combination hg
  obtain hb4|hc4|hab|hac|⟨hb',hc'⟩ := carrier_types (starRingAut : RingAut ℂ)
    star_involutive B₀ C₀ hl hc k₁ k₂ hv₁ hv₂ (fun z hz => on z _ (hb _ hz)) (fun z hz => on z _ (hd _ hz))
  · exact Or.inl hb4
  · exact Or.inr (Or.inl hc4)
  · refine Or.inr (Or.inr (Or.inl (collinear_graph (j := j) _ hl fun z hz => ?_)))
    exact hz.elim (fun hA => on _ _ (ha z hA)) (hab z)
  · refine Or.inr (Or.inr (Or.inr (Or.inl (collinear_graph (j := j) _ hl fun z hz => ?_))))
    exact hz.elim (fun hA => on _ _ (ha z hA)) (hac z)
  · refine Or.inr (Or.inr (Or.inr (Or.inr (collinear_graph (j := h-j) _ (neg_ne_zero.mpr hl) fun z hz => ?_))))
    exact hz.elim (hb' z) (hc' z)

end Real
end Erdos104.ReflectedCarriers
