import Submission.ProductExtraction

/-!
# Transfer of bounded-degree curve tests to a scalar ultrapower

The scalars are germs, but labels are in the *full dependent product* of the finite
label sets. `liftFiniteTests` provides precisely the avoidance hypothesis of
`ProductExtraction.exists_plane_generic`. Coordinate projections need not be injective.
-/

namespace Erdos104.CurveCoverLimit

open Filter

variable {δ A β σ τ k : Type*}

/-- The characteristic does not change on passing to germs at a nontrivial filter. -/
instance charZero_germ {R : Type*} [AddMonoidWithOne R] [CharZero R] (v : Filter δ) [v.NeBot] :
    CharZero (Germ v R) where
  cast_injective _ _ h := Nat.cast_injective (R := R) (Germ.const_inj.mp h)

variable [Field k]

/-- A representative of a nonzero scalar germ is nonzero on an ultrafilter-large set. -/
lemma germ_ne_zero_iff (U : Ultrafilter δ) (x : δ → k) :
    Germ.ofFun (l := (U : Filter δ)) x ≠ 0 ↔ ∀ᶠ n in U, x n ≠ 0 :=
  (not_congr Germ.coe_eq).trans Ultrafilter.eventually_not.symm

/-- Algebraic closure of an ultrapower of an arbitrary algebraically closed field.
Lift the finitely many coefficients to scalar functions. A positive-degree coefficient
stays nonzero on a large set, where the specializations have roots. -/
instance isAlgClosed_germ (U : Ultrafilter δ) [IsAlgClosed k] :
    IsAlgClosed (Germ (U : Filter δ) k) := by
  classical
  let π := Germ.coeRingHom (R := k) (U : Filter δ)
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  let d := p.natDegree
  have hd : 0 < d := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hp)
  have hc : p.coeff d ≠ 0 := Polynomial.coeff_natDegree.trans_ne
    (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero)
  obtain ⟨P, hP⟩ := Polynomial.map_surjective π (fun x => Quotient.exists_rep x) p
  rw [← hP, Polynomial.coeff_map] at hc
  have hn := (germ_ne_zero_iff U (P.coeff d)).mp hc
  let e n := Pi.evalRingHom (fun _ : δ => k) n
  let x n := Classical.epsilon fun a => (P.map (e n)).eval a = 0
  have hx : ∀ᶠ n in U, (P.eval x) n = 0 := by
    filter_upwards [hn] with n hne
    have hc' : (P.map (e n)).coeff d ≠ 0 := by rw [Polynomial.coeff_map]; exact hne
    have hdeg := Polynomial.natDegree_pos_iff_degree_pos.mp
      (hd.trans_le (Polynomial.le_natDegree_of_ne_zero hc'))
    have hz : (P.map (e n)).eval (e n x) = 0 :=
      Classical.epsilon_spec (IsAlgClosed.exists_root _ hdeg.ne')
    exact (Polynomial.eval_map_apply (e n) x).symm.trans hz
  refine ⟨π x, ?_⟩
  rw [← hP, Polynomial.eval_map_apply]
  exact Germ.coe_eq.mpr hx

section Coefficients

variable {R : Type*} [CommSemiring R]

/-- Specialize each coefficient function of a polynomial at the same index. -/
noncomputable abbrev specialize (Q : MvPolynomial β (δ → R)) (n : δ) : MvPolynomial β R :=
  MvPolynomial.map (Pi.evalRingHom (fun _ : δ => R) n) Q

lemma totalDegree_specialize_le (Q : MvPolynomial β (δ → R)) (n : δ) :
    (specialize Q n).totalDegree ≤ Q.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset _ Q)

/-- Both taking the quotient to germs and specializing at an index commute with
polynomial evaluation. The variable values may be *arbitrary functions*. -/
lemma eval_map_germ (v : Filter δ) (Q : MvPolynomial β (δ → R)) (x : β → δ → R) :
    MvPolynomial.eval (fun j => Germ.ofFun (x j)) (MvPolynomial.map (Germ.coeRingHom v) Q) =
      Germ.ofFun (fun n => MvPolynomial.eval (fun j => x j n) (specialize Q n)) := by
  calc _ = (Germ.coeRingHom v) (MvPolynomial.eval x Q) :=
          (MvPolynomial.map_eval _ x Q).symm
       _ = _ := congrArg Germ.ofFun (funext fun n =>
          MvPolynomial.map_eval (Pi.evalRingHom (fun _ : δ => R) n) x Q)

/-- A single test over the scalar ultrapower has a family of uniformly bounded-degree
representatives. It is a nonzero polynomial at almost every index, and evaluates
correctly at every tuple of representative functions. -/
theorem lift_nonzero_test (U : Ultrafilter δ) (p : MvPolynomial β (Germ (U : Filter δ) k))
    (hp : p ≠ 0) :
    ∃ (q : δ → MvPolynomial β k) (D : ℕ), (∀ n, (q n).totalDegree ≤ D) ∧
      (∀ᶠ n in U, q n ≠ 0) ∧ ∀ x : β → δ → k,
        MvPolynomial.eval (fun j => Germ.ofFun (x j)) p =
          Germ.ofFun (fun n => MvPolynomial.eval (fun j => x j n) (q n)) := by
  let π := Germ.coeRingHom (R := k) (U : Filter δ)
  obtain ⟨Q, rfl⟩ := MvPolynomial.map_surjective π (fun a => Quotient.exists_rep a) p
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp
  rw [MvPolynomial.coeff_map] at hm
  refine ⟨specialize Q, Q.totalDegree, totalDegree_specialize_le Q, ?_, eval_map_germ _ Q⟩
  filter_upwards [(germ_ne_zero_iff U (MvPolynomial.coeff m Q)).mp hm] with n hn
  intro he
  apply hn
  simpa only [specialize, MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Pi.evalRingHom_apply] using
    congrArg (MvPolynomial.coeff m) he

end Coefficients

/-- Lift coordinates to scalar germs; a label is an actual section of the given
family `J` of label types, not an equivalence class of sections. -/
abbrev starCoords (v : Filter δ) {J : δ → Type*} (x : (n : δ) → σ → J n → k)
    (a : σ) (i : (n : δ) → J n) : Germ v k :=
  Germ.ofFun (fun n => x n a (i n))

section Fixed

attribute [local instance] ProductExtraction.germAlgebra

/-- Constant-coefficient extension of a fixed polynomial, bundled as a ring map.
Using `starPoly` does not require installing the algebra instance at the call site. -/
noncomputable abbrev starPoly (v : Filter δ) :
    MvPolynomial σ k →+* MvPolynomial σ (Germ v k) :=
  MvPolynomial.map (algebraMap k (Germ v k))

/-- For a fixed polynomial the coefficient map is the inclusion of constant germs. -/
lemma eval_star (v : Filter δ) (x : σ → δ → k) (p : MvPolynomial σ k) :
    MvPolynomial.eval (fun a => Germ.ofFun (x a)) (MvPolynomial.map (algebraMap k (Germ v k)) p) =
      Germ.ofFun (fun n => MvPolynomial.eval (fun a => x a n) p) := by
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact ProductExtraction.aeval_germ v x p

variable {I J : δ → Type*}

/-- The two sides of a rectangle can be specialized at independently chosen labels. -/
lemma eval_star_rectangle (v : Filter δ) (x : (n : δ) → σ → I n → k)
    (y : (n : δ) → τ → J n → k) (p : MvPolynomial (σ ⊕ τ) k)
    (i : (n : δ) → I n) (j : (n : δ) → J n) :
    MvPolynomial.eval (Sum.elim (fun a => starCoords v x a i) (fun b => starCoords v y b j))
        (MvPolynomial.map (algebraMap k (Germ v k)) p) =
      Germ.ofFun (fun n => MvPolynomial.eval
        (Sum.elim (fun a => x n a (i n)) (fun b => y n b (j n))) p) := by
  let s (t : σ ⊕ τ) (n : δ) := Sum.elim (fun a => x n a (i n)) (fun b => y n b (j n)) t
  have hs : Sum.elim (fun a => starCoords v x a i) (fun b => starCoords v y b j) =
      fun t => Germ.ofFun (s t) := by funext t; cases t <;> rfl
  rw [hs, eval_star]

/-- Transfer a fixed polynomial equation on complete rectangles to the product labels. -/
theorem star_rectangle_zero (v : Filter δ) (x : (n : δ) → σ → I n → k)
    (y : (n : δ) → τ → J n → k) (p : MvPolynomial (σ ⊕ τ) k)
    (h : ∀ n i j, MvPolynomial.eval (Sum.elim (fun a => x n a i) (fun b => y n b j)) p = 0)
    (i : (n : δ) → I n) (j : (n : δ) → J n) :
    MvPolynomial.eval (Sum.elim (fun a => starCoords v x a i) (fun b => starCoords v y b j))
        (MvPolynomial.map (algebraMap k (Germ v k)) p) = 0 := by
  rw [eval_star_rectangle]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun n => h n (i n) (j n))

/-- Transfer a fixed nonvanishing test that need only hold on matched labels.
No nonvanishing is imposed off the matching. -/
theorem star_matching_ne_zero (U : Ultrafilter δ) (x : (n : δ) → σ → I n → k)
    (y : (n : δ) → τ → I n → k) (p : MvPolynomial (σ ⊕ τ) k)
    (h : ∀ n i, MvPolynomial.eval (Sum.elim (fun a => x n a i) (fun b => y n b i)) p ≠ 0)
    (i : (n : δ) → I n) :
    MvPolynomial.eval (Sum.elim (fun a => starCoords (U : Filter δ) x a i)
        (fun b => starCoords (U : Filter δ) y b i))
        (MvPolynomial.map (algebraMap k (Germ (U : Filter δ) k)) p) ≠ 0 := by
  rw [eval_star_rectangle, germ_ne_zero_iff]
  exact Eventually.of_forall fun n => h n (i n)

end Fixed

section Realization

variable {J₀ T : Type*}

/-- Logical form of failure of a uniform-degree cover at one array. -/
lemma not_cover_iff {D : ℕ} (z : A → β → J₀ → k) :
    (¬ ∃ f : A → MvPolynomial β k, (∀ a, f a ≠ 0 ∧ (f a).totalDegree ≤ D) ∧
      ∀ i, ∃ a, MvPolynomial.eval (fun j => z a j i) (f a) = 0) ↔
    ∀ f : A → MvPolynomial β k, (∀ a, f a ≠ 0 ∧ (f a).totalDegree ≤ D) →
      ∃ i : J₀, ∀ a, MvPolynomial.eval (fun j => z a j i) (f a) ≠ 0 := by
  classical
  constructor
  · intro h f hf
    by_contra! hcover
    exact h ⟨f, hf, hcover⟩
  · intro h ⟨f, hf, hcover⟩
    obtain ⟨i, hi⟩ := h f hf
    obtain ⟨a, ha⟩ := hcover i
    exact hi a ha

/-- Multiply together the tests at each location. Empty locations are assigned `1`.
This only uses the finiteness of the list of tests, not finiteness of the set of
locations or of the variable type. -/
theorem avoid_factors {D : ℕ} (z : A → β → J₀ → k)
    (avoid : ∀ f : A → MvPolynomial β k, (∀ a, f a ≠ 0 ∧ (f a).totalDegree ≤ D) →
      ∃ i : J₀, ∀ a, MvPolynomial.eval (fun j => z a j i) (f a) ≠ 0)
    (s : Finset T) (loc : T → A) (p : T → MvPolynomial β k)
    (hp : ∀ t ∈ s, p t ≠ 0) (hdeg : (∑ t ∈ s, (p t).totalDegree) ≤ D) :
    ∃ i : J₀, ∀ t ∈ s, MvPolynomial.eval (fun j => z (loc t) j i) (p t) ≠ 0 := by
  classical
  let part a := s.filter (fun t => loc t = a)
  let f a := (part a).prod p
  obtain ⟨i, hi⟩ := avoid f fun a => ⟨Finset.prod_ne_zero_iff.mpr
    (fun t ht => hp t (Finset.mem_filter.mp ht).1),
    (MvPolynomial.totalDegree_finsetProd (part a) p).trans
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ s)).trans hdeg)⟩
  refine ⟨i, fun t ht => ?_⟩
  have hi' := hi (loc t)
  change MvPolynomial.eval _ ((part (loc t)).prod p) ≠ 0 at hi'
  rw [map_prod] at hi'
  exact Finset.prod_ne_zero_iff.mp hi' t (Finset.mem_filter.mpr ⟨ht, rfl⟩)

/-- Realize every finite set of tests over the scalar ultrapower on one *matching*
label section. The hypotheses ask for bounded-degree avoidance at almost every
index for each fixed bound. `hJ` supplies harmless labels at exceptional indices. -/
theorem starRealize (U : Ultrafilter δ) {J : δ → Type*} (z : (n : δ) → A → β → J n → k)
    (hJ : ∀ n, Nonempty (J n))
    (avoid : ∀ D : ℕ, ∀ᶠ n in U, ∀ f : A → MvPolynomial β k,
      (∀ a, f a ≠ 0 ∧ (f a).totalDegree ≤ D) →
        ∃ i : J n, ∀ a, MvPolynomial.eval (fun j => z n a j i) (f a) ≠ 0)
    (s : Finset (A × {p : MvPolynomial β (Germ (U : Filter δ) k) // p ≠ 0})) :
    ∃ i : (n : δ) → J n, ∀ t ∈ s,
      MvPolynomial.eval (fun j => starCoords (U : Filter δ) (fun n => z n t.1) j i) t.2.val ≠ 0 := by
  classical
  let T := A × {p : MvPolynomial β (Germ (U : Filter δ) k) // p ≠ 0}
  choose q D hdeg hn hev using fun t : T => lift_nonzero_test U t.2.val t.2.property
  have hgood : ∀ᶠ n in U, ∀ t ∈ s, q t n ≠ 0 := (eventually_all_finset s).mpr fun t _ => hn t
  have hex : ∀ᶠ n in U, ∃ i : J n, ∀ t ∈ s,
      MvPolynomial.eval (fun j => z n t.1 j i) (q t n) ≠ 0 := by
    filter_upwards [hgood, avoid (∑ t ∈ s, D t)] with n hn' hav
    exact avoid_factors (z n) hav s Prod.fst (fun t => q t n) hn'
      (Finset.sum_le_sum fun t _ => hdeg t n)
  let (n : δ) : Nonempty (J n) := hJ n
  let i (n : δ) := Classical.epsilon fun i : J n =>
    ∀ t ∈ s, MvPolynomial.eval (fun j => z n t.1 j i) (q t n) ≠ 0
  have hi : ∀ᶠ n in U, ∀ t ∈ s,
      MvPolynomial.eval (fun j => z n t.1 j (i n)) (q t n) ≠ 0 :=
    hex.mono (fun _ hn' => Classical.epsilon_spec hn')
  refine ⟨i, fun t ht => ?_⟩
  change MvPolynomial.eval (fun j => Germ.ofFun (fun n => z n t.1 j (i n))) t.2.val ≠ 0
  rw [hev t (fun j n => z n t.1 j (i n)), germ_ne_zero_iff]
  exact hi.mono fun _ hn' => hn' t ht

/-- In the countersequence at degree `n`, the tuple of constant ones already gives
nonempty label sets. Since `U ≤ atTop`, each fixed finite sum of representative
degrees eventually fits the available bound. -/
theorem liftFiniteTests (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) {J : ℕ → Type*}
    (z : (n : ℕ) → A → β → J n → k)
    (hn : ∀ n (f : A → MvPolynomial β k), (∀ a, f a ≠ 0 ∧ (f a).totalDegree ≤ n) →
      ∃ i : J n, ∀ a, MvPolynomial.eval (fun j => z n a j i) (f a) ≠ 0)
    (s : Finset (A × {p : MvPolynomial β (Germ (U : Filter ℕ) k) // p ≠ 0})) :
    ∃ i : (n : ℕ) → J n, ∀ t ∈ s,
      MvPolynomial.eval (fun j => starCoords (U : Filter ℕ) (fun n => z n t.1) j i) t.2.val ≠ 0 := by
  apply starRealize U z _ _ s
  · intro n
    obtain ⟨i, _⟩ := hn n (fun _ => 1) (fun _ => ⟨one_ne_zero, by simp⟩)
    exact ⟨i⟩
  · intro D
    filter_upwards [(eventually_ge_atTop D).filter_mono hU] with n hDn
    exact fun f hf => hn n f fun a => ⟨(hf a).1, (hf a).2.trans hDn⟩

end Realization

end Erdos104.CurveCoverLimit
