import Submission.Proof.Work.RQEBlock

/-! # Input combinators for real semialgebraic queries

`Semiscalar h f` says that the **graph** of a real-valued function is semialgebraic over
`h : K →+* ℝ`. Constants from `K` and rational constants are allowed; an arbitrary real
parameter over a smaller coefficient ring should instead be a free coordinate. Inverse and
division are the total Lean operations, with no nonvanishing hypothesis.

Use `by real_semialgebraic` for nested scalar, vector, matrix and finite-index quantifiers.
For example, with `i : Fin t` the predicate on an `n × t` array
```
fun z : Fin n × Fin t → ℝ =>
  ∀ v : Fin t → ℝ, (∀ k : Fin n, ∑ j, z (k, j) * v j = 0) → v i = 0
```
needs no polynomial syntax or coordinate renaming by hand. Use
`real_semialgebraic [hP.preimage h]` to pull back a known predicate along a tuple of computed
values, or `[hf.comp h]` for a known scalar. Unfold client definitions to expose the formula.
`fun_prop` is also registered for the arithmetic and comparison fragment.

The output is a proof of existence of a single sign dictionary over `K`, **not** a decision
procedure for truth, a computed dictionary, or a numeric degree estimate. Keep all varying
parameters free before using the uniform-format lemmas on the resulting family.
-/

noncomputable section

namespace Erdos1083.RQE

open MvPolynomial Finset

variable {K σ τ ι : Type*} [CommRing K] (h : K →+* ℝ)

/-- `none` is the proposed output, `some i` is input coordinate `i`. -/
@[fun_prop] def Semiscalar (f : (σ → ℝ) → ℝ) : Prop :=
  Semialgebraic h (fun w : Option σ → ℝ => w none = f (w ∘ some))

variable {f g : (σ → ℝ) → ℝ} {F : (σ → ℝ) → τ → ℝ}

/-- Use a scalar graph at named slots of a larger environment. No finiteness or
injectivity is required of the coordinate map. -/
theorem Semiscalar.graphAt (hf : Semiscalar h f) (j : σ → τ) (out : τ) :
    Semialgebraic h (fun w => w out = f (w ∘ j)) :=
  Semialgebraic.reindex h hf (fun i : Option σ => i.elim out j)

theorem Semiscalar.reindex (hf : Semiscalar h f) (j : σ → τ) :
    Semiscalar h (fun w => f (w ∘ j)) := hf.graphAt h (some ∘ j) none

/-- Multivariate polynomial test value in the input ring. -/
theorem Semiscalar.poly (p : MvPolynomial σ K) : Semiscalar h (fun x => eval₂ h x p) := by
  simpa only [Semiscalar, eval₂_X, eval₂_rename] using
    Semialgebraic.poly_eq h (X (none : Option σ)) (rename some p)

@[fun_prop] theorem Semiscalar.coord (i : σ) : Semiscalar h (fun x => x i) := by
  simpa only [eval₂_X] using Semiscalar.poly h (X i : MvPolynomial σ K)

@[fun_prop] theorem Semiscalar.const (c : K) : Semiscalar h (fun _ : σ → ℝ => h c) := by
  simpa only [eval₂_C] using Semiscalar.poly h (C c : MvPolynomial σ K)

@[fun_prop] theorem Semiscalar.natCast (n : ℕ) : Semiscalar h (fun _ : σ → ℝ => (n : ℝ)) := by
  simpa only [map_natCast] using Semiscalar.const (σ := σ) h (n : K)

@[fun_prop] theorem Semiscalar.intCast (n : ℤ) : Semiscalar h (fun _ : σ → ℝ => (n : ℝ)) := by
  simpa only [map_intCast] using Semiscalar.const (σ := σ) h (n : K)

@[fun_prop] theorem Semiscalar.zero : Semiscalar h (fun _ : σ → ℝ => (0 : ℝ)) := by
  simpa only [map_zero] using Semiscalar.const (σ := σ) h 0

@[fun_prop] theorem Semiscalar.one : Semiscalar h (fun _ : σ → ℝ => (1 : ℝ)) := by
  simpa only [map_one] using Semiscalar.const (σ := σ) h 1

@[fun_prop] theorem Semiscalar.ofNat (n : ℕ) [n.AtLeastTwo] :
    Semiscalar h (fun _ : σ → ℝ => (ofNat(n) : ℝ)) := by
  simpa only [map_ofNat] using Semiscalar.const (σ := σ) h (ofNat(n) : K)

/-- Arbitrary real constants are permitted *over the reals*. -/
@[fun_prop] theorem Semiscalar.realConst (r : ℝ) :
    Semiscalar (RingHom.id ℝ) (fun _ : σ → ℝ => r) := Semiscalar.const _ r

/-- The graph of a tuple of scalar functions, with source on the left. -/
theorem Semiscalar.graph [Finite τ] (hF : ∀ i, Semiscalar h (fun x => F x i)) :
    Semialgebraic h (fun w : σ ⊕ τ → ℝ => F (w ∘ Sum.inl) = w ∘ Sum.inr) := by
  apply (Semialgebraic.finite_all h (fun i => (hF i).graphAt h Sum.inl (Sum.inr i))).congr h
  exact fun _ => ⟨fun H => funext fun i => (H i).symm, fun H i => (congrFun H i).symm⟩

/- Finite substitution via the graph. Only the arities one and two (and their output slots)
are needed to bootstrap the scalar arithmetic below. -/
private theorem pullFinite [Finite τ] {P : (τ → ℝ) → Prop} (hP : Semialgebraic h P)
    (hF : ∀ i, Semiscalar h (fun x => F x i)) : Semialgebraic h (fun x => P (F x)) := by
  apply (((Semiscalar.graph h hF).and h (hP.reindex h Sum.inr)).exBlockRight h).congr h
  intro x
  change (∃ y, F x = y ∧ P y) ↔ P (F x)
  simp

/-- Image of a semialgebraic set under a semialgebraic tuple between finite coordinate spaces. -/
theorem Semialgebraic.image [Finite σ] [Finite τ] {S : Set (σ → ℝ)}
    (hS : Semialgebraic h (· ∈ S)) (hF : ∀ i, Semiscalar h (fun x => F x i)) :
    Semialgebraic h (· ∈ F '' S) :=
  ((hS.reindex h Sum.inl).and h (Semiscalar.graph h hF)).exBlock h

/- Given a substitution of inputs, extend it by the identity on the proposed scalar output. -/
private def keepOutput (F : (σ → ℝ) → τ → ℝ) (w : Option σ → ℝ) (i : Option τ) : ℝ :=
  i.elim (w none) (F (w ∘ some))

private theorem keepOutput_entries (hF : ∀ i, Semiscalar h (fun x => F x i)) :
    ∀ j, Semiscalar h (fun w => keepOutput F w j) := by
  rintro (_ | i)
  · exact Semiscalar.coord h none
  · exact (hF i).reindex h some

private theorem pairScalars (hf : Semiscalar h f) (hg : Semiscalar h g) :
    ∀ b : Bool, Semiscalar h (fun x => cond b (f x) (g x)) := by
  intro b; cases b <;> assumption

/-- Substitute two scalars in a binary scalar operation. -/
theorem Semiscalar.binary {op : ℝ → ℝ → ℝ}
    (hop : Semiscalar h (fun v : Bool → ℝ => op (v true) (v false)))
    (hf : Semiscalar h f) (hg : Semiscalar h g) : Semiscalar h (fun x => op (f x) (g x)) :=
  pullFinite (F := keepOutput (fun x b => cond b (f x) (g x))) h hop
    (keepOutput_entries h (pairScalars h hf hg))

/-- Substitute two scalars in a binary test. -/
theorem Semialgebraic.binary {R : ℝ → ℝ → Prop}
    (hR : Semialgebraic h (fun v : Bool → ℝ => R (v true) (v false)))
    (hf : Semiscalar h f) (hg : Semiscalar h g) : Semialgebraic h (fun x => R (f x) (g x)) :=
  pullFinite (F := fun x b => cond b (f x) (g x)) h hR (pairScalars h hf hg)

@[fun_prop] theorem Semiscalar.add (hf : Semiscalar h f) (hg : Semiscalar h g) :
    Semiscalar h (fun x => f x + g x) := by
  apply Semiscalar.binary h _ hf hg
  have A := Semiscalar.poly h (X true + X false : MvPolynomial Bool K)
  simp only [MvPolynomial.eval₂_add, eval₂_X] at A
  exact A

@[fun_prop] theorem Semiscalar.mul (hf : Semiscalar h f) (hg : Semiscalar h g) :
    Semiscalar h (fun x => f x * g x) := by
  apply Semiscalar.binary h _ hf hg
  have A := Semiscalar.poly h (X true * X false : MvPolynomial Bool K)
  simp only [MvPolynomial.eval₂_mul, eval₂_X] at A
  exact A

@[fun_prop] theorem Semiscalar.neg (hf : Semiscalar h f) : Semiscalar h (fun x => - f x) := by
  simpa using ((Semiscalar.intCast h (-1)).mul h hf)

@[fun_prop] theorem Semiscalar.sub (hf : Semiscalar h f) (hg : Semiscalar h g) :
    Semiscalar h (fun x => f x - g x) := by simpa only [sub_eq_add_neg] using hf.add h (hg.neg h)

@[fun_prop] theorem Semiscalar.pow (hf : Semiscalar h f) (n : ℕ) :
    Semiscalar h (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using Semiscalar.natCast (σ := σ) h 1
  | succ n ih => simpa only [pow_succ] using ih.mul h hf

theorem Semiscalar.eq (hf : Semiscalar h f) (hg : Semiscalar h g) :
    Semialgebraic h (fun x => f x = g x) := by
  apply Semialgebraic.binary h _ hf hg
  simpa only [eval₂_X] using Semialgebraic.poly_eq h (X true) (X false)

theorem Semiscalar.lt (hf : Semiscalar h f) (hg : Semiscalar h g) :
    Semialgebraic h (fun x => f x < g x) := by
  apply Semialgebraic.binary h _ hf hg
  simpa only [eval₂_X] using Semialgebraic.poly_lt h (X true) (X false)

theorem Semiscalar.le (hf : Semiscalar h f) (hg : Semiscalar h g) :
    Semialgebraic h (fun x => f x ≤ g x) := by simpa only [not_lt] using (hg.lt h hf).not h

/-- Total inverse: the graph is `(a = 0 ∧ b = 0) ∨ a * b = 1`. -/
@[fun_prop] theorem Semiscalar.inv (hf : Semiscalar h f) : Semiscalar h (fun x => (f x)⁻¹) := by
  have a := hf.reindex h some
  have b := Semiscalar.coord (σ := Option σ) h none
  have z := Semiscalar.zero (σ := Option σ) h
  have u := Semiscalar.one (σ := Option σ) h
  apply (((a.eq h z).and h (b.eq h z)).or h ((a.mul h b).eq h u)).congr h
  intro w
  by_cases H : f (w ∘ some) = 0
  · simp [H]
  · simp [H, mul_comm (f (w ∘ some)), mul_eq_one_iff_eq_inv₀ H]

@[fun_prop] theorem Semiscalar.div (hf : Semiscalar h f) (hg : Semiscalar h g) :
    Semiscalar h (fun x => f x / g x) := by simpa only [div_eq_mul_inv] using hf.mul h (hg.inv h)

@[fun_prop] theorem Semiscalar.zpow (hf : Semiscalar h f) (n : ℤ) :
    Semiscalar h (fun x => f x ^ n) := by
  cases n with
  | ofNat n => simpa using hf.pow h n
  | negSucc n => simpa only [zpow_negSucc] using (hf.pow h (n + 1)).inv h

@[fun_prop] theorem Semiscalar.ratCast (q : ℚ) : Semiscalar h (fun _ : σ → ℝ => (q : ℝ)) := by
  simpa only [Rat.cast_def] using (Semiscalar.intCast (σ := σ) h q.num).div h (Semiscalar.natCast h q.den)

@[fun_prop] theorem Semiscalar.finsetSum (s : Finset ι) {v : (σ → ℝ) → ι → ℝ}
    (hv : ∀ i ∈ s, Semiscalar h (fun x => v x i)) : Semiscalar h (fun x => ∑ i ∈ s, v x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Semiscalar.natCast (σ := σ) h 0
  | insert i s hi ih =>
    simpa only [sum_insert hi] using
      (hv i (mem_insert_self ..)).add h (ih fun j hj => hv j (mem_insert_of_mem hj))

@[fun_prop] theorem Semiscalar.finsetProd (s : Finset ι) {v : (σ → ℝ) → ι → ℝ}
    (hv : ∀ i ∈ s, Semiscalar h (fun x => v x i)) : Semiscalar h (fun x => ∏ i ∈ s, v x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Semiscalar.natCast (σ := σ) h 1
  | insert i s hi ih =>
    simpa only [prod_insert hi] using
      (hv i (mem_insert_self ..)).mul h (ih fun j hj => hv j (mem_insert_of_mem hj))

/-- Test any subset of the three signs of a computed value. -/
theorem Semiscalar.signTest (hf : Semiscalar h f) (A : SignType → Prop) :
    Semialgebraic h (fun x => A (SignType.sign (f x))) := by
  have H := Semialgebraic.atom h (X () : MvPolynomial Unit K) A
  simp only [eval₂_X] at H
  exact pullFinite (F := fun x _ => f x) h H (fun _ => hf)

/-- Evaluate a fixed polynomial on computed coordinates. Only its finitely many variables
matter, even if the index type is infinite. -/
theorem Semiscalar.eval₂ (p : MvPolynomial τ K) (hF : ∀ i, Semiscalar h (fun x => F x i)) :
    Semiscalar h (fun x => MvPolynomial.eval₂ h (F x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval₂_C] using Semiscalar.const (σ := σ) h c
  | add p q hp hq => simpa only [eval₂_add] using hp.add h hq
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X] using hp.mul h (hF i)

/-- Substitute any tuple of semialgebraic scalars. Unlike taking a graph or an image, a
preimage does not need the target index type to be finite: pull back the finite sign table. -/
theorem Semialgebraic.preimage {P : (τ → ℝ) → Prop} (hp : Semialgebraic h P)
    (hF : ∀ i, Semiscalar h (fun x => F x i)) : Semialgebraic h (fun x => P (F x)) := by
  obtain ⟨T, A, H⟩ := (semialgebraic_iff_signPatterns h).mp hp
  have row (s : T → SignType) : Semialgebraic h (fun x => signPattern h T (F x) = s) :=
    (Semialgebraic.finite_all h (fun p : T =>
      (Semiscalar.eval₂ h p.val hF).signTest h (· = s p))).congr h (fun _ => funext_iff.symm)
  apply (Semialgebraic.finset_ex h A (fun s _ => row s)).congr h
  intro x
  rw [H (F x)]
  exact ⟨fun ⟨_, hs, eq⟩ => eq ▸ hs, fun hs => ⟨_, hs, rfl⟩⟩

/-- Composition of a scalar function with a semialgebraic tuple. -/
theorem Semiscalar.comp {G : (τ → ℝ) → ℝ} (hG : Semiscalar h G)
    (hF : ∀ i, Semiscalar h (fun x => F x i)) : Semiscalar h (fun x => G (F x)) :=
  Semialgebraic.preimage (F := keepOutput F) h hG (keepOutput_entries h hF)

/-- A parameter-independent proposition requires no polynomial tests, and no proof of it. -/
theorem Semialgebraic.const (p : Prop) : Semialgebraic h (fun _ : σ → ℝ => p) :=
  ⟨∅, fun _ _ _ => Iff.rfl⟩

theorem Semialgebraic.imp {P Q : (σ → ℝ) → Prop} (hp : Semialgebraic h P)
    (hq : Semialgebraic h Q) : Semialgebraic h (fun x => P x → Q x) :=
  ((hp.not h).or h hq).congr h (fun _ => or_iff_not_imp_left.trans (by simp))

theorem Semialgebraic.iff {P Q : (σ → ℝ) → Prop} (hp : Semialgebraic h P)
    (hq : Semialgebraic h Q) : Semialgebraic h (fun x => P x ↔ Q x) :=
  ((hp.imp h hq).and h (hq.imp h hp)).congr h (fun _ => iff_iff_implies_and_implies.symm)

/-- Glue scalars along a semialgebraic condition. -/
theorem Semiscalar.ite {P : (σ → ℝ) → Prop} [DecidablePred P] (hP : Semialgebraic h P)
    (hf : Semiscalar h f) (hg : Semiscalar h g) :
    Semiscalar h (fun x => if P x then f x else g x) := by
  have hp := hP.reindex h some
  apply ((hp.and h hf).or h ((hp.not h).and h hg)).congr h
  intro w
  by_cases H : P (w ∘ some) <;> simp [H]

@[fun_prop] theorem Semiscalar.abs (hf : Semiscalar h f) : Semiscalar h (fun x => |f x|) := by
  have H (a : ℝ) : |a| = if 0 ≤ a then a else -a := by
    split_ifs with ha
    · exact abs_of_nonneg ha
    · exact abs_of_neg (lt_of_not_ge ha)
  simpa only [H] using Semiscalar.ite h ((Semiscalar.zero h).le h hf) hf (hf.neg h)

/-- The determinant of a finite matrix of computed entries, also in size zero. -/
theorem Semiscalar.det [DecidableEq ι] [Fintype ι] {M : (σ → ℝ) → Matrix ι ι ℝ}
    (hM : ∀ i j, Semiscalar h (fun x => M x i j)) : Semiscalar h (fun x => (M x).det) := by
  simp_rw [Matrix.det_apply']
  exact Semiscalar.finsetSum h univ fun e _ => (Semiscalar.intCast h _).mul h
    (Semiscalar.finsetProd h univ fun i _ => hM (e i) i)

/-- Dot product of two computed tuples. -/
theorem Semiscalar.dotProduct [Fintype ι] {u v : (σ → ℝ) → ι → ℝ}
    (hu : ∀ i, Semiscalar h (fun x => u x i)) (hv : ∀ i, Semiscalar h (fun x => v x i)) :
    Semiscalar h (fun x => u x ⬝ᵥ v x) :=
  Semiscalar.finsetSum h univ fun i _ => (hu i).mul h (hv i)

theorem Semiscalar.mulVec [Fintype τ] {A : (σ → ℝ) → Matrix ι τ ℝ} (i : ι)
    (hA : ∀ j, Semiscalar h (fun x => A x i j)) (hF : ∀ j, Semiscalar h (fun x => F x j)) :
    Semiscalar h (fun x => (A x).mulVec (F x) i) := Semiscalar.dotProduct h hA hF

theorem Semiscalar.matrixMul {κ : Type*} [Fintype τ] {A : (σ → ℝ) → Matrix ι τ ℝ}
    {B : (σ → ℝ) → Matrix τ κ ℝ} (i : ι) (k : κ) (hA : ∀ j, Semiscalar h (fun x => A x i j))
    (hB : ∀ j, Semiscalar h (fun x => B x j k)) : Semiscalar h (fun x => (A x * B x) i k) :=
  Semiscalar.dotProduct h hA hB

/-- Assemble a coordinate of a tuple with disjoint input blocks. -/
theorem Semiscalar.sumElim {G : (σ → ℝ) → ι → ℝ} (j : τ ⊕ ι)
    (hF : ∀ i, Semiscalar h (fun x => F x i)) (hG : ∀ i, Semiscalar h (fun x => G x i)) :
    Semiscalar h (fun x => Sum.elim (F x) (G x) j) := by
  cases j with
  | inl i => exact hF i
  | inr i => exact hG i

/- Quantifying ordinary Lean binders

These rules have `P x y` in the conclusion, so higher-order pattern unification recovers the
body of the query. The premise restricts a *single* enlarged environment along the injections.
In particular this does not prove semialgebraicity separately for each fixed real witness.
-/

theorem Semialgebraic.existsReal {P : (σ → ℝ) → ℝ → Prop}
    (hP : Semialgebraic h (fun w : Option σ → ℝ => P (fun i => w (some i)) (w none))) :
    Semialgebraic h (fun x => ∃ r : ℝ, P x r) := hP.ex h

theorem Semialgebraic.forallReal {P : (σ → ℝ) → ℝ → Prop}
    (hP : Semialgebraic h (fun w : Option σ → ℝ => P (fun i => w (some i)) (w none))) :
    Semialgebraic h (fun x => ∀ r : ℝ, P x r) := hP.all h

theorem Semialgebraic.existsVec [Finite τ] {P : (σ → ℝ) → (τ → ℝ) → Prop}
    (hP : Semialgebraic h (fun w : τ ⊕ σ → ℝ => P (fun i => w (.inr i)) (fun j => w (.inl j)))) :
    Semialgebraic h (fun x => ∃ v : τ → ℝ, P x v) := hP.exBlock h

theorem Semialgebraic.forallVec [Finite τ] {P : (σ → ℝ) → (τ → ℝ) → Prop}
    (hP : Semialgebraic h (fun w : τ ⊕ σ → ℝ => P (fun i => w (.inr i)) (fun j => w (.inl j)))) :
    Semialgebraic h (fun x => ∀ v : τ → ℝ, P x v) := hP.allBlock h

theorem Semialgebraic.existsMatrix [Finite ι] [Finite τ] {P : (σ → ℝ) → Matrix ι τ ℝ → Prop}
    (hP : Semialgebraic h (fun w : (ι × τ) ⊕ σ → ℝ =>
      P (fun i => w (.inr i)) (Matrix.of fun i j => w (.inl (i, j))))) :
    Semialgebraic h (fun x => ∃ A : Matrix ι τ ℝ, P x A) := by
  apply (Semialgebraic.existsVec (P := fun x v => P x (Function.curry v)) h hP).congr h
  exact fun _ => ⟨fun ⟨_, ht⟩ => ⟨_, ht⟩, fun ⟨A, ht⟩ => ⟨Function.uncurry A, ht⟩⟩

theorem Semialgebraic.forallMatrix [Finite ι] [Finite τ] {P : (σ → ℝ) → Matrix ι τ ℝ → Prop}
    (hP : Semialgebraic h (fun w : (ι × τ) ⊕ σ → ℝ =>
      P (fun i => w (.inr i)) (Matrix.of fun i j => w (.inl (i, j))))) :
    Semialgebraic h (fun x => ∀ A : Matrix ι τ ℝ, P x A) := by
  apply (Semialgebraic.forallVec (P := fun x v => P x (Function.curry v)) h hP).congr h
  exact fun _ => ⟨fun H A => H (Function.uncurry A), fun H _ => H _⟩

theorem Semialgebraic.tupleEq [Finite ι] {α : ι → Sort*} {F G : (σ → ℝ) → (i : ι) → α i}
    (he : ∀ i, Semialgebraic h (fun x => F x i = G x i)) : Semialgebraic h (fun x => F x = G x) :=
  (Semialgebraic.finite_all h he).congr h (fun _ => funext_iff.symm)

theorem Semialgebraic.matrixEq [Finite ι] [Finite τ] {M N : (σ → ℝ) → Matrix ι τ ℝ}
    (he : ∀ i j, Semialgebraic h (fun x => M x i j = N x i j)) :
    Semialgebraic h (fun x => M x = N x) :=
  Semialgebraic.tupleEq h (fun i => Semialgebraic.tupleEq h (he i))

theorem Semiscalar.ne (hf : Semiscalar h f) (hg : Semiscalar h g) :
    Semialgebraic h (fun x => f x ≠ g x) := (hf.eq h hg).not h

theorem Semiscalar.signEq (hf : Semiscalar h f) (s : SignType) :
    Semialgebraic h (fun x => SignType.sign (f x) = s) := hf.signTest h (· = s)

theorem Semiscalar.polyReindex (p : MvPolynomial τ K) (j : τ → σ) :
    Semiscalar h (fun x => MvPolynomial.eval₂ h (x ∘ j) p) := (Semiscalar.poly h p).reindex h j

attribute [fun_prop] Semialgebraic
attribute [fun_prop] Semialgebraic.const Semialgebraic.and Semialgebraic.or Semialgebraic.not
  Semialgebraic.iff Semiscalar.eq Semiscalar.ne Semiscalar.lt Semiscalar.le Semiscalar.signEq
  Semiscalar.ite Semiscalar.det Semiscalar.dotProduct Semiscalar.mulVec Semiscalar.matrixMul
  Semiscalar.poly Semiscalar.eval₂

open Lean Elab Tactic in
/-- Prove fixed-query semialgebraicity, **not** the truth of the query. Optional terms are
additional introduction rules, e.g. `real_semialgebraic [hP.preimage h]` for an input atom
applied to a tuple of computed values. -/
elab "real_semialgebraic" hs:(Lean.Parser.Tactic.SolveByElim.args)? : tactic => do
  let g ← getMainTarget
  unless g.isAppOf ``Semialgebraic || g.isAppOf ``Semiscalar do
    throwError "expected a Semialgebraic or Semiscalar goal (unfold the query if needed)"
  let args := hs.getD (← `(Lean.Parser.Tactic.SolveByElim.args| []))
  evalTactic (← `(tactic| (
    repeat' first
      | (intro)
      | apply_assumption (transparency := .reducible) -symm -exfalso only [*,
       Semialgebraic.const, Semialgebraic.and, Semialgebraic.or, Semialgebraic.not,
       Semialgebraic.imp, Semialgebraic.iff, Semialgebraic.image, Semialgebraic.finset_all, Semialgebraic.finset_ex,
       Semialgebraic.existsReal, Semialgebraic.forallReal, Semialgebraic.existsVec,
       Semialgebraic.forallVec, Semialgebraic.existsMatrix, Semialgebraic.forallMatrix,
       Semialgebraic.finite_all, Semialgebraic.finite_ex, Semialgebraic.tupleEq, Semialgebraic.matrixEq,
       Semiscalar.eq, Semiscalar.lt, Semiscalar.le, Semiscalar.ne, Semiscalar.signEq,
       Semiscalar.coord, Semiscalar.zero, Semiscalar.one, Semiscalar.ofNat, Semiscalar.const,
       Semiscalar.natCast, Semiscalar.intCast, Semiscalar.ratCast, Semiscalar.realConst,
       Semiscalar.add, Semiscalar.mul, Semiscalar.sub, Semiscalar.neg, Semiscalar.div, Semiscalar.inv,
       Semiscalar.pow, Semiscalar.zpow, Semiscalar.abs, Semiscalar.ite, Semiscalar.det,
       Semiscalar.sumElim, Semiscalar.dotProduct, Semiscalar.mulVec, Semiscalar.matrixMul,
       Semiscalar.finsetSum, Semiscalar.finsetProd, Semiscalar.poly, Semiscalar.polyReindex,
       Semiscalar.eval₂]
      | apply_assumption (transparency := .reducible) -symm -exfalso only $args
      | simp (failIfUnchanged := true) only [Function.comp_apply, Matrix.of_apply,
          Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Matrix.zero_apply, dotProduct,
          Pi.zero_apply, Set.mem_ofPred_eq]
      -- Also accept unbundled `ι → τ → ℝ` where reducible matching did not unfold `Matrix`.
      | apply Semialgebraic.existsMatrix
      | apply Semialgebraic.forallMatrix
    done)))

end Erdos1083.RQE
