import FormalConjecturesUtil

/-!
# A fixed ultraproduct over the natural numbers

Equality of projected sequences is eventual equality along `U`. The ring operations
come from the corresponding ring congruence on the dependent product; ultrafilter
maximality allows us to use coordinatewise inversion. No finiteness of the factors
is needed for the field structure. Prefixes of binary sequences give an explicit
embedding into this quotient whenever the factors have `2 ^ n` distinct objects.
-/

namespace E571.UF

open Filter

noncomputable section

universe u

/-- A free ultrafilter on `ℕ`. -/
abbrev U : Ultrafilter ℕ := hyperfilter ℕ

theorem U_le_atTop : U.toFilter ≤ atTop := Nat.hyperfilter_le_atTop

theorem finite_notMem_U {s : Set ℕ} (hs : s.Finite) : s ∉ U := hs.notMem_hyperfilter

/-- The dependent ultraproduct with respect to `U`. -/
abbrev QFld (K : ℕ → Type u) := Filter.Product U.toFilter K

variable {K : ℕ → Type u}

/-- The class of a sequence in the dependent ultraproduct. -/
def ofSeq (x : ∀ n, K n) : QFld K := Quotient.mk (productSetoid U.toFilter K) x

theorem ofSeq_surjective : Function.Surjective (ofSeq (K := K)) := Quotient.mk_surjective

/-- The dependent version of eventual equality: the equality is in `K n` at index `n`. -/
theorem seq_eq {x y : ∀ n, K n} : ofSeq x = ofSeq y ↔ ∀ᶠ n in U, x n = y n :=
  Quotient.eq

theorem seq_ne {x y : ∀ n, K n} : ofSeq x ≠ ofSeq y ↔ ∀ᶠ n in U, x n ≠ y n :=
  (not_congr seq_eq).trans Ultrafilter.eventually_not.symm

section Field

variable (K) [∀ n, Field (K n)]

/-- Eventual equality is a ring congruence on the ring of sequences. -/
private def seqCon : RingCon (∀ n, K n) where
  toSetoid := productSetoid U.toFilter K
  add' := fun h h' => (Filter.Eventually.and h h').mono fun _ ⟨e, e'⟩ => congrArg₂ (· + ·) e e'
  mul' := fun h h' => (Filter.Eventually.and h h').mono fun _ ⟨e, e'⟩ => congrArg₂ (· * ·) e e'

instance instField : Field (QFld K) := by
  letI : CommRing (QFld K) := inferInstanceAs (CommRing (seqCon K).Quotient)
  let invFun : QFld K → QFld K := Quotient.map' (fun x n => (x n : K n)⁻¹) fun _ _ h =>
    Filter.Eventually.mono h fun _ e => congrArg Inv.inv e
  exact { (inferInstance : CommRing (QFld K)) with
    inv := invFun
    exists_pair_ne := ⟨ofSeq (fun n => (0 : K n)), ofSeq (fun n => (1 : K n)),
      seq_ne.mpr (Eventually.of_forall fun _ => zero_ne_one)⟩
    inv_zero := seq_eq.mpr (Eventually.of_forall fun n => inv_zero (G₀ := K n))
    mul_inv_cancel := fun q hq => by
      obtain ⟨x, rfl⟩ := ofSeq_surjective q
      have hx := (seq_ne (x := x) (y := fun n => (0 : K n))).mp hq
      exact seq_eq.mpr (hx.mono fun _ h => mul_inv_cancel₀ h)
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-- The quotient projection as a ring homomorphism. -/
def ofSeqHom : (∀ n, K n) →+* QFld K := (seqCon K).mk'

variable {K}

@[simp] theorem ofSeqHom_apply (x : ∀ n, K n) : ofSeqHom K x = ofSeq x := rfl

@[simp] theorem ofSeq_zero : ofSeq (fun n => (0 : K n)) = 0 := rfl

@[simp] theorem ofSeq_one : ofSeq (fun n => (1 : K n)) = 1 := rfl

@[simp] theorem ofSeq_add (x y : ∀ n, K n) :
    ofSeq (fun n => x n + y n) = ofSeq x + ofSeq y := rfl

@[simp] theorem ofSeq_neg (x : ∀ n, K n) : ofSeq (fun n => -x n) = -ofSeq x := rfl

@[simp] theorem ofSeq_sub (x y : ∀ n, K n) :
    ofSeq (fun n => x n - y n) = ofSeq x - ofSeq y := rfl

@[simp] theorem ofSeq_mul (x y : ∀ n, K n) :
    ofSeq (fun n => x n * y n) = ofSeq x * ofSeq y := rfl

@[simp] theorem ofSeq_inv (x : ∀ n, K n) : ofSeq (fun n => (x n)⁻¹) = (ofSeq x)⁻¹ := rfl

@[simp] theorem ofSeq_pow (x : ∀ n, K n) (d : ℕ) :
    ofSeq (fun n => x n ^ d) = (ofSeq x) ^ d := rfl

@[simp] theorem ofSeq_sum {ι : Type*} (s : Finset ι) (x : ι → ∀ n, K n) :
    ofSeq (fun n => ∑ i ∈ s, x i n) = ∑ i ∈ s, ofSeq (x i) := by
  simpa only [← Finset.sum_apply, ofSeqHom_apply] using map_sum (ofSeqHom K) x s

@[simp] theorem ofSeq_prod {ι : Type*} (s : Finset ι) (x : ι → ∀ n, K n) :
    ofSeq (fun n => ∏ i ∈ s, x i n) = ∏ i ∈ s, ofSeq (x i) := by
  simpa only [← Finset.prod_apply, ofSeqHom_apply] using map_prod (ofSeqHom K) x s

end Field

/-- The first `n` bits of `s`, encoded as an index in `Fin (2 ^ n)`. -/
def prefixIndex (s : ℕ → Bool) (n : ℕ) : Fin (2 ^ n) :=
  finFunctionFinEquiv fun i : Fin n => finTwoEquiv.symm (s i)

theorem prefixIndex_eq_iff {s t : ℕ → Bool} {n : ℕ} :
    prefixIndex s n = prefixIndex t n ↔ ∀ i < n, s i = t i := by
  constructor
  · intro h i hi
    exact finTwoEquiv.symm.injective (congrFun (finFunctionFinEquiv.injective h) ⟨i, hi⟩)
  · intro h
    exact congrArg finFunctionFinEquiv <|
      funext fun i : Fin n => congrArg finTwoEquiv.symm (h i i.isLt)

theorem prefixIndex_eventually_ne_atTop {s t : ℕ → Bool} (h : s ≠ t) :
    ∀ᶠ n in atTop, prefixIndex s n ≠ prefixIndex t n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact (eventually_gt_atTop i).mono fun _ hn he => hi (prefixIndex_eq_iff.mp he i hn)

theorem prefixIndex_eventually_ne {s t : ℕ → Bool} (h : s ≠ t) :
    ∀ᶠ n in U, prefixIndex s n ≠ prefixIndex t n :=
  (prefixIndex_eventually_ne_atTop h).filter_mono U_le_atTop

/-- Select an object in each factor using a binary prefix. If each family of objects
is injectively indexed, the selected ultraproduct elements are injectively indexed as well. -/
def prefixEmbedding (f : ∀ n : ℕ, Fin (2 ^ n) → K n) (hf : ∀ n, Function.Injective (f n)) :
    (ℕ → Bool) ↪ QFld K where
  toFun s := ofSeq fun n => f n (prefixIndex s n)
  inj' := by
    intro s t h
    by_contra hne
    exact (seq_ne.mpr <| (prefixIndex_eventually_ne hne).mono fun n hn => (hf n).ne hn) h

@[simp] theorem prefixEmbedding_apply (f : ∀ n : ℕ, Fin (2 ^ n) → K n)
    (hf : ∀ n, Function.Injective (f n)) (s : ℕ → Bool) :
    prefixEmbedding f hf s = ofSeq (fun n => f n (prefixIndex s n)) := rfl

/-- Cantor's diagonal argument for the index type of `prefixEmbedding`. -/
theorem uncountable_binary : Uncountable (ℕ → Bool) := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hf
  obtain ⟨b, hb⟩ := Function.exists_fixed_point_of_surjective f hf Bool.not
  exact Bool.not_ne_self b hb

/-- Finite factors of size at least `2 ^ n` have uncountable ultraproduct. -/
theorem uncountable [∀ n, Fintype (K n)] (hK : ∀ n, 2 ^ n ≤ Fintype.card (K n)) :
    Uncountable (QFld K) := by
  let e (n : ℕ) : Fin (2 ^ n) ↪ K n :=
    (Fin.castLEEmb (hK n)).trans (Fintype.equivFin (K n)).symm.toEmbedding
  have : Uncountable (ℕ → Bool) := uncountable_binary
  exact (prefixEmbedding (fun n => e n) (fun n => (e n).injective)).uncountable

end

end E571.UF
