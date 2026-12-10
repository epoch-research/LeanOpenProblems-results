import FormalConjecturesUtil

/-!
# Quadratic words for the Erdős 138 tags

A nonzero leading coefficient gives fibres of size at most two in an integral domain.
The index set need not be an initial interval: it suffices that the evaluation points are
injective on the selected positions. The catalogues count actual words (not coefficient
triples), so no uniqueness of the description of a word is needed.
-/

namespace Erdos138.Tag

open Finset

/-- Evaluation of the quadratic with coefficients `A, B, C`, in descending order. -/
def quadEval {R : Type*} [Semiring R] (A B C x : R) : R := A * x ^ 2 + B * x + C

/-- The natural-indexed word of quadratic values. Its `k`-prefix uses `Finset.range k`. -/
def quadWord {R : Type*} [Semiring R] (A B C : R) (n : ℕ) : R := quadEval A B C n

@[simp] lemma intCast_quadEval {R : Type*} [Ring R] (A B C x : ℤ) :
    ((quadEval A B C x : ℤ) : R) = quadEval (A : R) B C x := by
  simp [quadEval]

@[simp] lemma intCast_quadWord {R : Type*} [Ring R] (A B C : ℤ) (n : ℕ) :
    ((quadWord A B C n : ℤ) : R) = quadWord (A : R) B C n := by
  simp [quadWord]

section Fibres

variable {ι R : Type*} [CommRing R] [IsDomain R]

/-- A collision between distinct arguments forces their sum to obey a single linear equation.
This factorization works also in characteristic two. -/
lemma quadEval_eq_iff (A B C x y : R) :
    quadEval A B C x = quadEval A B C y ↔ x = y ∨ A * (x + y) + B = 0 := by
  have h : quadEval A B C x - quadEval A B C y = (x - y) * (A * (x + y) + B) := by
    unfold quadEval; ring
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero]

/-- Any value occurs at most twice, for *any* finite set of positions with distinct keys. -/
theorem quad_fiber_card_le_two [DecidableEq R] (s : Finset ι) (x : ι → R)
    (hx : Set.InjOn x (s : Set ι)) {A : R} (hA : A ≠ 0) (B C y : R) :
    (s.filter fun i => quadEval A B C (x i) = y).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := two_lt_card_iff.mp h
  obtain ⟨his,hi⟩ := mem_filter.mp hi
  obtain ⟨hjs,hj⟩ := mem_filter.mp hj
  obtain ⟨hls,hl⟩ := mem_filter.mp hl
  have eij := ((quadEval_eq_iff A B C (x i) (x j)).mp (hi.trans hj.symm)).resolve_left
    (fun he => hij (hx his hjs he))
  have eil := ((quadEval_eq_iff A B C (x i) (x l)).mp (hi.trans hl.symm)).resolve_left
    (fun he => hil (hx his hls he))
  exact hjl (hx hjs hls (add_left_cancel (mul_left_cancel₀ hA (add_right_cancel (eij.trans eil.symm)))))

/-- A chart only has to agree with the observed values on the selected positions. -/
theorem quad_fiber_card_le_two_of_eqOn [DecidableEq R] (s : Finset ι) (x : ι → R)
    (hx : Set.InjOn x (s : Set ι)) {A B C : R} (hA : A ≠ 0) {w : ι → R}
    (hw : ∀ i ∈ s, w i = quadEval A B C (x i)) (y : R) :
    (s.filter fun i => w i = y).card ≤ 2 := by
  have he : (s.filter fun i => w i = y) = s.filter (fun i => quadEval A B C (x i) = y) :=
    filter_congr fun i hi => by rw [hw i hi]
  rw [he]; exact quad_fiber_card_le_two s x hx hA B C y

end Fibres

/-- The integer quadratic word on `[0,k)` has multiplicity at most two. -/
theorem intQuad_fiber_le_two (k : ℕ) {A : ℤ} (hA : A ≠ 0) (B C y : ℤ) :
    ((range k).filter fun n => quadWord A B C n = y).card ≤ 2 :=
  quad_fiber_card_le_two (range k) (fun n : ℕ => (n : ℤ))
    (fun _ _ _ _ h => Int.ofNat_inj.mp h) hA B C y

/-- Natural casts are injective on the whole prefix up to and including length `p`. -/
lemma zmod_cast_injOn_range {p k : ℕ} (hk : k ≤ p) :
    Set.InjOn (fun n : ℕ => (n : ZMod p)) (range k : Set ℕ) := by
  intro i hi j hj he
  have hi' : i < p := (mem_range.mp hi).trans_le hk
  have hj' : j < p := (mem_range.mp hj).trans_le hk
  simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using
    (ZMod.natCast_eq_natCast_iff' i j p).mp he

/-- The prime-field quadratic word on `[0,k)` has multiplicity at most two. -/
theorem zmodQuad_fiber_le_two {p k : ℕ} [Fact p.Prime] (hk : k ≤ p)
    {A : ZMod p} (hA : A ≠ 0) (B C y : ZMod p) :
    ((range k).filter fun n => quadWord A B C n = y).card ≤ 2 :=
  quad_fiber_card_le_two (range k) (fun n : ℕ => (n : ZMod p))
    (zmod_cast_injOn_range hk) hA B C y

/-- Integer coefficients and actual integer values, then reduction modulo the prime. -/
theorem intQuad_mod_fiber_le_two {p k : ℕ} [Fact p.Prime] (hk : k ≤ p)
    {A : ℤ} (hA : A % (p : ℤ) ≠ 0) (B C : ℤ) (y : ZMod p) :
    ((range k).filter fun n => ((quadWord A B C n : ℤ) : ZMod p) = y).card ≤ 2 := by
  have hA' : (A : ZMod p) ≠ 0 := fun hz =>
    hA (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hz))
  simpa only [intCast_quadWord] using zmodQuad_fiber_le_two hk hA' (B : ZMod p) C y

/-- The same bound if residue labels are stored as integer remainders rather than in `ZMod`. -/
theorem intQuad_emod_fiber_le_two {p k : ℕ} [Fact p.Prime] (hk : k ≤ p)
    {A : ℤ} (hA : A % (p : ℤ) ≠ 0) (B C y : ℤ) :
    ((range k).filter fun n => quadWord A B C n % (p : ℤ) = y).card ≤ 2 := by
  refine (card_le_card ?_).trans (intQuad_mod_fiber_le_two hk hA B C (y : ZMod p))
  intro n hn
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn, (ZMod.intCast_mod (quadWord A B C n) p).symm.trans
    (congrArg (fun z : ℤ => (z : ZMod p)) he)⟩

section Catalogues

variable {ι R : Type*} [Semiring R]

/-- The words on `x` with all three coefficients in the finite set `S`. This covers shifted,
restricted, and even infinite index types; the bound costs only the three coefficients. -/
noncomputable def quadCatalogue (S : Finset R) (x : ι → R) : Finset (ι → R) := by
  classical
  exact (S ×ˢ (S ×ˢ S)).image fun abc => fun i => quadEval abc.1 abc.2.1 abc.2.2 (x i)

lemma mem_quadCatalogue (S : Finset R) (x : ι → R) (w : ι → R) :
    w ∈ quadCatalogue S x ↔ ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, w = fun i => quadEval A B C (x i) := by
  classical
  constructor
  · intro h
    obtain ⟨⟨A,B,C⟩,habc,e⟩ := mem_image.mp h
    obtain ⟨ha,hbc⟩ := mem_product.mp habc
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    exact ⟨A,ha,B,hb,C,hc,e.symm⟩
  · rintro ⟨A,ha,B,hb,C,hc,rfl⟩
    exact mem_image.mpr ⟨(A,B,C), mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩, rfl⟩

theorem quadCatalogue_card_le (S : Finset R) (x : ι → R) :
    (quadCatalogue S x).card ≤ S.card ^ 3 := by
  classical
  refine card_image_le.trans_eq ?_
  simp only [card_product]; ring

/-- Uniform residue-word catalogue; `p` need not even be prime for the cardinality estimate. -/
noncomputable def zmodQuadCatalogue (p : ℕ) [NeZero p] (x : ι → ZMod p) : Finset (ι → ZMod p) :=
  quadCatalogue univ x

lemma mem_zmodQuadCatalogue (p : ℕ) [NeZero p] (x w : ι → ZMod p) :
    w ∈ zmodQuadCatalogue p x ↔ ∃ A B C, w = fun i => quadEval A B C (x i) := by
  simp only [zmodQuadCatalogue, mem_quadCatalogue, mem_univ, true_and]

theorem zmodQuadCatalogue_card_le (p : ℕ) [NeZero p] (x : ι → ZMod p) :
    (zmodQuadCatalogue p x).card ≤ p ^ 3 := by
  simpa only [zmodQuadCatalogue, card_univ, ZMod.card] using quadCatalogue_card_le univ x

/-- Uniform integer-word catalogue with the absolute value of each coefficient at most `H`. -/
noncomputable def intQuadCatalogue (H : ℕ) (x : ι → ℤ) : Finset (ι → ℤ) :=
  quadCatalogue (Icc (-(H : ℤ)) H) x

lemma mem_intQuadCatalogue (H : ℕ) (x w : ι → ℤ) :
    w ∈ intQuadCatalogue H x ↔ ∃ A, |A| ≤ (H : ℤ) ∧ ∃ B, |B| ≤ (H : ℤ) ∧
      ∃ C, |C| ≤ (H : ℤ) ∧ w = fun i => quadEval A B C (x i) := by
  simp only [intQuadCatalogue, mem_quadCatalogue, mem_Icc, abs_le]

theorem intQuadCatalogue_card_le (H : ℕ) (x : ι → ℤ) :
    (intQuadCatalogue H x).card ≤ (2 * H + 1) ^ 3 := by
  have hbox : (Icc (-(H : ℤ)) H).card = 2 * H + 1 := by rw [Int.card_Icc]; omega
  simpa only [intQuadCatalogue, hbox] using quadCatalogue_card_le (Icc (-(H : ℤ)) H) x

end Catalogues

end Erdos138.Tag
