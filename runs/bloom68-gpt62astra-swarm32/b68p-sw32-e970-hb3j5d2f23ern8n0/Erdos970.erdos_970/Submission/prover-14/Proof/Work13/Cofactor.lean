import FormalConjecturesUtil

/-!
# Exact row compression for a signed translate of the natural interval `[1,X]`

`row A X d` consists of the physical positions `n ∈ [1,X]` with `d ∣ A+n`.
Its elements are parametrized by `site A d j` for the *integer* range `1 ≤ j ≤ len A X d`.
Conditional on a row, a modulus `e` coprime to `d` has compressed label `-(A/d)`.
All divisions of integers are Euclidean, including when `A` is negative. The lemmas
also reindex an arbitrary weight, not only unweighted or nonnegative counts.
-/

set_option autoImplicit false

namespace Cof13

open Finset

/-- True number of multiples of `d` in `(A,A+X]`, in floor-difference coordinates. -/
def len (A : ℤ) (X d : ℕ) : ℕ := (((A + X) / d) - A / d).toNat

/-- Physical positions numbered from 1. -/
def row (A : ℤ) (X d : ℕ) : Finset ℕ := (Icc 1 X).filter (fun n => (d : ℤ) ∣ A + n)

/-- As an element of the offset interval `[1,X]`. -/
def site (A : ℤ) (d j : ℕ) : ℕ := (((A / d + j) * d) - A).toNat

/-- Local index of a position in the row. -/
def index (A : ℤ) (d n : ℕ) : ℕ := (((A+n) / d) - A / d).toNat

/-- The actual word on the cofactor interval. -/
def word (A : ℤ) (d : ℕ) (p : ℕ) : ZMod p := ((-(A / d) : ℤ) : ZMod p)

@[simp] theorem mem_row (A : ℤ) (X d n : ℕ) : n ∈ row A X d ↔
    1 ≤ n ∧ n ≤ X ∧ (d:ℤ) ∣ A + n := by simp [row, and_assoc]

theorem cast_len {A : ℤ} {X d : ℕ} (hd : 0 < d) :
    (len A X d : ℤ) = (A+X) / d - A / d := by
  apply Int.toNat_of_nonneg
  apply sub_nonneg.mpr
  apply Int.ediv_le_ediv (show 0 < (d : ℤ) by exact_mod_cast hd)
  omega

theorem cast_index {A : ℤ} {d n : ℕ} (hd : 0 < d) :
    (index A d n : ℤ) = (A+n) / d - A / d := cast_len hd

theorem cast_site {A : ℤ} {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    (site A d j : ℤ) = (A/d + j) * d - A := by
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have hj' : A / d < A / d + (j : ℤ) := by omega
  have ht := (Int.ediv_lt_iff_lt_mul hd').mp hj'
  exact Int.toNat_of_nonneg (by omega)

/-- Physical integer at local index `j`. -/
theorem add_site {A : ℤ} {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    A + site A d j = (A/d + j) * d := by rw [cast_site hd hj]; abel

/-- The starting endpoint depends on the full signed translate only through its residue. -/
theorem cast_site_mod {A : ℤ} {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    (site A d j : ℤ) = (j : ℤ) * d - A % d := by
  have h := Int.ediv_mul_add_emod A d
  rw [cast_site hd hj, add_mul]
  omega

theorem site_mem {A : ℤ} {X d j : ℕ} (hd : 0 < d) (hj : j ∈ Icc 1 (len A X d)) :
    site A d j ∈ row A X d := by
  obtain ⟨hj₁, hjX⟩ := mem_Icc.mp hj
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have he := cast_site (A := A) hd hj₁
  have hi : A / (d:ℤ) < A / d + j := by omega
  have hlo := (Int.ediv_lt_iff_lt_mul hd').mp hi
  have hc := cast_len (A := A) (X := X) hd
  have hhi : A / (d:ℤ) + j ≤ (A + X) / d := by omega
  have hhi' := (Int.le_ediv_iff_mul_le hd').mp hhi
  rw [mem_row]
  refine ⟨by omega, by omega, ?_⟩
  rw [add_site hd hj₁]
  exact dvd_mul_left _ _

theorem index_mem {A : ℤ} {X d n : ℕ} (hd : 0 < d) (hn : n ∈ row A X d) :
    index A d n ∈ Icc 1 (len A X d) := by
  obtain ⟨hn₁,hnX,hdn⟩ := (mem_row ..).mp hn
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have he := cast_index (A := A) (n := n) hd
  have hf := cast_len (A := A) (X := X) hd
  have hm : (A+n) / (d:ℤ) ≤ (A+X) / d := Int.ediv_le_ediv hd' (by omega)
  have hl : A / d < (A + n) / d := (Int.ediv_lt_iff_lt_mul hd').mpr
    (by rw [Int.ediv_mul_cancel hdn]; omega)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

theorem site_index {A : ℤ} {X d n : ℕ} (hd : 0 < d) (hn : n ∈ row A X d) :
    site A d (index A d n) = n := by
  have hi := (mem_Icc.mp (index_mem hd hn)).1
  have he := cast_site (A := A) hd hi
  rw [cast_index hd, add_sub_cancel] at he
  rw [Int.ediv_mul_cancel ((mem_row ..).mp hn).2.2] at he
  omega

theorem index_site {A : ℤ} {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    index A d (site A d j) = j := by
  have he := cast_index (A := A) (n := site A d j) hd
  have hd' : (d : ℤ) ≠ 0 := by positivity
  rw [add_site hd hj, mul_comm, Int.mul_ediv_cancel_left _ hd'] at he
  omega

/-- Generic change of variables in an actual row. -/
theorem sum_row {G : Type*} [AddCommMonoid G] (f : ℕ → G) {A : ℤ} {X d : ℕ}
    (hd : 0 < d) : ∑ n ∈ row A X d, f n = ∑ j ∈ Icc 1 (len A X d), f (site A d j) := by
  apply sum_bij' (fun n _ => index A d n) (fun j _ => site A d j)
  · exact fun _ hn => index_mem hd hn
  · exact fun _ hj => site_mem hd hj
  · exact fun _ hn => site_index hd hn
  · exact fun _ hj => index_site hd (mem_Icc.mp hj).1
  · intro n hn; rw [site_index hd hn]

@[simp] theorem card_row {A : ℤ} {X d : ℕ} (hd : 0 < d) : (row A X d).card = len A X d := by
  simpa [Nat.card_Icc] using sum_row (A := A) (X := X) (fun _ => (1:ℕ)) hd

/-- For positive modulus the length error is *strictly* less than one uniformly in `A`. -/
theorem len_error {A : ℤ} {X d : ℕ} (hd : 0 < d) :
    |(len A X d : ℝ) - (X:ℝ)/d| < 1 := by
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hdR : 0 < (d:ℝ) := by positivity
  have hr₁ := Int.emod_lt_of_pos A hd'
  have hr₂ := Int.emod_lt_of_pos (A + X) hd'
  have hz₁ := Int.emod_nonneg A hd'.ne'
  have hz₂ := Int.emod_nonneg (A + X) hd'.ne'
  have he : (len A X d : ℤ) * d - X = A % d - (A+X) % d := by
    rw [cast_len hd, sub_mul]
    linarith only [Int.ediv_mul_add_emod A d, Int.ediv_mul_add_emod (A + X) d]
  have hloZ : -(d:ℤ) < (len A X d : ℤ) * d - X := by rw [he]; omega
  have hhiZ : (len A X d : ℤ) * d - X < (d:ℤ) := by rw [he]; omega
  have hloR : -(d:ℝ) < (len A X d : ℝ) * d - X := by exact_mod_cast hloZ
  have hhiR : (len A X d : ℝ) * d - X < (d:ℝ) := by exact_mod_cast hhiZ
  have hdiv : (len A X d : ℝ) - X/d = ((len A X d:ℝ) * d - X)/d := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hdR,
      div_lt_iff₀ hdR, one_mul, abs_lt]
  exact ⟨hloR,hhiR⟩

/-- A composite product hit is exactly a hit in the quotient coordinate. No prime or
coprime assumption is needed, as the global row tests `d*e` (not the lcm). -/
theorem mul_dvd_add_site {A : ℤ} {d e j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    ((d*e:ℕ):ℤ) ∣ A + site A d j ↔ (e:ℤ) ∣ A/d + j := by
  rw [add_site hd hj, Nat.cast_mul, mul_comm (A / _ + _) _, mul_dvd_mul_iff_left]
  positivity

/-- On a genuine `d`-row every coprime hit descends in the actual integer model. -/
theorem dvd_add_site {A : ℤ} {d e j : ℕ} (hd : 0 < d) (hj : 0 < j) (he : e.Coprime d) :
    (e:ℤ) ∣ A + site A d j ↔ (e:ℤ) ∣ A/d + j := by
  rw [add_site hd hj]; constructor
  · exact he.isCoprime.dvd_of_dvd_mul_right
  · exact fun h => dvd_mul_of_dvd_left h _

theorem dvd_iff_word (A : ℤ) (d e j : ℕ) : (e:ℤ) ∣ A/d + j ↔ (j : ZMod e) = word A d e := by
  change _ ↔ _ = ((-(A/d) : ℤ) : ZMod e)
  rw [Int.cast_neg, eq_neg_iff_add_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [add_comm]

theorem hit_iff_word {A : ℤ} {d e j : ℕ} (hd : 0 < d) (hj : 0 < j) (he : e.Coprime d) :
    (e:ℤ) ∣ A + site A d j ↔ (j : ZMod e) = word A d e :=
  (dvd_add_site hd hj he).trans (dvd_iff_word ..)

/-- Reindex a filter along the row bijection for arbitrary additional tests. -/
theorem card_filter_row {A : ℤ} {X d : ℕ} (hd : 0 < d) (test : ℕ → Prop) [DecidablePred test] :
    ((row A X d).filter test).card =
    ((Icc 1 (len A X d)).filter (fun j => test (site A d j))).card := by
  rw [card_filter, card_filter]
  exact sum_row _ hd

/-- A true residual survivor count on the node equals the decoder count on `[1,M]`,
with the exact signs/Euclidean quotients used by two-point secants. -/
theorem survivor_compress {A : ℤ} {X d : ℕ} (hd : 0 < d) (P : Finset ℕ)
    (hP : ∀ e ∈ P, e.Coprime d) :
    ((row A X d).filter (fun n : ℕ => ∀ e ∈ P, ¬ (e:ℤ) ∣ A+(n:ℤ))).card =
    ((Icc 1 (len A X d)).filter (fun j => ∀ e ∈ P, (j : ZMod e) ≠ word A d e)).card := by
  classical
  rw [card_filter_row hd]
  congr 1
  refine filter_congr fun j hj => forall₂_congr fun e he => ?_
  exact not_congr (hit_iff_word hd (mem_Icc.mp hj).1 (hP e he))

/- ## Composing levels and reading a CRT histogram from its encoded AP -/

theorem ediv_nested (A : ℤ) (d e : ℕ) : A / (d:ℤ) / e = A / ↑(d*e) := by
  rw [Int.ediv_ediv]
  simp

/-- Floors compose exactly when the original row is compressed a second time. -/
theorem len_nested {A : ℤ} {X d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    len (A/d) (len A X d) e = len A X (d*e) := by
  apply Int.natCast_inj.mp
  rw [cast_len he, cast_len hd, add_sub_cancel, cast_len (Nat.mul_pos hd he)]
  rw [ediv_nested, ediv_nested]

/-- There is no unknown translate introduced when passing to a grandchild. -/
theorem word_nested (A : ℤ) (d e p : ℕ) : word (A/d) e p = word A (d*e) p := by
  dsimp [word]; rw [ediv_nested, Nat.cast_mul]

/-- First site of the AP. Equivalent to `d` rather than zero in the `A ≡ 0` case. -/
def first (A : ℤ) (d : ℕ) : ℤ := d - (A % d)

theorem first_pos_le (A : ℤ) {d : ℕ} (hd : 0 < d) : 0 < first A d ∧ first A d ≤ d := by
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  dsimp [first]
  exact ⟨sub_pos.mpr (Int.emod_lt_of_pos _ hd'), sub_le_self _ (Int.emod_nonneg _ hd'.ne')⟩

theorem cast_site_succ {A : ℤ} {d : ℕ} (j : ℕ) (hd : 0 < d) :
    (site A d (j+1) : ℤ) = first A d + j*d := by
  rw [cast_site_mod hd (Nat.succ_pos _)]
  dsimp [first]; ring

/-- Reindexing in the `range M` convention, where the first AP entry is its least
positive representative.  This also works for `M=0`. -/
theorem sum_row_range {G : Type*} [AddCommMonoid G] (f : ℕ → G) {A : ℤ} {X d : ℕ}
    (hd : 0 < d) : ∑ n ∈ row A X d, f n = ∑ j ∈ range (len A X d), f (site A d (j+1)) := by
  rw [sum_row f hd]
  refine sum_bij' (fun j _ => j - 1) (fun j _ => j + 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
  · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
  · intro j hj; rw [mem_Icc] at hj; omega
  · intro _ _; omega
  · intro j hj; rw [mem_Icc] at hj; congr 2; omega

/-- Actual row histogram for a trial residue, on the zero-based grid AP. -/
def hist (b : ℤ) (d M p : ℕ) (a : ZMod p) : ℕ :=
  ((range M).filter (fun j : ℕ => ((((b + (j:ℤ)*d):ℤ) : ZMod p) = a))).card

theorem hist_eq {A : ℤ} {X d : ℕ} (hd : 0 < d) (p : ℕ) (a : ZMod p) :
    ((row A X d).filter (fun n : ℕ => (n : ZMod p) = a)).card =
    hist (first A d) d (len A X d) p a := by
  unfold hist
  rw [card_filter, sum_row_range _ hd, card_filter]
  apply sum_congr rfl
  intro j _; rw [← Int.cast_natCast, cast_site_succ j hd]

theorem root_dvd_word (A : ℤ) (p n : ℕ) : (p:ℤ) ∣ A+n ↔ (n : ZMod p) = ((-A:ℤ):ZMod p) := by
  simpa [word] using dvd_iff_word A 1 p n

/-- The true CRT count is the *same* AP histogram evaluated at the true label, not just
an independently rounded value. -/
theorem len_mul_hist {A : ℤ} {X d p : ℕ} (hd : 0 < d) (hp : 0 < p) (hcop : d.Coprime p) :
    len A X (d*p) = hist (first A d) d (len A X d) p ((-A : ℤ) : ZMod p) := by
  rw [← card_row (Nat.mul_pos hd hp), ← hist_eq hd]
  congr 1; ext n
  simp only [mem_row, mem_filter, ← root_dvd_word, Nat.cast_mul]
  constructor
  · rintro ⟨hn,hX,H⟩
    exact ⟨⟨hn,hX,dvd_trans (dvd_mul_right _ _) H⟩,dvd_trans (dvd_mul_left _ _) H⟩
  · rintro ⟨⟨hn,hX,hdn⟩,hpn⟩
    exact ⟨hn,hX,hcop.isCoprime.mul_dvd hdn hpn⟩

/-- Recentering cost used by the tensor grid. -/
theorem center_error {A : ℤ} {X d p : ℕ} (hd : 0 < d) (hp : 0 < p) :
    |(len A X d : ℝ)/p - (X:ℝ)/(d*p)| < 1/(p:ℝ) := by
  rw [← div_div, ← sub_div, abs_div, abs_of_pos (show 0 < (p:ℝ) by positivity)]
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (len_error hd)

/- ## Origin and label adapters for arbitrary assigned residues -/

/-- Lift arbitrary residue labels to one (signed, unrestricted height) common translate. -/
theorem exists_origin (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (r : (p : ℕ) → ZMod p) :
    ∃ A : ℤ, ∀ p ∈ P, ((-A:ℤ):ZMod p) = r p := by
  have pair : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun p hp q hq hn => (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hn
  obtain ⟨u, hu⟩ := Nat.chineseRemainderOfFinset (fun p => (r p).val) id P
    (fun p hp => (hP p hp).ne_zero) pair
  refine ⟨-(u : ℤ), fun p hp => ?_⟩
  have : NeZero p := ⟨(hP p hp).ne_zero⟩
  have h := (ZMod.natCast_eq_natCast_iff u (r p).val p).mpr (hu p hp)
  simpa using h

theorem prod_dvd_iff (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) (z : ℤ) :
    ((∏ p ∈ E,p : ℕ):ℤ) ∣ z ↔ ∀ p ∈ E, (p:ℤ) ∣ z := by
  simp only [Int.natCast_dvd]
  exact ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,
    fun h => prod_primes_dvd _ (fun p hp => (hE p hp).prime) h⟩

/-- CRT counts for all subproducts use this *same* `A`; no independent shifts chosen
for different rows. -/
theorem all_hits_iff {A : ℤ} {P E : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : E ⊆ P) (r : (p : ℕ) → ZMod p) (hr : ∀ p ∈ P, ((-A:ℤ):ZMod p) = r p) (n : ℕ) :
    (∀ p ∈ E, (n : ZMod p) = r p) ↔ ((↑(∏ p ∈ E,p : ℕ):ℤ) ∣ A + n) := by
  rw [prod_dvd_iff E (fun p hp => hP p (hE hp))]
  apply forall₂_congr fun p hp => ?_
  rw [root_dvd_word, hr p (hE hp)]

/-- This version simultaneously handles the natural integer labels used by arithmetic
sieves and the ZMod words emitted by the decoder. -/
theorem original_label {A : ℤ} (r : ℕ → ℤ) (p : ℕ) (h : ((-A:ℤ):ZMod p) = (r p : ZMod p)) :
    (p:ℤ) ∣ A + r p := by
  simpa [sub_neg_eq_add, add_comm] using (ZMod.intCast_eq_intCast_iff_dvd_sub (-A) (r p) p).mp h

/- ## What is determined by the stored residues? -/

/-- Unlike a cofactor's word, the physical AP on a row is specified by `A mod d`.
This uses the integer discrepancy, not a hypothetical choice of floor/ceiling. -/
theorem row_eq_of_modEq {A B : ℤ} {d : ℕ} (h : A ≡ B [ZMOD (d:ℤ)]) (X : ℕ) :
    row A X d = row B X d := by
  ext n
  simp only [mem_row, ← Int.modEq_zero_iff_dvd]
  rw [show A + n ≡ 0 [ZMOD (d:ℤ)] ↔ B + n ≡ 0 [ZMOD (d:ℤ)] from
    ⟨fun h0 => (h.symm.add_right _).trans h0, fun h0 => (h.add_right _).trans h0⟩]

theorem len_eq_of_modEq {A B : ℤ} {d : ℕ} (hd : 0 < d) (h : A ≡ B [ZMOD (d:ℤ)])
    (X : ℕ) : len A X d = len B X d := by
  rw [← card_row hd, row_eq_of_modEq h, card_row hd]

theorem first_eq_of_modEq {A B : ℤ} {d : ℕ} (h : A ≡ B [ZMOD (d:ℤ)]) :
    first A d = first B d := by simp only [first, h.eq]

theorem modEq_prod_of_agree {A B : ℤ} (E : Finset ℕ) (hp : ∀ p ∈ E, p.Prime)
    (agree : ∀ p ∈ E, ((-A : ℤ) : ZMod p) = ((-B : ℤ) : ZMod p)) :
    A ≡ B [ZMOD ((∏ p ∈ E,p : ℕ):ℤ)] := by
  rw [Int.modEq_iff_dvd, prod_dvd_iff E hp]
  intro p h
  exact (Int.modEq_iff_dvd.mp <| Int.neg_modEq_neg.mp <|
    (ZMod.intCast_eq_intCast_iff (-A) (-B) p).mp (agree p h))

/-- A cofactor residue and an unordered sample of the prime labels suffice to determine
the APPARENT score at *every* target prime, irrespective of any unseen labels.
No degree, cardinality, primality or coprimality assumption on the target modulus is
needed for equality of the histograms. The *true* CRT histogram formula separately
assumes the target modulus coprime to the product. -/
theorem hist_determined {A B : ℤ} {j : ℕ} (hj : 0 < j) (E : Finset ℕ)
    (hp : ∀ p ∈ E, p.Prime) (hjE : j.Coprime (∏ p ∈ E,p))
    (aj : A ≡ B [ZMOD (j:ℤ)])
    (agree : ∀ p ∈ E, ((-A : ℤ) : ZMod p) = ((-B : ℤ) : ZMod p))
    (X p : ℕ) (a : ZMod p) :
    let d := j * ∏ q ∈ E,q
    hist (first A d) d (len A X d) p a = hist (first B d) d (len B X d) p a := by
  let e := ∏ p ∈ E,p
  have he : 0 < e := prod_pos fun p h => (hp p h).pos
  have hd : A ≡ B [ZMOD (↑(j*e):ℤ)] := by
    rw [Int.modEq_iff_dvd, Nat.cast_mul]
    exact hjE.isCoprime.mul_dvd (Int.modEq_iff_dvd.mp aj)
      (Int.modEq_iff_dvd.mp (modEq_prod_of_agree E hp agree))
  change hist (first A (j*e)) _ (len A X (j*e)) _ _ = _
  rw [first_eq_of_modEq hd, len_eq_of_modEq (Nat.mul_pos hj he) hd]

end Cof13
