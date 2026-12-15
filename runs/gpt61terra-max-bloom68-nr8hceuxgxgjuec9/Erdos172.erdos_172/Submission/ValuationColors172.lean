import Mathlib
import Submission.ValuationRay172

/-!
A verified infinite special case of the finite sum-product question.  Given
any finite coloring of the vector of valuations at a fixed family of primes
dividing one integer R > 1, there is an infinite sequence of distinct positive
integers whose nonempty finite sums and products all have the same color.
The coloring of the valuation vector is arbitrary, not assumed periodic.

The key Ramsey input is Mathlib's strong Hindman theorem.  A parity
refinement of the 2-adic valuation ensures its output sequence is injective;
the sums of distinct powers identity is proved in the companion module.
This does not solve the arbitrary-color conjecture.  Spec.lean is not imported.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace ValuationColors172

open Filter Hindman

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A finite sum of positive stream elements is positive. -/
theorem fs_positive {a : Stream' ℕ} {n : ℕ} (hn : n ∈ Hindman.FS a) :
    (∀ i, 0 < a.get i) → 0 < n := by
  induction hn with
  | head' a =>
    intro ha
    exact ha 0
  | tail' a n hn ih =>
    intro ha
    apply ih
    intro i
    simpa using ha (i+1)
  | cons' a n hn ih =>
    intro ha
    have h := ha 0
    have h' := ih (fun i => by simpa using ha (i+1))
    omega

/-- Strong Hindman, refined so that the chosen exponent stream is injective. -/
theorem exists_injective_mono_FS {κ : Type*} [Finite κ] (f : ℕ → κ) :
    ∃ a : Stream' ℕ, (∀ i, 0 < a.get i) ∧ Function.Injective a.get ∧
      ∃ c : κ, ∀ F : Finset ℕ, F.Nonempty → f (∑ i ∈ F, a.get i) = c := by
  classical
  let parity (n : ℕ) : Fin 2 := ⟨padicValNat 2 n % 2, Nat.mod_lt _ (by decide)⟩
  let refined (n : ℕ) : κ × Fin 2 := (f n, parity n)
  let cells (c : κ × Fin 2) : Set ℕ := {n | 0 < n ∧ refined n = c}
  let S : Set (Set ℕ) := Set.range cells
  have Sfinite : S.Finite := Set.finite_range cells
  have cover : Hindman.FS (Stream'.const (1 : ℕ)) ⊆ ⋃₀ S := by
    intro n hn
    have hnpos : 0 < n := fs_positive hn (by intro i; simp [Stream'.get_const])
    exact Set.mem_sUnion.mpr ⟨cells (refined n), ⟨refined n, rfl⟩, hnpos, rfl⟩
  obtain ⟨C, hC, a, ha⟩ := Hindman.FS_partition_regular (Stream'.const (1 : ℕ)) S Sfinite cover
  obtain ⟨d, rfl⟩ := hC
  have single (i : ℕ) : 0 < a.get i ∧ refined (a.get i) = d :=
    ha (Hindman.FS.singleton a i)
  have pair {i j : ℕ} (hij : i < j) :
      0 < a.get i + a.get j ∧ refined (a.get i + a.get j) = d :=
    ha (Hindman.FS.add_two a i j hij)
  have inj : Function.Injective a.get := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hpar := congrArg Prod.snd ((single i).2.trans (pair hij).2.symm)
      have hm : padicValNat 2 (a.get i) % 2 =
          padicValNat 2 (a.get i + a.get i) % 2 := by
        simpa [refined, parity, heq] using congrArg Fin.val hpar
      have hval : padicValNat 2 (a.get i + a.get i) = padicValNat 2 (a.get i) + 1 := by
        have hpos : a.get i ≠ 0 := (single i).1.ne'
        rw [← two_mul, padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hpos]
        simp [add_comm]
      rw [hval] at hm
      omega
    · have hpar := congrArg Prod.snd ((single j).2.trans (pair hji).2.symm)
      have hm : padicValNat 2 (a.get j) % 2 =
          padicValNat 2 (a.get j + a.get j) % 2 := by
        simpa [refined, parity, heq] using congrArg Fin.val hpar
      have hval : padicValNat 2 (a.get j + a.get j) = padicValNat 2 (a.get j) + 1 := by
        have hpos : a.get j ≠ 0 := (single j).1.ne'
        rw [← two_mul, padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hpos]
        simp [add_comm]
      rw [hval] at hm
      omega
  refine ⟨a, fun i => (single i).1, inj, d.1, ?_⟩
  intro F hF
  have h := ha (Hindman.FS.finsetSum a F hF)
  exact congrArg Prod.fst h.2

#print axioms exists_injective_mono_FS


/-- Every finite coloring of valuations at primes dividing `R` has an
infinite, injective, positive sums-and-products witness of multiples of `R`. -/
theorem valuation_vector_infinite_divisible {ι κ : Type*} [Finite κ]
    (p : ι → ℕ) (R : ℕ) (hprime : ∀ i, Nat.Prime (p i))
    (hdiv : ∀ i, p i ∣ R) (hR : 2 ≤ R) (color : (ι → ℕ) → κ) :
    ∃ a : ℕ → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧ (∀ i, R ∣ a i) ∧
      ∃ c : κ, ∀ F : Finset ℕ, F.Nonempty →
        color (fun j => padicValNat (p j) (∑ i ∈ F, a i)) = c ∧
        color (fun j => padicValNat (p j) (∏ i ∈ F, a i)) = c := by
  classical
  let g : ℕ → κ := fun e => color (fun j => e * padicValNat (p j) R)
  obtain ⟨b, hbpos, hbinj, c, hc⟩ := exists_injective_mono_FS g
  let a : ℕ → ℕ := fun i => R ^ b.get i
  have hainj : Function.Injective a := by
    intro i j hij
    apply hbinj
    exact Nat.pow_right_injective hR hij
  have hapos : ∀ i, 0 < a i := by
    intro i
    dsimp [a]
    exact pow_pos (by omega) _
  have hadiv : ∀ i, R ∣ a i := by
    intro i
    exact dvd_pow_self R (hbpos i).ne'
  refine ⟨a, hainj, hapos, hadiv, c, ?_⟩
  intro F hF
  have hFimage : (F.image b.get).Nonempty := Finset.image_nonempty.mpr hF
  let e := (F.image b.get).min' hFimage
  have he : e ∈ F.image b.get := Finset.min'_mem _ _
  obtain ⟨j, hjF, hje⟩ := Finset.mem_image.mp he
  have hecolor : g e = c := by
    have hs := hc {j} (by simp)
    simpa [hje] using hs
  have hsum : (∑ i ∈ F, a i) = ∑ k ∈ F.image b.get, R^k := by
    dsimp [a]
    symm
    exact Finset.sum_image (fun _ _ _ _ h => hbinj h)
  have hvalsum : (fun j => padicValNat (p j) (∑ i ∈ F, a i)) =
      (fun j => e * padicValNat (p j) R) := by
    funext j
    let : Fact (Nat.Prime (p j)) := ⟨hprime j⟩
    rw [hsum]
    exact ValuationRay172.val_sum_distinct_powers (hdiv j) (by omega) _ hFimage
  have hvalprod : (fun j => padicValNat (p j) (∏ i ∈ F, a i)) =
      (fun j => (∑ i ∈ F, b.get i) * padicValNat (p j) R) := by
    funext j
    let : Fact (Nat.Prime (p j)) := ⟨hprime j⟩
    dsimp [a]
    rw [Finset.prod_pow_eq_pow_sum, padicValNat.pow]
  constructor
  · rw [hvalsum]
    exact hecolor
  · rw [hvalprod]
    exact hc F hF

/-- The same infinite witness without recording divisibility. -/
theorem valuation_vector_infinite {ι κ : Type*} [Finite κ]
    (p : ι → ℕ) (R : ℕ) (hprime : ∀ i, Nat.Prime (p i))
    (hdiv : ∀ i, p i ∣ R) (hR : 2 ≤ R) (color : (ι → ℕ) → κ) :
    ∃ a : ℕ → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧
      ∃ c : κ, ∀ F : Finset ℕ, F.Nonempty →
        color (fun j => padicValNat (p j) (∑ i ∈ F, a i)) = c ∧
        color (fun j => padicValNat (p j) (∏ i ∈ F, a i)) = c := by
  obtain ⟨a, hainj, hapos, _, c, hc⟩ :=
    valuation_vector_infinite_divisible p R hprime hdiv hR color
  exact ⟨a, hainj, hapos, c, hc⟩

#print axioms valuation_vector_infinite_divisible
#print axioms valuation_vector_infinite

/-- Select an index at which a nonempty finite set has least exponent. -/
noncomputable def leastIndex (b : ℕ → ℕ) (F : Finset ℕ) : ℕ := by
  classical
  exact if hF : F.Nonempty then
    Classical.choose (Finset.mem_image.mp (Finset.min'_mem (F.image b)
      (Finset.image_nonempty.mpr hF)))
  else 0

theorem leastIndex_spec (b : ℕ → ℕ) (F : Finset ℕ) (hF : F.Nonempty) :
    leastIndex b F ∈ F ∧ b (leastIndex b F) =
      (F.image b).min' (Finset.image_nonempty.mpr hF) := by
  classical
  unfold leastIndex
  simp only [dif_pos hF]
  exact Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem (F.image b)
    (Finset.image_nonempty.mpr hF)))

/-- The valuation of a finite product of nonzero integers is the sum of valuations. -/
theorem valuation_finset_prod {α : Type*} [DecidableEq α] {p : ℕ}
    [Fact (Nat.Prime p)] (F : Finset α) (z : α → ℕ) (hn : ∀ i ∈ F, z i ≠ 0) :
    padicValNat p (∏ i ∈ F, z i) = ∑ i ∈ F, padicValNat p (z i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x F hx ih =>
    have hx0 : z x ≠ 0 := hn x (by simp)
    have hF0 : ∀ i ∈ F, z i ≠ 0 := by intro i hi; exact hn i (by simp [hi])
    have hp0 : (∏ i ∈ F, z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hF0
    rw [Finset.prod_insert hx, Finset.sum_insert hx, padicValNat.mul hx0 hp0, ih hF0]

/-- Valuation formula for products of disjoint finite sums of powers. -/
theorem valuation_mixed_formula {ι : Type*} (p : ι → ℕ) (R : ℕ)
    (hprime : ∀ i, Nat.Prime (p i)) (hdiv : ∀ i, p i ∣ R) (hR : 2 ≤ R)
    (b : ℕ → ℕ) (hbinj : Function.Injective b) (H : Finset (Finset ℕ))
    (hne : ∀ F ∈ H, F.Nonempty)
    (hdis : ∀ F ∈ H, ∀ G ∈ H, F ≠ G → Disjoint F G) :
    ∃ I : Finset ℕ, (H.Nonempty → I.Nonempty) ∧
      (fun j => padicValNat (p j) (∏ F ∈ H, ∑ i ∈ F, R ^ b i)) =
        (fun j => (∑ i ∈ I, b i) * padicValNat (p j) R) := by
  classical
  let pick : Finset ℕ → ℕ := leastIndex b
  have pick_mem : ∀ F ∈ H, pick F ∈ F := by
    intro F hF
    exact (leastIndex_spec b F (hne F hF)).1
  have pick_inj : Set.InjOn pick H := by
    intro F hF G hG heq
    by_contra hFG
    have hd := hdis F hF G hG hFG
    have hmF := pick_mem F hF
    have hmG := pick_mem G hG
    exact (Finset.disjoint_left.mp hd hmF) (by simpa [heq] using hmG)
  let I := H.image pick
  have hI : H.Nonempty → I.Nonempty := Finset.image_nonempty.mpr
  refine ⟨I, hI, ?_⟩
  funext j
  let : Fact (Nat.Prime (p j)) := ⟨hprime j⟩
  have sums_pos : ∀ F ∈ H, 0 < ∑ i ∈ F, R ^ b i := by
    intro F hF
    exact Finset.sum_pos (fun i hi => pow_pos (by omega) _) (hne F hF)
  rw [valuation_finset_prod H _ (fun F hF => (sums_pos F hF).ne')]
  have sum_one : ∀ F ∈ H,
      padicValNat (p j) (∑ i ∈ F, R ^ b i) = b (pick F) * padicValNat (p j) R := by
    intro F hF
    have hFne := hne F hF
    have hFimage : (F.image b).Nonempty := Finset.image_nonempty.mpr hFne
    have hs : (∑ i ∈ F, R ^ b i) = ∑ k ∈ F.image b, R^k := by
      symm
      exact Finset.sum_image hbinj.injOn
    rw [hs, ValuationRay172.val_sum_distinct_powers (hdiv j) (by omega) _ hFimage]
    rw [← (leastIndex_spec b F hFne).2]
  rw [Finset.sum_congr rfl sum_one, ← Finset.sum_mul]
  dsimp [I]
  rw [Finset.sum_image pick_inj]

/-- All disjoint products of nonempty sums are monochromatic for valuation colors. -/
theorem valuation_vector_mixed_infinite {ι κ : Type*} [Finite κ]
    (p : ι → ℕ) (R : ℕ) (hprime : ∀ i, Nat.Prime (p i))
    (hdiv : ∀ i, p i ∣ R) (hR : 2 ≤ R) (color : (ι → ℕ) → κ) :
    ∃ a : ℕ → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∃ c : κ,
      ∀ H : Finset (Finset ℕ), H.Nonempty →
        (∀ F ∈ H, F.Nonempty) → (∀ F ∈ H, ∀ G ∈ H, F ≠ G → Disjoint F G) →
        color (fun j => padicValNat (p j) (∏ F ∈ H, ∑ i ∈ F, a i)) = c := by
  classical
  let g : ℕ → κ := fun e => color (fun j => e * padicValNat (p j) R)
  obtain ⟨b, hbpos, hbinj, c, hc⟩ := exists_injective_mono_FS g
  let a : ℕ → ℕ := fun i => R ^ b.get i
  have hainj : Function.Injective a := by
    intro i j hij
    apply hbinj
    exact Nat.pow_right_injective hR hij
  have hapos : ∀ i, 0 < a i := by intro i; exact pow_pos (by omega) _
  refine ⟨a, hainj, hapos, c, ?_⟩
  intro H hH hne hdis
  obtain ⟨I, hI, hformula⟩ := valuation_mixed_formula p R hprime hdiv hR b.get hbinj H hne hdis
  dsimp [a]
  rw [hformula]
  exact hc I (hI hH)

#print axioms valuation_mixed_formula
#print axioms valuation_vector_mixed_infinite

/-- A finite coloring may simultaneously inspect a residue modulo `q` and
an arbitrary function of the valuation vector.  The witness has residue zero. -/
theorem valuation_periodic_infinite {ι κ : Type*} [Finite κ]
    (p : ι → ℕ) (R q : ℕ) (hprime : ∀ i, Nat.Prime (p i))
    (hdiv : ∀ i, p i ∣ R) (hR : 2 ≤ R) (hq : q ∣ R)
    (color : ℕ → (ι → ℕ) → κ) :
    ∃ a : ℕ → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∃ c : κ,
      ∀ F : Finset ℕ, F.Nonempty →
        color ((∑ i ∈ F, a i) % q) (fun j => padicValNat (p j) (∑ i ∈ F, a i)) = c ∧
        color ((∏ i ∈ F, a i) % q) (fun j => padicValNat (p j) (∏ i ∈ F, a i)) = c := by
  let phi : (ι → ℕ) → κ := color 0
  obtain ⟨a, hainj, hapos, haR, c, hc⟩ :=
    valuation_vector_infinite_divisible p R hprime hdiv hR phi
  refine ⟨a, hainj, hapos, c, ?_⟩
  intro F hF
  have hsum : q ∣ ∑ i ∈ F, a i :=
    Finset.dvd_sum (fun i _ => dvd_trans hq (haR i))
  obtain ⟨i, hi⟩ := hF
  have hprod : q ∣ ∏ i ∈ F, a i :=
    dvd_trans (dvd_trans hq (haR i)) (Finset.dvd_prod_of_mem a hi)
  simpa only [Nat.mod_eq_zero_of_dvd hsum, Nat.mod_eq_zero_of_dvd hprod, phi] using hc F ⟨i, hi⟩

#print axioms valuation_periodic_infinite

/-- Translate an injective indexed witness to exactly the `Finset A`
quantification used in the finite Erdős 172 specification. -/
theorem indexed_to_finset {κ : Type*} (chi : ℕ → κ) (a : ℕ → ℕ)
    (hainj : Function.Injective a) (hapos : ∀ i, 0 < a i)
    (c : κ) (hcolor : ∀ F : Finset ℕ, F.Nonempty →
      chi (∑ i ∈ F, a i) = c ∧ chi (∏ i ∈ F, a i) = c) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧
      ∀ S : Finset A, S.Nonempty →
        chi (∑ x ∈ S, (x : ℕ)) = c ∧ chi (∏ x ∈ S, (x : ℕ)) = c := by
  classical
  let A := (Finset.range m).image a
  have hcard : A.card = m := by simp [A, Finset.card_image_of_injective _ hainj]
  have hpos : ∀ x ∈ A, 0 < x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hapos i
  refine ⟨A, hcard, hpos, ?_⟩
  intro S hS
  have pre (x : A) : ∃ i, a i = (x : ℕ) := by
    have hx : (x : ℕ) ∈ A := x.property
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact ⟨i, hi⟩
  let index : A → ℕ := fun x => Classical.choose (pre x)
  have index_spec (x : A) : a (index x) = (x : ℕ) := Classical.choose_spec (pre x)
  have index_inj : Function.Injective index := by
    intro x y h
    apply Subtype.ext
    calc
      (x : ℕ) = a (index x) := (index_spec x).symm
      _ = a (index y) := by rw [h]
      _ = (y : ℕ) := index_spec y
  let F := S.image index
  have hF : F.Nonempty := Finset.image_nonempty.mpr hS
  have hs : (∑ i ∈ F, a i) = ∑ x ∈ S, (x : ℕ) := by
    dsimp [F]
    rw [Finset.sum_image index_inj.injOn]
    exact Finset.sum_congr rfl (fun x _ => index_spec x)
  have hp : (∏ i ∈ F, a i) = ∏ x ∈ S, (x : ℕ) := by
    dsimp [F]
    rw [Finset.prod_image index_inj.injOn]
    exact Finset.prod_congr rfl (fun x _ => index_spec x)
  have h := hcolor F hF
  simpa [hs, hp] using h

/-- A special case of the exact finite specification, for valuation colors. -/
theorem valuation_vector_finite {ι κ : Type*} [Finite κ]
    (p : ι → ℕ) (R : ℕ) (hprime : ∀ i, Nat.Prime (p i))
    (hdiv : ∀ i, p i ∣ R) (hR : 2 ≤ R) (color : (ι → ℕ) → κ) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧ ∃ c : κ,
      ∀ S : Finset A, S.Nonempty →
        color (fun j => padicValNat (p j) (∑ x ∈ S, (x : ℕ))) = c ∧
        color (fun j => padicValNat (p j) (∏ x ∈ S, (x : ℕ))) = c := by
  obtain ⟨a, hainj, hapos, c, hcolor⟩ :=
    valuation_vector_infinite p R hprime hdiv hR color
  let chi : ℕ → κ := fun n => color (fun j => padicValNat (p j) n)
  obtain ⟨A, hcard, hpos, hmono⟩ := indexed_to_finset chi a hainj hapos c hcolor m
  exact ⟨A, hcard, hpos, c, hmono⟩

/-- The exact finite-set statement for an arbitrary joint coloring of a
residue and a fixed family of prime valuations. -/
theorem valuation_periodic_finite {ι κ : Type*} [Finite κ]
    (p : ι → ℕ) (R q : ℕ) (hprime : ∀ i, Nat.Prime (p i))
    (hdiv : ∀ i, p i ∣ R) (hR : 2 ≤ R) (hq : q ∣ R)
    (color : ℕ → (ι → ℕ) → κ) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧ ∃ c : κ,
      ∀ S : Finset A, S.Nonempty →
        color ((∑ x ∈ S, (x : ℕ)) % q)
          (fun j => padicValNat (p j) (∑ x ∈ S, (x : ℕ))) = c ∧
        color ((∏ x ∈ S, (x : ℕ)) % q)
          (fun j => padicValNat (p j) (∏ x ∈ S, (x : ℕ))) = c := by
  obtain ⟨a, hainj, hapos, c, hcolor⟩ :=
    valuation_periodic_infinite p R q hprime hdiv hR hq color
  let chi : ℕ → κ := fun n => color (n % q) (fun j => padicValNat (p j) n)
  obtain ⟨A, hcard, hpos, hmono⟩ := indexed_to_finset chi a hainj hapos c hcolor m
  exact ⟨A, hcard, hpos, c, hmono⟩

/-- Every coloring depending only on a fixed finite family of prime
valuations and a fixed modulus has positive witnesses of every size. -/
theorem finite_primes_and_modulo {ι κ : Type*} [Fintype ι] [Finite κ]
    (p : ι → ℕ) (hprime : ∀ i, Nat.Prime (p i)) (q : ℕ) (hq : 0 < q)
    (color : ℕ → (ι → ℕ) → κ) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧ ∃ c : κ,
      ∀ S : Finset A, S.Nonempty →
        color ((∑ x ∈ S, (x : ℕ)) % q)
          (fun j => padicValNat (p j) (∑ x ∈ S, (x : ℕ))) = c ∧
        color ((∏ x ∈ S, (x : ℕ)) % q)
          (fun j => padicValNat (p j) (∏ x ∈ S, (x : ℕ))) = c := by
  classical
  let P : ℕ := ∏ i, p i
  let R : ℕ := 2 * q * P
  have hP : 0 < P := Finset.prod_pos (fun i _ => (hprime i).pos)
  have hqp : 0 < q * P := Nat.mul_pos hq hP
  have hR : 2 ≤ R := by dsimp [R]; nlinarith
  have hqR : q ∣ R := dvd_mul_of_dvd_left (dvd_mul_left q 2) P
  have hpR : ∀ i, p i ∣ R := by
    intro i
    have hd : p i ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    exact dvd_mul_of_dvd_right hd (2 * q)
  exact valuation_periodic_finite p R q hprime hpR hR hqR color m

#print axioms indexed_to_finset
#print axioms valuation_vector_finite
#print axioms valuation_periodic_finite
#print axioms finite_primes_and_modulo

end ValuationColors172
