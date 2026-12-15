import Submission.TreeBase

/-! # Counting digit tests over a full period -/
namespace Erdos66.Book
open Finset Real
noncomputable section

theorem Same.mono {B : Book} {I J : Finset ℕ} {x y : ℤ} (h : B.Same I x y)
    (sub : J ⊆ I) : B.Same J x y :=
  fun i hi ↦ h i (sub hi)

private lemma digit_coprime (B : Book) {i j : ℕ} (h : i ≠ j) :
    Nat.Coprime (B.D i) (B.D j) :=
  (Nat.coprime_primes (B.prime i) (B.prime j)).mpr (B.inj.ne h)

theorem same_iff (B : Book) (I : Finset ℕ) (x y : ℤ) :
    B.Same I x y ↔ x % (B.moduli I : ℤ) = y % (B.moduli I : ℤ) := by
  change B.Same I x y ↔ x ≡ y [ZMOD (B.moduli I : ℤ)]
  simp only [Same, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.modEq_iff_dvd, moduli, Nat.cast_prod]
  exact ⟨prod_dvd_of_coprime (fun _ _ _ _ h ↦ (B.digit_coprime h).isCoprime),
    fun h _ hi ↦ (dvd_prod_of_mem _ hi).trans h⟩

theorem crt (B : Book) (I : Finset ℕ) (f : ℕ → ℤ) :
    ∃ x : ℤ, ∀ i ∈ I, (x : ZMod (B.D i)) = (f i : ZMod (B.D i)) := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun i ↦ (f i : ZMod (B.D i)).val) B.D I
    (fun i _ ↦ (B.prime i).ne_zero) (fun _ _ _ _ h ↦ B.digit_coprime h)
  refine ⟨k, fun i hi ↦ ?_⟩
  rw [Int.cast_natCast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk i hi)).trans (ZMod.natCast_zmod_val _)

open scoped Classical in
/-- Express the coerced range of offsets in `pcount` as an integer interval. -/
private lemma pcount_ctr (B : Book) (I : Finset ℕ) (E : ℤ → Prop) (x : ℤ) :
    pcount (B.moduli I) E x = #(B.Ctr I (fun r ↦ E (x + r))) := by
  simp [pcount, Ctr, Int.Ico_eq_finset_map, filter_image, filter_map,
    card_image_of_injective _ Nat.cast_injective]

/-- A translated period enumerates each pair of an old residue and a new digit once. -/
private lemma period_sum (B : Book) {I : Finset ℕ} {i : ℕ} (hi : i ∉ I)
    (x : ℤ) (g : ℤ → ZMod (B.D i) → ℕ) :
    (∑ k ∈ Ico (0:ℤ) (B.moduli (insert i I) : ℤ),
      g ((x+k) % B.moduli I) ((x+k : ℤ) : ZMod (B.D i))) =
    ∑ r ∈ Ico (0:ℤ) (B.moduli I : ℤ), ∑ z, g r z := by
  let K := Ico (0:ℤ) (B.moduli (insert i I) : ℤ)
  let R := Ico (0:ℤ) (B.moduli I : ℤ)
  let f := fun k : ℤ ↦ ((x+k) % B.moduli I, ((x+k : ℤ) : ZMod (B.D i)))
  have hinj : Set.InjOn f K := by
    intro a ha b hb hab
    have hs : B.Same (insert i I) (x+a) (x+b) := by
      rw [Same, forall_mem_insert]
      exact ⟨congrArg Prod.snd hab, (B.same_iff I _ _).mpr (congrArg Prod.fst hab)⟩
    have hmod : a % (B.moduli (insert i I) : ℤ) = b % (B.moduli (insert i I) : ℤ) :=
      Int.ModEq.add_left_cancel' x ((B.same_iff _ _ _).mp hs)
    obtain ⟨ha, ha'⟩ := mem_Ico.mp ha
    obtain ⟨hb, hb'⟩ := mem_Ico.mp hb
    rwa [Int.emod_eq_of_lt ha ha', Int.emod_eq_of_lt hb hb'] at hmod
  have hfull : K.image f = R ×ˢ univ := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨k, _, rfl⟩ := mem_image.mp hp
      have hP : 0 < (B.moduli I : ℤ) := by exact_mod_cast B.moduli_pos I
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩,
        mem_univ _⟩
    · rw [card_image_of_injOn hinj, card_product, card_univ, ZMod.card]
      simp only [K, R, Int.card_Ico, sub_zero, Int.toNat_natCast, moduli, prod_insert hi]
      exact le_of_eq (mul_comm _ _)
  rw [← sum_product', ← hfull, sum_image hinj]

/-- Count extensions of the allowed old residues, using the digit set for each one. -/
private lemma split_count (B : Book) {I : Finset ℕ} {i : ℕ} (hi : i ∉ I)
    (x : ℤ) (P Q : ℤ → Prop) (S : ℤ → Finset (ZMod (B.D i)))
    (h : ∀ y : ℤ, P y ↔ Q (y % B.moduli I) ∧ (y : ZMod (B.D i)) ∈ S (y % B.moduli I)) :
    pcount (B.moduli (insert i I)) P x = ∑ r ∈ B.Ctr I Q, #(S r) := by
  classical
  let g (r : ℤ) (z : ZMod (B.D i)) : ℕ := if Q r ∧ z ∈ S r then 1 else 0
  rw [pcount_ctr, Ctr, card_filter]
  refine Eq.trans ?_ ((B.period_sum hi x g).trans ?_)
  · exact sum_congr rfl fun k _ ↦ by simp only [g, h]
  · rw [Ctr, sum_filter]
    refine sum_congr rfl fun r _ ↦ ?_
    by_cases hr : Q r <;> simp [g, hr]

private lemma Tests.iff_of_same {B : Book} {I : Finset ℕ} {E : ℕ → ℤ → Prop} {l u : ℕ → ℝ}
    (h : B.Tests I E l u) {x y : ℤ} (hxy : B.Same I x y) :
    (∀ i ∈ I, E i x) ↔ ∀ i ∈ I, E i y := by
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  obtain ⟨S, hS, -⟩ := h i hi y
  rw [hS x (hxy.mono (filter_subset ..)), hS y (fun _ _ ↦ rfl), hxy i hi]

theorem period_tree : PeriodTree := by
  intro B I E l u
  induction I using Finset.induction_on_max_value B.rank with
  | empty =>
    intro _ x
    simp [pcount, moduli]
  | insert i I hi hr ih =>
    intro hT x
    -- Even in case of a tie, the new digit is not a predecessor of any old one.
    have old : B.Tests I E l u := by
      intro j hj
      simpa only [pred, filter_insert, if_neg (not_lt.mpr (hr j hj))] using
        hT j (mem_insert_of_mem hj)
    have ih0 := ih old 0
    simp only [pcount_ctr, zero_add] at ih0
    choose S hS using hT i (mem_insert_self i I)
    have sub : B.pred (insert i I) i ⊆ I := by
      rw [pred, filter_insert, if_neg (lt_irrefl _)]
      exact filter_subset ..
    have hcount := B.split_count hi x (fun y ↦ ∀ j ∈ insert i I, E j y)
        (fun r ↦ ∀ j ∈ I, E j r) S (by
      intro y
      have hy : B.Same I y (y % B.moduli I) :=
        (B.same_iff I _ _).mpr (Int.emod_emod _ _).symm
      rw [forall_mem_insert, and_comm]
      exact and_congr (old.iff_of_same hy) ((hS _).1 y (hy.mono sub)))
    rw [hcount, Nat.cast_sum, prod_insert hi, prod_insert hi]
    obtain ⟨hl, hlS, hSu⟩ := (hS 0).2
    constructor
    · refine (mul_le_mul_of_nonneg_left ih0.1 hl).trans ?_
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun r _ ↦ (hS r).2.2.1
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left ih0.2 (hl.trans (hlS.trans hSu)))
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun r _ ↦ (hS r).2.2.2

end
end Erdos66.Book
