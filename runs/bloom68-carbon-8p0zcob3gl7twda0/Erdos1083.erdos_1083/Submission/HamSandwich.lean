import FormalConjecturesUtil

/-!
# Discrete Polynomial Ham Sandwich Theorem for Erdős Problem 1083

This module proves:
1. `restrictTotalDegree_finrank`:
   $\dim_{\mathbb{R}} \text{MvPolynomial.restrictTotalDegree } (\text{Fin } d)\, \mathbb{R}\, D = \binom{d + D}{D}$.
2. `discrete_ky_fan`, `borsuk_ulam_cube_boundary`, `borsuk_ulam_sphere`:
   combinatorial proof of Ky Fan / Tucker's Lemma on the centrally symmetric Kuhn triangulation of
   $\partial[-(N+1), N+1]^{m+1}$ and deduction of the Borsuk–Ulam theorem.
3. `exists_linear_ham_sandwich`, `exists_polynomial_ham_sandwich`:
   Stone–Tukey discrete linear and polynomial Ham Sandwich theorems via continuous clamp smoothing.
4. `exists_polynomial_cell_partition`:
   iterated $t$-bisection polynomial cell partitioning of a finite point set in $\mathbb{R}^d$.
-/

open Filter Topology MvPolynomial
open scoped Finset

namespace Erdos1083

/-
## Part 1: Dimension of Bounded-Degree Multivariate Polynomials
-/
section PolynomialDimension

private noncomputable def finsuppToMultisetRestricted {d D : ℕ} :
    {f : Fin d →₀ ℕ | (f.sum fun _ n ↦ n) ≤ D} ≃
      {m : Multiset (Fin d) // Multiset.card m ≤ D} :=
  Equiv.subtypeEquiv Multiset.toFinsupp.symm.toEquiv (by
    intro f
    simp [AddEquiv.toEquiv_eq_coe, Multiset.toFinsupp_symm_apply]
    rfl)

private lemma card_filterMap_eq_countP {α β : Type*} (f : α → Option β) (s : Multiset α) :
    Multiset.card (s.filterMap f) = Multiset.countP (fun a ↦ (f a).isSome) s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filterMap_cons, Multiset.countP_cons]
    cases h : f a <;> simp [ih]

private lemma multiset_decomposition_option {α : Type*} [DecidableEq α] (m : Multiset (Option α)) :
    m = (m.filterMap id).map Option.some +
      Multiset.replicate (m.count Option.none) Option.none := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    cases a with
    | none => simp [← ih]
    | some val => simpa [Multiset.cons_add]

private def multisetToSymOption {d D : ℕ} :
    {m : Multiset (Fin d) // Multiset.card m ≤ D} ≃ Sym (Option (Fin d)) D where
  toFun := fun ⟨m, hm⟩ ↦
    ⟨m.map Option.some + Multiset.replicate (D - m.card) Option.none, by
      simpa using Nat.add_sub_of_le hm⟩
  invFun := fun ⟨m', hm'⟩ ↦
    ⟨m'.filterMap id, by
      rw [← hm', card_filterMap_eq_countP]
      exact Multiset.countP_le_card _ _⟩
  left_inv := fun ⟨m, _hm⟩ ↦ by
    apply Subtype.ext
    simp only [Multiset.filterMap_add, Multiset.filterMap_map]
    have h1 : Multiset.filterMap (Option.some ∘ id) m = m := by
      induction m using Multiset.induction_on <;> simp
    erw [h1]
    simp only [add_eq_left, Multiset.eq_zero_iff_forall_notMem, Multiset.mem_filterMap,
      Multiset.mem_replicate, ne_eq, id_eq, exists_eq_right, reduceCtorEq, and_false,
      not_false_eq_true, implies_true]
  right_inv := fun ⟨m', hm'⟩ ↦ by
    apply Subtype.ext
    subst hm'
    dsimp only
    conv_rhs => rw [multiset_decomposition_option m']
    congr 2
    have hsplit : m'.card =
        m'.countP (fun x ↦ x.isSome) + m'.countP (fun x ↦ x.isNone) := by
      rw [Multiset.card_eq_countP_add_countP (fun x ↦ x.isSome)]
      congr; ext x; simp [Option.isNone]
    simp only [hsplit, Multiset.countP_eq_card_filter, Option.isNone_iff_eq_none,
      card_filterMap_eq_countP, id_eq, add_tsub_cancel_left, Multiset.count_eq_card_filter_eq]
    congr with x
    rw [eq_comm]

/-- Equivalence between exponent vectors in `Fin d →₀ ℕ` of total degree `≤ D` and
`Sym (Option (Fin d)) D`. -/
noncomputable def boundedDegreeMonomialsEquiv (d D : ℕ) :
    {f : Fin d →₀ ℕ | (f.sum fun _ n ↦ n) ≤ D} ≃ Sym (Option (Fin d)) D :=
  finsuppToMultisetRestricted.trans multisetToSymOption

/-- Number of monomials in `d` variables of total degree `≤ D` equals `(d + D).choose D`. -/
theorem card_boundedDegreeMonomials (d D : ℕ) :
    Nat.card {f : Fin d →₀ ℕ | (f.sum fun _ n ↦ n) ≤ D} = Nat.choose (d + D) D := by
  rw [Nat.card_congr (boundedDegreeMonomialsEquiv d D), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin, Nat.succ_add_sub_one]

/-- The real vector space of polynomials in `d` variables of total degree at most `D` has dimension
`(d + D).choose D`. -/
theorem restrictTotalDegree_finrank (d D : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ D) = Nat.choose (d + D) D := by
  let _ : Fintype {f : Fin d →₀ ℕ | (f.sum fun _ n ↦ n) ≤ D} :=
    Fintype.ofEquiv (Sym (Option (Fin d)) D) (boundedDegreeMonomialsEquiv d D).symm
  rw [MvPolynomial.restrictTotalDegree,
    Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℝ _),
    Fintype.card_congr (boundedDegreeMonomialsEquiv d D),
    Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin, Nat.succ_add_sub_one]

end PolynomialDimension

/-
## Part 2: Combinatorial Ky Fan / Tucker Lemma and Borsuk–Ulam Theorem
-/
section BorsukUlam

/-- Fixed-point-free involution on a finite set implies even cardinality. -/
private lemma even_card_of_involution {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    Even #S := by
  classical
  suffices ∀ n : ℕ, ∀ T : Finset α, #T = n →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f (f x) = x) → (∀ x ∈ T, f x ≠ x) → Even #T from
    this #S S rfl hmem hinv hne
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hcard hT_mem hT_inv hT_ne
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ T := hT_mem x hx
      have hfx_ne : f x ≠ x := hT_ne x hx
      have hfx_erase : f x ∈ T.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
      let T' : Finset α := (T.erase x).erase (f x)
      have hT'_card : #T' + 2 = #T := by
        have h1 : #(T.erase x) + 1 = #T := Finset.card_erase_add_one hx
        have h2 : #T' + 1 = #(T.erase x) := Finset.card_erase_add_one hfx_erase
        omega
      have hT'_lt : #T' < n := by omega
      have hT'_mem : ∀ y ∈ T', f y ∈ T' := by
        intro y hy
        obtain ⟨hy_ne_fx, hy_er⟩ := Finset.mem_erase.mp hy
        obtain ⟨hy_ne_x, hyT⟩ := Finset.mem_erase.mp hy_er
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hT_mem y hyT⟩⟩
        · intro hfy_eq_fx
          have := congrArg f hfy_eq_fx
          rw [hT_inv y hyT, hT_inv x hx] at this
          exact hy_ne_x this
        · intro hfy_eq_x
          have := congrArg f hfy_eq_x
          rw [hT_inv y hyT] at this
          exact hy_ne_fx this
      have hT'_sub : T' ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have heven : Even #T' := ih #T' hT'_lt T' rfl hT'_mem
        (fun y hy ↦ hT_inv y (hT'_sub hy)) (fun y hy ↦ hT_ne y (hT'_sub hy))
      rw [← hT'_card]
      exact heven.add ⟨1, rfl⟩

/-- A tuple of signed labels `v : Fin (m + 1) → Bool × ℕ` is alternating with initial sign `b₀`
if its magnitudes `(v ·).2` can be strictly sorted by a permutation `π` under which the signs
alternate starting with `b₀`. -/
private def altSign (b₀ : Bool) {m : ℕ} (v : Fin (m + 1) → Bool × ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin (m + 1)),
    StrictMono (fun q : Fin (m + 1) ↦ (v (π q)).2) ∧
    ∀ q : Fin (m + 1), (v (π q)).1 = bne b₀ (decide (Odd q.1))

private noncomputable instance decidableAltSign (b₀ : Bool) {m : ℕ} (v : Fin (m + 1) → Bool × ℕ) :
    Decidable (altSign b₀ v) :=
  Classical.propDecidable _

private lemma strictMono_perm_eq_refl {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : StrictMono σ) :
    σ = Equiv.refl (Fin n) := by
  apply Equiv.ext
  intro q
  apply le_antisymm
  · by_contra hlt
    replace hlt : σ q > q := lt_of_not_ge hlt
    have hid : ∀ x : Fin n, x ≤ σ x := StrictMono.id_le hσ
    have hsum : ∑ x : Fin n, (x : ℕ) = ∑ x : Fin n, (σ x : ℕ) :=
      (Equiv.sum_comp σ fun x : Fin n ↦ (x : ℕ)).symm
    have hle : ∀ x ∈ (Finset.univ : Finset (Fin n)), (x : ℕ) ≤ (σ x : ℕ) :=
      fun x _ ↦ hid x
    have hlt' : (q : ℕ) < (σ q : ℕ) := hlt
    have hstrict := Finset.sum_lt_sum hle ⟨q, Finset.mem_univ q, hlt'⟩
    omega
  · exact StrictMono.id_le hσ q

private lemma unique_strictMono_perm {n : ℕ} {f : Fin n → ℕ} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h₁ : StrictMono (fun q ↦ f (π₁ q))) (h₂ : StrictMono (fun q ↦ f (π₂ q))) :
    π₁ = π₂ := by
  have hrel : StrictMono (π₁.symm * π₂) := by
    intro a b hab
    by_contra hge
    replace hge : (π₁.symm * π₂) b ≤ (π₁.symm * π₂) a := le_of_not_gt hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have : a = b := ((π₁.symm * π₂).injective heq).symm
      exact hab.ne this
    · have hlt1 : f (π₁ ((π₁.symm * π₂) b)) < f (π₁ ((π₁.symm * π₂) a)) := h₁ hlt
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply] at hlt1
      exact (lt_asymm (h₂ hab) hlt1).elim
  have hid := strictMono_perm_eq_refl (π₁.symm * π₂) hrel
  apply Equiv.ext
  intro q
  have hq := congrArg (fun e : Equiv.Perm (Fin n) ↦ π₁ (e q)) hid
  simpa using hq.symm

private lemma altSign_not_both {m : ℕ} (v : Fin (m + 1) → Bool × ℕ) :
    ¬ (altSign true v ∧ altSign false v) := by
  rintro ⟨⟨π₁, h₁, hs₁⟩, ⟨π₂, h₂, hs₂⟩⟩
  have hπ : π₁ = π₂ := unique_strictMono_perm (f := fun q ↦ (v q).2) h₁ h₂
  subst hπ
  have ht := hs₁ 0
  have hf := hs₂ 0
  simp at ht hf
  rw [ht] at hf
  exact Bool.noConfusion hf

private lemma not_eq_bne_iff (a b c : Bool) : ((!a) = bne b c) ↔ (a = bne (!b) c) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma bne_ne_bne_not (b c : Bool) : bne b c ≠ bne b (!c) := by
  cases b <;> cases c <;> decide

private lemma bne_not_eq_of_ne (a b c d : Bool) (hne : a ≠ b) (hb : b = bne c d) :
    a = bne c (!d) := by
  revert hne hb
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma decide_odd_succ (n : ℕ) : decide (Odd (n + 1)) = !decide (Odd n) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : ¬ Odd (k + k) := by rintro ⟨m, hm⟩; omega
    simp [show Odd (k + k + 1) from ⟨k, by ring⟩, h2]
  · have h1 : Odd (2 * k + 1) := ⟨k, rfl⟩
    have h2 : ¬ Odd (2 * k + 1 + 1) := by rintro ⟨m, hm⟩; omega
    simp [h1, h2]

private lemma altSign_neg_iff {m : ℕ} (b₀ : Bool) (v : Fin (m + 1) → Bool × ℕ) :
    altSign b₀ (fun q ↦ (!(v q).1, (v q).2)) ↔ altSign (!b₀) v := by
  constructor <;> rintro ⟨π, hmono, hsign⟩ <;> refine ⟨π, hmono, fun q ↦ ?_⟩
  · exact (not_eq_bne_iff (v (π q)).1 b₀ (decide (Odd q.1))).mp (hsign q)
  · exact (not_eq_bne_iff (v (π q)).1 b₀ (decide (Odd q.1))).mpr (hsign q)

private lemma altSign_comp_perm {m : ℕ} (b₀ : Bool) (v : Fin (m + 1) → Bool × ℕ)
    (σ : Equiv.Perm (Fin (m + 1))) :
    altSign b₀ (v ∘ σ) ↔ altSign b₀ v := by
  constructor
  · rintro ⟨π, hmono, hsign⟩
    exact ⟨σ * π, hmono, hsign⟩
  · rintro ⟨π, hmono, hsign⟩
    exact ⟨σ.symm * π, by simpa [Function.comp_def] using hmono,
      by intro q; simpa using hsign q⟩

private lemma altSign_of_monotone {m : ℕ} (b₀ : Bool) {w : Fin (m + 1) → Bool × ℕ}
    (hmono : Monotone (fun q ↦ (w q).2)) :
    altSign b₀ w ↔
      StrictMono (fun q : Fin (m + 1) ↦ (w q).2) ∧
        ∀ q : Fin (m + 1), (w q).1 = bne b₀ (decide (Odd q.1)) := by
  constructor
  · rintro ⟨π, hstrict, hsign⟩
    have hπ_mono : StrictMono π := by
      intro a b hab
      by_contra hge
      have hle : (w (π b)).2 ≤ (w (π a)).2 := hmono (le_of_not_gt hge)
      exact (not_lt_of_ge hle (hstrict hab)).elim
    have hπ : π = Equiv.refl _ := strictMono_perm_eq_refl π hπ_mono
    subst hπ
    exact ⟨hstrict, hsign⟩
  · rintro ⟨hstrict, hsign⟩
    exact ⟨Equiv.refl _, hstrict, hsign⟩

private lemma succAbove_comp_eq_of_adj_eq {m : ℕ} {α : Type*} (w : Fin (m + 2) → α)
    (q₀ : Fin (m + 1)) (hq : w q₀.castSucc = w q₀.succ) :
    w ∘ q₀.castSucc.succAbove = w ∘ q₀.succ.succAbove := by
  ext j
  simp only [Function.comp_apply]
  rcases lt_trichotomy j q₀ with hlt | rfl | hgt
  · have h1 : j.castSucc < q₀.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
    have h2 : j.castSucc < q₀.succ := h1.trans q₀.castSucc_lt_succ
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
  · have h1 : ¬ j.castSucc < j.castSucc := lt_irrefl _
    have h2 : j.castSucc < j.succ := j.castSucc_lt_succ
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h1), Fin.succAbove_of_castSucc_lt _ _ h2]
    exact hq.symm
  · have h1 : q₀.castSucc ≤ j.castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hgt)
    have h2 : q₀.succ ≤ j.castSucc := hgt
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]

private lemma card_filter_pair_even {α : Type*} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] (a b : α) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hiff : P a ↔ P b) (hother : ∀ r ∈ s, r ≠ a → r ≠ b → ¬ P r) :
    Even #{r ∈ s | P r} := by
  by_cases hPa : P a
  · have hPb : P b := hiff.mp hPa
    have heq : {r ∈ s | P r} = {a, b} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr_mem, hPr⟩
        by_contra hne
        push Not at hne
        exact hother r hr_mem hne.1 hne.2 hPr
      · rintro (rfl | rfl)
        · exact ⟨ha, hPa⟩
        · exact ⟨hb, hPb⟩
    rw [heq, Finset.card_pair hab]
    exact ⟨1, rfl⟩
  · have hPb : ¬ P b := fun hb' ↦ hPa (hiff.mpr hb')
    have heq : {r ∈ s | P r} = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hr_mem
      by_cases hra : r = a
      · subst hra; exact hPa
      · by_cases hrb : r = b
        · subst hrb; exact hPb
        · exact hother r hr_mem hra hrb
    rw [heq, Finset.card_empty]
    exact Even.zero

/-- Ky Fan's Simplex Parity Lemma: for a complement-free tuple of `m + 2` signed labels,
the number of positively alternating `(m + 1)`-facets is odd iff the tuple itself is
alternating (positively or negatively). -/
private lemma ky_fan_simplex_parity {m : ℕ} (v : Fin (m + 2) → Bool × ℕ)
    (hno_comp : ∀ a b : Fin (m + 2), v a ≠ (!(v b).1, (v b).2)) :
    Odd #{r : Fin (m + 2) | altSign true (v ∘ r.succAbove)} ↔
      (altSign true v ∨ altSign false v) := by
  -- Sort `v` by `.2` using `Tuple.sort`, keeping `σ` opaque for fast kernel/whnf reduction
  obtain ⟨σ, hw_mono⟩ : ∃ σ : Equiv.Perm (Fin (m + 2)), Monotone (fun q ↦ ((v ∘ σ) q).2) :=
    ⟨Tuple.sort (fun j ↦ (v j).2), Tuple.monotone_sort (fun j ↦ (v j).2)⟩
  let w : Fin (m + 2) → Bool × ℕ := v ∘ σ
  have hw_nocomp : ∀ a b : Fin (m + 2), w a ≠ (!(w b).1, (w b).2) :=
    fun a b ↦ hno_comp (σ a) (σ b)
  -- Show facet count is invariant under `σ`
  have hfacet_perm : ∀ r : Fin (m + 2),
      altSign true (w ∘ r.succAbove) ↔ altSign true (v ∘ (σ r).succAbove) := by
    intro r
    -- `σ ∘ r.succAbove` and `(σ r).succAbove` are two embeddings `Fin (m + 1) ↪ Fin (m + 2)`
    -- with the exact same range `{x | x ≠ σ r}`
    have hrange : ∀ j : Fin (m + 1), σ (r.succAbove j) ≠ σ r :=
      fun j h ↦ r.succAbove_ne j (σ.injective h)
    let f : Fin (m + 1) → Fin (m + 1) := fun j ↦
      if h : (σ (r.succAbove j)).1 < (σ r).1 then
        ⟨(σ (r.succAbove j)).1, by omega⟩
      else
        ⟨(σ (r.succAbove j)).1 - 1, by
          have := (σ (r.succAbove j)).2
          have := Fin.val_ne_of_ne (hrange j)
          omega⟩
    have hf_spec : ∀ j : Fin (m + 1), (σ r).succAbove (f j) = σ (r.succAbove j) := by
      intro j
      have hne_val : (σ (r.succAbove j)).1 ≠ (σ r).1 := Fin.val_ne_of_ne (hrange j)
      dsimp only [f]
      split_ifs with h
      · have hlt : (⟨(σ (r.succAbove j)).1, by omega⟩ : Fin (m + 1)).castSucc < σ r := h
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
        rfl
      · have hle : σ r ≤ (⟨(σ (r.succAbove j)).1 - 1, by omega⟩ : Fin (m + 1)).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc]
          omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        ext; simp; omega
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 := congrArg (σ r).succAbove hab
      rw [hf_spec, hf_spec] at h1
      exact Fin.succAbove_right_injective (σ.injective h1)
    obtain ⟨πf, hπf⟩ : ∃ πf : Equiv.Perm (Fin (m + 1)), ∀ j, πf j = f j :=
      ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun _ ↦ rfl⟩
    have hcomp : w ∘ r.succAbove = (v ∘ (σ r).succAbove) ∘ πf := by
      funext j
      simp [w, hπf, hf_spec]
    rw [hcomp, altSign_comp_perm]
  have hcard_eq : #{r : Fin (m + 2) | altSign true (v ∘ r.succAbove)} =
      #{r : Fin (m + 2) | altSign true (w ∘ r.succAbove)} := by
    symm
    refine Finset.card_bij (fun r _ ↦ σ r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact (hfacet_perm r).mp hr
    · intro r₁ _ r₂ _ h
      exact σ.injective h
    · intro r' hr'
      refine ⟨σ.symm r', ?_, σ.apply_symm_apply r'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      rw [hfacet_perm, σ.apply_symm_apply]
      exact hr'
  rw [hcard_eq, ← altSign_comp_perm true v σ, ← altSign_comp_perm false v σ]
  change Odd #{r : Fin (m + 2) | altSign true (w ∘ r.succAbove)} ↔
    (altSign true w ∨ altSign false w)
  have hfacet_mono : ∀ r : Fin (m + 2), Monotone (fun j : Fin (m + 1) ↦ ((w ∘ r.succAbove) j).2) :=
    fun r ↦ hw_mono.comp (Fin.strictMono_succAbove r).monotone
  -- Check whether `w` has strictly increasing magnitudes
  by_cases hstrict : StrictMono (fun q : Fin (m + 2) ↦ (w q).2)
  · -- All facets also have strictly increasing magnitudes
    have hstrict_r : ∀ r : Fin (m + 2),
        StrictMono (fun j : Fin (m + 1) ↦ ((w ∘ r.succAbove) j).2) :=
      fun r ↦ hstrict.comp (Fin.strictMono_succAbove r)
    -- Check whether adjacent signs in `w` ever repeat
    by_cases hadj : ∃ q₀ : Fin (m + 1), (w q₀.castSucc).1 = (w q₀.succ).1
    · obtain ⟨q₀, hq₀⟩ := hadj
      have hnot_alt : ¬ (altSign true w ∨ altSign false w) := by
        rintro (ht | hf)
        · obtain ⟨_, hsign⟩ := (altSign_of_monotone true hw_mono).mp ht
          have h1 := hsign q₀.castSucc
          have h2 := hsign q₀.succ
          rw [hq₀] at h1
          have hodd : decide (Odd q₀.succ.1) = !decide (Odd q₀.castSucc.1) := by
            simp [Fin.val_succ, Fin.val_castSucc, decide_odd_succ]
          rw [hodd] at h2
          exact bne_ne_bne_not _ _ (h1.symm.trans h2)
        · obtain ⟨_, hsign⟩ := (altSign_of_monotone false hw_mono).mp hf
          have h1 := hsign q₀.castSucc
          have h2 := hsign q₀.succ
          rw [hq₀] at h1
          have hodd : decide (Odd q₀.succ.1) = !decide (Odd q₀.castSucc.1) := by
            simp [Fin.val_succ, Fin.val_castSucc, decide_odd_succ]
          rw [hodd] at h2
          exact bne_ne_bne_not _ _ (h1.symm.trans h2)
      have heven : Even #{r : Fin (m + 2) | altSign true (w ∘ r.succAbove)} := by
        refine card_filter_pair_even Finset.univ (fun r ↦ altSign true (w ∘ r.succAbove))
          q₀.castSucc q₀.succ (Finset.mem_univ _) (Finset.mem_univ _)
          q₀.castSucc_lt_succ.ne ?_ ?_
        · rw [altSign_of_monotone true (hfacet_mono _), altSign_of_monotone true (hfacet_mono _)]
          simp only [hstrict_r, true_and]
          have hsign_eq := succAbove_comp_eq_of_adj_eq (fun q ↦ (w q).1) q₀ hq₀
          constructor <;> intro h j
          · have h_eq : (w (q₀.castSucc.succAbove j)).1 = (w (q₀.succ.succAbove j)).1 :=
              congrFun hsign_eq j
            simpa [Function.comp_apply, ← h_eq] using h j
          · have h_eq : (w (q₀.castSucc.succAbove j)).1 = (w (q₀.succ.succAbove j)).1 :=
              congrFun hsign_eq j
            simpa [Function.comp_apply, h_eq] using h j
        · intro r _ hra hrb halt
          obtain ⟨_, hsign⟩ := (altSign_of_monotone true (hfacet_mono r)).mp halt
          have hra' : r.1 ≠ q₀.1 := Fin.val_ne_of_ne hra
          have hrb' : r.1 ≠ q₀.1 + 1 := Fin.val_ne_of_ne hrb
          have hr_lt_or_gt : r < q₀.castSucc ∨ q₀.succ < r := by
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
            omega
          rcases hr_lt_or_gt with hr_lt | hr_gt
          · -- `q₀.castSucc` and `q₀.succ` appear at `q₀ - 1` and `q₀` in `r.succAbove`
            have hq₀_pos : 0 < q₀.1 := by
              simp only [Fin.lt_def, Fin.val_castSucc] at hr_lt
              omega
            let j₀ : Fin (m + 1) := ⟨q₀.1 - 1, by omega⟩
            have hj1 : r.succAbove j₀ = q₀.castSucc := by
              have hle : r ≤ j₀.castSucc := by
                simp only [Fin.le_def, Fin.val_castSucc, j₀]
                simp only [Fin.lt_def, Fin.val_castSucc] at hr_lt
                omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle]
              ext; simp [j₀]; omega
            have hj2 : r.succAbove q₀ = q₀.succ := by
              have hle : r ≤ q₀.castSucc := le_of_lt hr_lt
              exact Fin.succAbove_of_le_castSucc r q₀ hle
            have hs1 := hsign j₀
            have hs2 := hsign q₀
            simp only [Function.comp_apply, hj1, hj2] at hs1 hs2
            rw [hq₀] at hs1
            have hodd : decide (Odd q₀.1) = !decide (Odd j₀.1) := by
              have : q₀.1 = j₀.1 + 1 := by simp [j₀]; omega
              rw [this, decide_odd_succ]
            rw [hodd] at hs2
            exact bne_ne_bne_not _ _ (hs1.symm.trans hs2)
          · -- `q₀.castSucc` and `q₀.succ` appear at `q₀` and `q₀ + 1` in `r.succAbove`
            have hq₀_lt : q₀.1 + 1 < m + 1 := by
              simp only [Fin.lt_def, Fin.val_succ] at hr_gt
              have := r.2
              omega
            let j₁ : Fin (m + 1) := ⟨q₀.1 + 1, hq₀_lt⟩
            have hj1 : r.succAbove q₀ = q₀.castSucc := by
              have hlt : q₀.castSucc < r := q₀.castSucc_lt_succ.trans hr_gt
              exact Fin.succAbove_of_castSucc_lt r q₀ hlt
            have hj2 : r.succAbove j₁ = q₀.succ := by
              have hlt : j₁.castSucc < r := by
                simp only [Fin.lt_def, Fin.val_castSucc, j₁]
                exact hr_gt
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
              ext; simp [j₁]
            have hs1 := hsign q₀
            have hs2 := hsign j₁
            simp only [Function.comp_apply, hj1, hj2] at hs1 hs2
            rw [hq₀] at hs1
            have hodd : decide (Odd j₁.1) = !decide (Odd q₀.1) := by
              simp [j₁, decide_odd_succ]
            rw [hodd] at hs2
            exact bne_ne_bne_not _ _ (hs1.symm.trans hs2)
      simp [Nat.not_odd_iff_even.mpr heven, hnot_alt]
    · -- No adjacent equal signs: `w` itself alternates!
      push Not at hadj
      have hw_alt_formula : ∀ k : ℕ, (hk : k < m + 2) →
          (w ⟨k, hk⟩).1 = bne (w 0).1 (decide (Odd k)) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hstep := hadj ⟨k, by omega⟩
          have hprev := ih (by omega)
          have hne : (w ⟨k + 1, hk⟩).1 ≠ (w ⟨k, by omega⟩).1 := fun h ↦ hstep h.symm
          have hodd : decide (Odd (k + 1)) = !decide (Odd k) := decide_odd_succ k
          rw [hodd]
          exact bne_not_eq_of_ne _ _ _ _ hne hprev
      have hw_alt : altSign (w 0).1 w := by
        rw [altSign_of_monotone (w 0).1 hw_mono]
        exact ⟨hstrict, fun q ↦ hw_alt_formula q.1 q.2⟩
      have hrhs : altSign true w ∨ altSign false w := by
        cases h0 : (w 0).1
        · exact Or.inr (h0 ▸ hw_alt)
        · exact Or.inl (h0 ▸ hw_alt)
      -- Count facets: if `(w 0).1 = true`, unique facet is `Fin.last (m + 1)`; else `0`
      have hodd_card : Odd #{r : Fin (m + 2) | altSign true (w ∘ r.succAbove)} := by
        cases h0 : (w 0).1
        · -- `(w 0).1 = false`: unique pos-alt facet is `r = 0`
          have heq : Finset.univ.filter (fun r : Fin (m + 2) ↦ altSign true (w ∘ r.succAbove)) =
              {0} := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rw [altSign_of_monotone true (hfacet_mono r)]
            simp only [hstrict_r r, true_and]
            constructor
            · intro hsign
              by_contra hr0
              have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
              -- At `j = 0`, `r.succAbove 0 = 0`, so sign is `(w 0).1 = false ≠ true`!
              have h0_lt : (0 : Fin (m + 1)).castSucc < r := by
                simp [Fin.lt_def, hr_pos]
              have hs0 := hsign 0
              rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt r 0 h0_lt, Fin.castSucc_zero,
                h0] at hs0
              simp at hs0
            · rintro rfl j
              simp only [Function.comp_apply, Fin.succAbove_zero]
              have := hw_alt_formula (j.1 + 1) j.succ.2
              have hj_eq : (⟨j.1 + 1, j.succ.2⟩ : Fin (m + 2)) = j.succ := Fin.ext rfl
              rw [hj_eq, h0] at this
              simpa [decide_odd_succ] using this
          rw [heq, Finset.card_singleton]
          exact odd_one
        · -- `(w 0).1 = true`: unique pos-alt facet is `r = Fin.last (m + 1)`
          have heq : Finset.univ.filter (fun r : Fin (m + 2) ↦ altSign true (w ∘ r.succAbove)) =
              {Fin.last (m + 1)} := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rw [altSign_of_monotone true (hfacet_mono r)]
            simp only [hstrict_r r, true_and]
            constructor
            · intro hsign
              by_contra hrlast
              have hr_lt : r.1 < m + 1 := by
                have := r.2
                have : r.1 ≠ m + 1 := fun h ↦ hrlast (Fin.ext h)
                omega
              by_cases hr0 : r = 0
              · subst hr0
                have hs0 := hsign 0
                simp only [Function.comp_apply, Fin.succAbove_zero] at hs0
                have hw1 := hw_alt_formula 1 (by omega)
                rw [h0] at hw1
                simp at hs0 hw1
                rw [hw1] at hs0
                exact Bool.false_ne_true hs0
              · have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
                let j₀ : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
                let j₁ : Fin (m + 1) := ⟨r.1, hr_lt⟩
                have hj0 : r.succAbove j₀ = ⟨r.1 - 1, by omega⟩ := by
                  have hlt : j₀.castSucc < r := by
                    simp only [Fin.lt_def, Fin.val_castSucc, j₀]
                    omega
                  rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
                  rfl
                have hj1 : r.succAbove j₁ = ⟨r.1 + 1, by omega⟩ := by
                  have hle : r ≤ j₁.castSucc := by simp [j₁]
                  rw [Fin.succAbove_of_le_castSucc _ _ hle]
                  rfl
                have hs0 := hsign j₀
                have hs1 := hsign j₁
                simp only [Function.comp_apply, hj0, hj1] at hs0 hs1
                have hw0 := hw_alt_formula (r.1 - 1) (by omega)
                have hw1 := hw_alt_formula (r.1 + 1) (by omega)
                -- `r - 1` and `r + 1` have the same parity, while `j₀` and `j₁` have opposite parity
                have hpar1 : decide (Odd (r.1 + 1)) = decide (Odd (r.1 - 1)) := by
                  have : r.1 + 1 = (r.1 - 1) + 1 + 1 := by omega
                  rw [this, decide_odd_succ, decide_odd_succ, Bool.not_not]
                have hpar2 : decide (Odd j₁.1) = !decide (Odd j₀.1) := by
                  have : j₁.1 = j₀.1 + 1 := by simp [j₀, j₁]; omega
                  rw [this, decide_odd_succ]
                rw [hw0] at hs0
                rw [hw1, hpar1] at hs1
                rw [hpar2] at hs1
                exact bne_ne_bne_not _ _ (hs0.symm.trans hs1)
            · rintro rfl j
              simp only [Function.comp_apply, Fin.succAbove_last]
              have := hw_alt_formula j.1 j.castSucc.2
              have hj_eq : (⟨j.1, j.castSucc.2⟩ : Fin (m + 2)) = j.castSucc := Fin.ext rfl
              rw [hj_eq, h0] at this
              simpa using this
          rw [heq, Finset.card_singleton]
          exact odd_one
      simp [hodd_card, hrhs]
  · -- `w` is monotone in `.2` but NOT `StrictMono`, so some adjacent pair has equal `.2`, hence equal `w`
    have hadj_eq : ∃ q₀ : Fin (m + 1), w q₀.castSucc = w q₀.succ := by
      have hnot : ¬ ∀ a b : Fin (m + 2), a < b → (w a).2 < (w b).2 := hstrict
      push Not at hnot
      obtain ⟨a, b, hab, hge⟩ := hnot
      have ha_lt : a.1 < m + 1 := by omega
      let q₀ : Fin (m + 1) := ⟨a.1, ha_lt⟩
      refine ⟨q₀, ?_⟩
      have hle1 : (w q₀.castSucc).2 ≤ (w q₀.succ).2 := hw_mono q₀.castSucc_lt_succ.le
      have hle2 : (w q₀.succ).2 ≤ (w b).2 := hw_mono (by simp [Fin.le_def, q₀]; omega)
      have hmag_eq : (w q₀.castSucc).2 = (w q₀.succ).2 := by
        have hwa : w q₀.castSucc = w a := by congr 1
        rw [hwa] at hle1 ⊢
        omega
      have hnc := hw_nocomp q₀.castSucc q₀.succ
      ext
      · by_contra hsign_ne
        apply hnc
        ext
        · cases h1 : (w q₀.castSucc).1 <;> cases h2 : (w q₀.succ).1 <;> simp_all
        · exact hmag_eq
      · exact hmag_eq
    obtain ⟨q₀, hq₀⟩ := hadj_eq
    have hnot_alt : ¬ (altSign true w ∨ altSign false w) := by
      rintro (ht | hf)
      · exact hstrict ((altSign_of_monotone true hw_mono).mp ht).1
      · exact hstrict ((altSign_of_monotone false hw_mono).mp hf).1
    have heven : Even #{r : Fin (m + 2) | altSign true (w ∘ r.succAbove)} := by
      refine card_filter_pair_even Finset.univ (fun r ↦ altSign true (w ∘ r.succAbove))
        q₀.castSucc q₀.succ (Finset.mem_univ _) (Finset.mem_univ _)
        q₀.castSucc_lt_succ.ne ?_ ?_
      · rw [succAbove_comp_eq_of_adj_eq w q₀ hq₀]
      · intro r _ hra hrb halt
        obtain ⟨hstrict_f, _⟩ := (altSign_of_monotone true (hfacet_mono r)).mp halt
        obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hra.symm
        obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq hrb.symm
        have hj_ne : j₁ ≠ j₂ := by
          intro h
          rw [h, hj₂] at hj₁
          exact q₀.castSucc_lt_succ.ne hj₁.symm
        have hmag_ne : ((w ∘ r.succAbove) j₁).2 ≠ ((w ∘ r.succAbove) j₂).2 :=
          hstrict_f.injective.ne hj_ne
        simp only [Function.comp_apply, hj₁, hj₂, hq₀] at hmag_ne
        exact hmag_ne rfl
    simp [Nat.not_odd_iff_even.mpr heven, hnot_alt]

/-- Sign bit `Bool` mapped to `±1 : ℤ`. -/
private def boolSign (b : Bool) : ℤ := if b then 1 else -1

private lemma boolSign_not (b : Bool) : boolSign (!b) = - boolSign b := by
  cases b <;> rfl

private lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> rfl

/-- Boundary `k`-simplex of `[-(N+1), N+1]^(k+1)` in the centrally symmetric Kuhn triangulation. -/
private structure BoundarySimplex (k N : ℕ) where
  s : Fin (k + 1) → Bool
  z : Fin (k + 1) → Fin (N + 1)
  σ : Equiv.Perm (Fin (k + 1))
  hz : z (σ 0) = Fin.last N
  deriving DecidableEq

private noncomputable instance fintypeBoundarySimplex (k N : ℕ) : Fintype (BoundarySimplex k N) :=
  Fintype.ofInjective
    (fun τ : BoundarySimplex k N ↦ (τ.s, τ.z, τ.σ))
    (fun a b h ↦ by
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      congr 1
      · exact h.1
      · exact h.2.1
      · exact h.2.2)

/-- The `k + 1` vertices in `Fin (k + 1) → ℤ` of a boundary `k`-simplex `τ`. -/
private def bvert {k N : ℕ} (τ : BoundarySimplex k N) (j : Fin (k + 1)) (i : Fin (k + 1)) : ℤ :=
  boolSign (τ.s i) * ((τ.z i : ℤ) + if (τ.σ.symm i).1 ≤ j.1 then 1 else 0)

/-- Antipodal involution on `BoundarySimplex k N`. -/
private def antipodeSimplex {k N : ℕ} (τ : BoundarySimplex k N) : BoundarySimplex k N where
  s := fun i ↦ !(τ.s i)
  z := τ.z
  σ := τ.σ
  hz := τ.hz

private lemma bvert_antipode {k N : ℕ} (τ : BoundarySimplex k N) (j : Fin (k + 1)) :
    bvert (antipodeSimplex τ) j = - bvert τ j := by
  ext i
  simp [bvert, antipodeSimplex, boolSign_not]

private lemma antipodeSimplex_involutive {k N : ℕ} (τ : BoundarySimplex k N) :
    antipodeSimplex (antipodeSimplex τ) = τ := by
  cases τ
  simp [antipodeSimplex]

private lemma bvert_mem_boundary {k N : ℕ} (τ : BoundarySimplex k N) (j : Fin (k + 1)) :
    (∀ i : Fin (k + 1), |bvert τ j i| ≤ (N : ℤ) + 1) ∧
      ∃ i : Fin (k + 1), |bvert τ j i| = (N : ℤ) + 1 := by
  refine ⟨fun i ↦ ?_, ⟨τ.σ 0, ?_⟩⟩
  · rw [bvert, abs_mul, abs_boolSign, one_mul, abs_of_nonneg]
    · have hz_lt : (τ.z i).1 < N + 1 := (τ.z i).2
      split_ifs <;> omega
    · split_ifs <;> omega
  · rw [bvert, abs_mul, abs_boolSign, one_mul, τ.hz]
    simp only [Equiv.symm_apply_apply, Fin.val_zero, zero_le, ↓reduceIte, Fin.val_last]
    exact abs_of_nonneg (by omega)

private lemma bvert_diff_le_one {k N : ℕ} (τ : BoundarySimplex k N)
    (j₁ j₂ : Fin (k + 1)) (i : Fin (k + 1)) :
    |bvert τ j₁ i - bvert τ j₂ i| ≤ 1 := by
  have h : bvert τ j₁ i - bvert τ j₂ i =
      boolSign (τ.s i) *
        ((if (τ.σ.symm i).1 ≤ j₁.1 then 1 else 0) -
          (if (τ.σ.symm i).1 ≤ j₂.1 then 1 else 0)) := by
    simp [bvert]
    ring
  rw [h, abs_mul, abs_boolSign, one_mul]
  split_ifs <;> norm_num

/-- Predicate identifying the unpaired equator `(k)`-facets of the upper hemisphere `H_+^(k+1)`. -/
private def isEquator {k N : ℕ} (τ : BoundarySimplex (k + 1) N) (r : Fin (k + 2)) : Prop :=
  r = Fin.last (k + 1) ∧ τ.σ (Fin.last (k + 1)) = Fin.last (k + 1) ∧ τ.z (Fin.last (k + 1)) = 0

private instance decidableIsEquator {k N : ℕ} (τ : BoundarySimplex (k + 1) N) (r : Fin (k + 2)) :
    Decidable (isEquator τ r) := by
  unfold isEquator
  infer_instance

/-- Cyclic rotation of indices `1, ..., k + 1` in `Fin (k + 2)` fixing `0`. -/
private def rotSucc (k : ℕ) : Equiv.Perm (Fin (k + 2)) :=
  Equiv.Perm.decomposeFin.symm (0, finRotate (k + 1))

private lemma rotSucc_zero (k : ℕ) : rotSucc k 0 = 0 := by
  simp [rotSucc]

private lemma rotSucc_symm_zero (k : ℕ) : (rotSucc k).symm 0 = 0 := by
  have h := congrArg (rotSucc k).symm (rotSucc_zero k)
  simpa using h.symm

private lemma rotSucc_succ (k : ℕ) (x : Fin (k + 1)) :
    rotSucc k x.succ = (finRotate (k + 1) x).succ := by
  simp [rotSucc]

private lemma rotSucc_last (k : ℕ) : rotSucc k (Fin.last (k + 1)) = 1 := by
  have hlast : Fin.last (k + 1) = (Fin.last k).succ := (Fin.succ_last k).symm
  rw [hlast, rotSucc_succ, finRotate_last, Fin.succ_zero_eq_one]

private lemma rotSucc_symm_one (k : ℕ) : (rotSucc k).symm 1 = Fin.last (k + 1) := by
  have h := congrArg (rotSucc k).symm (rotSucc_last k)
  simpa using h.symm

private lemma rotSucc_of_pos_lt {k : ℕ} {m : ℕ} (hm0 : 0 < m) (hmk : m < k + 1) :
    rotSucc k ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
  have heq : (⟨m, by omega⟩ : Fin (k + 2)) = (⟨m - 1, by omega⟩ : Fin (k + 1)).succ := by
    ext; simp; omega
  rw [heq, rotSucc_succ, finRotate_of_lt (by omega : m - 1 < k)]
  ext; simp; omega

private lemma rotSucc_symm_of_gt_one {k : ℕ} {m : ℕ} (hm1 : 1 < m) (hmk : m < k + 2) :
    (rotSucc k).symm ⟨m, hmk⟩ = ⟨m - 1, by omega⟩ := by
  apply (rotSucc k).injective
  rw [Equiv.apply_symm_apply, rotSucc_of_pos_lt (by omega) (by omega)]
  ext; simp; omega

/-- Combinatorial facet-pairing involution on non-equator `(τ, r)` in the upper hemisphere
`τ.s (Fin.last (k + 1)) = true`. -/
private def hemiAdj {k N : ℕ} (p : BoundarySimplex (k + 1) N × Fin (k + 2)) :
    BoundarySimplex (k + 1) N × Fin (k + 2) :=
  let τ := p.1
  let r := p.2
  if hr0 : r = 0 then
    if hz1 : τ.z (τ.σ 1) = Fin.last N then
      -- Branch 1a: corner ridge swap `0 ↔ 1`
      (⟨τ.s, τ.z, τ.σ * Equiv.swap (0 : Fin (k + 2)) 1, by simpa using hz1⟩, 0)
    else
      -- Branch 1b → Branch 3a: increment `z (σ 1)` and rotate `1 .. k + 1`
      have hlt : (τ.z (τ.σ 1)).1 < N := by
        have := (τ.z (τ.σ 1)).2
        have hne : (τ.z (τ.σ 1)).1 ≠ N := fun h ↦ hz1 (Fin.ext h)
        omega
      let z' := Function.update τ.z (τ.σ 1) ⟨(τ.z (τ.σ 1)).1 + 1, by omega⟩
      let σ' := τ.σ * rotSucc k
      have hz' : z' (σ' 0) = Fin.last N := by
        have h0 : σ' 0 = τ.σ 0 := by simp [σ', rotSucc_zero]
        have h01 : (0 : Fin (k + 2)) ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this
        have hne : τ.σ 0 ≠ τ.σ 1 := τ.σ.injective.ne h01
        dsimp only [z']
        rw [h0, Function.update_of_ne hne, τ.hz]
      (⟨τ.s, z', σ', hz'⟩, Fin.last (k + 1))
  else if hrlast : r = Fin.last (k + 1) then
    if hzl : τ.z (τ.σ (Fin.last (k + 1))) = 0 then
      -- Branch 3b: flip sign at `x_{σ(last)} = 0`
      let s' := Function.update τ.s (τ.σ (Fin.last (k + 1))) (!(τ.s (τ.σ (Fin.last (k + 1)))))
      (⟨s', τ.z, τ.σ, τ.hz⟩, Fin.last (k + 1))
    else
      -- Branch 3a → Branch 1b: decrement `z (σ (last))` and inverse-rotate `1 .. k + 1`
      have hpos : 0 < (τ.z (τ.σ (Fin.last (k + 1)))).1 :=
        Nat.pos_of_ne_zero (fun h ↦ hzl (Fin.ext h))
      let z' := Function.update τ.z (τ.σ (Fin.last (k + 1)))
        ⟨(τ.z (τ.σ (Fin.last (k + 1)))).1 - 1, by omega⟩
      let σ' := τ.σ * (rotSucc k).symm
      have hz' : z' (σ' 0) = Fin.last N := by
        have h0 : σ' 0 = τ.σ 0 := by simp [σ', rotSucc_symm_zero]
        have hlast_ne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) :=
          fun h ↦ by have := congrArg Fin.val h; simp at this
        have hne : τ.σ 0 ≠ τ.σ (Fin.last (k + 1)) := τ.σ.injective.ne hlast_ne
        dsimp only [z']
        rw [h0, Function.update_of_ne hne, τ.hz]
      (⟨τ.s, z', σ', hz'⟩, 0)
  else
    -- Branch 2 (`0 < r < k + 1`): interior swap `r ↔ r + 1`
    have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
    have hr_lt : r.1 < k + 1 := by
      have := r.2
      have : r.1 ≠ k + 1 := fun h ↦ hrlast (Fin.ext h)
      omega
    let r_next : Fin (k + 2) := ⟨r.1 + 1, by omega⟩
    let σ' := τ.σ * Equiv.swap r r_next
    have hz' : τ.z (σ' 0) = Fin.last N := by
      have h0_ne_r : (0 : Fin (k + 2)) ≠ r := Ne.symm hr0
      have h0_ne_rn : (0 : Fin (k + 2)) ≠ r_next :=
        fun h ↦ by have := congrArg Fin.val h; simp [r_next] at this
      have h0 : σ' 0 = τ.σ 0 := by
        simp only [σ', Equiv.Perm.coe_mul, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne h0_ne_r h0_ne_rn]
      rw [h0, τ.hz]
    (⟨τ.s, τ.z, σ', hz'⟩, r)

private lemma hemiAdj_props {k N : ℕ} (p : BoundarySimplex (k + 1) N × Fin (k + 2))
    (hs : p.1.s (Fin.last (k + 1)) = true) (hneq : ¬ isEquator p.1 p.2) :
    (hemiAdj p).1.s (Fin.last (k + 1)) = true ∧
      ¬ isEquator (hemiAdj p).1 (hemiAdj p).2 ∧
      hemiAdj (hemiAdj p) = p ∧
      hemiAdj p ≠ p ∧
      ∀ j : Fin (k + 1),
        bvert (hemiAdj p).1 ((hemiAdj p).2.succAbove j) = bvert p.1 (p.2.succAbove j) := by
  rcases p with ⟨τ, r⟩
  dsimp only at hs hneq ⊢
  have h01 : (0 : Fin (k + 2)) ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this
  have h0_ne_last : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hz1 : τ.z (τ.σ 1) = Fin.last N
    · -- Branch 1a
      have hadj : hemiAdj (τ, 0) =
          (⟨τ.s, τ.z, τ.σ * Equiv.swap (0 : Fin (k + 2)) 1, by simpa using hz1⟩, 0) := by
        simp only [hemiAdj, ↓reduceDIte, hz1]
      rw [hadj]
      refine ⟨hs, ?_, ?_, ?_, ?_⟩
      · rintro ⟨h, -, -⟩; exact h0_ne_last h
      · have hz0 : τ.z ((τ.σ * Equiv.swap (0 : Fin (k + 2)) 1) 1) = Fin.last N := by
          simpa using τ.hz
        simp only [hemiAdj, ↓reduceDIte, hz0]
        apply Prod.ext
        · cases τ with
          | mk s₁ z₁ σ₁ hz₁ =>
            simp only [BoundarySimplex.mk.injEq, true_and]
            simp [mul_assoc, Equiv.swap_mul_self]
        · rfl
      · intro heq
        have hσ := congrArg (fun q ↦ q.1.σ 0) heq
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at hσ
        exact τ.σ.injective.ne h01 hσ.symm
      · intro j
        ext i
        simp only [Fin.succAbove_zero, bvert]
        congr 2
        have hsymm : (τ.σ * Equiv.swap (0 : Fin (k + 2)) 1).symm i =
            Equiv.swap (0 : Fin (k + 2)) 1 (τ.σ.symm i) := rfl
        rw [hsymm]
        by_cases hp0 : τ.σ.symm i = 0
        · simp [hp0]
        · by_cases hp1 : τ.σ.symm i = 1
          · simp [hp1]
          · rw [Equiv.swap_apply_of_ne_of_ne hp0 hp1]
    · -- Branch 1b
      have hlt : (τ.z (τ.σ 1)).1 < N := by
        have := (τ.z (τ.σ 1)).2
        have hne : (τ.z (τ.σ 1)).1 ≠ N := fun h ↦ hz1 (Fin.ext h)
        omega
      let z' := Function.update τ.z (τ.σ 1) ⟨(τ.z (τ.σ 1)).1 + 1, by omega⟩
      let σ' := τ.σ * rotSucc k
      have hz' : z' (σ' 0) = Fin.last N := by
        have h0 : σ' 0 = τ.σ 0 := by simp [σ', rotSucc_zero]
        have hne : τ.σ 0 ≠ τ.σ 1 := τ.σ.injective.ne h01
        dsimp only [z']
        rw [h0, Function.update_of_ne hne, τ.hz]
      have hadj : hemiAdj (τ, 0) = (⟨τ.s, z', σ', hz'⟩, Fin.last (k + 1)) := by
        simp only [hemiAdj, ↓reduceDIte, hz1]
        rfl
      rw [hadj]
      have hσ'_last : σ' (Fin.last (k + 1)) = τ.σ 1 := by
        simp [σ', rotSucc_last]
      have hz'_last_ne0 : z' (σ' (Fin.last (k + 1))) ≠ 0 := by
        dsimp only [z']
        rw [hσ'_last, Function.update_self]
        intro h
        have := congrArg Fin.val h
        simp at this
      refine ⟨hs, ?_, ?_, ?_, ?_⟩
      · rintro ⟨-, hσ_eq, hz_eq⟩
        rw [hσ_eq] at hz'_last_ne0
        exact hz'_last_ne0 hz_eq
      · have hlast_ne0 : (Fin.last (k + 1) : Fin (k + 2)) ≠ 0 := h0_ne_last.symm
        simp only [hemiAdj, hlast_ne0, ↓reduceDIte, hz'_last_ne0]
        apply Prod.ext
        · cases τ with
          | mk s₁ z₁ σ₁ hz₁ =>
            dsimp only [z', σ'] at hσ'_last ⊢
            simp only [BoundarySimplex.mk.injEq, true_and]
            refine ⟨?_, ?_⟩
            · funext i
              by_cases hi : i = (σ₁ * rotSucc k) (Fin.last (k + 1))
              · rw [hi, Function.update_self]
                apply Fin.ext
                dsimp only
                rw [hσ'_last, Function.update_self]
                simp
              · rw [Function.update_of_ne hi]
                rw [hσ'_last] at hi
                rw [Function.update_of_ne hi]
            · apply Equiv.ext; intro x; simp
        · rfl
      · intro heq
        have hr := congrArg Prod.snd heq
        exact h0_ne_last.symm hr
      · intro j
        ext i
        simp only [Fin.succAbove_last, Fin.succAbove_zero, bvert]
        congr 1
        have hsymm : σ'.symm i = (rotSucc k).symm (τ.σ.symm i) := rfl
        rw [hsymm]
        let p := τ.σ.symm i
        change (z' i : ℤ) + (if ((rotSucc k).symm p).1 ≤ j.castSucc.1 then 1 else 0) =
          (τ.z i : ℤ) + (if p.1 ≤ j.succ.1 then 1 else 0)
        by_cases hp0 : p = 0
        · have hi_ne : i ≠ τ.σ 1 := by
            intro h; apply h01
            have hp_eq : p = 1 := by dsimp [p]; rw [h, Equiv.symm_apply_apply]
            exact hp0.symm.trans hp_eq
          rw [hp0, rotSucc_symm_zero]
          simp [z', Function.update_of_ne hi_ne]
        · by_cases hp1 : p = 1
          · have hi_eq : i = τ.σ 1 := by
              have := congrArg τ.σ hp1
              simpa [p] using this
            rw [hp1, rotSucc_symm_one, hi_eq]
            have hj_lt : ¬ k + 1 ≤ j.1 := not_le_of_gt j.2
            have h1_le : 1 ≤ j.succ.1 := by simp [Fin.val_succ]
            simp only [z', Function.update_self, Fin.val_last, Fin.val_castSucc, hj_lt,
              ↓reduceIte, Fin.val_one, h1_le]
            push_cast
            ring
          · have hi_ne : i ≠ τ.σ 1 := by
              intro h; apply hp1; simp [p, h]
            have hp_gt1 : 1 < p.1 := by
              have : p.1 ≠ 0 := fun h ↦ hp0 (Fin.ext h)
              have : p.1 ≠ 1 := fun h ↦ hp1 (Fin.ext h)
              omega
            have hrot := rotSucc_symm_of_gt_one hp_gt1 p.2
            rw [show p = ⟨p.1, p.2⟩ from rfl, hrot]
            simp only [z', Function.update_of_ne hi_ne, Fin.val_castSucc, Fin.val_succ]
            have hiff : (p.1 - 1 ≤ j.1) ↔ (p.1 ≤ j.1 + 1) := by omega
            simp [hiff]
  · by_cases hrlast : r = Fin.last (k + 1)
    · subst hrlast
      by_cases hzl : τ.z (τ.σ (Fin.last (k + 1))) = 0
      · -- Branch 3b
        let s' := Function.update τ.s (τ.σ (Fin.last (k + 1))) (!(τ.s (τ.σ (Fin.last (k + 1)))))
        have hadj : hemiAdj (τ, Fin.last (k + 1)) = (⟨s', τ.z, τ.σ, τ.hz⟩, Fin.last (k + 1)) := by
          simp only [hemiAdj, hr0, ↓reduceDIte, hzl]
          rfl
        rw [hadj]
        have hσ_ne : τ.σ (Fin.last (k + 1)) ≠ Fin.last (k + 1) := by
          intro hσ_eq
          have hzl' : τ.z (Fin.last (k + 1)) = 0 := hσ_eq ▸ hzl
          exact hneq ⟨rfl, hσ_eq, hzl'⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [s']
          rw [Function.update_of_ne hσ_ne.symm]
          exact hs
        · rintro ⟨-, hσ_eq, -⟩
          exact hσ_ne hσ_eq
        · simp only [hemiAdj, hr0, ↓reduceDIte, hzl]
          apply Prod.ext
          · cases τ with
            | mk s₁ z₁ σ₁ hz₁ =>
              dsimp only [s']
              simp only [BoundarySimplex.mk.injEq, and_true]
              ext i
              by_cases hi : i = σ₁ (Fin.last (k + 1))
              · subst hi; simp
              · simp [hi]
          · rfl
        · intro heq
          have hs_eq := congrArg (fun q ↦ q.1.s (τ.σ (Fin.last (k + 1)))) heq
          simp [s'] at hs_eq
        · intro j
          ext i
          simp only [Fin.succAbove_last, bvert, s']
          by_cases hi : i = τ.σ (Fin.last (k + 1))
          · subst hi
            have hsymm : τ.σ.symm (τ.σ (Fin.last (k + 1))) = Fin.last (k + 1) :=
              Equiv.symm_apply_apply _ _
            have hj_lt : ¬ k + 1 ≤ j.1 := not_le_of_gt j.2
            simp [hsymm, hzl, hj_lt]
          · simp [Function.update_of_ne hi]
      · -- Branch 3a
        have hpos : 0 < (τ.z (τ.σ (Fin.last (k + 1)))).1 :=
          Nat.pos_of_ne_zero (fun h ↦ hzl (Fin.ext h))
        let z' := Function.update τ.z (τ.σ (Fin.last (k + 1)))
          ⟨(τ.z (τ.σ (Fin.last (k + 1)))).1 - 1, by omega⟩
        let σ' := τ.σ * (rotSucc k).symm
        have hz' : z' (σ' 0) = Fin.last N := by
          have h0 : σ' 0 = τ.σ 0 := by simp [σ', rotSucc_symm_zero]
          have hne : τ.σ 0 ≠ τ.σ (Fin.last (k + 1)) := τ.σ.injective.ne h0_ne_last
          dsimp only [z']
          rw [h0, Function.update_of_ne hne, τ.hz]
        have hadj : hemiAdj (τ, Fin.last (k + 1)) = (⟨τ.s, z', σ', hz'⟩, 0) := by
          simp only [hemiAdj, hr0, ↓reduceDIte, hzl]
          rfl
        rw [hadj]
        have hσ'1 : σ' 1 = τ.σ (Fin.last (k + 1)) := by
          simp [σ', rotSucc_symm_one]
        have hz'1_ne : z' (σ' 1) ≠ Fin.last N := by
          dsimp only [z']
          rw [hσ'1, Function.update_self]
          intro h
          have hval : (τ.z (τ.σ (Fin.last (k + 1)))).1 - 1 = N := congrArg Fin.val h
          have := (τ.z (τ.σ (Fin.last (k + 1)))).2
          omega
        refine ⟨hs, ?_, ?_, ?_, ?_⟩
        · rintro ⟨h, -, -⟩; exact h0_ne_last h
        · simp only [hemiAdj, ↓reduceDIte, hz'1_ne]
          apply Prod.ext
          · cases τ with
            | mk s₁ z₁ σ₁ hz₁ =>
              dsimp only [z', σ'] at hσ'1 ⊢
              simp only [BoundarySimplex.mk.injEq, true_and]
              refine ⟨?_, ?_⟩
              · funext i
                by_cases hi : i = (σ₁ * (rotSucc k).symm) 1
                · rw [hi, Function.update_self]
                  apply Fin.ext
                  dsimp only at hpos ⊢
                  rw [hσ'1, Function.update_self]
                  dsimp only
                  omega
                · rw [Function.update_of_ne hi]
                  rw [hσ'1] at hi
                  rw [Function.update_of_ne hi]
              · apply Equiv.ext; intro x; simp
          · rfl
        · intro heq
          have hr := congrArg Prod.snd heq
          exact h0_ne_last hr
        · intro j
          ext i
          simp only [Fin.succAbove_zero, Fin.succAbove_last, bvert]
          congr 1
          have hsymm : σ'.symm i = rotSucc k (τ.σ.symm i) := by
            simp [σ', Equiv.Perm.mul_def]
          rw [hsymm]
          let p := τ.σ.symm i
          change (z' i : ℤ) + (if (rotSucc k p).1 ≤ j.succ.1 then 1 else 0) =
            (τ.z i : ℤ) + (if p.1 ≤ j.castSucc.1 then 1 else 0)
          by_cases hp0 : p = 0
          · have hi_ne : i ≠ τ.σ (Fin.last (k + 1)) := by
              intro h; apply h0_ne_last
              have hp_eq : p = Fin.last (k + 1) := by
                dsimp [p]; rw [h, Equiv.symm_apply_apply]
              exact hp0.symm.trans hp_eq
            rw [hp0, rotSucc_zero]
            simp [z', Function.update_of_ne hi_ne]
          · by_cases hplast : p = Fin.last (k + 1)
            · have hi_eq : i = τ.σ (Fin.last (k + 1)) := by
                have := congrArg τ.σ hplast
                simpa [p] using this
              rw [hplast, rotSucc_last, hi_eq]
              have hj_lt : ¬ k + 1 ≤ j.1 := not_le_of_gt j.2
              have h1_le : 1 ≤ j.succ.1 := by simp [Fin.val_succ]
              simp only [z', Function.update_self, Fin.val_one, h1_le, ↓reduceIte,
                Fin.val_last, Fin.val_castSucc, hj_lt]
              omega
            · have hi_ne : i ≠ τ.σ (Fin.last (k + 1)) := by
                intro h; apply hplast; simp [p, h]
              have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero (fun h ↦ hp0 (Fin.ext h))
              have hp_lt : p.1 < k + 1 := by
                have := p.2
                have : p.1 ≠ k + 1 := fun h ↦ hplast (Fin.ext h)
                omega
              have hrot := rotSucc_of_pos_lt hp_pos hp_lt
              rw [show p = ⟨p.1, p.2⟩ from rfl, hrot]
              simp [z', Function.update_of_ne hi_ne, Fin.val_succ, Fin.val_castSucc]
    · -- Branch 2 (`0 < r < k + 1`)
      have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
      have hr_lt : r.1 < k + 1 := by
        have := r.2
        have : r.1 ≠ k + 1 := fun h ↦ hrlast (Fin.ext h)
        omega
      let r_next : Fin (k + 2) := ⟨r.1 + 1, by omega⟩
      let σ' := τ.σ * Equiv.swap r r_next
      have hz' : τ.z (σ' 0) = Fin.last N := by
        have h0_ne_r : (0 : Fin (k + 2)) ≠ r := Ne.symm hr0
        have h0_ne_rn : (0 : Fin (k + 2)) ≠ r_next :=
          fun h ↦ by have := congrArg Fin.val h; simp [r_next] at this
        have h0 : σ' 0 = τ.σ 0 := by
          simp only [σ', Equiv.Perm.coe_mul, Function.comp_apply]
          rw [Equiv.swap_apply_of_ne_of_ne h0_ne_r h0_ne_rn]
        rw [h0, τ.hz]
      have hadj : hemiAdj (τ, r) = (⟨τ.s, τ.z, σ', hz'⟩, r) := by
        simp only [hemiAdj, hr0, hrlast, ↓reduceDIte]
        rfl
      rw [hadj]
      have hr_ne_rn : r ≠ r_next :=
        fun h ↦ by have := congrArg Fin.val h; simp [r_next] at this
      refine ⟨hs, ?_, ?_, ?_, ?_⟩
      · rintro ⟨h, -, -⟩; exact hrlast h
      · cases τ with
        | mk s₁ z₁ σ₁ hz₁ =>
          dsimp only [hemiAdj]
          simp only [hr0, hrlast, ↓reduceDIte]
          apply Prod.ext
          · dsimp only [σ']
            simp only [BoundarySimplex.mk.injEq, true_and]
            apply Equiv.ext; intro x; simp [r_next]
          · rfl
      · intro heq
        have hσ := congrArg (fun q ↦ q.1.σ r) heq
        simp only [σ', Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at hσ
        exact τ.σ.injective.ne hr_ne_rn hσ.symm
      · intro j
        ext i
        simp only [bvert]
        congr 2
        have hsymm : σ'.symm i = Equiv.swap r r_next (τ.σ.symm i) := rfl
        rw [hsymm]
        let m := (r.succAbove j).1
        have hm_ne_r : m ≠ r.1 := Fin.val_ne_of_ne (r.succAbove_ne j)
        by_cases hp_r : τ.σ.symm i = r
        · have hiff : (r.1 + 1 ≤ m) ↔ (r.1 ≤ m) := by omega
          simp [hp_r, r_next, m, hiff]
        · by_cases hp_rn : τ.σ.symm i = r_next
          · have hiff : (r.1 ≤ m) ↔ (r.1 + 1 ≤ m) := by omega
            simp [hp_rn, r_next, m, hiff]
          · simp [Equiv.swap_apply_of_ne_of_ne hp_r hp_rn]

/-- Bijection between equator `(k)`-facets of `H_+^(k+1)` and `BoundarySimplex k N`. -/
private noncomputable def equatorEquiv (k N : ℕ) :
    {p : BoundarySimplex (k + 1) N × Fin (k + 2) //
      p.1.s (Fin.last (k + 1)) = true ∧ isEquator p.1 p.2} ≃ BoundarySimplex k N where
  toFun := fun ⟨⟨τ, _r⟩, ⟨_hs, _, hσ_last, _hz_last⟩⟩ ↦
    have hne : ∀ i : Fin (k + 1), τ.σ i.castSucc ≠ Fin.last (k + 1) := by
      intro i h
      dsimp only at hσ_last
      rw [← hσ_last] at h
      exact (Fin.castSucc_lt_last i).ne (τ.σ.injective h)
    let f : Fin (k + 1) → Fin (k + 1) := fun i ↦ Fin.castPred (τ.σ i.castSucc) (hne i)
    have hf_spec : ∀ i : Fin (k + 1), (f i).castSucc = τ.σ i.castSucc :=
      fun i ↦ Fin.castSucc_castPred (τ.σ i.castSucc) (hne i)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 := congrArg Fin.castSucc hab
      rw [hf_spec, hf_spec] at h1
      exact Fin.castSucc_injective _ (τ.σ.injective h1)
    let σ₀ : Equiv.Perm (Fin (k + 1)) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hz₀ : (fun i : Fin (k + 1) ↦ τ.z i.castSucc) (σ₀ 0) = Fin.last N := by
      dsimp only
      have h0 : (σ₀ 0).castSucc = τ.σ 0 := by simpa [σ₀] using hf_spec 0
      rw [h0, τ.hz]
    ⟨fun i ↦ τ.s i.castSucc, fun i ↦ τ.z i.castSucc, σ₀, hz₀⟩
  invFun := fun τ₀ ↦
    let σ' : Equiv.Perm (Fin (k + 2)) :=
      (Equiv.permCongr finSuccEquivLast.symm) (Equiv.optionCongr τ₀.σ)
    have hσ'_cast : ∀ i : Fin (k + 1), σ' i.castSucc = (τ₀.σ i).castSucc := by
      intro i
      simp [σ', Equiv.permCongr_apply]
    have hσ'_last : σ' (Fin.last (k + 1)) = Fin.last (k + 1) := by
      simp [σ', Equiv.permCongr_apply]
    let s' : Fin (k + 2) → Bool := @Fin.snoc (k + 1) (fun _ ↦ Bool) τ₀.s true
    let z' : Fin (k + 2) → Fin (N + 1) := @Fin.snoc (k + 1) (fun _ ↦ Fin (N + 1)) τ₀.z 0
    have hz' : z' (σ' 0) = Fin.last N := by
      have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [h0, hσ'_cast 0]
      simp [z', τ₀.hz]
    ⟨(⟨s', z', σ', hz'⟩, Fin.last (k + 1)),
      ⟨by simp [s'], rfl, hσ'_last, by simp [z']⟩⟩
  left_inv := by
    rintro ⟨⟨τ, r⟩, ⟨hs, hr_eq, hσ_last, hz_last⟩⟩
    dsimp only at hs hr_eq hσ_last hz_last
    subst hr_eq
    apply Subtype.ext
    apply Prod.ext
    · cases τ with
      | mk s₁ z₁ σ₁ hz₁ =>
        dsimp only at hs hσ_last hz_last ⊢
        simp only [BoundarySimplex.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [hs]
          · simp
        · ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [hz_last]
          · simp
        · apply Equiv.ext
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [Equiv.permCongr_apply, hσ_last]
          · simp [Equiv.permCongr_apply]
    · rfl
  right_inv := fun τ₀ ↦ by
    cases τ₀ with
    | mk s₀ z₀ σ₀ hz₀ =>
      simp only [BoundarySimplex.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · ext i; simp
      · ext i; simp
      · apply Equiv.ext
        intro i
        apply Fin.castSucc_injective (k + 1)
        simp [Equiv.permCongr_apply]

private lemma equatorEquiv_symm_bvert {k N : ℕ} (τ₀ : BoundarySimplex k N) (j : Fin (k + 1)) :
    bvert ((equatorEquiv k N).symm τ₀).1.1 (((equatorEquiv k N).symm τ₀).1.2.succAbove j) =
      @Fin.snoc (k + 1) (fun _ ↦ ℤ) (bvert τ₀ j) 0 := by
  have hr_last : ((equatorEquiv k N).symm τ₀).1.2 = Fin.last (k + 1) := rfl
  rw [hr_last, Fin.succAbove_last]
  ext i
  refine Fin.lastCases ?_ (fun q ↦ ?_) i
  · simp only [Fin.snoc_last, bvert]
    have hσ_last : ((equatorEquiv k N).symm τ₀).1.1.σ.symm (Fin.last (k + 1)) =
        Fin.last (k + 1) := by
      apply ((equatorEquiv k N).symm τ₀).1.1.σ.injective
      rw [Equiv.apply_symm_apply]
      exact ((equatorEquiv k N).symm τ₀).2.2.2.1.symm
    have hz_last : ((equatorEquiv k N).symm τ₀).1.1.z (Fin.last (k + 1)) = 0 :=
      ((equatorEquiv k N).symm τ₀).2.2.2.2
    have hj_lt : ¬ k + 1 ≤ j.1 := not_le_of_gt j.2
    simp [hσ_last, hz_last, hj_lt]
  · simp only [Fin.snoc_castSucc, bvert, equatorEquiv]
    have hsymm : (((Equiv.permCongr finSuccEquivLast.symm) (Equiv.optionCongr τ₀.σ)).symm
        q.castSucc) = (τ₀.σ.symm q).castSucc := by
      apply ((Equiv.permCongr finSuccEquivLast.symm) (Equiv.optionCongr τ₀.σ)).injective
      simp [Equiv.permCongr_apply]
    simp [hsymm]

/-- Inductive parity theorem on `BoundarySimplex k N`: for any antipodal labeling
`λ : (Fin (k + 1) → ℤ) → Bool × ℕ` with no complementary edge on `BoundarySimplex k N`,
the number of positively alternating boundary `k`-simplices is odd. -/
private theorem odd_card_posAlt_boundary (k N : ℕ)
    (lam : (Fin (k + 1) → ℤ) → Bool × ℕ)
    (hantip : ∀ x : Fin (k + 1) → ℤ,
      (∀ i, |x i| ≤ (N : ℤ) + 1) → (∃ i, |x i| = (N : ℤ) + 1) →
        lam (-x) = (!(lam x).1, (lam x).2))
    (hnocomp : ∀ (τ : BoundarySimplex k N) (a b : Fin (k + 1)),
      lam (bvert τ b) ≠ (!(lam (bvert τ a)).1, (lam (bvert τ a)).2)) :
    Odd #{τ : BoundarySimplex k N | altSign true (fun j ↦ lam (bvert τ j))} := by
  induction k with
  | zero =>
    have hi0 : ∀ i : Fin (0 + 1), i = 0 := fun i ↦ Fin.ext (by omega)
    let τ_pos : BoundarySimplex 0 N := ⟨fun _ ↦ true, fun _ ↦ Fin.last N, Equiv.refl _, rfl⟩
    let τ_neg : BoundarySimplex 0 N := antipodeSimplex τ_pos
    have huniv : (Finset.univ : Finset (BoundarySimplex 0 N)) = {τ_pos, τ_neg} := by
      ext τ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hs0 : τ.s 0
      · right
        cases τ with
        | mk s z σ hz =>
          have hσ : σ = Equiv.refl _ := by apply Equiv.ext; intro i; rw [hi0 (σ i), hi0 i]; rfl
          subst hσ
          have hz' : z = fun _ ↦ Fin.last N := by funext i; rw [hi0 i]; exact hz
          have hs' : s = fun _ ↦ false := by funext i; rw [hi0 i]; exact hs0
          subst hz' hs'
          rfl
      · left
        cases τ with
        | mk s z σ hz =>
          have hσ : σ = Equiv.refl _ := by apply Equiv.ext; intro i; rw [hi0 (σ i), hi0 i]; rfl
          subst hσ
          have hz' : z = fun _ ↦ Fin.last N := by funext i; rw [hi0 i]; exact hz
          have hs' : s = fun _ ↦ true := by funext i; rw [hi0 i]; exact hs0
          subst hz' hs'
          rfl
    have halt_0 : ∀ τ : BoundarySimplex 0 N,
        altSign true (fun j ↦ lam (bvert τ j)) ↔ (lam (bvert τ 0)).1 = true := by
      intro τ
      rw [altSign_of_monotone true (fun a b _ ↦ by rw [hi0 a, hi0 b])]
      refine ⟨fun ⟨_, hs⟩ ↦ by simpa using hs 0, fun h ↦ ⟨?_, fun q ↦ ?_⟩⟩
      · intro a b hab
        rw [hi0 a, hi0 b] at hab
        exact (lt_irrefl _ hab).elim
      · rw [hi0 q]
        simpa using h
    have hmem := bvert_mem_boundary τ_pos 0
    have hant := hantip (bvert τ_pos 0) hmem.1 hmem.2
    have hneg_vert : bvert τ_neg 0 = - bvert τ_pos 0 := bvert_antipode τ_pos 0
    have hfilter : Finset.univ.filter
          (fun τ : BoundarySimplex 0 N ↦ altSign true (fun j ↦ lam (bvert τ j))) =
        if (lam (bvert τ_pos 0)).1 then {τ_pos} else {τ_neg} := by
      ext τ
      rw [Finset.mem_filter, huniv]
      simp only [Finset.mem_insert, Finset.mem_singleton, halt_0]
      cases hpos_b : (lam (bvert τ_pos 0)).1
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hb⟩
          · rw [hpos_b] at hb; exact (Bool.false_ne_true hb).elim
          · rfl
        · rintro rfl
          refine ⟨Or.inr rfl, ?_⟩
          simp [hneg_vert, hant, hpos_b]
      · simp only [↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hb⟩
          · rfl
          · simp [hneg_vert, hant, hpos_b] at hb
        · rintro rfl
          exact ⟨Or.inl rfl, hpos_b⟩
    change Odd #(Finset.univ.filter
      (fun τ : BoundarySimplex 0 N ↦ altSign true (fun j ↦ lam (bvert τ j))))
    rw [hfilter]
    split_ifs <;> simp [odd_one]
  | succ k ih =>
    let snoc0 (x : Fin (k + 1) → ℤ) : Fin (k + 2) → ℤ := @Fin.snoc (k + 1) (fun _ ↦ ℤ) x 0
    let lam₀ : (Fin (k + 1) → ℤ) → Bool × ℕ := fun x ↦ lam (snoc0 x)
    have hsnoc_neg : ∀ x : Fin (k + 1) → ℤ, snoc0 (-x) = - snoc0 x := by
      intro x; ext i; refine Fin.lastCases (by simp [snoc0]) (fun j ↦ by simp [snoc0]) i
    have hsnoc_bd : ∀ x : Fin (k + 1) → ℤ,
        (∀ i, |x i| ≤ (N : ℤ) + 1) → (∃ i, |x i| = (N : ℤ) + 1) →
          (∀ i, |snoc0 x i| ≤ (N : ℤ) + 1) ∧
            ∃ i, |snoc0 x i| = (N : ℤ) + 1 := by
      intro x hle ⟨i₀, hi₀⟩
      refine ⟨fun i ↦ Fin.lastCases (by simp [snoc0]; omega) (fun j ↦ by simpa [snoc0] using hle j) i,
        ⟨i₀.castSucc, by simpa [snoc0] using hi₀⟩⟩
    have h_ih : Odd #{τ₀ : BoundarySimplex k N | altSign true (fun j ↦ lam₀ (bvert τ₀ j))} := by
      refine ih lam₀ (fun x hle hex ↦ ?_) (fun τ₀ a b ↦ ?_)
      · obtain ⟨hle', hex'⟩ := hsnoc_bd x hle hex
        simpa [lam₀, hsnoc_neg] using hantip (snoc0 x) hle' hex'
      · let q := (equatorEquiv k N).symm τ₀
        have ha := equatorEquiv_symm_bvert τ₀ a
        have hb := equatorEquiv_symm_bvert τ₀ b
        simpa only [lam₀, snoc0, ← ha, ← hb] using
          hnocomp q.1.1 (q.1.2.succAbove a) (q.1.2.succAbove b)
    -- Split `BoundarySimplex (k + 1) N` into `H_+` (`s last = true`) and `H_-` (`s last = false`)
    let Hpos : Finset (BoundarySimplex (k + 1) N) :=
      Finset.univ.filter (fun τ ↦ τ.s (Fin.last (k + 1)) = true)
    let Hneg : Finset (BoundarySimplex (k + 1) N) :=
      Finset.univ.filter (fun τ ↦ τ.s (Fin.last (k + 1)) = false)
    -- Step 1: `# {τ | posAlt τ} = # {τ ∈ Hpos | posAlt τ ∨ negAlt τ}` by antipodality
    have hsplit_sphere :
        #{τ : BoundarySimplex (k + 1) N | altSign true (fun j ↦ lam (bvert τ j))} =
          #{τ ∈ Hpos | altSign true (fun j ↦ lam (bvert τ j)) ∨
            altSign false (fun j ↦ lam (bvert τ j))} := by
      have h_part : Finset.univ.filter
            (fun τ : BoundarySimplex (k + 1) N ↦ altSign true (fun j ↦ lam (bvert τ j))) =
          {τ ∈ Hpos | altSign true (fun j ↦ lam (bvert τ j))} ∪
            {τ ∈ Hneg | altSign true (fun j ↦ lam (bvert τ j))} := by
        ext τ
        simp only [Hpos, Hneg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        cases τ.s (Fin.last (k + 1)) <;> tauto
      have h_disj : Disjoint
          {τ ∈ Hpos | altSign true (fun j ↦ lam (bvert τ j))}
          {τ ∈ Hneg | altSign true (fun j ↦ lam (bvert τ j))} := by
        rw [Finset.disjoint_left]
        intro τ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Hpos, Hneg] at h1 h2
        rw [h1.1] at h2
        exact Bool.noConfusion h2.1
      have h_neg_bij : #{τ ∈ Hneg | altSign true (fun j ↦ lam (bvert τ j))} =
          #{τ ∈ Hpos | altSign false (fun j ↦ lam (bvert τ j))} := by
        refine Finset.card_bij (fun τ _ ↦ antipodeSimplex τ) ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Hneg, Hpos] at hτ ⊢
          refine ⟨by simp [antipodeSimplex, hτ.1], ?_⟩
          have hfun : (fun j ↦ lam (bvert (antipodeSimplex τ) j)) =
              (fun j ↦ (!(lam (bvert τ j)).1, (lam (bvert τ j)).2)) := by
            funext j
            obtain ⟨hle, hex⟩ := bvert_mem_boundary τ j
            rw [bvert_antipode, hantip _ hle hex]
          rw [hfun, altSign_neg_iff]
          exact hτ.2
        · intro a _ b _ hab
          have := congrArg antipodeSimplex hab
          rwa [antipodeSimplex_involutive, antipodeSimplex_involutive] at this
        · intro b hb
          refine ⟨antipodeSimplex b, ?_, antipodeSimplex_involutive b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Hneg, Hpos] at hb ⊢
          refine ⟨by simp [antipodeSimplex, hb.1], ?_⟩
          have hfun : (fun j ↦ lam (bvert (antipodeSimplex b) j)) =
              (fun j ↦ (!(lam (bvert b j)).1, (lam (bvert b j)).2)) := by
            funext j
            obtain ⟨hle, hex⟩ := bvert_mem_boundary b j
            rw [bvert_antipode, hantip _ hle hex]
          rw [hfun, altSign_neg_iff]
          exact hb.2
      have h_disj2 : Disjoint
          {τ ∈ Hpos | altSign true (fun j ↦ lam (bvert τ j))}
          {τ ∈ Hpos | altSign false (fun j ↦ lam (bvert τ j))} := by
        rw [Finset.disjoint_filter]
        intro τ _ ht hf
        exact altSign_not_both _ ⟨ht, hf⟩
      have h_or : {τ ∈ Hpos | altSign true (fun j ↦ lam (bvert τ j)) ∨
            altSign false (fun j ↦ lam (bvert τ j))} =
          {τ ∈ Hpos | altSign true (fun j ↦ lam (bvert τ j))} ∪
            {τ ∈ Hpos | altSign false (fun j ↦ lam (bvert τ j))} := by
        ext τ; simp [Finset.mem_filter, Finset.mem_union]; tauto
      change #(Finset.univ.filter
        (fun τ : BoundarySimplex (k + 1) N ↦ altSign true (fun j ↦ lam (bvert τ j)))) = _
      rw [h_part, Finset.card_union_of_disjoint h_disj, h_neg_bij,
        ← Finset.card_union_of_disjoint h_disj2, ← h_or]
    rw [hsplit_sphere]
    -- Step 2: Double-count pos-alt facets `F` of `τ ∈ Hpos` modulo 2
    let F : Finset (BoundarySimplex (k + 1) N × Fin (k + 2)) :=
      (Hpos ×ˢ Finset.univ).filter (fun p ↦
        altSign true ((fun j ↦ lam (bvert p.1 j)) ∘ p.2.succAbove))
    -- 2a: Sum over `τ ∈ Hpos` gives `Odd #F ↔ Odd #{τ ∈ Hpos | posAlt τ ∨ negAlt τ}`
    have hF_fiber : #F = ∑ τ ∈ Hpos,
        #{r : Fin (k + 2) | altSign true ((fun j ↦ lam (bvert τ j)) ∘ r.succAbove)} := by
      simp only [F, Finset.card_filter, Finset.sum_product]
    have htau_parity : ∀ τ ∈ Hpos,
        Odd #{r : Fin (k + 2) | altSign true ((fun j ↦ lam (bvert τ j)) ∘ r.succAbove)} ↔
          (altSign true (fun j ↦ lam (bvert τ j)) ∨
            altSign false (fun j ↦ lam (bvert τ j))) := by
      intro τ _
      exact ky_fan_simplex_parity (fun j ↦ lam (bvert τ j)) (fun a b ↦ hnocomp τ b a)
    -- 2b: Split `F` into equator facets `F_eq` and paired interior facets `F_int`
    let F_eq : Finset (BoundarySimplex (k + 1) N × Fin (k + 2)) :=
      F.filter (fun p ↦ isEquator p.1 p.2)
    let F_int : Finset (BoundarySimplex (k + 1) N × Fin (k + 2)) :=
      F.filter (fun p ↦ ¬ isEquator p.1 p.2)
    have hF_split : #F = #F_eq + #F_int := by
      have hu : F_eq ∪ F_int = F := by
        ext p
        simp only [F_eq, F_int, Finset.mem_union, Finset.mem_filter]
        tauto
      have hd : Disjoint F_eq F_int := by
        rw [Finset.disjoint_filter]
        intro _ _ h1 h2
        exact h2 h1
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hF_int_even : Even #F_int := by
      refine even_card_of_involution F_int hemiAdj ?_ ?_ ?_
      · intro p hp
        simp only [F_int, F, Hpos, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, and_true] at hp ⊢
        obtain ⟨⟨hs, halt⟩, hneq⟩ := hp
        obtain ⟨hs', hneq', -, -, hvert⟩ := hemiAdj_props p hs hneq
        refine ⟨⟨hs', ?_⟩, hneq'⟩
        have hcomp : ((fun j ↦ lam (bvert (hemiAdj p).1 j)) ∘ (hemiAdj p).2.succAbove) =
            ((fun j ↦ lam (bvert p.1 j)) ∘ p.2.succAbove) := by
          funext j; simp [hvert j]
        rwa [hcomp]
      · intro p hp
        simp only [F_int, F, Hpos, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, and_true] at hp
        exact (hemiAdj_props p hp.1.1 hp.2).2.2.1
      · intro p hp
        simp only [F_int, F, Hpos, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, and_true] at hp
        exact (hemiAdj_props p hp.1.1 hp.2).2.2.2.1
    have hF_eq_card : #F_eq =
        #{τ₀ : BoundarySimplex k N | altSign true (fun j ↦ lam₀ (bvert τ₀ j))} := by
      refine Finset.card_bij
        (fun p hp ↦ equatorEquiv k N ⟨p, by
          simp only [F_eq, F, Hpos, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, and_true] at hp
          exact ⟨hp.1.1, hp.2⟩⟩) ?_ ?_ ?_
      · intro p hp
        simp only [F_eq, F, Hpos, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, and_true] at hp ⊢
        let sub : {q : BoundarySimplex (k + 1) N × Fin (k + 2) //
            q.1.s (Fin.last (k + 1)) = true ∧ isEquator q.1 q.2} := ⟨p, ⟨hp.1.1, hp.2⟩⟩
        have hp_eq : p = ((equatorEquiv k N).symm (equatorEquiv k N sub)).1 := by
          rw [Equiv.symm_apply_apply]
        have hvert := equatorEquiv_symm_bvert (equatorEquiv k N sub)
        have hfun : (fun j ↦ lam₀ (bvert (equatorEquiv k N sub) j)) =
            ((fun j ↦ lam (bvert p.1 j)) ∘ p.2.succAbove) := by
          funext j
          simp only [lam₀, snoc0, Function.comp_apply, ← hvert j]
          rw [← hp_eq]
        rw [hfun]
        exact hp.1.2
      · intro p₁ hp₁ p₂ hp₂ heq
        have hsub := (equatorEquiv k N).injective heq
        exact congrArg Subtype.val hsub
      · intro τ₀ hτ₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ₀
        let q := (equatorEquiv k N).symm τ₀
        refine ⟨q.1, ?_, by simp [q]⟩
        simp only [F_eq, F, Hpos, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, and_true]
        refine ⟨⟨q.2.1, ?_⟩, q.2.2⟩
        have hfun : ((fun j ↦ lam (bvert q.1.1 j)) ∘ q.1.2.succAbove) =
            (fun j ↦ lam₀ (bvert τ₀ j)) := by
          funext j
          simp [lam₀, snoc0, q, equatorEquiv_symm_bvert]
        rwa [hfun]
    have hF_odd : Odd #F := by
      rw [hF_split, hF_eq_card]
      exact h_ih.add_even hF_int_even
    -- Relate `Odd #F` to `Odd #{τ ∈ Hpos | ...}` via sum parity
    have hsum_odd : ∀ (S : Finset (BoundarySimplex (k + 1) N))
        (g : BoundarySimplex (k + 1) N → ℕ),
        Odd (∑ τ ∈ S, g τ) ↔ Odd #{τ ∈ S | Odd (g τ)} := by
      classical
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.filter_insert]
        by_cases hga : Odd (g a)
        · have hnot : a ∉ s.filter (fun τ ↦ Odd (g τ)) :=
            fun h ↦ ha (Finset.mem_filter.mp h).1
          rw [if_pos hga, Finset.card_insert_of_notMem hnot, Nat.odd_add, Nat.odd_add,
            ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, ih]
          have h1 : Odd 1 := odd_one
          tauto
        · rw [if_neg hga, Nat.odd_add, ← Nat.not_odd_iff_even, ih]
          tauto
    rw [hF_fiber, hsum_odd] at hF_odd
    have hfilter_eq :
        {τ ∈ Hpos | Odd #{r : Fin (k + 2) |
          altSign true ((fun j ↦ lam (bvert τ j)) ∘ r.succAbove)}} =
        {τ ∈ Hpos | altSign true (fun j ↦ lam (bvert τ j)) ∨
          altSign false (fun j ↦ lam (bvert τ j))} := by
      ext τ
      simp only [Finset.mem_filter]
      exact and_congr_right fun hτ ↦ htau_parity τ hτ
    rwa [← hfilter_eq]

/-- Discrete Ky Fan / Tucker Sphere Lemma on `∂[-(N+1), N+1]^(m+1)`:
any antipodal labeling of the boundary grid with `Bool × Fin m` admits two boundary grid points
within `ℓ_∞` distance `1` (vertices of the same boundary Kuhn simplex) with opposite labels. -/
theorem discrete_ky_fan (m N : ℕ)
    (lam : (Fin (m + 1) → ℤ) → Bool × Fin m)
    (hantip : ∀ x : Fin (m + 1) → ℤ,
      (∀ i, |x i| ≤ (N : ℤ) + 1) → (∃ i, |x i| = (N : ℤ) + 1) →
        lam (-x) = (!(lam x).1, (lam x).2)) :
    ∃ x y : Fin (m + 1) → ℤ,
      ((∀ i, |x i| ≤ (N : ℤ) + 1) ∧ ∃ i, |x i| = (N : ℤ) + 1) ∧
      ((∀ i, |y i| ≤ (N : ℤ) + 1) ∧ ∃ i, |y i| = (N : ℤ) + 1) ∧
      (∀ i, |x i - y i| ≤ 1) ∧
      lam y = (!(lam x).1, (lam x).2) := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm_pos
  · let τ₀ : BoundarySimplex 0 N := ⟨fun _ ↦ true, fun _ ↦ Fin.last N, Equiv.refl _, rfl⟩
    exact Fin.elim0 (lam (bvert τ₀ 0)).2
  · by_contra hno
    push Not at hno
    let lamNat : (Fin (m + 1) → ℤ) → Bool × ℕ := fun x ↦ ((lam x).1, ((lam x).2).1)
    have hodd := odd_card_posAlt_boundary m N lamNat
      (fun x hle hex ↦ by simp [lamNat, hantip x hle hex])
      (fun τ a b h ↦ by
        apply hno (bvert τ a) (bvert τ b) (bvert_mem_boundary τ a) (bvert_mem_boundary τ b)
          (bvert_diff_le_one τ a b)
        have h1 : (lam (bvert τ b)).1 = !(lam (bvert τ a)).1 := congrArg Prod.fst h
        have h2 : ((lam (bvert τ b)).2).1 = ((lam (bvert τ a)).2).1 := congrArg Prod.snd h
        exact Prod.ext h1 (Fin.ext h2))
    have hpos_card : 0 < #{τ : BoundarySimplex m N | altSign true (fun j ↦ lamNat (bvert τ j))} :=
      hodd.pos
    obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hpos_card
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    obtain ⟨π, hstrict, -⟩ := hτ
    -- `q ↦ (lam (bvert τ (π q))).2` is injective `Fin (m + 1) → Fin m`, impossible!
    have hinj : Function.Injective (fun q : Fin (m + 1) ↦ (lam (bvert τ (π q))).2) := by
      intro a b hab
      exact hstrict.injective (congrArg Fin.val hab)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard

/-- Characterization of the unit sphere in `Fin (n + 1) → ℝ` (with the `ℓ_∞` sup-norm) as the
boundary `∂[-1, 1]^(n + 1)`. -/
lemma mem_sphere_zero_one_pi_iff {n : ℕ} (x : Fin (n + 1) → ℝ) :
    x ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1 ↔
      (∀ i : Fin (n + 1), |x i| ≤ 1) ∧ ∃ i : Fin (n + 1), |x i| = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro hx
    have hle : ∀ i : Fin (n + 1), |x i| ≤ 1 := by
      intro i
      rw [← Real.norm_eq_abs, ← hx]
      exact norm_le_pi_norm x i
    refine ⟨hle, ?_⟩
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin (n + 1) ↦ |x i|) Finset.univ_nonempty
    have hnorm_le : ‖x‖ ≤ |x i₀| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg (x i₀))).mpr fun i ↦ by
        rw [Real.norm_eq_abs]
        exact hi₀ i (Finset.mem_univ i)
    refine ⟨i₀, le_antisymm (hle i₀) ?_⟩
    linarith
  · rintro ⟨hle, i₀, hi₀⟩
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        rw [Real.norm_eq_abs]
        exact hle i
    · rw [← hi₀, ← Real.norm_eq_abs]
      exact norm_le_pi_norm x i₀

/-- Canonical argmax index on `Fin m` for a real profile `w : Fin m → ℝ` (`0 < m`), choosing the
minimum index attaining the maximum value. -/
private noncomputable def argMaxFin {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) : Fin m :=
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let M : ℝ := (Finset.univ.image w).max' (hne.image w)
  have hM_mem : M ∈ Finset.univ.image w := Finset.max'_mem _ _
  have hfilter_ne : (Finset.univ.filter (fun k : Fin m ↦ w k = M)).Nonempty := by
    obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hM_mem
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hwk⟩⟩
  (Finset.univ.filter (fun k : Fin m ↦ w k = M)).min' hfilter_ne

private lemma argMaxFin_ge {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) (k : Fin m) :
    w k ≤ w (argMaxFin hm w) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let M : ℝ := (Finset.univ.image w).max' (hne.image w)
  have hw_eq : w (argMaxFin hm w) = M := by
    dsimp only [argMaxFin]
    have hmin_mem := Finset.min'_mem (Finset.univ.filter (fun j : Fin m ↦ w j = M))
      (by
        obtain ⟨j, hj, hwj⟩ :=
          Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image w) (hne.image w))
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hwj⟩⟩)
    exact (Finset.mem_filter.mp hmin_mem).2
  rw [hw_eq]
  exact Finset.le_max' (Finset.univ.image w) (w k) (Finset.mem_image_of_mem w (Finset.mem_univ k))

/-- **Borsuk–Ulam Theorem on the `ℓ_∞` Sphere `∂[-1, 1]^(m + 1)`**:
Every continuous antipodal map `g : ∂[-1, 1]^(m + 1) → (Fin m → ℝ)` vanishes at some point on
`∂[-1, 1]^(m + 1) = Metric.sphere (0 : Fin (m + 1) → ℝ) 1`. -/
theorem borsuk_ulam_cube_boundary {m : ℕ}
    {g : (Fin (m + 1) → ℝ) → (Fin m → ℝ)}
    (hcont : ContinuousOn g (Metric.sphere (0 : Fin (m + 1) → ℝ) 1))
    (hantip : ∀ x ∈ Metric.sphere (0 : Fin (m + 1) → ℝ) 1, g (-x) = -g x) :
    ∃ x ∈ Metric.sphere (0 : Fin (m + 1) → ℝ) 1, g x = 0 := by
  let S : Set (Fin (m + 1) → ℝ) := Metric.sphere (0 : Fin (m + 1) → ℝ) 1
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨fun _ ↦ 1, ?_, funext fun k ↦ Fin.elim0 k⟩
    rw [mem_sphere_zero_one_pi_iff]
    exact ⟨fun _ ↦ by norm_num, ⟨0, by norm_num⟩⟩
  · by_contra hno
    push Not at hno
    -- Rescale the integer cube boundary `∂[-(N+1), N+1]^(m+1)` to `S`
    let scale (N : ℕ) (z : Fin (m + 1) → ℤ) : Fin (m + 1) → ℝ :=
      fun i ↦ (z i : ℝ) / ((N : ℝ) + 1)
    have hscale_neg : ∀ (N : ℕ) (z : Fin (m + 1) → ℤ), scale N (-z) = -scale N z := by
      intro N z
      ext i
      simp [scale, neg_div]
    have hscale_mem : ∀ (N : ℕ) (z : Fin (m + 1) → ℤ),
        (∀ i, |z i| ≤ (N : ℤ) + 1) → (∃ i, |z i| = (N : ℤ) + 1) → scale N z ∈ S := by
      intro N z hle ⟨i₀, hi₀⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [mem_sphere_zero_one_pi_iff]
      refine ⟨fun i ↦ ?_, ⟨i₀, ?_⟩⟩
      · have hzi : |(z i : ℝ)| ≤ (N : ℝ) + 1 := by exact_mod_cast hle i
        dsimp only [scale]
        rw [abs_div, abs_of_pos hN_pos]
        exact (div_le_one hN_pos).mpr hzi
      · have hzi₀ : |(z i₀ : ℝ)| = (N : ℝ) + 1 := by exact_mod_cast hi₀
        dsimp only [scale]
        rw [abs_div, abs_of_pos hN_pos, hzi₀, div_self hN_pos.ne']
    -- Define the Ky Fan labeling at resolution `N`
    let lam (N : ℕ) (z : Fin (m + 1) → ℤ) : Bool × Fin m :=
      let v := g (scale N z)
      let k := argMaxFin hm_pos (fun j ↦ |v j|)
      (decide (0 ≤ v k), k)
    have hlam_antip : ∀ (N : ℕ) (z : Fin (m + 1) → ℤ),
        (∀ i, |z i| ≤ (N : ℤ) + 1) → (∃ i, |z i| = (N : ℤ) + 1) →
          lam N (-z) = (!(lam N z).1, (lam N z).2) := by
      intro N z hle hex
      have hx_mem : scale N z ∈ S := hscale_mem N z hle hex
      have hgx_ne : g (scale N z) ≠ 0 := hno (scale N z) hx_mem
      have hg_neg : g (scale N (-z)) = -g (scale N z) := by
        rw [hscale_neg, hantip (scale N z) hx_mem]
      have hk_eq : argMaxFin hm_pos (fun j ↦ |g (scale N (-z)) j|) =
          argMaxFin hm_pos (fun j ↦ |g (scale N z) j|) := by
        congr 1
        funext j
        rw [hg_neg, Pi.neg_apply, abs_neg]
      set k := argMaxFin hm_pos (fun j ↦ |g (scale N z) j|)
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hgx_ne
      have hvk_pos : 0 < |g (scale N z) k| :=
        lt_of_lt_of_le (abs_pos.mpr hj₀) (argMaxFin_ge hm_pos (fun j ↦ |g (scale N z) j|) j₀)
      have hvk_ne : g (scale N z) k ≠ 0 := abs_pos.mp hvk_pos
      have hsign_flip : decide (0 ≤ g (scale N (-z)) k) = !decide (0 ≤ g (scale N z) k) := by
        rw [hg_neg, Pi.neg_apply]
        rcases lt_or_gt_of_ne hvk_ne with hlt | hgt
        · have h1 : ¬ (0 ≤ g (scale N z) k) := not_le.mpr hlt
          have h2 : 0 ≤ -g (scale N z) k := by linarith
          simp [h1, h2]
        · have h1 : 0 ≤ g (scale N z) k := hgt.le
          have h2 : ¬ (0 ≤ -g (scale N z) k) := by linarith
          simp [h1, h2]
      dsimp only [lam]
      rw [hk_eq]
      exact Prod.ext hsign_flip rfl
    -- Extract opposite-labeled nearby boundary grid pairs `(z_N, w_N)` for every `N`
    have hex_pair : ∀ N : ℕ, ∃ x y : Fin (m + 1) → ℝ,
        x ∈ S ∧ y ∈ S ∧ ‖x - y‖ ≤ 1 / ((N : ℝ) + 1) ∧ ‖g x‖ ≤ ‖g x - g y‖ := by
      intro N
      obtain ⟨z, w, ⟨hz_le, hz_ex⟩, ⟨hw_le, hw_ex⟩, hdiff, hopp⟩ :=
        discrete_ky_fan m N (lam N) (hlam_antip N)
      let x := scale N z
      let y := scale N w
      have hxS : x ∈ S := hscale_mem N z hz_le hz_ex
      have hyS : y ∈ S := hscale_mem N w hw_le hw_ex
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hxy_norm : ‖x - y‖ ≤ 1 / ((N : ℝ) + 1) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        dsimp only [x, y, scale]
        rw [← sub_div, abs_div, abs_of_pos hN_pos]
        have hzi : |(z i : ℝ) - (w i : ℝ)| ≤ 1 := by exact_mod_cast hdiff i
        exact div_le_div_of_nonneg_right hzi hN_pos.le
      have hgx_le : ‖g x‖ ≤ ‖g x - g y‖ := by
        let k := (lam N z).2
        have hk_w : (lam N w).2 = k := by
          have := congrArg Prod.snd hopp
          exact this
        have hs_w : (lam N w).1 = !(lam N z).1 := by
          have := congrArg Prod.fst hopp
          exact this
        have hs_x_def : (lam N z).1 = decide (0 ≤ g x k) := rfl
        have hs_w_def : (lam N w).1 = decide (0 ≤ g y k) := by
          dsimp only [lam, y] at hk_w ⊢
          rw [hk_w]
        rw [hs_x_def, hs_w_def] at hs_w
        have h_opp_real : |g x k| ≤ |g x k - g y k| := by
          by_cases h0 : 0 ≤ g x k
          · simp only [h0, decide_true, Bool.not_true, decide_eq_false_iff_not, not_le] at hs_w
            rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
            linarith
          · have hlt : g x k < 0 := lt_of_not_ge h0
            simp only [h0, decide_false, Bool.not_false, decide_eq_true_eq] at hs_w
            rw [abs_of_neg hlt, abs_of_nonpos (by linarith)]
            linarith
        have hnorm_gx : ‖g x‖ ≤ |g x k| :=
          (pi_norm_le_iff_of_nonneg (abs_nonneg (g x k))).mpr fun j ↦ by
            rw [Real.norm_eq_abs]
            exact argMaxFin_ge hm_pos (fun q ↦ |g x q|) j
        have hdiff_le : |g x k - g y k| ≤ ‖g x - g y‖ := by
          rw [← Pi.sub_apply, ← Real.norm_eq_abs]
          exact norm_le_pi_norm (g x - g y) k
        exact (hnorm_gx.trans h_opp_real).trans hdiff_le
      exact ⟨x, y, hxS, hyS, hxy_norm, hgx_le⟩
    choose x_seq y_seq hx_seq hy_seq hxy_dist hgx_bound using hex_pair
    -- Use compactness of `S` to pass to a convergent subsequence
    obtain ⟨x_star, hx_star, φ, hφ_mono, hx_tendsto⟩ :=
      (isCompact_sphere (0 : Fin (m + 1) → ℝ) 1).tendsto_subseq hx_seq
    have hy_tendsto : Tendsto (y_seq ∘ φ) atTop (𝓝 x_star) := by
      rw [Metric.tendsto_atTop] at hx_tendsto ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hx_tendsto (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
      have hn₂ : N₂ ≤ φ n := ((le_max_right N₁ N₂).trans hn).trans (hφ_mono.id_le n)
      have hφ_gt : 2 / ε < (φ n : ℝ) + 1 := by
        have hcast : (N₂ : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr hn₂
        linarith
      have hdist_xy : dist (y_seq (φ n)) (x_seq (φ n)) < ε / 2 := by
        rw [dist_comm, dist_eq_norm]
        refine (hxy_dist (φ n)).trans_lt ?_
        have hpos1 : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos1]
        have hmul : (2 / ε) * (ε / 2) < ((φ n : ℝ) + 1) * (ε / 2) :=
          mul_lt_mul_of_pos_right hφ_gt (half_pos hε)
        have hcancel : (2 / ε) * (ε / 2) = 1 := by field_simp
        linarith
      calc dist ((y_seq ∘ φ) n) x_star
          ≤ dist (y_seq (φ n)) (x_seq (φ n)) + dist (x_seq (φ n)) x_star := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdist_xy (hN₁ n hn₁)
        _ = ε := add_halves ε
    have hgx_tendsto : Tendsto (fun n ↦ g (x_seq (φ n))) atTop (𝓝 (g x_star)) :=
      (hcont x_star hx_star).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tendsto
          (Eventually.of_forall fun n ↦ hx_seq (φ n)))
    have hgy_tendsto : Tendsto (fun n ↦ g (y_seq (φ n))) atTop (𝓝 (g x_star)) :=
      (hcont x_star hx_star).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tendsto
          (Eventually.of_forall fun n ↦ hy_seq (φ n)))
    have hnorm_gx_tendsto : Tendsto (fun n ↦ ‖g (x_seq (φ n))‖) atTop (𝓝 ‖g x_star‖) :=
      hgx_tendsto.norm
    have hnorm_diff_tendsto :
        Tendsto (fun n ↦ ‖g (x_seq (φ n)) - g (y_seq (φ n))‖) atTop (𝓝 0) := by
      simpa using (hgx_tendsto.sub hgy_tendsto).norm
    have hnorm_le_zero : ‖g x_star‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm_gx_tendsto hnorm_diff_tendsto
        (Eventually.of_forall fun n ↦ hgx_bound (φ n))
    exact hno x_star hx_star (norm_le_zero_iff.mp hnorm_le_zero)

/-- **Borsuk–Ulam Theorem on the Euclidean Unit Sphere `S^m ⊆ ℝ^(m + 1)`**:
Every continuous antipodal map `g : S^m → (Fin m → ℝ)` on the unit sphere in
`EuclideanSpace ℝ (Fin (m + 1))` vanishes at some point on the sphere. -/
theorem borsuk_ulam_sphere {m : ℕ}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → (Fin m → ℝ)}
    (hcont : ContinuousOn g (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (hantip : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, g (-x) = -g x) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, g x = 0 := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm
  let proj : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ (‖L x‖)⁻¹ • L x
  have hLx_ne : ∀ x ∈ Metric.sphere (0 : Fin (m + 1) → ℝ) 1, ‖L x‖ ≠ 0 := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    exact norm_ne_zero_iff.mpr ((map_ne_zero_iff L L.injective).mpr hx_ne)
  have hproj_mem : Set.MapsTo proj
      (Metric.sphere (0 : Fin (m + 1) → ℝ) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
    intro x hx
    have hne := hLx_ne x hx
    have hpos : 0 < ‖L x‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [proj]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hne]
  have hproj_cont : ContinuousOn proj (Metric.sphere (0 : Fin (m + 1) → ℝ) 1) :=
    (ContinuousOn.inv₀ L.continuous.norm.continuousOn hLx_ne).smul L.continuous.continuousOn
  have hproj_antip : ∀ x : Fin (m + 1) → ℝ, proj (-x) = -proj x := by
    intro x
    dsimp only [proj]
    rw [map_neg, norm_neg, smul_neg]
  obtain ⟨x, hx, hgx⟩ := borsuk_ulam_cube_boundary
    (hcont.comp hproj_cont hproj_mem)
    (fun x hx ↦ by
      simp only [Function.comp_apply, hproj_antip, hantip (proj x) (hproj_mem hx)])
  exact ⟨proj x, hproj_mem hx, hgx⟩

/-- Subtype form of the Borsuk–Ulam theorem on the Euclidean unit sphere `S^m`. -/
theorem borsuk_ulam {m : ℕ}
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → (Fin m → ℝ))
    (hcont : Continuous g)
    (hantip : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      g ⟨-x.1, by simp⟩ = -g x) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, g x = 0 := by
  classical
  let g_ext : EuclideanSpace ℝ (Fin (m + 1)) → (Fin m → ℝ) := fun x ↦
    if hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 then g ⟨x, hx⟩ else 0
  have heq_on : ∀ x (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
      g_ext x = g ⟨x, hx⟩ := fun x hx ↦ dif_pos hx
  have hcont_on : ContinuousOn g_ext (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).domRestrict g_ext = g := by
      funext ⟨x, hx⟩
      exact dif_pos hx
    rwa [hfun]
  obtain ⟨x, hx, hgx⟩ := borsuk_ulam_sphere hcont_on (fun x hx ↦ by
    have hneg : -x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm] at hx ⊢
      rw [norm_neg]
      exact hx
    rw [heq_on (-x) hneg, heq_on x hx]
    exact hantip ⟨x, hx⟩)
  exact ⟨⟨x, hx⟩, by rwa [← heq_on x hx]⟩

end BorsukUlam

/-
## Part 3: Stone–Tukey Discrete Linear and Polynomial Ham Sandwich Theorems
-/
section HamSandwich

private def clamp1 (t : ℝ) : ℝ := max (-1) (min 1 t)

private lemma continuous_clamp1 : Continuous clamp1 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp1_neg (t : ℝ) : clamp1 (-t) = -clamp1 t := by
  dsimp only [clamp1]
  rcases le_total 1 (-t) with h1 | h1 <;>
    rcases le_total 1 t with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    rcases le_total (-1 : ℝ) (-t) with h3 | h3 <;>
    rcases le_total (-1 : ℝ) t with h4 | h4 <;>
    rcases le_total (-1 : ℝ) 1 with h5 | h5 <;>
    simp only [max_eq_left, max_eq_right, h3, h4, h5] <;>
    linarith

private lemma neg_one_le_clamp1 (t : ℝ) : -1 ≤ clamp1 t := le_max_left _ _

private lemma clamp1_le_one (t : ℝ) : clamp1 t ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 t)

private lemma clamp1_eq_one_of_le {t : ℝ} (ht : 1 ≤ t) : clamp1 t = 1 := by
  simp [clamp1, min_eq_left ht]

private lemma clamp1_eq_neg_one_of_le {t : ℝ} (ht : t ≤ -1) : clamp1 t = -1 := by
  have hmin : min 1 t = t := min_eq_right (by linarith)
  simp [clamp1, hmin, max_eq_left ht]

/-- Standard dot-product pairing on `Fin n → ℝ`. -/
def linEval {n : ℕ} (c v : Fin n → ℝ) : ℝ := ∑ j : Fin n, c j * v j

private lemma linEval_neg_left {n : ℕ} (c v : Fin n → ℝ) :
    linEval (-c) v = -linEval c v := by
  simp [linEval, ← Finset.sum_neg_distrib]

private lemma continuous_linEval_left {n : ℕ} (v : Fin n → ℝ) :
    Continuous (fun c : Fin n → ℝ ↦ linEval c v) :=
  continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const

/-- **Discrete Linear Ham Sandwich via Feature Map**:
Given `s ≤ m` finite sets `A : Fin s → Finset α` and any feature map `φ : α → (Fin (m + 1) → ℝ)`,
there exists a nonzero coefficient vector `c : Fin (m + 1) → ℝ` (`c ≠ 0`) simultaneously bisecting
all `s` sets with respect to the linear functional `x ↦ linEval c (φ x)`. -/
theorem exists_linear_ham_sandwich_feature {α : Type*} {s m : ℕ} (hsm : s ≤ m)
    (φ : α → (Fin (m + 1) → ℝ)) (A : Fin s → Finset α) :
    ∃ c : Fin (m + 1) → ℝ, c ≠ 0 ∧ ∀ i : Fin s,
      2 * #{x ∈ A i | 0 < linEval c (φ x)} ≤ #(A i) ∧
        2 * #{x ∈ A i | linEval c (φ x) < 0} ≤ #(A i) := by
  -- Pad `A` with empty sets from `Fin s` to `Fin m`
  let B : Fin m → Finset α := fun k ↦ if hk : k.1 < s then A ⟨k.1, hk⟩ else ∅
  -- Smooth `B` at slope `n + 1` using `clamp1`
  let g (n : ℕ) (c : Fin (m + 1) → ℝ) : Fin m → ℝ :=
    fun k ↦ ∑ x ∈ B k, clamp1 (((n : ℝ) + 1) * linEval c (φ x))
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    continuous_pi fun k ↦
      continuous_finsetSum _ fun x _ ↦
        continuous_clamp1.comp (continuous_const.mul (continuous_linEval_left (φ x)))
  have hg_antip : ∀ (n : ℕ) (c : Fin (m + 1) → ℝ), g n (-c) = -g n c := by
    intro n c
    ext k
    simp only [g, Pi.neg_apply, linEval_neg_left, mul_neg, clamp1_neg, Finset.sum_neg_distrib]
  -- Apply Borsuk–Ulam for each `n : ℕ`
  have hex_c : ∀ n : ℕ, ∃ c ∈ Metric.sphere (0 : Fin (m + 1) → ℝ) 1, g n c = 0 := fun n ↦
    borsuk_ulam_cube_boundary (hg_cont n).continuousOn (fun c _ ↦ hg_antip n c)
  choose c_seq hc_sphere hgc_zero using hex_c
  -- Extract a convergent subsequence on the compact sphere
  obtain ⟨c_star, hc_star_mem, ψ, hψ_mono, hc_tendsto⟩ :=
    (isCompact_sphere (0 : Fin (m + 1) → ℝ) 1).tendsto_subseq hc_sphere
  have hc_star_ne : c_star ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hc_star_mem
    intro h0
    simp [h0] at hc_star_mem
  refine ⟨c_star, hc_star_ne, fun i ↦ ?_⟩
  let k : Fin m := ⟨i.1, i.2.trans_le hsm⟩
  have hBk : B k = A i := dif_pos i.2
  have hzero_k : ∀ n : ℕ,
      ∑ x ∈ A i, clamp1 (((ψ n : ℝ) + 1) * linEval (c_seq (ψ n)) (φ x)) = 0 := by
    intro n
    have hk_eq := congrFun (hgc_zero (ψ n)) k
    simpa [g, hBk] using hk_eq
  -- Helper: finite conjunction of `Eventually` properties
  have hev_finset : ∀ (T : Finset α) (P : α → ℕ → Prop),
      (∀ x ∈ T, ∀ᶠ n in atTop, P x n) → ∀ᶠ n in atTop, ∀ x ∈ T, P x n := by
    classical
    intro T P hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have ha_ev := hT a (Finset.mem_insert_self a t)
      have ht_ev := ih fun x hx ↦ hT x (Finset.mem_insert_of_mem hx)
      filter_upwards [ha_ev, ht_ev] with n han htn x hx
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact han
      · exact htn x hxt
  -- Helper: if `0 < linEval d_vec (φ x)`, eventually `((ψ n + 1) * ...)` exceeds `1`
  refine ⟨?_, ?_⟩
  · -- Upper bound on `{x ∈ A i | 0 < linEval c_star (φ x)}`
    let P_pos := (A i).filter (fun x ↦ 0 < linEval c_star (φ x))
    let P_rest := (A i).filter (fun x ↦ ¬ 0 < linEval c_star (φ x))
    have hev_one : ∀ x ∈ P_pos, ∀ᶠ n in atTop,
        clamp1 (((ψ n : ℝ) + 1) * linEval (c_seq (ψ n)) (φ x)) = 1 := by
      intro x hx
      have hx_pos : 0 < linEval c_star (φ x) := (Finset.mem_filter.mp hx).2
      let δ : ℝ := linEval c_star (φ x) / 2
      have hδ_pos : 0 < δ := half_pos hx_pos
      have hlin_tendsto : Tendsto (fun n ↦ linEval (c_seq (ψ n)) (φ x)) atTop
          (𝓝 (linEval c_star (φ x))) :=
        (continuous_linEval_left (φ x)).continuousAt.tendsto.comp hc_tendsto
      have hev_gt : ∀ᶠ n in atTop, δ < linEval (c_seq (ψ n)) (φ x) :=
        (tendsto_order.mp hlin_tendsto).1 δ (by dsimp [δ]; linarith)
      have hψ_atTop : Tendsto (fun n : ℕ ↦ (ψ n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      filter_upwards [hev_gt, hψ_atTop.eventually_ge_atTop (1 / δ)] with n hgt hge
      refine clamp1_eq_one_of_le ?_
      have hpos_ψ : (0 : ℝ) < (ψ n : ℝ) + 1 := by positivity
      calc (1 : ℝ) = (1 / δ) * δ := by field_simp
        _ ≤ ((ψ n : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right hge hδ_pos.le
        _ ≤ ((ψ n : ℝ) + 1) * linEval (c_seq (ψ n)) (φ x) :=
            mul_le_mul_of_nonneg_left hgt.le hpos_ψ.le
    obtain ⟨n₀, hn₀⟩ := (hev_finset P_pos _ hev_one).exists
    have hsplit_sum :
        (∑ x ∈ A i, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x))) =
          (∑ x ∈ P_pos, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x))) +
            ∑ x ∈ P_rest, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x)) := by
      classical
      have hu : P_pos ∪ P_rest = A i := by
        ext x; simp only [P_pos, P_rest, Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint P_pos P_rest := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
      rw [← hu, Finset.sum_union hd]
    have hsplit_card : #(A i) = #P_pos + #P_rest := by
      classical
      have hu : P_pos ∪ P_rest = A i := by
        ext x; simp only [P_pos, P_rest, Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint P_pos P_rest := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hsum_pos :
        (∑ x ∈ P_pos, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x))) = (#P_pos : ℝ) := by
      calc (∑ x ∈ P_pos, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x)))
          = ∑ _x ∈ P_pos, (1 : ℝ) := Finset.sum_congr rfl hn₀
        _ = (#P_pos : ℝ) := by simp
    have hsum_rest :
        -(#P_rest : ℝ) ≤
          ∑ x ∈ P_rest, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x)) := by
      calc -(#P_rest : ℝ)
          = ∑ _x ∈ P_rest, (-1 : ℝ) := by simp
        _ ≤ ∑ x ∈ P_rest, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x)) :=
            Finset.sum_le_sum fun x _ ↦ neg_one_le_clamp1 _
    have hineq_real : (2 : ℝ) * (#P_pos : ℝ) ≤ (#(A i) : ℝ) := by
      have h0 := hzero_k n₀
      rw [hsplit_sum, hsum_pos] at h0
      have hcard_r : (#(A i) : ℝ) = (#P_pos : ℝ) + (#P_rest : ℝ) := by exact_mod_cast hsplit_card
      linarith
    exact_mod_cast hineq_real
  · -- Upper bound on `{x ∈ A i | linEval c_star (φ x) < 0}`
    let P_neg := (A i).filter (fun x ↦ linEval c_star (φ x) < 0)
    let P_rest := (A i).filter (fun x ↦ ¬ linEval c_star (φ x) < 0)
    have hev_neg_one : ∀ x ∈ P_neg, ∀ᶠ n in atTop,
        clamp1 (((ψ n : ℝ) + 1) * linEval (c_seq (ψ n)) (φ x)) = -1 := by
      intro x hx
      have hx_neg : linEval c_star (φ x) < 0 := (Finset.mem_filter.mp hx).2
      let δ : ℝ := -linEval c_star (φ x) / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      have hlin_tendsto : Tendsto (fun n ↦ linEval (c_seq (ψ n)) (φ x)) atTop
          (𝓝 (linEval c_star (φ x))) :=
        (continuous_linEval_left (φ x)).continuousAt.tendsto.comp hc_tendsto
      have hev_lt : ∀ᶠ n in atTop, linEval (c_seq (ψ n)) (φ x) < -δ :=
        (tendsto_order.mp hlin_tendsto).2 (-δ) (by dsimp [δ]; linarith)
      have hψ_atTop : Tendsto (fun n : ℕ ↦ (ψ n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      filter_upwards [hev_lt, hψ_atTop.eventually_ge_atTop (1 / δ)] with n hlt hge
      refine clamp1_eq_neg_one_of_le ?_
      have hpos_ψ : (0 : ℝ) < (ψ n : ℝ) + 1 := by positivity
      have h1 : (1 : ℝ) ≤ ((ψ n : ℝ) + 1) * δ := by
        calc (1 : ℝ) = (1 / δ) * δ := by field_simp
          _ ≤ ((ψ n : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right hge hδ_pos.le
      have h2 : ((ψ n : ℝ) + 1) * linEval (c_seq (ψ n)) (φ x) ≤ -(((ψ n : ℝ) + 1) * δ) := by
        have := mul_le_mul_of_nonneg_left hlt.le hpos_ψ.le
        linarith
      linarith
    obtain ⟨n₀, hn₀⟩ := (hev_finset P_neg _ hev_neg_one).exists
    have hsplit_sum :
        (∑ x ∈ A i, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x))) =
          (∑ x ∈ P_neg, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x))) +
            ∑ x ∈ P_rest, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x)) := by
      classical
      have hu : P_neg ∪ P_rest = A i := by
        ext x; simp only [P_neg, P_rest, Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint P_neg P_rest := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
      rw [← hu, Finset.sum_union hd]
    have hsplit_card : #(A i) = #P_neg + #P_rest := by
      classical
      have hu : P_neg ∪ P_rest = A i := by
        ext x; simp only [P_neg, P_rest, Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint P_neg P_rest := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hsum_neg :
        (∑ x ∈ P_neg, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x))) =
          -(#P_neg : ℝ) := by
      calc (∑ x ∈ P_neg, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x)))
          = ∑ _x ∈ P_neg, (-1 : ℝ) := Finset.sum_congr rfl hn₀
        _ = -(#P_neg : ℝ) := by simp
    have hsum_rest :
        (∑ x ∈ P_rest, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x))) ≤
          (#P_rest : ℝ) := by
      calc (∑ x ∈ P_rest, clamp1 (((ψ n₀ : ℝ) + 1) * linEval (c_seq (ψ n₀)) (φ x)))
          ≤ ∑ _x ∈ P_rest, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ clamp1_le_one _
        _ = (#P_rest : ℝ) := by simp
    have hineq_real : (2 : ℝ) * (#P_neg : ℝ) ≤ (#(A i) : ℝ) := by
      have h0 := hzero_k n₀
      rw [hsplit_sum, hsum_neg] at h0
      have hcard_r : (#(A i) : ℝ) = (#P_neg : ℝ) + (#P_rest : ℝ) := by exact_mod_cast hsplit_card
      linarith
    exact_mod_cast hineq_real

/-- **Discrete Linear Ham Sandwich Theorem in `ℝ^(m + 1)`**:
Given `m` finite point sets `B : Fin m → Finset (Fin (m + 1) → ℝ)`, there exists a nonzero vector
`c : Fin (m + 1) → ℝ` (`c ≠ 0`) whose homogeneous hyperplane `{v | linEval c v = 0}` simultaneously
bisects every `B k`. -/
theorem exists_linear_ham_sandwich {m : ℕ}
    (B : Fin m → Finset (Fin (m + 1) → ℝ)) :
    ∃ c : Fin (m + 1) → ℝ, c ≠ 0 ∧ ∀ k : Fin m,
      2 * #{v ∈ B k | 0 < linEval c v} ≤ #(B k) ∧
        2 * #{v ∈ B k | linEval c v < 0} ≤ #(B k) :=
  exists_linear_ham_sandwich_feature le_rfl id B

/-- **Discrete Affine Hyperplane Ham Sandwich Theorem in `ℝ^m`**:
Given `m` finite point sets `A : Fin m → Finset (Fin m → ℝ)`, there exists an affine hyperplane
`{x | linEval a x + b = 0}` with `(a, b) ≠ (0, 0)` simultaneously bisecting every `A k`. -/
theorem exists_affine_ham_sandwich {m : ℕ}
    (A : Fin m → Finset (Fin m → ℝ)) :
    ∃ (a : Fin m → ℝ) (b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧ ∀ k : Fin m,
      2 * #{x ∈ A k | 0 < linEval a x + b} ≤ #(A k) ∧
        2 * #{x ∈ A k | linEval a x + b < 0} ≤ #(A k) := by
  let φ : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun x ↦ @Fin.snoc m (fun _ ↦ ℝ) x 1
  obtain ⟨c, hc_ne, hbisect⟩ := exists_linear_ham_sandwich_feature le_rfl φ A
  let a : Fin m → ℝ := Fin.init c
  let b : ℝ := c (Fin.last m)
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hc_ne
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact h.2
    · exact congrFun h.1 i
  have heval : ∀ x : Fin m → ℝ, linEval c (φ x) = linEval a x + b := by
    intro x
    simp only [linEval, φ, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one, a, b,
      Fin.init]
  refine ⟨a, b, hab_ne, fun k ↦ ?_⟩
  simpa only [heval] using hbisect k

private lemma mvPoly_totalDegree_finset_sum_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (D : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma mvPoly_totalDegree_finset_prod_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- **Stone–Tukey Discrete Polynomial Ham Sandwich Theorem (`Fin d → ℝ`)**:
If `s < Nat.choose (d + D) D` and `A : Fin s → Finset (Fin d → ℝ)`, there exists a nonzero
multivariate polynomial `P : MvPolynomial (Fin d) ℝ` of total degree at most `D` simultaneously
bisecting all `A i`. -/
theorem exists_polynomial_ham_sandwich {d D s : ℕ}
    (hs : s < Nat.choose (d + D) D)
    (A : Fin s → Finset (Fin d → ℝ)) :
    ∃ P : MvPolynomial (Fin d) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ i : Fin s,
        2 * #{x ∈ A i | 0 < MvPolynomial.eval x P} ≤ #(A i) ∧
          2 * #{x ∈ A i | MvPolynomial.eval x P < 0} ≤ #(A i) := by
  let m : ℕ := Nat.choose (d + D) D - 1
  have hm_succ : m + 1 = Nat.choose (d + D) D := Nat.sub_add_cancel (by omega)
  have hsm : s ≤ m := by omega
  have hcard_sym : Fintype.card (Sym (Option (Fin d)) D) = m + 1 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin, Nat.succ_add_sub_one,
      hm_succ]
  let e : Fin (m + 1) ≃ {f : Fin d →₀ ℕ | (f.sum fun _ n ↦ n) ≤ D} :=
    (Fintype.equivFinOfCardEq hcard_sym).symm.trans (boundedDegreeMonomialsEquiv d D).symm
  let φ : (Fin d → ℝ) → (Fin (m + 1) → ℝ) :=
    fun x j ↦ MvPolynomial.eval x (MvPolynomial.monomial (e j).1 (1 : ℝ))
  obtain ⟨c, hc_ne, hbisect⟩ := exists_linear_ham_sandwich_feature hsm φ A
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ j : Fin (m + 1), MvPolynomial.monomial (e j).1 (c j)
  have hP_ne : P ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
    intro hP0
    have hcoeff : MvPolynomial.coeff (e j₀).1 P = 0 := by simp [hP0]
    have hcoeff_eq : MvPolynomial.coeff (e j₀).1 P = c j₀ := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      have hiff : ∀ j : Fin (m + 1), ((e j).1 = (e j₀).1) ↔ (j = j₀) := by
        intro j
        rw [← Subtype.ext_iff, e.injective.eq_iff]
      simp [hiff]
    exact hj₀ (hcoeff_eq.symm.trans hcoeff)
  have hP_deg : P.totalDegree ≤ D := by
    refine mvPoly_totalDegree_finset_sum_le Finset.univ _ D fun j _ ↦ ?_
    exact (MvPolynomial.totalDegree_monomial_le (e j).1 (c j)).trans (e j).2
  have hP_eval : ∀ x : Fin d → ℝ, MvPolynomial.eval x P = linEval c (φ x) := by
    intro x
    simp only [P, map_sum, linEval, φ, MvPolynomial.eval_monomial, one_mul]
  refine ⟨P, hP_ne, hP_deg, fun i ↦ ?_⟩
  simpa only [hP_eval] using hbisect i

/-- **Stone–Tukey Discrete Polynomial Ham Sandwich Theorem (`EuclideanSpace ℝ (Fin d)`)**:
Euclidean-space version of `exists_polynomial_ham_sandwich` for `Finset (EuclideanSpace ℝ (Fin d))`. -/
theorem exists_polynomial_ham_sandwich_euclidean {d D s : ℕ}
    (hs : s < Nat.choose (d + D) D)
    (A : Fin s → Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ P : MvPolynomial (Fin d) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ i : Fin s,
        2 * #{x ∈ A i | 0 < MvPolynomial.eval x.ofLp P} ≤ #(A i) ∧
          2 * #{x ∈ A i | MvPolynomial.eval x.ofLp P < 0} ≤ #(A i) := by
  let m : ℕ := Nat.choose (d + D) D - 1
  have hm_succ : m + 1 = Nat.choose (d + D) D := Nat.sub_add_cancel (by omega)
  have hsm : s ≤ m := by omega
  have hcard_sym : Fintype.card (Sym (Option (Fin d)) D) = m + 1 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin, Nat.succ_add_sub_one,
      hm_succ]
  let e : Fin (m + 1) ≃ {f : Fin d →₀ ℕ | (f.sum fun _ n ↦ n) ≤ D} :=
    (Fintype.equivFinOfCardEq hcard_sym).symm.trans (boundedDegreeMonomialsEquiv d D).symm
  let φ : EuclideanSpace ℝ (Fin d) → (Fin (m + 1) → ℝ) :=
    fun x j ↦ MvPolynomial.eval x.ofLp (MvPolynomial.monomial (e j).1 (1 : ℝ))
  obtain ⟨c, hc_ne, hbisect⟩ := exists_linear_ham_sandwich_feature hsm φ A
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ j : Fin (m + 1), MvPolynomial.monomial (e j).1 (c j)
  have hP_ne : P ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
    intro hP0
    have hcoeff : MvPolynomial.coeff (e j₀).1 P = 0 := by simp [hP0]
    have hcoeff_eq : MvPolynomial.coeff (e j₀).1 P = c j₀ := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      have hiff : ∀ j : Fin (m + 1), ((e j).1 = (e j₀).1) ↔ (j = j₀) := by
        intro j
        rw [← Subtype.ext_iff, e.injective.eq_iff]
      simp [hiff]
    exact hj₀ (hcoeff_eq.symm.trans hcoeff)
  have hP_deg : P.totalDegree ≤ D := by
    refine mvPoly_totalDegree_finset_sum_le Finset.univ _ D fun j _ ↦ ?_
    exact (MvPolynomial.totalDegree_monomial_le (e j).1 (c j)).trans (e j).2
  have hP_eval : ∀ x : EuclideanSpace ℝ (Fin d),
      MvPolynomial.eval x.ofLp P = linEval c (φ x) := by
    intro x
    simp only [P, map_sum, linEval, φ, MvPolynomial.eval_monomial, one_mul]
  refine ⟨P, hP_ne, hP_deg, fun i ↦ ?_⟩
  simpa only [hP_eval] using hbisect i

end HamSandwich

/-
## Part 4: Iterated `t`-Bisection Polynomial Cell Partitioning
-/
section CellPartition

private lemma mul_choose_succ_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
      simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have ih1 := ih k
      have ih2 := ih (k + 1)
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      calc (k + 2) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2))
          = (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) +
              (k + 2) * Nat.choose (n + 1) (k + 2) := by ring
        _ = (n + 1) * Nat.choose n k + Nat.choose (n + 1) (k + 1) +
              (n + 1) * Nat.choose n (k + 1) := by rw [ih1, ih2]
        _ = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) +
              Nat.choose (n + 1) (k + 1) := by ring
        _ = (n + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by
              rw [← Nat.choose_succ_succ n k]
        _ = (n + 2) * Nat.choose (n + 1) (k + 1) := by ring

/-- Elementary lower bound `(D + 1) ^ d ≤ d! * (d + D).choose D` on the dimension of degree-`≤ D`
polynomials in `d` variables. -/
lemma pow_add_one_le_factorial_mul_choose (d D : ℕ) :
    (D + 1) ^ d ≤ d.factorial * Nat.choose (d + D) D := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hchoose1 : (d + 1) * Nat.choose (d + 1 + D) D =
        (d + D + 1) * Nat.choose (d + D) D := by
      have h1 : Nat.choose (d + 1 + D) D = Nat.choose (d + D + 1) (d + 1) := by
        rw [← Nat.choose_symm (by omega : D ≤ d + 1 + D)]
        congr 1 <;> omega
      have h2 : Nat.choose (d + D) D = Nat.choose (d + D) d := by
        rw [← Nat.choose_symm (by omega : D ≤ d + D)]
        congr 1
        omega
      rw [h1, h2]
      exact mul_choose_succ_succ (d + D) d
    calc (D + 1) ^ (d + 1)
        = (D + 1) * (D + 1) ^ d := pow_succ' (D + 1) d
      _ ≤ (d + D + 1) * (d.factorial * Nat.choose (d + D) D) :=
          Nat.mul_le_mul (by omega) ih
      _ = d.factorial * ((d + D + 1) * Nat.choose (d + D) D) := by ring
      _ = d.factorial * ((d + 1) * Nat.choose (d + 1 + D) D) := by rw [← hchoose1]
      _ = (d + 1).factorial * Nat.choose (d + 1 + D) D := by
          rw [Nat.factorial_succ]; ring

/-- Choosing the minimal degree `D` with `M < (d + D).choose D` (`1 ≤ d`) yields `D ^ d ≤ d! * M`
and `(D : ℝ) ≤ (d! * M) ^ (1 / d)`. -/
lemma exists_degree_choose_gt {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    ∃ D : ℕ, M < Nat.choose (d + D) D ∧
      D ^ d ≤ d.factorial * M ∧
      (D : ℝ) ≤ ((d.factorial * M : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  classical
  have hex : ∃ D : ℕ, M < Nat.choose (d + D) D := by
    refine ⟨M, ?_⟩
    have h1 : Nat.choose (M + 1) M = M + 1 := by
      rw [← Nat.choose_symm (by omega : M ≤ M + 1)]
      simp
    have h2 : Nat.choose (M + 1) M ≤ Nat.choose (d + M) M :=
      Nat.choose_le_choose M (by omega)
    omega
  let D : ℕ := Nat.find hex
  have hD_gt : M < Nat.choose (d + D) D := Nat.find_spec hex
  have hDd : D ^ d ≤ d.factorial * M := by
    rcases Nat.eq_zero_or_pos D with h0 | hpos
    · rw [h0, Nat.zero_pow (by omega)]
      exact Nat.zero_le _
    · have hle : Nat.choose (d + (D - 1)) (D - 1) ≤ M :=
        not_lt.mp (Nat.find_min hex (by omega : D - 1 < D))
      calc D ^ d = (D - 1 + 1) ^ d := by congr 1; omega
        _ ≤ d.factorial * Nat.choose (d + (D - 1)) (D - 1) :=
            pow_add_one_le_factorial_mul_choose d (D - 1)
        _ ≤ d.factorial * M := Nat.mul_le_mul_left _ hle
  have hD_real : (D : ℝ) ≤ ((d.factorial * M : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hDd_r : (D : ℝ) ^ d ≤ ((d.factorial * M : ℕ) : ℝ) := by exact_mod_cast hDd
    have hrpow : ((D : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) ≤
        ((d.factorial * M : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg D) d) hDd_r (by positivity)
    have hlhs : ((D : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) = (D : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    rwa [hlhs] at hrpow
  exact ⟨D, hD_gt, hDd, hD_real⟩

private lemma geom_sum_rpow_two_le {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    (∑ j ∈ Finset.range t, ((2 : ℝ) ^ j) ^ ((1 : ℝ) / (d : ℝ))) ≤
      2 * (d : ℝ) * ((2 : ℝ) ^ t) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hq_pow : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ ((1 : ℝ) / (d : ℝ)) = q ^ k := by
    intro k
    dsimp only [q]
    rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hq_d : q ^ d = 2 := by
    rw [← hq_pow d, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have hq1 : 1 ≤ q := Real.one_le_rpow (by norm_num) (by positivity)
  have htele : ∀ n : ℕ, (q - 1) * (∑ k ∈ Finset.range n, q ^ k) = q ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hsum_d_le : (∑ k ∈ Finset.range d, q ^ k) ≤ 2 * (d : ℝ) := by
    calc (∑ k ∈ Finset.range d, q ^ k)
        ≤ ∑ _k ∈ Finset.range d, (2 : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [← hq_d]
          exact pow_le_pow_right₀ hq1 (Finset.mem_range.mp hk).le
      _ = 2 * (d : ℝ) := by simp [mul_comm]
  have h1_le : 1 ≤ (q - 1) * (2 * (d : ℝ)) := by
    have htd := htele d
    rw [hq_d] at htd
    have hmul : (q - 1) * (∑ k ∈ Finset.range d, q ^ k) ≤ (q - 1) * (2 * (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_d_le (by linarith)
    linarith
  have hS_nonneg : 0 ≤ ∑ j ∈ Finset.range t, q ^ j :=
    Finset.sum_nonneg fun j _ ↦ pow_nonneg (by linarith) j
  have hqt_le : (q - 1) * (∑ j ∈ Finset.range t, q ^ j) ≤ q ^ t := by
    linarith [htele t]
  simp only [hq_pow]
  calc (∑ j ∈ Finset.range t, q ^ j)
      = 1 * (∑ j ∈ Finset.range t, q ^ j) := (one_mul _).symm
    _ ≤ ((q - 1) * (2 * (d : ℝ))) * (∑ j ∈ Finset.range t, q ^ j) :=
        mul_le_mul_of_nonneg_right h1_le hS_nonneg
    _ = 2 * (d : ℝ) * ((q - 1) * (∑ j ∈ Finset.range t, q ^ j)) := by ring
    _ ≤ 2 * (d : ℝ) * q ^ t := mul_le_mul_of_nonneg_left hqt_le (by positivity)

/-- Open sign cell of a finite point set `A : Finset (Fin d → ℝ)` cut out by strict signs `σ`
of `t` polynomials `P : Fin t → MvPolynomial (Fin d) ℝ`. -/
noncomputable def signCell {d t : ℕ} (A : Finset (Fin d → ℝ))
    (P : Fin t → MvPolynomial (Fin d) ℝ) (σ : Fin t → Bool) : Finset (Fin d → ℝ) :=
  A.filter fun x ↦ ∀ j : Fin t,
    if σ j then 0 < MvPolynomial.eval x (P j) else MvPolynomial.eval x (P j) < 0

/-- Open sign cell for `Finset (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def signCellEuclidean {d t : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d)))
    (P : Fin t → MvPolynomial (Fin d) ℝ) (σ : Fin t → Bool) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  A.filter fun x ↦ ∀ j : Fin t,
    if σ j then 0 < MvPolynomial.eval x.ofLp (P j) else MvPolynomial.eval x.ofLp (P j) < 0

/-- **Iterated `t`-Bisection Polynomial Cell Partition (`Fin d → ℝ`)**:
For any `d ≥ 1`, `t : ℕ`, and `A : Finset (Fin d → ℝ)`, there exist `t` nonzero polynomials
`P : Fin t → MvPolynomial (Fin d) ℝ` whose product `Q = ∏ j, P j` is nonzero of total degree at
most `2 * d * (d! * 2^t)^(1/d)` (with each `(P j).totalDegree ≤ (d! * 2^j)^(1/d)`), partitioning
`{x ∈ A | eval x Q ≠ 0}` into `2 ^ t` pairwise disjoint sign cells, each of size `≤ #A / 2 ^ t`. -/
theorem exists_polynomial_cell_partition {d : ℕ} (hd : 1 ≤ d) (t : ℕ)
    (A : Finset (Fin d → ℝ)) :
    ∃ P : Fin t → MvPolynomial (Fin d) ℝ,
      (∀ j : Fin t, P j ≠ 0) ∧
      (∏ j : Fin t, P j) ≠ 0 ∧
      (∀ j : Fin t,
        ((P j).totalDegree : ℝ) ≤ ((d.factorial * 2 ^ j.1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ∧
      (((∏ j : Fin t, P j).totalDegree : ℝ) ≤
        2 * (d : ℝ) * ((d.factorial * 2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ∧
      (∀ σ₁ σ₂ : Fin t → Bool, σ₁ ≠ σ₂ → Disjoint (signCell A P σ₁) (signCell A P σ₂)) ∧
      Finset.univ.biUnion (signCell A P) =
        A.filter (fun x ↦ MvPolynomial.eval x (∏ j : Fin t, P j) ≠ 0) ∧
      ∀ σ : Fin t → Bool, 2 ^ t * #(signCell A P σ) ≤ #A := by
  -- Step 1: Build `P : Fin t → MvPolynomial (Fin d) ℝ` by induction on `t`
  have hbuild : ∃ P : Fin t → MvPolynomial (Fin d) ℝ,
      (∀ j : Fin t, P j ≠ 0) ∧
      (∀ j : Fin t,
        ((P j).totalDegree : ℝ) ≤ ((d.factorial * 2 ^ j.1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ∧
      (∀ σ : Fin t → Bool, 2 ^ t * #(signCell A P σ) ≤ #A) := by
    induction t with
    | zero =>
      refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun σ ↦ ?_⟩
      have hcell : signCell A Fin.elim0 σ = A := by
        ext x
        simp [signCell]
      simp [hcell]
    | succ k ih =>
      obtain ⟨P₀, hP₀_ne, hP₀_deg, hP₀_card⟩ := ih
      obtain ⟨D_k, hDk_gt, -, hDk_real⟩ := exists_degree_choose_gt hd (2 ^ k)
      have hcard_bool : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
      let e : Fin (2 ^ k) ≃ (Fin k → Bool) := (Fintype.equivFinOfCardEq hcard_bool).symm
      obtain ⟨P_last, hPl_ne, hPl_deg, hPl_bisect⟩ :=
        exists_polynomial_ham_sandwich hDk_gt (fun i : Fin (2 ^ k) ↦ signCell A P₀ (e i))
      let P : Fin (k + 1) → MvPolynomial (Fin d) ℝ :=
        @Fin.snoc k (fun _ ↦ MvPolynomial (Fin d) ℝ) P₀ P_last
      refine ⟨P, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [P] using hPl_ne
        · simpa [P] using hP₀_ne i
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [P, Fin.snoc_last, Fin.val_last]
          exact (Nat.cast_le.mpr hPl_deg).trans hDk_real
        · simpa [P] using hP₀_deg i
      · intro σ
        let σ₀ : Fin k → Bool := Fin.init σ
        let b : Bool := σ (Fin.last k)
        have hcell_eq : signCell A P σ =
            (signCell A P₀ σ₀).filter (fun x ↦
              if b then 0 < MvPolynomial.eval x P_last else MvPolynomial.eval x P_last < 0) := by
          ext x
          simp only [signCell, Finset.mem_filter]
          refine ⟨fun ⟨hxA, hall⟩ ↦ ⟨⟨hxA, fun i ↦ ?_⟩, ?_⟩, fun ⟨⟨hxA, hall₀⟩, hlast⟩ ↦ ⟨hxA, ?_⟩⟩
          · simpa [P, σ₀, Fin.init] using hall i.castSucc
          · simpa [P, b] using hall (Fin.last k)
          · intro j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simpa [P, b] using hlast
            · simpa [P, σ₀, Fin.init] using hall₀ i
        have hbis := hPl_bisect (e.symm σ₀)
        rw [Equiv.apply_symm_apply] at hbis
        have h2_le : 2 * #(signCell A P σ) ≤ #(signCell A P₀ σ₀) := by
          rw [hcell_eq]
          cases b
          · simpa using hbis.2
          · simpa using hbis.1
        calc 2 ^ (k + 1) * #(signCell A P σ)
            = 2 ^ k * (2 * #(signCell A P σ)) := by ring
          _ ≤ 2 ^ k * #(signCell A P₀ σ₀) := Nat.mul_le_mul_left _ h2_le
          _ ≤ #A := hP₀_card σ₀
  obtain ⟨P, hP_ne, hP_deg, hP_card⟩ := hbuild
  refine ⟨P, hP_ne, ?_, hP_deg, ?_, ?_, ?_, hP_card⟩
  · -- Nonzero product `∏ j, P j ≠ 0`
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hP_ne j
  · -- Total degree of product via geometric series
    have hprod_nat : (∏ j : Fin t, P j).totalDegree ≤ ∑ j : Fin t, (P j).totalDegree :=
      mvPoly_totalDegree_finset_prod_le Finset.univ P
    have hprod_real : (((∏ j : Fin t, P j).totalDegree : ℕ) : ℝ) ≤
        ∑ j : Fin t, ((P j).totalDegree : ℝ) := by exact_mod_cast hprod_nat
    have hsum_range : (∑ j : Fin t, ((d.factorial * 2 ^ j.1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) =
        ((d.factorial : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
          ∑ k ∈ Finset.range t, ((2 : ℝ) ^ k) ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ((2 : ℝ) ^ k) ^ ((1 : ℝ) / (d : ℝ))) t,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
    have hgeom := geom_sum_rpow_two_le hd t
    have hfact_rpow : ((d.factorial : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
        (((2 : ℝ) ^ t) ^ ((1 : ℝ) / (d : ℝ))) =
          ((d.factorial * 2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
    calc (((∏ j : Fin t, P j).totalDegree : ℕ) : ℝ)
        ≤ ∑ j : Fin t, ((P j).totalDegree : ℝ) := hprod_real
      _ ≤ ∑ j : Fin t, ((d.factorial * 2 ^ j.1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hP_deg j
      _ = ((d.factorial : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
            ∑ k ∈ Finset.range t, ((2 : ℝ) ^ k) ^ ((1 : ℝ) / (d : ℝ)) := hsum_range
      _ ≤ ((d.factorial : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
            (2 * (d : ℝ) * ((2 : ℝ) ^ t) ^ ((1 : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * (d : ℝ) * (((d.factorial : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
            (((2 : ℝ) ^ t) ^ ((1 : ℝ) / (d : ℝ)))) := by ring
      _ = 2 * (d : ℝ) * ((d.factorial * 2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
          rw [hfact_rpow]
  · -- Pairwise disjointness of sign cells
    intro σ₁ σ₂ hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (Finset.mem_filter.mp hx₁).2 j
    have h2 := (Finset.mem_filter.mp hx₂).2 j
    cases hs₁ : σ₁ j <;> cases hs₂ : σ₂ j
    · exact hj (hs₁.trans hs₂.symm)
    · rw [hs₁] at h1; rw [hs₂] at h2; simp at h1 h2; linarith
    · rw [hs₁] at h1; rw [hs₂] at h2; simp at h1 h2; linarith
    · exact hj (hs₁.trans hs₂.symm)
  · -- Exact decomposition of `{x ∈ A | eval x Q ≠ 0}`
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, signCell, Finset.mem_filter,
      map_prod, Finset.prod_ne_zero_iff]
    constructor
    · rintro ⟨σ, hxA, hσ⟩
      refine ⟨hxA, fun j _ ↦ ?_⟩
      have hj := hσ j
      cases hb : σ j <;> rw [hb] at hj <;> simp at hj <;> linarith
    · rintro ⟨hxA, hall⟩
      refine ⟨fun j ↦ decide (0 < MvPolynomial.eval x (P j)), hxA, fun j ↦ ?_⟩
      by_cases hpos : 0 < MvPolynomial.eval x (P j)
      · simp [hpos]
      · have hne := hall j trivial
        have hlt : MvPolynomial.eval x (P j) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
        simp [hpos, hlt]

/-- Euclidean-space version of `exists_polynomial_cell_partition` for
`Finset (EuclideanSpace ℝ (Fin d))` (requiring no `DecidableEq` instance on `ℝ^d`). -/
theorem exists_polynomial_cell_partition_euclidean {d : ℕ} (hd : 1 ≤ d) (t : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ P : Fin t → MvPolynomial (Fin d) ℝ,
      (∀ j : Fin t, P j ≠ 0) ∧
      (∏ j : Fin t, P j) ≠ 0 ∧
      (∀ j : Fin t,
        ((P j).totalDegree : ℝ) ≤ ((d.factorial * 2 ^ j.1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ∧
      (((∏ j : Fin t, P j).totalDegree : ℝ) ≤
        2 * (d : ℝ) * ((d.factorial * 2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ∧
      (∀ σ₁ σ₂ : Fin t → Bool, σ₁ ≠ σ₂ →
        Disjoint (signCellEuclidean A P σ₁) (signCellEuclidean A P σ₂)) ∧
      (∀ x ∈ A, MvPolynomial.eval x.ofLp (∏ j : Fin t, P j) ≠ 0 ↔
        ∃ σ : Fin t → Bool, x ∈ signCellEuclidean A P σ) ∧
      ∀ σ : Fin t → Bool, 2 ^ t * #(signCellEuclidean A P σ) ≤ #A := by
  classical
  let toCoord : EuclideanSpace ℝ (Fin d) ↪ (Fin d → ℝ) :=
    { toFun := fun x ↦ x.ofLp
      inj' := fun x y h ↦ (WithLp.equiv 2 (Fin d → ℝ)).injective h }
  obtain ⟨P, hP_ne, hQ_ne, hP_deg, hQ_deg, hdisj, hbiUnion, hcard⟩ :=
    exists_polynomial_cell_partition hd t (A.map toCoord)
  have hcell_map : ∀ σ : Fin t → Bool,
      (signCellEuclidean A P σ).map toCoord = signCell (A.map toCoord) P σ := by
    intro σ
    ext y
    simp only [Finset.mem_map, signCellEuclidean, signCell, Finset.mem_filter, toCoord]
    constructor
    · rintro ⟨x, ⟨hxA, hσ⟩, rfl⟩
      exact ⟨⟨x, hxA, rfl⟩, hσ⟩
    · rintro ⟨⟨x, hxA, rfl⟩, hσ⟩
      exact ⟨x, ⟨hxA, hσ⟩, rfl⟩
  refine ⟨P, hP_ne, hQ_ne, hP_deg, hQ_deg, ?_, ?_, ?_⟩
  · intro σ₁ σ₂ hne
    have hd_map := hdisj σ₁ σ₂ hne
    rw [← hcell_map σ₁, ← hcell_map σ₂, Finset.disjoint_map] at hd_map
    exact hd_map
  · intro x hxA
    have hx_map : toCoord x ∈ A.map toCoord := Finset.mem_map_of_mem toCoord hxA
    have hmem_iff := Finset.ext_iff.mp hbiUnion (toCoord x)
    have hinj : ∀ y : EuclideanSpace ℝ (Fin d), toCoord y = toCoord x ↔ y = x :=
      fun y ↦ toCoord.injective.eq_iff
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, hx_map,
      ← hcell_map, Finset.mem_map, hinj] at hmem_iff
    exact hmem_iff.symm.trans (exists_congr fun σ ↦
      ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hxσ ↦ ⟨x, hxσ, rfl⟩⟩)
  · intro σ
    have hc := hcard σ
    rwa [← hcell_map σ, Finset.card_map, Finset.card_map] at hc

end CellPartition

end Erdos1083
