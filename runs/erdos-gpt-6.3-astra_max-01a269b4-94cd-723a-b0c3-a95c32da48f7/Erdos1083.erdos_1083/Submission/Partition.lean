import Submission.Ham

/-!
# Polynomial bisection and finite cell selection

Use the monomials in a box of exponents as coordinates for the finite ham
sandwich theorem. Cutting all current strict sign classes at once then gives
the iteration, without any general position assumption on the points.
-/

open Finset MvPolynomial

namespace Erdos1083

/-- One polynomial cut, simultaneously for all the indexed sets. -/
private lemma polynomial_bisect {E I J : Type} [Fintype I] [Fintype J]
    (s : I → Finset E) (f : E → J → ℝ) (d : ℕ)
    (h : Fintype.card I < d ^ Fintype.card J) :
    ∃ Q : MvPolynomial J ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ Fintype.card J * d ∧ ∀ i,
      2 * ((s i).filter (fun e => 0 < eval (f e) Q)).card ≤ (s i).card ∧
      2 * ((s i).filter (fun e => eval (f e) Q < 0)).card ≤ (s i).card := by
  classical
  let m : (J → Fin d) → (J →₀ ℕ) := fun a =>
    Finsupp.equivFunOnFinite.symm (fun j => (a j).val)
  have hm : Function.Injective m := by
    intro a b hab
    funext j
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective hab) j)
  let v : E → (J → Fin d) → ℝ := fun e a => (m a).prod (fun j n => f e j ^ n)
  have hd : Fintype.card I < Fintype.card (J → Fin d) := by
    rwa [Fintype.card_fun, Fintype.card_fin]
  obtain ⟨w, hw, hb⟩ := ham hd s v
  let Q : MvPolynomial J ℝ := ∑ a, monomial (m a) (w a)
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro hz
    apply hw
    funext a
    simpa [Q, coeff_sum, coeff_monomial, hm.eq_iff] using congrArg (coeff (m a)) hz
  · apply totalDegree_finsetSum_le
    intro a _
    refine (totalDegree_monomial_le (m a) (w a)).trans ?_
    rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
    calc
      _ ≤ ∑ _ : J, d := by
        apply sum_le_sum
        intro j _
        simpa only [m, Finsupp.equivFunOnFinite_symm_apply_apply, id_eq] using (a j).isLt.le
      _ = _ := by simp
  · have he (e : E) : eval (f e) Q = ∑ a, w a * v e a := by
      simp only [Q, eval_sum, eval_monomial, v]
    simpa only [he] using hb

private lemma pcuts_prefix {E J : Type} [Fintype J] (s : Finset E) (f : E → J → ℝ)
    (k j : ℕ) (hj : j ≤ k * Fintype.card J) :
    ∃ P : Fin j → MvPolynomial J ℝ,
      (∀ i, P i ≠ 0 ∧ (P i).totalDegree ≤ Fintype.card J * 2 ^ k) ∧
      ∀ p : Fin j → Bool, 2 ^ j *
        (s.filter (fun e => ∀ i, if p i then 0 < eval (f e) (P i)
          else eval (f e) (P i) < 0)).card ≤ s.card := by
  induction j with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun p => ?_⟩
    rw [pow_zero, one_mul]
    exact card_filter_le _ _
  | succ j ih =>
    obtain ⟨P, hP, hp⟩ := ih ((Nat.le_succ j).trans hj)
    let T := fun q : Fin j → Bool => s.filter (fun e => ∀ i,
      if q i then 0 < eval (f e) (P i) else eval (f e) (P i) < 0)
    have h : Fintype.card (Fin j → Bool) < (2 ^ k : ℕ) ^ Fintype.card J := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) hj
    obtain ⟨Q, hQ, hdeg, hb⟩ := polynomial_bisect T f (2 ^ k) h
    let P' : Fin (j + 1) → MvPolynomial J ℝ := Fin.cons Q P
    refine ⟨P', ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hQ, hdeg⟩
      | succ i => simpa only [P', Fin.cons_succ] using hP i
    · intro p
      let q : Fin j → Bool := fun i => p i.succ
      have hb' (b : Bool) : 2 * ((T q).filter (fun e =>
          if b then 0 < eval (f e) Q else eval (f e) Q < 0)).card ≤ (T q).card := by
        cases b
        · exact (hb q).2
        · exact (hb q).1
      rw [pow_succ, mul_assoc]
      refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (card_le_card ?_)).trans
        (hb' (p 0)))).trans (hp q)
      intro e he
      obtain ⟨hs, hsign⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hs, ?_⟩, ?_⟩
      · intro i
        simpa only [q, P', Fin.cons_succ] using hsign i.succ
      · simpa only [P', Fin.cons_zero] using hsign 0

/-- Every strict sign class of the cuts contains at most a `2^(-k * card J)`
fraction of `s`. Points lying on a zero set need not belong to any class. -/
theorem pcuts {E J : Type} [Fintype J] (s : Finset E) (f : E → J → ℝ) (k : ℕ) :
    ∃ P : Fin (k * Fintype.card J) → MvPolynomial J ℝ,
      (∀ i, P i ≠ 0 ∧ (P i).totalDegree ≤ Fintype.card J * 2 ^ k) ∧
      ∀ p : Fin (k * Fintype.card J) → Bool, 2 ^ (k * Fintype.card J) *
        (s.filter (fun e => ∀ i, if p i then 0 < eval (f e) (P i)
          else eval (f e) (P i) < 0)).card ≤ s.card :=
  pcuts_prefix s f k _ le_rfl

/-- Count incidences of cells with endpoints in the two possible orders. -/
private lemma sum_cell_endpoints {E A I : Type} [Fintype I] [DecidableEq I] [DecidableEq A]
    (s : Finset E) (f : E → I) (a : E → A) (M : ℝ)
    (ha : ∀ x, (((s.filter fun e => a e = x).image f).card : ℝ) ≤ M) :
    ∑ i, (((s.filter fun e => f e = i).image a).card : ℝ) ≤ M * (s.image a).card := by
  let r := fun i x => x ∈ (s.filter fun e => f e = i).image a
  calc
    _ ≤ ∑ i, (((s.image a).bipartiteAbove r i).card : ℝ) := by
      refine sum_le_sum fun i _ => Nat.cast_le.mpr (card_le_card ?_)
      intro x hx
      exact (mem_bipartiteAbove r).mpr ⟨image_subset_image (filter_subset _ _) hx, hx⟩
    _ = ∑ x ∈ s.image a, ((univ.bipartiteBelow r x).card : ℝ) := by
      norm_cast
      rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ ∑ _ ∈ s.image a, M := by
      refine sum_le_sum fun x _ => le_trans (Nat.cast_le.mpr (card_le_card ?_)) (ha x)
      intro i hi
      obtain ⟨e, he, hax⟩ := mem_image.mp ((mem_bipartiteBelow r).mp hi).2
      obtain ⟨hes, hfi⟩ := mem_filter.mp he
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨hes, hax⟩, hfi⟩
    _ = _ := by simp [mul_comm]

/-- Average a single score charging both endpoint counts against the edge count.
Here `S` is the total number of edges and `X,Y` bound the incidence totals. -/
private lemma weighted_cell {I : Type} [Fintype I] [Nonempty I]
    (w x y : I → ℝ) (S X Y : ℝ) (hS : 0 < S) (hX : 0 < X) (hY : 0 < Y)
    (hw : ∑ i, w i = S) (hx : ∑ i, x i ≤ X) (hy : ∑ i, y i ≤ Y)
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hsize : ∀ i, w i * Fintype.card I ≤ 2 * S) :
    ∃ i, S ≤ 4 * (Fintype.card I : ℝ) * w i ∧
      x i * Fintype.card I ≤ 16 * X ∧ y i * Fintype.card I ≤ 16 * Y := by
  let n : ℝ := Fintype.card I
  have hn : 0 ≤ n := by positivity
  let cost := fun i => S * (X * Y) + x i * n * (S * Y) + y i * n * (S * X)
  let gain := fun i => 4 * n * w i * (X * Y)
  have hsum : ∑ i, cost i ≤ ∑ i, gain i := by
    calc
      _ = n * (S * (X * Y)) + (∑ i, x i) * n * (S * Y) + (∑ i, y i) * n * (S * X) := by
        simp only [cost, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_mul, n]
      _ ≤ n * (S * (X * Y)) + X * n * (S * Y) + Y * n * (S * X) := by gcongr
      _ ≤ 4 * n * S * (X * Y) := by linarith only [show 0 ≤ n * S * X * Y by positivity]
      _ = _ := by simp only [gain, ← sum_mul, ← mul_sum, hw]
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty hsum
  dsimp only [cost, gain] at hi
  have h₀ : 0 ≤ S * (X * Y) := by positivity
  have h₁ : 0 ≤ x i * n * (S * Y) := by have := hx0 i; positivity
  have h₂ : 0 ≤ y i * n * (S * X) := by have := hy0 i; positivity
  have hb : w i * n ≤ 2 * S := hsize i
  have hg : 4 * n * w i * (X * Y) ≤ 16 * S * (X * Y) := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hb, hS]) (mul_pos hX hY).le
  refine ⟨i, le_of_mul_le_mul_right ?_ (mul_pos hX hY),
    le_of_mul_le_mul_right ?_ (mul_pos hS hY), le_of_mul_le_mul_right ?_ (mul_pos hS hX)⟩
  · linarith only [hi, h₁, h₂]
  · linarith only [hi, hg, h₀, h₂]
  · linarith only [hi, hg, h₀, h₁]

/-- If every cell has at most twice the average number of edges, and each
endpoint meets a bounded number of cells, there is a cell with many edges
but few distinct endpoints on both sides. -/
theorem pick_cell {E A B I : Type} [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (s : Finset E) (f : E → I) (a : E → A) (b : E → B) (M N : ℝ)
    (hs : s.Nonempty) (hm : 0 < M) (hn : 0 < N)
    (hsize : ∀ i, ((s.filter fun e => f e = i).card : ℝ) * Fintype.card I ≤ 2 * (s.card : ℝ))
    (ha : ∀ x, (((s.filter fun e => a e = x).image f).card : ℝ) ≤ M)
    (hb : ∀ y, (((s.filter fun e => b e = y).image f).card : ℝ) ≤ N) :
    ∃ t : Finset E, t ⊆ s ∧ (s.card : ℝ) ≤ 4 * (Fintype.card I : ℝ) * t.card ∧
      ((t.image a).card : ℝ) * Fintype.card I ≤ 16 * M * (s.image a).card ∧
      ((t.image b).card : ℝ) * Fintype.card I ≤ 16 * N * (s.image b).card := by
  let : Nonempty I := ⟨f hs.choose⟩
  let T := fun i => s.filter fun e => f e = i
  have hsum : (∑ i, ((T i).card : ℝ)) = s.card := by
    norm_cast
    exact (card_eq_sum_card_fiberwise (f := f) (s := s) (t := univ) (fun _ _ => mem_univ _)).symm
  have hS : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hA : (0 : ℝ) < (s.image a).card := by exact_mod_cast card_pos.mpr (hs.image a)
  have hB : (0 : ℝ) < (s.image b).card := by exact_mod_cast card_pos.mpr (hs.image b)
  obtain ⟨i, hi, hiA, hiB⟩ := weighted_cell
    (fun i => (T i).card) (fun i => ((T i).image a).card) (fun i => ((T i).image b).card)
    _ _ _ hS (mul_pos hm hA) (mul_pos hn hB) hsum
    (sum_cell_endpoints s f a M ha) (sum_cell_endpoints s f b N hb)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) hsize
  refine ⟨T i, filter_subset _ _, hi, ?_, ?_⟩
  · simpa only [mul_assoc] using hiA
  · simpa only [mul_assoc] using hiB

/-- Place the endpoints injectively in a rectangular array and take a row
supporting at least the average number of edges. -/
private lemma thin_image_nat {E A : Type} [DecidableEq A] (s : Finset E) (a : E → A)
    {K L : ℕ} (hs : s.Nonempty) (h : (s.image a).card ≤ K * L) :
    ∃ t : Finset E, t ⊆ s ∧ (t.image a).card ≤ L ∧ s.card ≤ K * t.card := by
  obtain ⟨g⟩ : Nonempty (↥(s.image a) ↪ Fin K × Fin L) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨x₀, hx₀⟩ := hs.image a
  let F : A → Fin K × Fin L := fun x =>
    if hx : x ∈ s.image a then g ⟨x, hx⟩ else g ⟨x₀, hx₀⟩
  have hinj : Set.InjOn F ↑(s.image a) := by
    intro x hx y hy he
    change x ∈ s.image a at hx
    change y ∈ s.image a at hy
    simp only [F, dif_pos hx, dif_pos hy] at he
    exact congrArg Subtype.val (g.injective he)
  let f := fun e => (F (a e)).1
  have hu : (univ : Finset (Fin K)).Nonempty := ⟨(F x₀).1, mem_univ _⟩
  have hsum : ∑ _ : Fin K, s.card ≤ ∑ i, K * (s.filter fun e => f e = i).card := by
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum,
      ← card_eq_sum_card_fiberwise (f := f) (s := s) (t := univ) (fun _ _ => mem_univ _)]
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le hu hsum
  let t := s.filter fun e => f e = i
  have ht : t ⊆ s := filter_subset _ _
  have hsub : t.image a ⊆ s.image a := image_subset_image ht
  have hf (x : A) (hx : x ∈ t.image a) : (F x).1 = i := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp he).2
  refine ⟨t, ht, ?_, hi⟩
  rw [← Fintype.card_fin L, ← card_univ]
  apply card_le_card_of_injOn (fun x => (F x).2) (fun _ _ => mem_univ _)
  intro x hx y hy hxy
  exact hinj (hsub hx) (hsub hy) (Prod.ext ((hf x hx).trans (hf y hy).symm) hxy)

/-- Thin to at most `n` endpoints while keeping at least a `1 / (4 * M)`
fraction of the edges. Both parameters may be nonintegral. -/
theorem thin_image {E A : Type} [DecidableEq A] (s : Finset E) (a : E → A)
    (n M : ℝ) (hs : s.Nonempty) (hn : 1 ≤ n) (hm : 1 ≤ M)
    (ha : ((s.image a).card : ℝ) ≤ n * M) :
    ∃ t : Finset E, t ⊆ s ∧ ((t.image a).card : ℝ) ≤ n ∧ (s.card : ℝ) ≤ 4 * M * t.card := by
  have hl : n ≤ 2 * (⌊n⌋₊ : ℝ) := by
    have h1 : (1 : ℝ) ≤ ⌊n⌋₊ := by exact_mod_cast (show 1 ≤ ⌊n⌋₊ from Nat.floor_pos.mpr hn)
    linarith [Nat.lt_floor_add_one n]
  have hk : (⌈2 * M⌉₊ : ℝ) ≤ 4 * M := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * M by linarith)]
  have h : (s.image a).card ≤ ⌈2 * M⌉₊ * ⌊n⌋₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    calc
      _ ≤ n * M := ha
      _ ≤ 2 * (⌊n⌋₊ : ℝ) * M := mul_le_mul_of_nonneg_right hl (by linarith)
      _ = (2 * M) * (⌊n⌋₊ : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  obtain ⟨t, ht, hta, htc⟩ := thin_image_nat s a hs h
  refine ⟨t, ht, le_trans (Nat.cast_le.mpr hta) (Nat.floor_le (by linarith)), ?_⟩
  exact le_trans (by exact_mod_cast htc : (s.card : ℝ) ≤ (⌈2 * M⌉₊ : ℝ) * t.card)
    (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))

end Erdos1083
