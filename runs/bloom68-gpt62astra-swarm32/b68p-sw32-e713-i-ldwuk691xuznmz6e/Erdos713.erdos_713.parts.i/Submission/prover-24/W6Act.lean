import Submission.W6Group

/-! The dyadic order constraint on an almost square W6-free direction table. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Rigidity

def permD (X : Type*) [Fintype X] : BiD (Equiv.Perm X) where
  d g h := ∑ i, if g i = h i then 0 else 1
  refl := by simp
  symm g h := by simp only [eq_comm]
  tri a b c := by
    rw [← sum_add_distrib]
    apply sum_le_sum; intro i _; split_ifs <;> simp_all
  left g h i := by simp only [Equiv.Perm.mul_apply, Equiv.apply_eq_iff_eq]
  right g h i := Equiv.sum_comp g (fun t ↦ if h t = i t then 0 else 1)

lemma permD_eq (X : Type*) [Fintype X] (a b : Equiv.Perm X) :
  (permD X).d a b = (univ.filter fun i ↦ a i ≠ b i).card := by
  simp [permD,card_filter,ite_not]


/-- A square, padded Latin direction table, with specified valid cells and
independently completed permutation in each direction. -/
structure W6Data (I X : Type*) [Fintype I] [Fintype X] where
  eqcard : Fintype.card I = Fintype.card X
  f : I → Equiv.Perm X
  A : I → Finset X
  uniq {i j : I} {x : X} : x ∈ A i → x ∈ A j → f i x = f j x → i = j

namespace W6Data
variable {I X : Type*} [Fintype I] [Fintype X] (T : W6Data I X)

abbrev n (_T : W6Data I X) := Fintype.card I

def holes := ∑ i, (T.A i)ᶜ.card
/-- Simultaneous left and right shift in the two-swap identity. -/
def left (d e : I) := T.f e * (T.f d)⁻¹
def right (d e : I) := (T.f e)⁻¹ * T.f d

/-- Number of trilinear failures with prescribed tested label `i`. -/
def err (i : I) := ∑ d, ∑ e, (permD X).d (T.left d e * T.f i) (T.f i * T.right d e)
def totalErr := ∑ i, T.err i
/-- Total failure count of commutation of `W` with the left shifts. -/
def commErr (W : Equiv.Perm X) := ∑ d, ∑ e, (permD X).d (W * T.left d e) (T.left d e * W)

end W6Data
end Rigidity

open Finset Function
open scoped Classical
namespace Rigidity.W6Data

variable {I X : Type*} [Fintype I] [Fintype X] (T : W6Data I X)

/-- Number of directions whose cell at `x` is missing. -/
def miss (x : X) : ℕ := (univ.filter fun i => x ∉ T.A i).card

theorem miss_sum : ∑ x, T.miss x = T.holes := by
  unfold miss holes
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1
  ext x
  simp

/-- Complete a single column to a bijection, keeping every valid cell unchanged. -/
lemma exists_column_equiv (x : X) : ∃ c : I ≃ X, ∀ i, x ∈ T.A i → c i = T.f i x := by
  let c₀ : I ≃ X := Fintype.equivOfCardEq T.eqcard
  let D := {i : I // x ∈ T.A i}
  have hinj : Injective (fun i : D => T.f i.1 x) :=
    fun i j h => Subtype.ext (T.uniq i.2 j.2 h)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun i : D => c₀ i.1)
    (fun i : D => T.f i.1 x) (c₀.injective.comp Subtype.val_injective) hinj
  exact ⟨c₀.trans τ, fun i hi => hτ ⟨i, hi⟩⟩

/-- In a completed column, conjugating `W` matches its action on the labels. Only
labels missing from the original column at the source or at the target can fail. -/
theorem exists_match (W : Equiv.Perm X) (x : X) : ∃ σ : Equiv.Perm I,
    (univ.filter (fun i => W (T.f i x) ≠ T.f (σ i) x)).card ≤ 2 * T.miss x := by
  obtain ⟨c, hc⟩ := T.exists_column_equiv x
  let σ := (c.trans W).trans c.symm
  have hσ (i : I) : W (c i) = c (σ i) := by simp [σ]
  let B := univ.filter fun i => x ∉ T.A i
  have hsub : (univ.filter fun i => W (T.f i x) ≠ T.f (σ i) x) ⊆ B ∪ B.map σ.symm.toEmbedding := by
    intro i hi
    simp only [mem_union, mem_map_equiv, Equiv.symm_symm, B, mem_filter, mem_univ, true_and]
    by_cases h : x ∈ T.A i
    · exact Or.inr fun h' => (mem_filter.mp hi).2 (by rw [← hc i h, ← hc (σ i) h', hσ])
    · exact Or.inl h
  refine ⟨σ, (card_le_card hsub).trans ?_⟩
  calc
    _ ≤ B.card + (B.map σ.symm.toEmbedding).card := card_union_le ..
    _ = 2 * T.miss x := by rw [card_map, two_mul]; rfl

/-- Testing at `right d e x` sees every disagreement except for at most `miss x`
points: the completed column, followed by `(T.f e)⁻¹`, enumerates `X` bijectively. -/
theorem test_le (u v : Equiv.Perm X) (x : X) (e : I) :
    (permD X).d u v ≤ T.miss x +
      (univ.filter (fun d => u (T.right d e x) ≠ v (T.right d e x))).card := by
  obtain ⟨c, hc⟩ := T.exists_column_equiv x
  let z := c.trans (T.f e).symm
  have hz (i : I) (hi : x ∈ T.A i) : z i = T.right i e x := by
    change (T.f e).symm (c i) = (T.f e).symm (T.f i x)
    rw [hc i hi]
  let B := univ.filter fun i => x ∉ T.A i
  let D := univ.filter fun d => u (T.right d e x) ≠ v (T.right d e x)
  rw [permD_eq]
  refine le_trans (card_le_card_of_injOn (t := B ∪ D) z.symm ?_ z.symm.injective.injOn)
    (card_union_le B D)
  intro y hy
  by_cases h : x ∈ T.A (z.symm y)
  · apply mem_union_right _
    have he : y = T.right (z.symm y) e x := by simpa only [Equiv.apply_symm_apply] using hz _ h
    exact mem_filter.mpr ⟨mem_univ _, he ▸ (mem_filter.mp hy).2⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- Indicator-sum form of `exists_match`, in the convention of `permD`. -/
theorem exists_match_sum (W : Equiv.Perm X) (x : X) : ∃ σ : Equiv.Perm I,
    (∑ i, if W (T.f i x) = T.f (σ i) x then 0 else 1) ≤ 2 * T.miss x := by
  simpa only [card_filter, ite_not] using T.exists_match W x

/-- Indicator-sum form of `test_le`, in the convention of `permD`. -/
theorem test_le_sum (u v : Equiv.Perm X) (x : X) (e : I) :
    (permD X).d u v ≤ T.miss x +
      ∑ d, if u (T.right d e x) = v (T.right d e x) then 0 else 1 := by
  simpa only [card_filter, ite_not] using T.test_le u v x e

end Rigidity.W6Data

open Finset
open scoped Classical

namespace Rigidity.W6Data

variable {I X : Type*} [Fintype I] [Fintype X] (T : W6Data I X)

/-- A threshold on any finite exceptional set charges its cardinality to the full sum. -/
private lemma threshold_mass {α : Type*} [Fintype α] (s : Finset α) (cost : α → ℕ) (k : ℕ)
    (hk : ∀ x ∈ s, k ≤ cost x) : s.card * k ≤ ∑ x, cost x := calc
  _ ≤ ∑ x ∈ s, cost x := by simpa using s.card_nsmul_le_sum cost k hk
  _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

private def estimateGood (b : ℕ) : Finset I :=
  univ.filter fun i ↦ (T.A i)ᶜ.card ≤ b ∧ 8 * T.err i ≤ T.n * b^2

private lemma mem_estimateGood {b : ℕ} {i : I} :
    i ∈ T.estimateGood b ↔ (T.A i)ᶜ.card ≤ b ∧ 8 * T.err i ≤ T.n * b^2 :=
  mem_filter_univ _

private lemma estimate_few {b : ℕ} (hb : 1 ≤ b) (hn : 0 < T.n)
    (hH : 64 * T.holes ≤ b^2) (hE : 64 * T.totalErr ≤ T.n * b^3) :
    T.n - (T.estimateGood b).card ≤ b := by
  let H := univ.filter fun i ↦ b < (T.A i)ᶜ.card
  let E := univ.filter fun i ↦ T.n * b^2 < 8 * T.err i
  have hHmass : H.card * b ≤ T.holes :=
    threshold_mass H (fun i ↦ (T.A i)ᶜ.card) b fun _ hi ↦ (mem_filter.mp hi).2.le
  have hHcard : 2 * H.card ≤ b := by
    apply Nat.le_of_mul_le_mul_right ?_ hb
    calc
      2 * H.card * b = 2 * (H.card * b) := Nat.mul_assoc ..
      _ ≤ 2 * T.holes := Nat.mul_le_mul_left _ hHmass
      _ ≤ b * b := by rw [← pow_two]; omega
  have hEmass : E.card * (T.n * b^2) ≤ 8 * T.totalErr := by
    simpa only [totalErr, mul_sum] using threshold_mass E (fun i ↦ 8 * T.err i) (T.n * b^2)
      fun _ hi ↦ (mem_filter.mp hi).2.le
  have hEcard : 2 * E.card ≤ b := by
    apply Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hn (pow_pos hb 2))
    calc
      2 * E.card * (T.n * b^2) = 2 * (E.card * (T.n * b^2)) := Nat.mul_assoc ..
      _ ≤ 2 * (8 * T.totalErr) := Nat.mul_le_mul_left _ hEmass
      _ ≤ T.n * b^3 := by omega
      _ = b * (T.n * b^2) := by ring
  have hsub : (T.estimateGood b)ᶜ ⊆ H ∪ E := by
    intro i hi
    simpa only [mem_compl, mem_estimateGood, not_and_or, not_le, H, E, mem_union,
      mem_filter, mem_univ, true_and] using hi
  have hcount := (card_le_card hsub).trans (card_union_le H E)
  rw [card_compl] at hcount
  change T.n - (T.estimateGood b).card ≤ H.card + E.card at hcount
  omega

/-- On the intersection of their valid domains, different rows disagree everywhere. -/
private lemma dist_rows {i j : I} (hij : i ≠ j) :
    T.n ≤ (permD X).d (T.f i) (T.f j) + ((T.A i)ᶜ.card + (T.A j)ᶜ.card) := by
  rw [n, T.eqcard, permD_eq]
  have hsub : T.A i ∩ T.A j ⊆ univ.filter fun x ↦ T.f i x ≠ T.f j x := by
    intro x hx
    obtain ⟨hi, hj⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, fun heq ↦ hij (T.uniq hi hj heq)⟩
  have hinter := card_le_card hsub
  have hcard := card_compl_add_card (T.A i ∩ T.A j)
  rw [compl_inter] at hcard
  have hunion := card_union_le (T.A i)ᶜ (T.A j)ᶜ
  omega

private lemma good_commErr {b : ℕ} {base i : I} (hbase : base ∈ T.estimateGood b)
    (hi : i ∈ T.estimateGood b) (hc : T.commErr (T.left base i) ≤ T.err i + T.err base) :
    4 * T.commErr (T.left base i) ≤ T.n * b^2 := by
  have he₁ := (T.mem_estimateGood.mp hbase).2
  have he₂ := (T.mem_estimateGood.mp hi).2
  omega

/-- Cancel the scale `n²` in the matching estimate for a good normalized row. -/
private lemma matching_bound {n b H C E D : ℕ} (hn : 0 < n) (hbn : b ≤ n)
    (hH : 64*H ≤ b^2) (hC : 4*C ≤ n*b^2) (hE : 64*E ≤ n*b^3)
    (hD : n^2*D ≤ 3*n^2*H + n*C + 2*E) : D ≤ b^2 := by
  apply Nat.le_of_mul_le_mul_left ?_ (pow_pos hn 2)
  apply hD.trans
  have hE' : 64*E ≤ n^2*b^2 := calc
    _ ≤ n*b^3 := hE
    _ = (n*b^2)*b := by ring
    _ ≤ (n*b^2)*n := Nat.mul_le_mul_left _ hbn
    _ = _ := by ring
  nlinarith only [Nat.mul_le_mul_left (n^2) hH, Nat.mul_le_mul_left n hC, hE',
    Nat.zero_le (n^2*b^2)]

/-- The same matching acts on every right normalization. A total distance of at most `b²`
leaves at most `b` indices at distance greater than `b`. -/
private lemma acts_of_matching {b : ℕ} (hb : 1 ≤ b) (base : I) (W : Equiv.Perm X)
    (σ : Equiv.Perm I) (hσ : (∑ j, (permD X).d (W * T.f j) (T.f (σ j))) ≤ b^2) :
    Acts (permD X) (T.left base) W b b := by
  let cost (j : I) := (permD X).d (W * T.f j) (T.f (σ j))
  let bad := univ.filter fun j ↦ b < cost j
  have hm := threshold_mass bad cost b fun _ hj ↦ (mem_filter.mp hj).2.le
  refine ⟨σ, bad, Nat.le_of_mul_le_mul_right ((hm.trans hσ).trans_eq (pow_two b)) hb, ?_⟩
  intro j hj
  calc
    (permD X).d (W * T.left base j) (T.left base (σ j)) =
        (permD X).d ((W * T.f j) * (T.f base)⁻¹) (T.f (σ j) * (T.f base)⁻¹) := by
          simp only [left, mul_assoc]
    _ = cost j := (permD X).right ..
    _ ≤ b := le_of_not_gt fun h ↦ hj (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- Both exceptional sets in `Family.w6_two_pow` test distance at threshold `8*b`. -/
private lemma few_exceptions {α : Type*} [Fintype α] (s : Finset α) (cost : α → ℕ)
    {b k : ℕ} (hb : 1 ≤ b) (h : 2 * (∑ x, cost x) ≤ k * b) :
    16 * (s.filter fun x ↦ 8*b < cost x).card ≤ k := by
  let bad := s.filter fun x ↦ 8*b < cost x
  have hm := threshold_mass bad cost (8*b) fun _ hx ↦ (mem_filter.mp hx).2.le
  apply Nat.le_of_mul_le_mul_right ?_ hb
  calc
    16 * bad.card * b = 2 * (bad.card * (8*b)) := by ring
    _ ≤ 2 * (∑ x, cost x) := Nat.mul_le_mul_left _ hm
    _ ≤ _ := h

private lemma normalized_diff (base d e : I) :
    T.left base e * (T.left base d)⁻¹ = T.left d e := by simp [left, mul_assoc]

private lemma normalized_tri (base a d e : I) :
    (permD X).d (T.left d e * T.left base a) (T.left e a * T.left base d) =
      (permD X).d (T.left d e * T.f a) (T.f a * T.right d e) := by
  calc
    _ = (permD X).d ((T.left d e * T.f a) * (T.f base)⁻¹)
        ((T.f a * T.right d e) * (T.f base)⁻¹) := by simp [left, right, mul_assoc]
    _ = _ := (permD X).right ..

/-- A square W6 table with the indicated hole and trilinear error budgets has size close to
an exact power of two, given the commutator and permutation-matching estimates. -/
theorem two_pow_of_estimate {b : ℕ} (hb : 1 ≤ b) (hsize : 128*b < T.n)
    (hH : 64*T.holes ≤ b^2) (hE : 64*T.totalErr ≤ T.n*b^3)
    (hc : ∀ i j, T.commErr (T.f i * (T.f j)⁻¹) ≤ T.err i + T.err j)
    (ha : ∀ W : Equiv.Perm X, ∃ σ : Equiv.Perm I,
      T.n^2 * (∑ i, (permD X).d (W * T.f i) (T.f (σ i))) ≤
        3*T.n^2*T.holes + T.n*T.commErr W + 2*T.totalErr) :
    ∃ k : ℕ, T.n - b ≤ 2^k ∧ 2^k * (T.n - 2*b) ≤ T.n^2 := by
  have hn : 0 < T.n := by omega
  have hbn : b ≤ T.n := by omega
  have hfew := T.estimate_few hb hn hH hE
  obtain ⟨base, hbase⟩ := card_pos.mp (show 0 < (T.estimateGood b).card by omega)
  have hcomm (i : I) (hi : i ∈ T.estimateGood b) :
      4 * T.commErr (T.left base i) ≤ T.n*b^2 := T.good_commErr hbase hi (hc i base)
  let F : Family I (Equiv.Perm X) := {
    toBiD := permD X
    S := T.left base
    good := T.estimateGood b
    base := base
    base_good := hbase
    base_one := by simp [left]
    e := b
    b := b
    qerr := by change 6*b < T.n; omega
    few_bad := hfew
    separated := by
      intro i j hi hj hij
      simp only [left, (permD X).right]
      have hd := T.dist_rows hij
      have hi' := (T.mem_estimateGood.mp hi).1
      have hj' := (T.mem_estimateGood.mp hj).1
      omega
    acts := by
      intro i hi
      obtain ⟨σ, hσ⟩ := ha (T.left base i)
      exact T.acts_of_matching hb base _ σ (matching_bound hn hbn hH (hcomm i hi) hE hσ)
  }
  apply F.w6_two_pow (by change 24*b < T.n; omega)
  · intro i
    simp only [Family.w6CommBad, Family.w6Diff, F, normalized_diff]
    apply few_exceptions _ _ hb
    simp only [Fintype.sum_prod_type]
    change 2 * T.commErr (T.left base i) ≤ T.n^2 * b
    have hC := hcomm i i.2
    calc
      2 * T.commErr (T.left base i) ≤ T.n*b^2 := by omega
      _ ≤ T.n^2*b := by nlinarith only [Nat.mul_le_mul_left (T.n*b) hbn]
  · simp only [Family.w6TriBad, Family.w6Diff, F, normalized_diff, normalized_tri]
    apply few_exceptions _ _ hb
    simp only [Fintype.sum_prod_type]
    change 2 * T.totalErr ≤ T.n^3 * b
    calc
      2 * T.totalErr ≤ T.n*b^3 := by omega
      _ ≤ T.n^3*b := by
        nlinarith only [Nat.mul_le_mul_left (T.n*b) (Nat.pow_le_pow_left hbn 2)]

end Rigidity.W6Data



open Finset Function
open scoped Classical
namespace Rigidity.W6Data
variable {I X : Type*} [Fintype I] [Fintype X] (T : W6Data I X)

theorem commErr_diff_le (i j : I) :
    T.commErr (T.f i * (T.f j)⁻¹) ≤ T.err i + T.err j := by
  unfold commErr err
  simp only [← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ sum_le_sum fun e _ ↦ ?_
  let D := permD X
  let L := T.left d e
  let R := T.right d e
  let a := T.f i
  let b := T.f j
  change D.d (a * b⁻¹ * L) (L * (a * b⁻¹)) ≤ D.d (L * a) (a * R) + D.d (L * b) (b * R)
  calc
    _ = D.d (a * (b⁻¹ * (L*b))) (L*a) := by rw [← D.right b]; simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ ≤ D.d (a * (b⁻¹ * (L*b))) (a*R) + D.d (a*R) (L*a) := D.tri ..
    _ = _ := by
      rw [D.left, ← D.left b (b⁻¹*(L*b)) R, D.symm (a*R) (L*a), mul_inv_cancel_left, add_comm]

private def diff (a b : X) : ℕ := if a = b then 0 else 1
private def cell (i d e : I) (x:X) : ℕ := diff ((T.left d e) (T.f i x)) (T.f i (T.right d e x))
private def commCell (W : Equiv.Perm X) (d e : I) (y:X) : ℕ :=
  diff (W (T.left d e y)) (T.left d e (W y))
private def mis (W : Equiv.Perm X) (i j : I) (x:X) : ℕ := diff (W (T.f i x)) (T.f j x)

private lemma transport (W : Equiv.Perm X) (i j d e : I) (x : X) :
    T.mis W i j (T.right d e x) ≤
      T.cell i d e x + T.commCell W d e (T.f i x) + T.mis W i j x + T.cell j d e x := by
  unfold mis cell commCell diff
  split_ifs <;> simp_all

/-- Sum over input directions at a fixed column and a fixed denominator. -/
private lemma sum_test (W : Equiv.Perm X) (x : X) (σ : Equiv.Perm I)
    (hσ : (∑ i, T.mis W i (σ i) x) ≤ 2*T.miss x) (e : I) :
    (∑ i, (permD X).d (W*T.f i) (T.f (σ i))) ≤ 3*T.n*T.miss x +
      ∑ d, (2*(∑ i, T.cell i d e x) + ∑ i, T.commCell W d e (T.f i x)) := by
  have h (i : I) : (permD X).d (W*T.f i) (T.f (σ i)) ≤ T.miss x +
      ∑ d, T.mis W i (σ i) (T.right d e x) := T.test_le_sum ..
  calc
    _ ≤ ∑ i, (T.miss x + ∑ d, T.mis W i (σ i) (T.right d e x)) := sum_le_sum fun i _ ↦ h i
    _ = T.n*T.miss x + ∑ d, ∑ i, T.mis W i (σ i) (T.right d e x) := by
      rw [sum_add_distrib]; simp only [sum_const, card_univ, smul_eq_mul, n]; rw [sum_comm (f := fun i d ↦ T.mis W i (σ i) (T.right d e x))]
    _ ≤ T.n*T.miss x + ∑ d, ((∑ i, T.cell i d e x) + (∑ i, T.commCell W d e (T.f i x)) +
        (2*T.miss x) + ∑ i, T.cell i d e x) := by
      apply Nat.add_le_add_left; apply sum_le_sum; intro d _
      have hh := sum_le_sum (s := univ) fun i _ ↦ T.transport W i (σ i) d e x
      simp only [sum_add_distrib, Equiv.sum_comp σ (fun i ↦ T.cell i d e x)] at hh
      omega
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, n]; ring

private lemma sum_rev_four {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (g : A → B → C → D → ℕ) : (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) = ∑ d, ∑ c, ∑ b, ∑ a, g a b c d := by
  conv_lhs => enter [2,a,2,b]; rw [sum_comm]
  conv_lhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => enter [2,d,2,a]; rw [sum_comm]
  conv_lhs => enter [2,d]; rw [sum_comm]
  conv_lhs => enter [2,d,2,c]; rw [sum_comm]

/-- Propagation from a single-column permutation matching. No pointwise bound on
Latin holes or on failures of the trilinear law is needed. -/
theorem matching_estimate (hn : 0 < T.n) (W : Equiv.Perm X) :
    ∃ σ : Equiv.Perm I, T.n^2 * (∑ i, (permD X).d (W*T.f i) (T.f (σ i))) ≤
      3*T.n^2*T.holes + T.n*T.commErr W + 2*T.totalErr := by
  have hx : 0 < Fintype.card X := T.eqcard ▸ hn
  choose σ hσ using fun x : X ↦ T.exists_match_sum W x
  let A (x : X) := ∑ i, (permD X).d (W*T.f i) (T.f (σ x i))
  have htest (x : X) (e : I) := T.sum_test W x (σ x) (hσ x) e
  have hsum := sum_le_sum (s := univ) fun x _ ↦ sum_le_sum (s := univ) fun e _ ↦ htest x e
  have hleft : (∑ x, ∑ _e : I, A x) = T.n * ∑ x, A x := by simp [mul_sum, n]
  have hc : (∑ x, ∑ e, ∑ d, ∑ i, T.cell i d e x) = T.totalErr := by
    change _ = ∑ i, ∑ d, ∑ e, ∑ x, T.cell i d e x
    exact sum_rev_four _
  have hcomm : (∑ x, ∑ e, ∑ d, ∑ i, T.commCell W d e (T.f i x)) = T.n * T.commErr W := by
    rw [sum_rev_four]
    have hcomp (i d e : I) : (∑ x, T.commCell W d e (T.f i x)) = ∑ x, T.commCell W d e x :=
      Equiv.sum_comp (T.f i) (T.commCell W d e)
    simp_rw [hcomp, sum_const, card_univ, smul_eq_mul]
    rfl
  have htotal : T.n * (∑ x, A x) ≤ 3*T.n^2*T.holes + T.n*T.commErr W + 2*T.totalErr := by
    rw [← hleft]; change (∑ x, ∑ _e : I, A x) ≤ _ at hsum
    apply hsum.trans_eq
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, ← Nat.mul_assoc,
      T.miss_sum, hc, hcomm, n]
    ring
  obtain ⟨x,hxm,hxmin⟩ := exists_min_image (univ : Finset X) A (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hx))
  refine ⟨σ x, le_trans ?_ htotal⟩
  have h := sum_le_sum (s := (univ : Finset X)) (f := fun _ ↦ A x) (g := A) fun y hy ↦ hxmin y hy
  simp only [sum_const, card_univ, smul_eq_mul, ← T.eqcard] at h
  simpa only [A, pow_two, Nat.mul_assoc] using Nat.mul_le_mul_left T.n h

/-- Padded Latin tables with few genuine W6 failures have near-dyadic order. -/
theorem two_pow {b : ℕ} (hb : 1 ≤ b) (hsize : 128*b < T.n)
    (hH : 64*T.holes ≤ b^2) (hE : 64*T.totalErr ≤ T.n*b^3) :
    ∃ k : ℕ, T.n - b ≤ 2^k ∧ 2^k * (T.n - 2*b) ≤ T.n^2 := by
  exact T.two_pow_of_estimate hb hsize hH hE T.commErr_diff_le (T.matching_estimate (by omega))

end Rigidity.W6Data
#print axioms Rigidity.W6Data.two_pow
