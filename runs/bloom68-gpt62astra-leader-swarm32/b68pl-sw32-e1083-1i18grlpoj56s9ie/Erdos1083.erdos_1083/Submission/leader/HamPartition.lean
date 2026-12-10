import FormalConjecturesUtil

/-! # Simultaneous bisection and polynomial sign partitions

From the Borsuk–Ulam property for odd maps on the boundary of a cube, this
file constructs simultaneous strict-sign bisectors for arbitrary families of
finite point sets. A continuous majority detector is a sum of products of
positive parts over all strict-majority subsets.
-/

open scoped BigOperators Finset

namespace Erdos1083.Partition

/-- Cube formulation of the Borsuk–Ulam property, to be discharged by the
antipodal-zero lemma. -/
def CubeBU : Prop :=
  ∀ (k : ℕ) (f : (Fin (k+1) → ℝ) → (Fin k → ℝ)), Continuous f →
    (∀ x, f (-x) = -f x) →
    ∃ x, (∀ i, |x i| ≤ 1) ∧ (∃ i, |x i| = 1) ∧ f x = 0

/-- Continuous detector for a strict positive majority. -/
noncomputable def posMajority {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  ∑ U ∈ s.powerset.filter (fun U => s.card < 2 * U.card), ∏ x ∈ U, max 0 (f x)

private theorem posMajority_pos_iff {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 < posMajority s f ↔ s.card < 2 * (s.filter fun x => 0 < f x).card := by
  classical
  rw [posMajority, Finset.sum_pos_iff_of_nonneg
    (fun U _ => Finset.prod_nonneg (fun x _ => le_max_left 0 (f x)))]
  constructor
  · rintro ⟨U, hU, hprod⟩
    obtain ⟨hsub, hmaj⟩ := Finset.mem_filter.mp hU
    have hcard : U.card ≤ (s.filter fun x => 0 < f x).card := by
      apply Finset.card_le_card
      intro x hx
      refine Finset.mem_filter.mpr ⟨(Finset.mem_powerset.mp hsub) hx, ?_⟩
      by_contra! hnonpos
      have hzero : (∏ y ∈ U, max 0 (f y)) = 0 := Finset.prod_eq_zero hx (max_eq_left hnonpos)
      linarith
    omega
  · intro hmaj
    let U := s.filter fun x => 0 < f x
    refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hmaj⟩,
      Finset.prod_pos fun x hx => ?_⟩
    exact lt_of_lt_of_le (Finset.mem_filter.mp hx).2 (le_max_right _ _)

private theorem continuous_posMajority {T α : Type*} [TopologicalSpace T]
    (s : Finset α) (F : T → α → ℝ) (hF : ∀ x, Continuous fun a => F a x) :
    Continuous fun a => posMajority s (F a) := by
  unfold posMajority
  apply continuous_finsetSum
  intro U hU
  apply continuous_finsetProd
  exact fun x _ => continuous_const.max (hF x)

/-- A polynomial or function bisects a point set if each strict sign contains
at most half the points. Zeros may be assigned to the partition boundary. -/
def Bisects {α : Type*} (s : Finset α) (f : α → ℝ) : Prop :=
  2 * (s.filter fun x => 0 < f x).card ≤ s.card ∧
  2 * (s.filter fun x => f x < 0).card ≤ s.card

private theorem bisects_of_majority_eq {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : posMajority s f = posMajority s (fun x => -f x)) : Bisects s f := by
  classical
  let P := s.filter fun x => 0 < f x
  let N := s.filter fun x => f x < 0
  have hs : P.card + N.card ≤ s.card := by
    have hd : Disjoint P N := Finset.disjoint_filter.mpr (fun x _ hx => not_lt.mpr (le_of_lt hx))
    rw [← Finset.card_union_of_disjoint hd]
    apply Finset.card_le_card
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hiff : s.card < 2 * P.card ↔ s.card < 2 * N.card := by
    simpa [P, N, posMajority_pos_iff] using (iff_of_eq (congrArg (0 < ·) hf))
  change 2 * P.card ≤ _ ∧ 2 * N.card ≤ _
  omega

/-- Simultaneous bisection by one member of a continuous odd family, not
necessarily linear. The parameter is on the unit cube boundary, hence nonzero. -/
theorem exists_odd_bisector (hBU : CubeBU) {k : ℕ} {α : Type*}
    (s : Fin k → Finset α) (L : (Fin (k+1) → ℝ) → α → ℝ)
    (hLc : ∀ x, Continuous fun a => L a x) (hLneg : ∀ a x, L (-a) x = -L a x) :
    ∃ a : Fin (k+1) → ℝ, (∀ j, |a j| ≤ 1) ∧ (∃ j, |a j| = 1) ∧
      ∀ i, Bisects (s i) (L a) := by
  let G (a : Fin (k+1) → ℝ) (i : Fin k) := posMajority (s i) (L a) - posMajority (s i) (L (-a))
  have hGc : Continuous G := continuous_pi fun i =>
    (continuous_posMajority (s i) L hLc).sub ((continuous_posMajority (s i) L hLc).comp continuous_neg)
  have hGn (a : Fin (k+1) → ℝ) : G (-a) = -G a := by
    funext i
    simp [G]
  obtain ⟨a, ha, ha', ha0⟩ := hBU k G hGc hGn
  refine ⟨a, ha, ha', fun i => bisects_of_majority_eq (s i) (L a) ?_⟩
  have hgi : G a i = 0 := congrFun ha0 i
  have hn : L (-a) = fun x => -L a x := funext (hLneg a)
  simpa [G, hn, sub_eq_zero] using hgi

/-- Finite ham-sandwich theorem in coefficient form. Given k finite point
families and k+1 real-valued functions, a nonzero real coefficient vector
simultaneously bisects them. -/
theorem exists_linear_bisector (hBU : CubeBU) {k : ℕ} {α : Type*}
    (s : Fin k → Finset α) (v : Fin (k+1) → α → ℝ) :
    ∃ a : Fin (k+1) → ℝ, (∃ j, a j ≠ 0) ∧
      ∀ i, Bisects (s i) (fun x => ∑ j, a j * v j x) := by
  let L (a : Fin (k+1) → ℝ) (x : α) := ∑ j, a j * v j x
  obtain ⟨a, -, ⟨i, hi⟩, ha⟩ := exists_odd_bisector hBU s L
    (fun x => continuous_finsetSum _ (fun j _ => (continuous_apply j).mul continuous_const))
    (fun a x => by simp [L, Finset.sum_neg_distrib])
  exact ⟨a, ⟨i, fun h => by simp [h] at hi⟩, ha⟩

open MvPolynomial

private theorem eval_combination {σ ι : Type*} [Fintype ι]
    (v : ι → MvPolynomial σ ℝ) (a : ι → ℝ) (x : σ → ℝ) :
    eval x (∑ j, a j • v j) = ∑ j, a j * eval x (v j) := by
  simp [Algebra.smul_def]

/-- Simultaneous bisection on a variety: use independent polynomial
restrictions on the variety to guarantee a nonzero restriction, irrespective
of the placement of the finite point sets (which themselves need not be on the variety). -/
theorem exists_polynomial_bisector_on (hBU : CubeBU) {σ : Type*} {k D : ℕ}
    (W : Set (σ → ℝ)) (s : Fin k → Finset (σ → ℝ))
    (v : Fin (k+1) → MvPolynomial σ ℝ)
    (hdeg : ∀ j, (v j).totalDegree ≤ D)
    (hW : LinearIndependent ℝ (fun j => fun x : W => eval x.val (v j))) :
    ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ D ∧ (∃ x ∈ W, eval x p ≠ 0) ∧
      ∀ i, Bisects (s i) (fun x => eval x p) := by
  obtain ⟨a, ⟨l, hl⟩, ha⟩ := exists_linear_bisector hBU s (fun j x => eval x (v j))
  refine ⟨∑ j, a j • v j, (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun j _ =>
    (totalDegree_smul_le _ _).trans (hdeg j))), ?_, ?_⟩
  · by_contra! hn
    apply hl
    apply Fintype.linearIndependent_iff.mp hW a _ l
    funext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      eval_combination] using hn x.val x.property
  · simpa only [eval_combination] using ha

/-- The sign cell for a given strict sign pattern. Points on a wall are
excluded from all sign cells. -/
noncomputable def signCell {τ α : Type*} (value : τ → α → ℝ) (s : Finset α) {m : ℕ}
    (p : Fin m → τ) (b : Fin m → Bool) : Finset α := by
  classical
  exact s.filter (fun x => ∀ i, if b i then 0 < value (p i) x else value (p i) x < 0)

private theorem signCell_snoc {τ α : Type*} (value : τ → α → ℝ) (s : Finset α) {m : ℕ}
    (p : Fin m → τ) (q : τ) (b : Fin (m+1) → Bool) :
    signCell value s (Fin.snoc p q) b =
      (signCell value s p (fun i => b i.castSucc)).filter
        (fun x => if b (Fin.last m) then 0 < value q x else value q x < 0) := by
  classical
  ext x
  simp only [signCell, Finset.mem_filter, Fin.forall_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last, and_assoc]

/-- Iterate simultaneous bisection. The exponent of 2 in the conclusion is
exact: no rounding loss is needed. -/
theorem exists_partition_of_bisectors {τ α : Type*} (s : Finset α) (value : τ → α → ℝ)
    (adm : ℕ → τ → Prop) (m : ℕ)
    (hbis : ∀ j < m, ∀ c : (Fin j → Bool) → Finset α,
      ∃ q, adm j q ∧ ∀ b, Bisects (c b) (value q)) :
    ∃ p : Fin m → τ, (∀ i, adm i.val (p i)) ∧
      ∀ b, 2^m * (signCell value s p b).card ≤ s.card := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun b => ?_⟩
    simp [signCell]
  | succ m ih =>
    obtain ⟨p, hp, hcard⟩ := ih (fun j hj => hbis j (by omega))
    obtain ⟨q, hq, hqcard⟩ := hbis m (by omega) (signCell value s p)
    refine ⟨Fin.snoc p q, ?_, fun b => ?_⟩
    · rw [Fin.forall_fin_succ']
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, Fin.val_castSucc] using
        And.intro hp hq
    · let c := signCell value s p (fun i => b i.castSucc)
      have hbq := hqcard (fun i => b i.castSucc)
      have hle : 2 * (signCell value s (Fin.snoc p q) b).card ≤ c.card := by
        rw [signCell_snoc]
        cases h : b (Fin.last m)
        · simpa [h, c] using hbq.2
        · simpa [h, c] using hbq.1
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hle).trans (hcard _)

/-- Polynomial partition on an arbitrary locus W, with explicit degree
budgets supplied by the caller's independent polynomial restrictions. -/
theorem exists_polynomial_partition_on (hBU : CubeBU) {σ : Type*}
    (W : Set (σ → ℝ)) (s : Finset (σ → ℝ)) (m : ℕ) (D : ℕ → ℕ)
    (hspace : ∀ j < m, ∃ v : Fin (2^j + 1) → MvPolynomial σ ℝ,
      (∀ i, (v i).totalDegree ≤ D j) ∧
      LinearIndependent ℝ (fun i => fun x : W => eval x.val (v i))) :
    ∃ p : Fin m → MvPolynomial σ ℝ,
      (∀ i, (p i).totalDegree ≤ D i.val ∧ ∃ x ∈ W, eval x (p i) ≠ 0) ∧
      ∀ b, 2^m * (signCell (fun f x => eval x f) s p b).card ≤ s.card := by
  apply exists_partition_of_bisectors s (fun (f : MvPolynomial σ ℝ) x => eval x f)
    (fun j p => p.totalDegree ≤ D j ∧ ∃ x ∈ W, eval x p ≠ 0) m
  intro j hj c
  let e := Fintype.equivFinOfCardEq (α := Fin j → Bool) (n := 2^j) (by simp)
  obtain ⟨v, hv, hi⟩ := hspace j hj
  obtain ⟨q, hd, hw, hb⟩ := exists_polynomial_bisector_on hBU W (c ∘ e.symm) v hv hi
  exact ⟨q, ⟨hd, hw⟩, fun b => by simpa using hb (e b)⟩

/-- The chosen coordinate projection of `W` is Zariski dense in its
`w`-dimensional target. -/
def DenseProjection {σ : Type*} {w : ℕ} (W : Set (σ → ℝ)) (coord : Fin w → σ) : Prop :=
  ∀ p : MvPolynomial (Fin w) ℝ, (∀ x ∈ W, eval (x ∘ coord) p = 0) → p = 0

/-- A sufficient geometric criterion for a dense projection. -/
theorem denseProjection_of_box {σ : Type*} {w : ℕ} {W : Set (σ → ℝ)}
    {coord : Fin w → σ} (I : Fin w → Set ℝ) (hinf : ∀ i, (I i).Infinite)
    (hcover : Set.univ.pi I ⊆ (fun x => x ∘ coord) '' W) : DenseProjection W coord := by
  intro p hp
  apply funext_set I hinf
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hcover hz
  simpa using hp x hx

private theorem exists_box_monomials {w k B : ℕ} (hk : k ≤ B^w) :
    ∃ v : Fin k → MvPolynomial (Fin w) ℝ,
      (∀ i, (v i).totalDegree ≤ w*B) ∧ LinearIndependent ℝ v := by
  classical
  obtain ⟨e : Fin k ↪ (Fin w → Fin B)⟩ := Function.Embedding.nonempty_iff_card_le.mpr
    (show Fintype.card (Fin k) ≤ Fintype.card (Fin w → Fin B) by simpa using hk)
  let s (i : Fin k) : Fin w →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (e i j).val)
  have hs : Function.Injective s := by
    intro a b h
    apply e.injective
    funext j
    apply Fin.ext
    simpa [s] using congrArg (fun f : Fin w →₀ ℕ => f j) h
  refine ⟨(basisMonomials (Fin w) ℝ) ∘ s, fun i => ?_,
    (basisMonomials _ _).linearIndependent.comp s hs⟩
  rw [Function.comp_apply, coe_basisMonomials, totalDegree_monomial _ one_ne_zero,
    Finsupp.sum_fintype _ _ (by simp)]
  calc ∑ j, s i j ≤ ∑ _j : Fin w, B := Finset.sum_le_sum (fun j _ => by
         simpa [s] using Nat.le_of_lt (e i j).isLt)
       _ = w*B := by simp

private theorem independent_restrictions {σ : Type*} {w k B : ℕ} (W : Set (σ → ℝ))
    (coord : Fin w → σ) (hW : DenseProjection W coord) (hk : k ≤ B^w) :
    ∃ v : Fin k → MvPolynomial σ ℝ, (∀ i, (v i).totalDegree ≤ w*B) ∧
      LinearIndependent ℝ (fun i => fun x : W => eval x.val (v i)) := by
  classical
  obtain ⟨f, hdeg, hf⟩ := exists_box_monomials hk
  refine ⟨fun i => rename coord (f i), fun i => (totalDegree_rename_le _ _).trans (hdeg i), ?_⟩
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro a ha
  refine hf a (hW _ ?_)
  intro x hx
  have h := congrFun ha ⟨x, hx⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, eval_rename,
    eval_combination] using h

private theorem degree_budget_sum (r w : ℕ) (hw : 0 < w) :
    ∑ i ∈ Finset.range (r*w), w*2^(i/w+1) ≤ 2*w^2 * (2^r - 1) := by
  induction r with
  | zero => simp
  | succ r hr =>
    rw [Nat.succ_mul, Finset.sum_range_add]
    have heq : ∑ i ∈ Finset.range w, w*2^((r*w+i)/w+1) = w^2 * 2^(r+1) := by
      calc ∑ i ∈ Finset.range w, w*2^((r*w+i)/w+1)
              = ∑ _i ∈ Finset.range w, w*2^(r+1) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [Nat.add_comm (r*w), Nat.add_mul_div_right _ _ hw,
                      Nat.div_eq_of_lt (Finset.mem_range.mp hi), zero_add]
           _ = w^2 * 2^(r+1) := by simp; ring
    rw [heq, pow_succ]
    have hpow : 0 < 2^r := by positivity
    calc ∑ i ∈ Finset.range (r*w), w*2^(i/w+1) + _
             ≤ 2*w^2*(2^r-1) + w^2*(2^r*2) := Nat.add_le_add_right hr _
         _ = 2*w^2 * (2^r*2-1) := by
              have h : 2^r - 1 + 2^r = 2^r * 2 - 1 := by omega
              rw [← h]; ring

/-- Polynomial partition with an explicit dimensional bound: if `W` has a
Zariski-dense projection onto `w` coordinates, `r*w` polynomial cuts of sum
of degrees at most `2*w^2*(2^r-1)` leave at most `#s / (2^r)^w` input
points in every strict sign cell. Each cut is nonzero on `W`. -/
theorem exists_polynomial_partition (hBU : CubeBU) {σ : Type*} {w : ℕ} (hw : 0 < w)
    (W : Set (σ → ℝ)) (coord : Fin w → σ) (hW : DenseProjection W coord)
    (s : Finset (σ → ℝ)) (r : ℕ) :
    ∃ p : Fin (r*w) → MvPolynomial σ ℝ, (∀ i, ∃ x ∈ W, eval x (p i) ≠ 0) ∧
      (∑ i, (p i).totalDegree) ≤ 2*w^2 * (2^r-1) ∧
      ∀ b, (2^r)^w * (signCell (fun f x => eval x f) s p b).card ≤ s.card := by
  let D (j : ℕ) := w * 2^(j/w+1)
  have hspace (j : ℕ) (_ : j < r*w) :=
    independent_restrictions W coord hW (k := 2^j+1) (B := 2^(j/w+1)) (by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by
        simpa [Nat.mul_comm] using Nat.lt_mul_div_succ j hw))
  obtain ⟨p, hp, hc⟩ := exists_polynomial_partition_on hBU W s (r*w) D hspace
  refine ⟨p, fun i => (hp i).2, ?_, fun b => by simpa [pow_mul] using hc b⟩
  calc ∑ i, (p i).totalDegree ≤ ∑ i : Fin (r*w), D i.val :=
             Finset.sum_le_sum (fun i _ => (hp i).1)
       _ = ∑ i ∈ Finset.range (r*w), w*2^(i/w+1) := Fin.sum_univ_eq_sum_range D _
       _ ≤ 2*w^2 * (2^r-1) := degree_budget_sum r w hw

end Erdos1083.Partition

