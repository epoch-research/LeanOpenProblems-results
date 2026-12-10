import Submission.DistanceEstimateImports
import Submission.LowRankTest
import FormalConjecturesForMathlib.Geometry.Metric

/-! # Physical Rows and its supporting estimates -/

section File_HamPartition
/-  # Simultaneous bisection and polynomial sign partitions -/
open scoped BigOperators Finset
namespace Erdos1083.Partition
def CubeBU : Prop :=
  ∀ (k : ℕ) (f : (Fin (k+1) → ℝ) → (Fin k → ℝ)), Continuous f →
    (∀ x, f (-x) = -f x) →
    ∃ x, (∀ i, |x i| ≤ 1) ∧ (∃ i, |x i| = 1) ∧ f x = 0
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
def DenseProjection {σ : Type*} {w : ℕ} (W : Set (σ → ℝ)) (coord : Fin w → σ) : Prop :=
  ∀ p : MvPolynomial (Fin w) ℝ, (∀ x ∈ W, eval (x ∘ coord) p = 0) → p = 0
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
         exact Nat.le_of_lt (e i j).isLt)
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
end File_HamPartition

section File_TuckerMesh
/-  # An antipodal cubical grid, with its hemisphere chains -/
namespace TuckerMesh
noncomputable section
open Finset
abbrev K := ZMod 2
abbrev Cell (n : ℕ) := Fin n → ℤ
abbrev Chain (n : ℕ) := Cell n →₀ K
def unit {n : ℕ} (c : Cell n) : Chain n := Finsupp.single c 1
private lemma unit_ext {n : ℕ} {V : Type*} [AddCommMonoid V] [Module K V]
    {f g : Chain n →ₗ[K] V} (h : ∀ c, f (unit c) = g (unit c)) : f = g := by
  apply Finsupp.lhom_ext
  intro c r
  have hr : r • unit c = Finsupp.single c r := by simp [unit]
  simpa only [← map_smul, hr] using congrArg (r • ·) (h c)
def front {n : ℕ} (z : ℤ) : Chain n →ₗ[K] Chain (n+1) :=
  Finsupp.lmapDomain K K (fun c : Cell n => (Fin.cons z c : Cell (n+1)))
@[simp] lemma front_unit {n} (z : ℤ) (c : Cell n) : front z (unit c) = unit (Fin.cons z c) := by
  simp [front, unit, Finsupp.lmapDomain_apply]
def flip (n : ℕ) : Chain n →ₗ[K] Chain n := Finsupp.lmapDomain K K (- ·)
@[simp] lemma flip_unit {n} (c : Cell n) : flip n (unit c) = unit (-c) := by
  simp [flip, unit, Finsupp.lmapDomain_apply]
private lemma neg_cons {n} (z : ℤ) (c : Cell n) : -(Fin.cons z c : Cell (n+1)) = Fin.cons (-z) (-c) := by
  ext i; cases i using Fin.cases <;> rfl
@[simp] lemma flip_front {n} (z : ℤ) (A : Chain n) :
    flip (n+1) (front z A) = front (-z) (flip n A) := by
  have h : (flip (n+1)).comp (front z) = (front (-z)).comp (flip n) := by
    apply unit_ext; intro c; simp [neg_cons]
  exact LinearMap.congr_fun h A
@[simp] lemma flip_flip {n} (A : Chain n) : flip n (flip n A) = A := by
  have h : (flip n).comp (flip n) = LinearMap.id := by
    apply unit_ext; simp
  exact LinearMap.congr_fun h A
def dim : {n : ℕ} → Cell n → ℕ
  | 0, _ => 0
  | _+1, c => (if c 0 % 2 = 1 then 1 else 0) + dim (Fin.tail c)
@[simp] lemma dim_cons {n} (z : ℤ) (c : Cell n) :
    dim (Fin.cons z c) = (if z % 2 = 1 then 1 else 0) + dim c := by simp [dim]
@[simp] lemma dim_neg {n} (c : Cell n) : dim (-c) = dim c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Fin.cons_self_tail c, neg_cons, dim_cons, dim_cons, ih]
    simp
def Below {n} (a b : Cell n) : Prop :=
  ∀ i, a i = b i ∨ (b i % 2 = 1 ∧ (a i = b i - 1 ∨ a i = b i + 1))
lemma below_refl {n} (a : Cell n) : Below a a := fun _ => Or.inl rfl
lemma below_trans {n} {a b c : Cell n} (h : Below a b) (g : Below b c) : Below a c := by
  intro i; specialize h i; specialize g i; omega
lemma below_close {n} {a b : Cell n} (h : Below a b) (i : Fin n) : |a i - b i| ≤ 1 := by
  rw [abs_le]; specialize h i; omega
def OnShell (M : ℕ) {n} (c : Cell n) : Prop :=
  (∀ i, |c i| ≤ 2*(M : ℤ)) ∧ ∃ i, |c i| = 2*(M : ℤ)
@[simp] lemma onshell_neg {M n} {c : Cell n} : OnShell M (-c) ↔ OnShell M c := by
  simp [OnShell]
lemma below_onshell {M n} {a b : Cell n} (h : Below a b) (g : OnShell M b) : OnShell M a := by
  obtain ⟨gb, i, hi⟩ := g
  constructor
  · intro j; specialize h j; specialize gb j
    rw [abs_le] at gb ⊢
    omega
  · use i
    specialize h i
    have hh : a i = b i := by rw [abs_eq_max_neg] at hi; omega
    rwa [hh]
def bd : (n : ℕ) → Chain n →ₗ[K] Chain n
  | 0 => 0
  | n+1 => Finsupp.linearCombination K fun c : Cell (n+1) =>
      front (c 0) (bd n (unit (Fin.tail c))) +
        if c 0 % 2 = 1 then
          (front (c 0-1) (unit (Fin.tail c)) + front (c 0+1) (unit (Fin.tail c))) else 0
lemma bd_front {n} (z : ℤ) (A : Chain n) :
    bd (n+1) (front z A) = front z (bd n A) +
      if z % 2 = 1 then front (z-1) A + front (z+1) A else 0 := by
  have h : (bd (n+1)).comp (front z) =
      (front z).comp (bd n) + if z % 2 = 1 then front (z-1) + front (z+1) else 0 := by
    apply unit_ext
    intro c
    rw [LinearMap.comp_apply, front_unit, bd]
    simp only [unit, Finsupp.linearCombination_single, one_smul, Fin.cons_zero, Fin.tail_cons,
      LinearMap.add_apply, LinearMap.comp_apply]
    split <;> rfl
  have hh := LinearMap.congr_fun h A
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at hh
  by_cases hz : z % 2 = 1 <;> simpa [hz] using hh
lemma bd_bd {n} (A : Chain n) : bd n (bd n A) = 0 := by
  induction n with
  | zero => simp [bd]
  | succ n ih =>
    have h : (bd (n+1)).comp (bd (n+1)) = 0 := by
      apply unit_ext
      intro c
      rw [← Fin.cons_self_tail c]
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, ← front_unit]
      rw [bd_front]
      by_cases hz : c 0 % 2 = 1
      · have hm : (c 0 - 1) % 2 ≠ 1 := by omega
        have hp : (c 0 + 1) % 2 ≠ 1 := by omega
        simp only [hz, if_true, map_add, bd_front, hm, hp, if_false, add_zero, ih, map_zero, zero_add,
          ZModModule.add_self]
      · simp [hz, bd_front, ih]
    exact LinearMap.congr_fun h A
lemma bd_flip {n} (A : Chain n) : bd n (flip n A) = flip n (bd n A) := by
  induction n with
  | zero => simp [bd]
  | succ n ih =>
    have h : (bd (n+1)).comp (flip (n+1)) = (flip (n+1)).comp (bd (n+1)) := by
      apply unit_ext
      intro c; rw [← Fin.cons_self_tail c]
      simp only [LinearMap.comp_apply, ← front_unit, flip_front, bd_front, map_add, ih]
      by_cases hz : c 0 % 2 = 1
      · have hneg : (-c 0) % 2 = 1 := by omega
        simp only [hz, hneg, if_true, map_add, flip_front]
        rw [show -(c 0 - 1) = -c 0 + 1 by omega, show -(c 0 + 1) = -c 0 - 1 by omega,
          add_comm (front (-c 0 - 1) _)]
      · simp [hz]
    exact LinearMap.congr_fun h A
def ribbon {n : ℕ} (M : ℕ) : Chain n →ₗ[K] Chain (n+1) :=
  ∑ i ∈ Finset.range M, front (2*(i : ℤ)+1)
lemma ribbon_zero {n} (A : Chain n) : ribbon 0 A = 0 := by simp [ribbon]
lemma ribbon_succ {n} (M : ℕ) (A : Chain n) : ribbon (M+1) A =
    ribbon M A + front (2*(M : ℤ)+1) A := by simp [ribbon, sum_range_succ]
lemma bd_ribbon {n} (M : ℕ) (A : Chain n) :
    bd (n+1) (ribbon M A) = ribbon M (bd n A) + (front 0 A + front (2*(M:ℤ)) A) := by
  induction M with
  | zero => simp [ribbon_zero, ZModModule.add_self]
  | succ M ih =>
    simp only [ribbon_succ, map_add, ih, bd_front, Nat.cast_succ]
    have h₁ : (2*(M:ℤ)+1) % 2 = 1 := by omega
    have h₂ : 2*(M:ℤ)+1+1 = 2*((M:ℤ)+1) := by omega
    simp only [h₁, if_true, add_sub_cancel_right, h₂]
    abel_nf
    simp [two_zsmul, ZModModule.add_self]
def box (M : ℕ) : (n : ℕ) → Chain n
  | 0 => unit 0
  | n+1 => ribbon M (box M n) + flip (n+1) (ribbon M (box M n))
@[simp] lemma flip_box (M n : ℕ) : flip n (box M n) = box M n := by
  cases n <;> simp [box, add_comm]
def hemi (M n : ℕ) : Chain (n+1) :=
  front (2*(M : ℤ)) (box M n) + ribbon M (bd n (box M n))
lemma bd_hemi (M n : ℕ) : bd (n+1) (hemi M n) = front 0 (bd n (box M n)) := by
  simp [hemi, bd_ribbon, bd_front, bd_bd, add_left_comm, ZModModule.add_self]
lemma hemi_total (M n : ℕ) : hemi M n + flip (n+1) (hemi M n) = bd (n+1) (box M (n+1)) := by
  simp only [box, map_add, bd_flip, bd_ribbon, hemi, flip_front, flip_box, neg_zero]
  abel_nf
  simp [two_zsmul, ZModModule.add_self]
def H (M : ℕ) : (n j : ℕ) → Chain n
  | 0, _ => 0
  | n+1, j => if j = n then hemi M n else front 0 (H M n j)
@[simp] lemma H_top (M n : ℕ) : H M (n+1) n = hemi M n := by simp [H]
lemma H_embed {M n j : ℕ} (h : j ≠ n) : H M (n+1) j = front 0 (H M n j) := by simp [H, h]
lemma bd_H_succ {M n j : ℕ} (h : j+1 < n) :
    bd n (H M n (j+1)) = H M n j + flip n (H M n j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j+1 = n
    · subst n
      rw [H_top, bd_hemi, H_embed (by omega), H_top, flip_front, neg_zero, ← map_add, hemi_total]
    · rw [H_embed he, bd_front, H_embed (by omega : j ≠ n), ih (by omega), flip_front]
      simp
lemma H_zero_point {M n : ℕ} (hn : 0 < n) : ∃ c, H M n 0 = unit c := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨Fin.cons (2*(M:ℤ)) (0 : Cell 0), by simp [hemi, box, bd]⟩
    | succ n =>
      obtain ⟨c, hc⟩ := ih (by omega)
      exact ⟨Fin.cons 0 c, by rw [H_embed (by omega), hc, front_unit]⟩
private lemma mem_add {n} {A B : Chain n} {a} (h : a ∈ (A+B).support) :
    a ∈ A.support ∨ a ∈ B.support := by
  classical
  exact Finset.mem_union.1 (Finsupp.support_add h)
private lemma mem_front {n} {A : Chain n} {a z} (h : a ∈ (front z A).support) :
    ∃ b ∈ A.support, a = Fin.cons z b := by
  classical
  obtain ⟨b, hb, hh⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨b, hb, hh.symm⟩
private lemma mem_flip {n} {A : Chain n} {a} (h : a ∈ (flip n A).support) :
    ∃ b ∈ A.support, a = -b := by
  classical
  obtain ⟨b, hb, hh⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨b, hb, hh.symm⟩
@[simp] lemma mem_unit {n} {a b : Cell n} : a ∈ (unit b).support ↔ a = b := by simp [unit]
private lemma mem_ribbon {n M} {A : Chain n} {a} (h : a ∈ (ribbon M A).support) :
    ∃ (i : ℕ), i < M ∧ ∃ b ∈ A.support, a = Fin.cons (2*(i:ℤ)+1) b := by
  rw [ribbon, LinearMap.sum_apply] at h
  obtain ⟨i, hi, hai⟩ := Finsupp.mem_support_finsetSum a h
  exact ⟨i, Finset.mem_range.mp hi, mem_front hai⟩
private lemma below_cons {n} {z w : ℤ} {a b : Cell n}
    (hw : z = w ∨ w % 2 = 1 ∧ (z = w-1 ∨ z = w+1)) (h : Below a b) :
    Below (Fin.cons z a) (Fin.cons w b) := by
  intro i; cases i using Fin.cases with
  | zero => exact hw
  | succ i => exact h i
lemma bd_unit_support {n} {a b : Cell n} (ha : a ∈ (bd n (unit b)).support) :
    Below a b ∧ dim a + 1 = dim b := by
  induction n with
  | zero => simp [bd] at ha
  | succ n ih =>
    let z := b 0; let c := Fin.tail b
    have he : b = Fin.cons z c := (Fin.cons_self_tail b).symm
    rw [he, ← front_unit, bd_front] at ha
    rw [he]
    rcases mem_add ha with ha | ha
    · obtain ⟨p, hp, rfl⟩ := mem_front ha
      obtain ⟨hpc, hpd⟩ := ih hp
      exact ⟨below_cons (Or.inl rfl) hpc, by simp only [dim_cons]; omega⟩
    · split at ha
      next hz =>
        rcases mem_add ha with ha | ha
        · obtain ⟨p, hp, rfl⟩ := mem_front ha
          obtain rfl := mem_unit.mp hp
          exact ⟨below_cons (Or.inr ⟨hz, Or.inl rfl⟩) (below_refl _), by
            simp only [dim_cons, hz, if_true]; split <;> omega⟩
        · obtain ⟨p, hp, rfl⟩ := mem_front ha
          obtain rfl := mem_unit.mp hp
          exact ⟨below_cons (Or.inr ⟨hz, Or.inr rfl⟩) (below_refl _), by
            simp only [dim_cons, hz, if_true]; split <;> omega⟩
      next => simp at ha
private lemma bound_cons {n M : ℕ} {c : Cell n} {z : ℤ}
    (hz : |z| ≤ 2*(M:ℤ)) (hc : ∀ i, |c i| ≤ 2*(M:ℤ)) :
    ∀ i, |(Fin.cons z c : Cell (n+1)) i| ≤ 2*(M:ℤ) := by
  intro i; cases i using Fin.cases with
  | zero => exact hz
  | succ i => exact hc i
private lemma shell_cons {n M : ℕ} {c : Cell n} {z : ℤ}
    (hz : |z| ≤ 2*(M:ℤ)) (hc : OnShell M c) : OnShell M (Fin.cons z c) := by
  obtain ⟨_, ⟨i, hi⟩⟩ := hc
  exact ⟨bound_cons hz ‹_›, i.succ, hi⟩
private lemma dim_ribbon_cell {n} (i : ℕ) (c : Cell n) :
    dim (Fin.cons (2*(i:ℤ)+1) c) = dim c + 1 := by
  have h : (2*(i:ℤ)+1) % 2 = 1 := by omega
  simp [h, Nat.add_comm]
private lemma bound_ribbon_coord {i M : ℕ} (hi : i < M) : |2*(i:ℤ)+1| ≤ 2*(M:ℤ) := by
  rw [abs_le]; omega
lemma box_support {M n} {c : Cell n} (h : c ∈ (box M n).support) :
    (∀ i, |c i| ≤ 2*(M:ℤ)) ∧ dim c = n := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, rfl⟩
  | succ n ih =>
    have step (a) (ha : a ∈ (ribbon M (box M n)).support) :
        (∀ i, |a i| ≤ 2*(M:ℤ)) ∧ dim a = n+1 := by
      obtain ⟨i, hi, b, hb, rfl⟩ := mem_ribbon ha
      obtain ⟨h₁, h₂⟩ := ih hb
      exact ⟨bound_cons (bound_ribbon_coord hi) h₁, by rw [dim_ribbon_cell, h₂]⟩
    rw [box] at h
    rcases mem_add h with hc | hc
    · exact step c hc
    · obtain ⟨a, ha, rfl⟩ := mem_flip hc
      simpa using step a ha
lemma hemi_support {M n} {c : Cell (n+1)} (h : c ∈ (hemi M n).support) :
    OnShell M c ∧ dim c = n := by
  induction n with
  | zero =>
    rw [hemi] at h
    rcases mem_add h with h | h
    · obtain ⟨a, _, rfl⟩ := mem_front h
      have hz : |2*(M:ℤ)| = 2*(M:ℤ) := abs_of_nonneg (by positivity)
      exact ⟨⟨bound_cons hz.le (fun i => i.elim0), 0, hz⟩, by simp [dim]⟩
    · simp [bd] at h
  | succ n ih =>
    rw [hemi] at h
    rcases mem_add h with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_front h
      obtain ⟨h₁, h₂⟩ := box_support ha
      have hz : |2*(M:ℤ)| = 2*(M:ℤ) := abs_of_nonneg (by positivity)
      exact ⟨⟨bound_cons hz.le h₁, 0, hz⟩, by simp [h₂]⟩
    · obtain ⟨i, hi, b, hb, rfl⟩ := mem_ribbon h
      rw [← hemi_total] at hb
      have hb' : OnShell M b ∧ dim b = n := by
        rcases mem_add hb with h₁ | h₂
        · exact ih h₁
        · obtain ⟨a, ha, rfl⟩ := mem_flip h₂
          simpa using ih ha
      exact ⟨shell_cons (bound_ribbon_coord hi) hb'.1, by rw [dim_ribbon_cell, hb'.2]⟩
lemma H_support {M n j} (hj : j < n) {c : Cell n} (hc : c ∈ (H M n j).support) :
    OnShell M c ∧ dim c = j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n
    · subst j; rw [H_top] at hc; exact hemi_support hc
    · rw [H_embed h] at hc
      obtain ⟨a, ha, rfl⟩ := mem_front hc
      obtain ⟨h₁, h₂⟩ := ih (by omega) ha
      exact ⟨shell_cons (by simp) h₁, by simp [h₂]⟩
def augment (n : ℕ) : Chain n →ₗ[K] K := Finsupp.linearCombination K (fun _ => 1)
@[simp] lemma augment_unit {n} (c : Cell n) : augment n (unit c) = 1 := by simp [augment, unit]
@[simp] lemma augment_front {n} (z : ℤ) (A : Chain n) :
    augment (n+1) (front z A) = augment n A := by
  have h : (augment (n+1)).comp (front z) = augment n := by
    apply unit_ext; simp
  exact LinearMap.congr_fun h A
@[simp] lemma augment_bd {n} (A : Chain n) : augment n (bd n A) = 0 := by
  induction n with
  | zero => simp [bd]
  | succ n ih =>
    have h : (augment (n+1)).comp (bd (n+1)) = 0 := by
      apply unit_ext
      intro c; rw [← Fin.cons_self_tail c]
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, ← front_unit, bd_front, map_add,
        augment_front, ih, zero_add]
      split <;> simp [ZModModule.add_self]
    exact LinearMap.congr_fun h A
end
end TuckerMesh
end File_TuckerMesh

section File_BorsukUlam
/-  Basic finite chains in an augmented simplex, over the field with two elements. -/
namespace Tucker
open Finset Finsupp
abbrev K := ZMod 2
abbrev Ch (V : Type*) := (Finset V) →₀ K
noncomputable def elt {V : Type*} (s : Finset V) : Ch V := Finsupp.single s 1
variable {V : Type*}
private theorem char_two_ch (x : Ch V) : x + x = 0 := by
  ext1 s
  simp [CharTwo.add_self_eq_zero]
noncomputable def bd : Ch V →ₗ[K] Ch V := by
  classical
  exact Finsupp.linearCombination K fun s => ∑ v ∈ s, elt (s.erase v)
open scoped Classical in
@[simp] theorem bd_elt (s : Finset V) : bd (Tucker.elt s) = ∑ v ∈ s, elt (s.erase v) := by
  classical
  simp [bd, elt]
noncomputable def cone (v : V) : Ch V →ₗ[K] Ch V := by
  classical
  exact Finsupp.linearCombination K fun s => if v ∈ s then 0 else elt (insert v s)
open scoped Classical in
@[simp] theorem cone_elt (v : V) (s : Finset V) : cone v (Tucker.elt s) = if v ∈ s then 0 else elt (insert v s) := by
  classical
  unfold cone elt
  simp
private theorem cone_homotopy_elt (v : V) (s : Finset V) : bd (cone v (Tucker.elt s)) + cone v (bd (Tucker.elt s)) = elt s := by
  classical
  by_cases hv : v ∈ s
  · simp only [cone_elt, if_pos hv, map_zero, zero_add, bd_elt, map_sum, mem_erase]
    rw [Finset.sum_eq_single v]
    · simp [hv]
    · intro u hu huv
      simp [huv.symm, hv]
    · simp [hv]
  · simp only [cone_elt, bd_elt, Finset.sum_insert hv, erase_insert hv,
      map_sum, mem_erase, hv, and_false, if_false]
    rw [add_assoc, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero (fun u hu => by
      rw [Finset.erase_insert_of_ne (show v ≠ u from fun h => hv (h ▸ hu))]; exact char_two_ch _), add_zero]
@[simp] theorem cone_homotopy (v : V) (x : Ch V) : bd (cone v x) + cone v (bd x) = x := by
  suffices h : (bd.comp (cone v)) + (cone v).comp bd = (LinearMap.id : Ch V →ₗ[K] Ch V) by
    exact DFunLike.congr_fun h x
  apply Finsupp.lhom_ext
  intro s c
  rw [← Finsupp.smul_single_one]
  simp only [map_smul]
  congr 1
  exact cone_homotopy_elt v s
theorem ch_ext {M : Type*} [AddCommMonoid M] [Module K M] {L L' : Ch V →ₗ[K] M}
    (h : ∀ s, L (Tucker.elt s) = L' (Tucker.elt s)) : L = L' := by
  apply Finsupp.lhom_ext
  intro s c
  rw [← Finsupp.smul_single_one]
  simp only [map_smul]
  congr 1
  exact h s
@[simp] theorem bd_bd (x : Ch V) : bd (bd x) = 0 := by
  suffices h : (bd.comp bd : Ch V →ₗ[K] Ch V) = 0 by
    exact DFunLike.congr_fun h x
  apply ch_ext
  intro s
  change bd (bd (Tucker.elt s)) = 0
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    have h1 := cone_homotopy v (Tucker.elt s)
    have h2 := cone_homotopy v (bd (Tucker.elt s))
    simp only [ih, map_zero, add_zero] at h2
    simp only [cone_elt, if_neg hv] at h1
    have h3 := congrArg bd h1
    rw [map_add, h2] at h3
    exact add_right_cancel (b := bd (Tucker.elt s)) (c := 0) (by simpa only [zero_add] using h3)
def Carr (P : Finset V → Prop) (x : Ch V) : Prop := ∀ s ∈ x.support, P s
theorem Carr.mono {P Q : Finset V → Prop} {x : Ch V} (h : Carr P x)
    (hPQ : ∀ s, P s → Q s) : Carr Q x := fun s hs => hPQ s (h s hs)
theorem Carr.zero (P : Finset V → Prop) : Carr P 0 := by simp [Carr]
theorem Carr.elt {P : Finset V → Prop} {s : Finset V} (h : P s) : Carr P (Tucker.elt s) := by
  simpa [Carr, Tucker.elt] using h
theorem Carr.add {P : Finset V → Prop} {x y : Ch V} (hx : Carr P x) (hy : Carr P y) : Carr P (x+y) := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h|h
  · exact hx s h
  · exact hy s h
theorem Carr.lc {I : Type*} {P : Finset V → Prop} {x : I →₀ K} {y : I → Ch V}
    (h : ∀ i ∈ x.support, Carr P (y i)) : Carr P (Finsupp.linearCombination K y x) := by
  classical
  intro s hs
  by_contra hP
  apply Finsupp.mem_support_iff.mp hs
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have : (y i) s = 0 := Finsupp.notMem_support_iff.mp (fun hs => hP (h i hi s hs))
  simp [this]
theorem Carr.map {M : Type*} {P : Finset V → Prop} {L : Ch M →ₗ[K] Ch V} {x : Ch M}
    (h : ∀ s ∈ x.support, Carr P (L (Tucker.elt s))) : Carr P (L x) := by
  have hL : L = Finsupp.linearCombination K (fun s => L (Tucker.elt s)) := by
    apply ch_ext; intro s; simp [Tucker.elt]
  rw [hL]
  exact Carr.lc h
open scoped Classical in
theorem Carr.cone {P : Finset V → Prop} (v : V) (x : Ch V)
    (h : ∀ s ∈ x.support, v ∉ s → P (insert v s)) : Carr P (cone v x) := by
  apply Carr.map
  intro s hs
  by_cases hv : v ∈ s
  · rw [cone_elt, if_pos hv]; exact Carr.zero _
  · rw [cone_elt, if_neg hv]; exact Carr.elt (h s hs hv)
theorem Carr.sum {I : Type*} {P : Finset V → Prop} {s : Finset I} {f : I → Ch V}
    (h : ∀ i ∈ s, Carr P (f i)) : Carr P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Carr.zero P
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]; exact .add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
open scoped Classical in
theorem Carr.bd {P : Finset V → Prop} (x : Ch V)
    (h : ∀ s ∈ x.support, ∀ v ∈ s, P (s.erase v)) : Carr P (Tucker.bd x) := by
  apply Carr.map
  intro s hs
  rw [bd_elt]
  exact Carr.sum (fun v hv => Carr.elt (h s hs v hv))
abbrev Lbl (k : ℕ) := (Fin k) × Bool
noncomputable local instance (priority := high) {k : ℕ} : DecidableEq (Lbl k) := Classical.decEq _
def op {k : ℕ} : Lbl k ≃ Lbl k where
  toFun z := (z.1, !z.2)
  invFun z := (z.1, !z.2)
  left_inv z := by simp
  right_inv z := by simp
@[simp] theorem op_symm {k : ℕ} : (op : Lbl k ≃ Lbl k).symm = op := rfl
@[simp] theorem op_op {k : ℕ} (v : Lbl k) : op (op v) = v := op.left_inv v
noncomputable def turn {k : ℕ} : Ch (Lbl k) →ₗ[K] Ch (Lbl k) :=
  Finsupp.lmapDomain K K op.finsetCongr
@[simp] theorem turn_elt {k : ℕ} (s : Finset (Lbl k)) : turn (Tucker.elt s) = Tucker.elt (s.map op.toEmbedding) := by
  simp [turn, Tucker.elt, Finsupp.lmapDomain_apply]
@[simp] theorem turn_coeff {k : ℕ} (x : Ch (Lbl k)) (s : Finset (Lbl k)) : turn x s = x (op.finsetCongr s) := by
  rw [turn, Finsupp.lmapDomain_apply, Finsupp.mapDomain_equiv_apply]; rfl
@[simp] theorem turn_cone {k : ℕ} (v : Lbl k) (x : Ch (Lbl k)) : turn (cone v x) = cone (op v) (turn x) := by
  refine DFunLike.congr_fun ((ch_ext ?_) : turn.comp (cone v) = (cone (op v)).comp turn) x
  intro s
  simp only [LinearMap.comp_apply, cone_elt, turn_elt]
  by_cases hv : v ∈ s <;> simp [hv]
@[simp] theorem turn_bd {k : ℕ} (x : Ch (Lbl k)) : turn (bd x) = bd (turn x) := by
  refine DFunLike.congr_fun ((ch_ext ?_) : turn.comp bd = (bd.comp turn : Ch (Lbl k) →ₗ[K] _)) x
  intro s
  simp only [LinearMap.comp_apply, turn_elt, bd_elt, map_sum, Finset.sum_map, Finset.map_erase]
def Good {k : ℕ} (j : ℕ) (s : Finset (Lbl k)) : Prop := s.card = j+1 ∧ ∀ v ∈ s, op v ∉ s
private theorem good_card {k j : ℕ} {s : Finset (Lbl k)} (h : Good j s) : s.card ≤ k := by
  have h_inj : Set.InjOn Prod.fst (s : Set (Lbl k)) := by
    rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' he
    have : a = a' := he
    subst a'
    cases b <;> cases b' <;> first | rfl | exact ((h.2 _ hab) hab').elim
  rw [← Finset.card_image_of_injOn h_inj]
  simpa using Finset.card_le_univ (s.image Prod.fst)
private theorem good_erase {k j : ℕ} {s : Finset (Lbl k)} (h : Good (j+1) s) {v : Lbl k} (hv : v ∈ s) :
    Good j (s.erase v) := by
  refine ⟨by simp [Finset.card_erase_of_mem hv, h.1], ?_⟩
  intro a ha ha'
  exact h.2 a (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase ha')
private theorem good_not_fixed {k j : ℕ} {s : Finset (Lbl k)} (hs : Good j s) : op.finsetCongr s ≠ s := by
  intro he
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.1]; omega)
  apply hs.2 v hv
  rw [← he]
  exact Finset.mem_map.mpr ⟨v,hv,rfl⟩
private theorem turn_split {k j : ℕ} {x : Ch (Lbl k)} (h : Carr (Good j) x) (h0 : x + turn x = 0) :
    ∃ y, Carr (Good j) y ∧ x = y + turn y := by
  classical
  let e := Fintype.equivFin (Finset (Lbl k))
  let f := (op (k := k)).finsetCongr
  have hff (s) : f (f s) = s := f.left_inv s
  have hinv (s) : x (f s) = x s := by
    have hz := (DFunLike.congr_fun h0 s)
    rw [Finsupp.add_apply, turn_coeff, Finsupp.zero_apply, add_eq_zero_iff_neg_eq, CharTwo.neg_eq] at hz
    exact hz.symm
  let p (s : Finset (Lbl k)) := e s < e (f s)
  refine ⟨x.filter p, fun s hs => h s (Finset.mem_filter.mp (Finsupp.support_filter p x ▸ hs)).1, ?_⟩
  ext s
  simp only [Finsupp.add_apply, turn_coeff, Finsupp.filter_apply]
  change x s = (if e s < e (f s) then x s else 0) + if e (f s) < e (f (f s)) then x (f s) else 0
  rw [hff, hinv]
  rcases lt_trichotomy (e s) (e (f s)) with hl | he | hg
  · simp [hl, not_lt_of_gt hl]
  · have hx : x s = 0 := Finsupp.notMem_support_iff.mp (fun hs => good_not_fixed (h s hs) (e.injective he).symm)
    simp [hx]
  · simp [hg, not_lt_of_gt hg]
theorem obstruction (k : ℕ) (C : ℕ → Ch (Lbl k)) (hc : ∀ j, j ≤ k → Carr (Good j) (C j))
    (hb : ∀ j, j<k → bd (C (j+1)) = C j + turn (C j)) : bd (C 0) ∅ = 0 := by
  classical
  have htop : C k = 0 := by
    ext s
    apply Finsupp.notMem_support_iff.mp
    intro hs
    have H := hc k le_rfl s hs
    have hle := good_card H
    rw [H.1] at hle; omega
  let P (j : ℕ) := ∃ b t : Ch (Lbl k), Carr (Good j) b ∧ C j = bd t + (b + turn b)
  have hP : P k := ⟨0,0,Carr.zero _,by simp [htop]⟩
  have H0 : P 0 := by
    apply Nat.decreasingInduction' (P := P) (n := k) _ (Nat.zero_le k) hP
    intro j hj _ h
    obtain ⟨b,t,hb',he⟩ := h
    have hbd : C j + turn (C j) = bd b + turn (bd b) := by
      rw [← hb j hj, he]; simp
    have hx : (C j + bd b) + turn (C j + bd b) = 0 := by
      rw [map_add]; calc
        _ = (C j + turn (C j)) + (bd b + turn (bd b)) := by abel
        _ = 0 := by rw [hbd, char_two_ch]
    obtain ⟨b',hgood,hb''⟩ := turn_split (Carr.add (hc j hj.le)
      (Carr.bd _ fun s hs v hv => good_erase (hb' s hs) hv)) hx
    refine ⟨b',b,hgood,?_⟩
    rw [← hb'']; symm; calc
      _ = C j + (bd b + bd b) := by abel
      _ = _ := by rw [char_two_ch, add_zero]
  obtain ⟨b,t,_,he⟩ := H0
  rw [he]; simp [← turn_bd, CharTwo.add_self_eq_zero, Equiv.finsetCongr_apply]
section Mesh
variable {Ω : Type*} {k : ℕ}
abbrev FCh (Ω : Type*) := Ω →₀ K
noncomputable def one (a : Ω) : FCh Ω := Finsupp.single a 1
theorem active_ext {M : Type*} [AddCommMonoid M] [Module K M] (x : FCh Ω) (L L' : FCh Ω →ₗ[K] M)
    (h : ∀ c ∈ x.support, L (one c) = L' (one c)) : L x = L' x := by
  classical
  rw [← Finsupp.sum_single x]
  change L (∑ c ∈ x.support, Finsupp.single c (x c)) = L' (∑ c ∈ x.support, Finsupp.single c (x c))
  rw [map_sum, map_sum]; apply Finset.sum_congr rfl
  intro c hc; rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (x c • ·) (h c hc)
variable (D : FCh Ω →ₗ[K] FCh Ω) (L : Ω → Lbl k)
private noncomputable def perCell : ℕ → Ω → Ch (Lbl k)
  | 0, c => elt {L c}
  | j+1, c => cone (L c) ((Finsupp.linearCombination K (perCell j)) (D (one c)))
private noncomputable def byDim (j : ℕ) := Finsupp.linearCombination K (perCell D L j)
@[simp] private theorem byDim_one (j : ℕ) (c : Ω) : byDim D L j (one c) = perCell D L j c := by
  simp [one, byDim]
private theorem byDim0_bd (x : FCh Ω) : bd (byDim D L 0 x) =
    (Finsupp.linearCombination K (fun _ : Ω => (1:K)) x) • elt ∅ := by
  let f := Finsupp.linearCombination K (fun _ : Ω => (1:K))
  refine active_ext x (bd.comp (byDim D L 0)) (f.smulRight (elt ∅)) ?_
  intro c hc
  change bd (byDim D L 0 (one c)) = f (one c) • elt ∅
  simp [f, perCell, byDim, one]
theorem noMesh
    (R : FCh Ω →ₗ[K] FCh Ω) (deg : Ω → ℕ) (rev : Ω → Ω)
    (on : Ω → Prop) (below : Ω → Ω → Prop)
    (hrefl : ∀ c, below c c) (htrans : ∀ {a b c}, below a b → below b c → below a c)
    (hon : ∀ {a c}, below a c → on c → on a)
    (hbd : ∀ {a c}, a ∈ (D (one c)).support → below a c ∧ deg a + 1 = deg c)
    (hbd2 : ∀ x, D (D x) = 0)
    (haug : ∀ c, Finsupp.linearCombination K (fun _ : Ω => (1:K)) (D (one c)) = 0)
    (hrev : ∀ c, R (one c) = one (rev c)) (hcomm : ∀ x, D (R x) = R (D x))
    (H : ℕ → FCh Ω) (hH : ∀ j, j≤k → ∀ a ∈ (H j).support, on a ∧ deg a = j)
    (hHsucc : ∀ j, j<k → D (H (j+1)) = H j + R (H j)) (hHz : ∃ a, H 0 = one a)
    (hLanti : ∀ c, on c → L (rev c) = op (L c))
    (hLc : ∀ c, on c → ∀ a, below a c → ∀ b, below b c → op (L a) ≠ L b) : False := by
  classical
  let F := byDim D L
  let f := perCell D L
  have hgrade : ∀ j c, on c → deg c = j → Carr
      (fun s => s.card = j+1 ∧ ∀ v ∈ s, ∃ a, below a c ∧ L a = v) (f j c) := by
    intro j; induction j with
    | zero =>
      intro c hc hd; apply Carr.elt
      exact ⟨by simp, fun v hv => ⟨c,hrefl c,(Finset.mem_singleton.mp hv).symm⟩⟩
    | succ j ih =>
      intro c hc hd
      let p := fun s : Finset (Lbl k) => s.card = j+1 ∧ ∀ v ∈ s, ∃ a, below a c ∧ L a = v
      have hpart : Carr p (F j (D (one c))) := by
        apply Carr.lc
        intro a ha
        obtain ⟨hac,hd'⟩ := hbd ha
        refine Carr.mono (Q := p) (ih a (hon hac hc) (by omega)) ?_
        rintro s ⟨hs,hl⟩; refine ⟨hs,?_⟩
        intro v hv; obtain ⟨b,hb,he⟩ := hl v hv
        exact ⟨b,htrans hb hac,he⟩
      apply Carr.cone
      intro s hs hnot
      change s ∈ (F j (D (one c))).support at hs
      rcases hpart s hs with ⟨hd',hg'⟩
      refine ⟨by rw [Finset.card_insert_of_notMem hnot, hd'],?_⟩
      intro v hv; rcases Finset.mem_insert.mp hv with h|h
      · exact ⟨c,hrefl c,h.symm⟩
      · exact hg' v h
  have hface : ∀ j c, on c → deg c = j+1 → bd (f (j+1) c) = F j (D (one c)) := by
    intro j; induction j with
    | zero =>
      intro c hc hdeg; change bd (cone (L c) (F 0 (D (one c)))) = _
      have h0 : bd (F 0 (D (one c))) = 0 := by rw [byDim0_bd, haug, zero_smul]
      simpa only [h0, map_zero, add_zero] using cone_homotopy (L c) (F 0 (D (one c)))
    | succ j ih =>
      intro c hc hdeg; change bd (cone (L c) (F (j+1) (D (one c)))) = _
      have h0 : bd (F (j+1) (D (one c))) = F j (D (D (one c))) := by
        apply active_ext _ (bd.comp (F (j+1))) ((F j).comp D)
        intro a ha; rcases hbd ha with ⟨hac,hda⟩
        simpa [F, f, LinearMap.comp_apply] using ih a (hon hac hc) (by omega)
      rw [hbd2,map_zero] at h0
      simpa only [h0, map_zero, add_zero] using cone_homotopy (L c) (F (j+1) (D (one c)))
  have hanti : ∀ j c, on c → deg c = j → turn (f j c) = f j (rev c) := by
    intro j; induction j with
    | zero =>
      intro c hc hd; simp [f, perCell, hLanti c hc]
    | succ j ih =>
      intro c hc hd
      change turn (cone (L c) (F j (D (one c)))) = cone (L (rev c)) (F j (D (one (rev c))))
      rw [← hrev, hcomm, turn_cone, hLanti c hc]; congr 1
      apply active_ext _ (turn.comp (F j)) ((F j).comp R)
      intro a ha; rcases hbd ha with ⟨hac,hda⟩
      simpa [F, f, LinearMap.comp_apply, hrev] using ih a (hon hac hc) (by omega)
  have hcell : ∀ j≤k, Carr (Good j) (F j (H j)) := by
    intro j hj; apply Carr.lc
    intro c hc; rcases hH j hj c hc with ⟨hon',hd⟩
    refine Carr.mono (Q := Good j) (hgrade j c hon' hd) ?_
    rintro s ⟨hg,hl⟩; refine ⟨hg,?_⟩
    intro v hv ho; rcases hl v hv with ⟨a,ha,rfl⟩; rcases hl (op (L a)) ho with ⟨b,hb,he⟩
    exact hLc c hon' a ha b hb he.symm
  have hchain : ∀ j<k, bd (F (j+1) (H (j+1))) = F j (H j) + turn (F j (H j)) := by
    intro j hj
    calc
      _ = F j (D (H (j+1))) := by
        apply active_ext _ (bd.comp _) ((F j).comp D)
        intro c hc; rcases hH (j+1) hj c hc with ⟨ha,hc'⟩
        simpa [F, f, LinearMap.comp_apply] using hface j c ha hc'
      _ = _ := by
        rw [hHsucc j hj, map_add]; congr 1
        apply active_ext _ ((F j).comp R) (turn.comp (F j))
        intro c hc; rcases hH j hj.le c hc with ⟨ha,hc'⟩
        simpa [F,f,LinearMap.comp_apply,hrev] using (hanti j c ha hc').symm
  have hz := obstruction k (fun j => F j (H j)) hcell hchain
  obtain ⟨a,ha⟩ := hHz
  rw [ha] at hz
  change bd (byDim D L 0 (one a)) ∅ = 0 at hz
  rw [byDim_one, perCell, bd_elt, Finset.sum_singleton] at hz
  simp [Tucker.elt] at hz
end Mesh
end Tucker
namespace Tucker
open Finset Metric
private noncomputable def argMax {n : ℕ} [Nonempty (Fin n)] (w : Fin n → ℝ) : Fin n :=
  (Finset.exists_max_image Finset.univ w Finset.univ_nonempty).choose
private theorem argMax_max {n : ℕ} [Nonempty (Fin n)] (w : Fin n → ℝ) (i : Fin n) : w i ≤ w (argMax w) :=
  (Finset.exists_max_image Finset.univ w Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)
private noncomputable def peak {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ℝ) : Fin n :=
  argMax (fun i => |u i|)
private theorem peak_norm {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ℝ) : |u (peak u)| = ‖u‖ := by
  apply le_antisymm
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm u (peak u)
  · exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by simpa [Real.norm_eq_abs,peak] using argMax_max (fun j => |u j|) i
@[simp] private theorem peak_neg {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ℝ) : peak (-u) = peak u := by simp [peak]
private noncomputable def label {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ℝ) : Lbl n :=
  (peak u,decide (0 ≤ u (peak u)))
private theorem label_neg {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ℝ) (hu : u ≠ 0) : label (-u) = op (label u) := by
  have hn := (abs_pos.mp (peak_norm u ▸ norm_pos_iff.mpr hu))
  rcases lt_or_gt_of_ne hn with h | h
  · simp [label,op,h.le,not_le_of_gt h]
  · simp [label,op,h.le,not_le_of_gt h]
private theorem labels_not_op {n : ℕ} [Nonempty (Fin n)] (u v : Fin n → ℝ) (h : dist u v < ‖u‖) :
    op (label u) ≠ label v := by
  intro he
  have hi : peak u = peak v := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  change (!decide (0 ≤ u (peak u))) = decide (0 ≤ v (peak v)) at hb
  rw [← hi] at hb
  have hd := (dist_pi_lt_iff (dist_nonneg.trans_lt h)).1 h (peak u)
  rw [Real.dist_eq, ← peak_norm u] at hd
  by_cases hu : 0 ≤ u (peak u)
  · rw [abs_of_nonneg hu, abs_lt] at hd
    have hv : 0 ≤ v (peak u) := by linarith [hd.2]
    simp [hu,hv] at hb
  · rw [abs_of_nonpos (le_of_not_ge hu),abs_lt] at hd
    have hv : ¬0 ≤ v (peak u) := by linarith [hd.1]
    simp [hu,hv] at hb
def GShell {n : ℕ} (M : ℕ) (c : Fin n → ℤ) : Prop :=
  (∀ i, |c i| ≤ (2 : ℤ) * M) ∧ ∃ i, |c i| = (2 : ℤ) * M
def MeshNoLabel (k : ℕ) : Prop := ∀ (M : ℕ), 0 < M → ∀ L : (Fin (k+1) → ℤ) → Lbl k,
  (∀ c, GShell M c → L (-c) = op (L c)) → ∃ a b, GShell M a ∧ GShell M b ∧
    (∀ i, |a i - b i| ≤ 2) ∧ op (L a) = L b
private theorem cube_norm {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) :
    ‖x‖ = 1 ↔ ((∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1) := by
  constructor
  · intro hx
    refine ⟨?_,⟨peak x, (peak_norm x).trans hx⟩⟩
    intro i; simpa only [Real.norm_eq_abs,hx] using norm_le_pi_norm x i
  · rintro ⟨hx,⟨i,hi⟩⟩
    apply le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by simpa [Real.norm_eq_abs] using hx i))
    rw [← hi]; simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
theorem cube_antipodal_of_mesh (k : ℕ) (hmesh : MeshNoLabel k)
    (f : (Fin (k+1) → ℝ) → (Fin k → ℝ)) (hf : Continuous f) (hneg : ∀ x, f (-x) = -f x) :
    ∃ x, (∀ i, |x i| ≤ 1) ∧ (∃ i, |x i| = 1) ∧ f x = 0 := by
  classical
  by_cases hk : k = 0
  · subst k; exact ⟨fun _ => (1:ℝ),by simp,⟨0,by simp⟩,Subsingleton.elim _ _⟩
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  by_contra h
  let S := Metric.sphere (0 : Fin (k+1) → ℝ) 1
  have hS (x : Fin (k+1) → ℝ) : x ∈ S ↔ ((∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1) := by
    simpa only [S, Metric.mem_sphere,dist_zero_right] using cube_norm x
  have hs' : S.Nonempty := ⟨fun _ => 1, (hS _).2 ⟨by simp,0,by simp⟩⟩
  have hs : IsCompact S := isCompact_sphere _ _
  obtain ⟨u,hu,hm⟩ := hs.exists_isMinOn hs' hf.norm.continuousOn
  have hfne {x} (hx : x ∈ S) : f x ≠ 0 := fun hy => h ⟨x,((hS _).1 hx).1,((hS _).1 hx).2,hy⟩
  have heps : 0 < ‖f u‖ := norm_pos_iff.mpr (hfne hu)
  have huc := Metric.uniformContinuousOn_iff.mp (hs.uniformContinuousOn_of_continuous hf.continuousOn)
  obtain ⟨δ,hδ,hcont⟩ := huc _ heps
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  let M := N+1
  have hM : 0 < M := Nat.zero_lt_succ _
  have hM' : 1/(M:ℝ) < δ := by simpa [M] using hN
  let res (c : Fin (k+1) → ℤ) (i : Fin (k+1)) : ℝ := c i / (2 * (M:ℝ))
  have hres {c} (hc : GShell M c) : res c ∈ S := by
    apply (hS _).2
    have hp : 0 < 2*(M:ℝ) := by positivity
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only [res]; rw [abs_div, abs_of_pos hp, div_le_one hp]
      exact_mod_cast hc.1 i
    · obtain ⟨i,hi⟩ := hc.2
      refine ⟨i,?_⟩
      dsimp only [res]; rw [abs_div, abs_of_pos hp, div_eq_one_iff_eq hp.ne']
      exact_mod_cast hi
  let L := fun c => label (f (res c))
  obtain ⟨a,b,ha,hb,hab,hop⟩ := hmesh M hM L (fun c hc => by
    have hn : res (-c) = -res c := by ext i; simp [res, neg_div]
    change label (f (res (-c))) = _
    rw [hn,hneg,label_neg _ (hfne (hres hc))])
  have hd : dist (res a) (res b) < δ := by
    refine (dist_pi_lt_iff hδ).2 fun i => ?_
    change |(a i : ℝ)/(2*M) - (b i : ℝ)/(2*M)| < δ
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*M)]
    apply lt_of_le_of_lt _ hM'
    have hab' : |(a i : ℝ) - (b i : ℝ)| ≤ 2 := by exact_mod_cast hab i
    calc _ ≤ 2/(2*(M:ℝ)) := by gcongr
         _ = _ := by field_simp
  exact (labels_not_op _ _ ((hcont _ (hres ha) _ (hres hb) hd).trans_le (hm (hres ha)))) hop
end Tucker
namespace Tucker
theorem mesh_no_label (k : ℕ) : MeshNoLabel k := by
  classical
  intro M _ L hL
  by_contra h
  apply noMesh (TuckerMesh.bd (k+1)) L (TuckerMesh.flip (k+1)) TuckerMesh.dim
    (- ·) (TuckerMesh.OnShell M) TuckerMesh.Below TuckerMesh.below_refl TuckerMesh.below_trans
    TuckerMesh.below_onshell TuckerMesh.bd_unit_support TuckerMesh.bd_bd
    (fun _ => TuckerMesh.augment_bd _) TuckerMesh.flip_unit TuckerMesh.bd_flip
    (TuckerMesh.H M (k+1)) (fun _ h _ ha => TuckerMesh.H_support (Nat.lt_succ_of_le h) ha)
    (fun _ h => TuckerMesh.bd_H_succ (Nat.succ_lt_succ h)) (TuckerMesh.H_zero_point (Nat.succ_pos _)) hL
  intro c hc a ha b hb hcomp
  apply h ⟨a,b,TuckerMesh.below_onshell ha hc,TuckerMesh.below_onshell hb hc,?_,hcomp⟩
  intro i
  have h₁ := TuckerMesh.below_close ha i
  have h₂ := TuckerMesh.below_close hb i
  rw [abs_le] at h₁ h₂ ⊢; omega
theorem cube_antipodal_zero (k : ℕ) (f : (Fin (k+1) → ℝ) → (Fin k → ℝ))
    (hf : Continuous f) (hneg : ∀ x, f (-x) = -f x) :
    ∃ x, (∀ i, |x i| ≤ 1) ∧ (∃ i, |x i| = 1) ∧ f x = 0 :=
  cube_antipodal_of_mesh k (mesh_no_label k) f hf hneg
end Tucker
end File_BorsukUlam

section File_PlanarSTFinal
/-  # Unconditional planar Szemerédi–Trotter and rich-line estimates -/
namespace Erdos1083.PlanarST
open Finset MvPolynomial Erdos1083.Partition
theorem partition2D : Partition2D := by
  classical
  intro P r
  have hd : DenseProjection (Set.univ : Set Point) (id : Fin 2 → Fin 2) := by
    intro p h; apply MvPolynomial.funext; intro z; simpa using h z (Set.mem_univ z)
  obtain ⟨p,hp,hD,hc⟩ := exists_polynomial_partition Tucker.cube_antipodal_zero (by decide : 0 < 2) _ _ hd P r
  refine ⟨p, fun i he => ?_, ?_, fun b => ?_⟩
  · obtain ⟨x,_,hx⟩ := hp i; simp [he] at hx
  ·
    calc (∑ i, (p i).totalDegree) ≤ 2*2^2*(2^r-1) := hD
         _ ≤ 8*2^r := by norm_num
  · refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (hc b)
    intro x hx; obtain ⟨hx,hx',hs⟩ := mem_filter.mp hx
    apply mem_filter.mpr; refine ⟨hx,fun i => ?_⟩
    have h := congrFun hs i
    change decide (0 < eval x (p i)) = b i at h
    rcases hb : b i with _ | _
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at *
      have hn := hx' i; exact lt_of_le_of_ne (not_lt.mp (by simpa using h)) hn
    · simp [hb] at h; simpa using h
end Erdos1083.PlanarST
end File_PlanarSTFinal

section File_WallJump
/-  # An exceptional-set lemma for lines incident to a polynomial wall -/
noncomputable section
namespace Erdos1083.WallJump
open MvPolynomial
variable {σ k : Type*} [Field k]
def restrictLine (a v : σ → k) : MvPolynomial σ k →+* Polynomial k :=
  eval₂Hom Polynomial.C fun i ↦ Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)
@[simp] theorem restrictLine_C (a v : σ → k) (b : k) :
    restrictLine a v (C b) = Polynomial.C b := eval₂_C ..
@[simp] theorem restrictLine_X (a v : σ → k) (i : σ) :
    restrictLine a v (X i) = Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i) :=
  eval₂_X ..
theorem eval_restrictLine (f : MvPolynomial σ k) (a v : σ → k) (t : k) :
    (restrictLine a v f).eval t = eval (a + t • v) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    simp [hp]
    left
    exact mul_comm ..
theorem natDegree_restrictLine_le (f : MvPolynomial σ k) (a v : σ → k) :
    (restrictLine a v f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [restrictLine, eval₂Hom_monomial]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_prod_le ..).trans ?_)
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (le_totalDegree hm)
  refine Polynomial.natDegree_pow_le.trans ?_
  have h : (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  simpa using Nat.mul_le_mul_left (m i) h
variable [Fintype σ]
theorem derivative_restrictLine (f : MvPolynomial σ k) (a v : σ → k) :
    Polynomial.derivative (restrictLine a v f) = ∑ i, Polynomial.C (v i) * restrictLine a v (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, mul_add,
      Finset.sum_add_distrib, restrictLine_X,
      Polynomial.derivative_C, Polynomial.derivative_X, one_mul, mul_zero, add_zero]
    simp [pderiv_X, Pi.single_apply, mul_assoc, Finset.sum_mul, apply_ite]
    ring
variable [CharZero k]
private theorem exists_pderiv_ne_zero (f : MvPolynomial σ k) (hf : f.totalDegree ≠ 0) :
    ∃ i, pderiv i f ≠ 0 := by
  classical
  by_contra! h
  apply hf
  rw [totalDegree_eq_zero_iff_eq_C]
  ext m
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
  have hcoeff := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h i, coeff_zero, Finsupp.sub_add_single_one_cancel hi] at hcoeff
  have hpos (n : ℕ) : (n : k) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  simpa [coeff_C, Ne.symm hm] using (mul_eq_zero.mp hcoeff.symm).resolve_right (hpos _)
omit [Fintype σ] [CharZero k] in
private theorem totalDegree_pderiv_lt {f : MvPolynomial σ k} (hf : 0 < f.totalDegree) (i : σ) :
    (pderiv i f).totalDegree < f.totalDegree := by
  classical
  change (pderiv i f).support.sup _ < f.totalDegree
  refine (Finset.sup_lt_iff hf).2 ?_
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single i 1 ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have H := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at H
  simpa using H
theorem exists_line_jumps (f : MvPolynomial σ k) (hf : f ≠ 0) :
    ∃ J : (σ → k) → (σ → k) → Finset k,
      (∀ a v, (J a v).card ≤ f.totalDegree) ∧
      ∀ x, eval x f = 0 → ∃ w : σ → k, w ≠ 0 ∧
        ∀ a v t, a + t • v = x → t ∉ J a v → ∑ i, w i * v i = 0 := by
  classical
  by_cases hd : f.totalDegree = 0
  · refine ⟨fun _ _ ↦ ∅, by simp, ?_⟩
    intro x hx
    have he := totalDegree_eq_zero_iff_eq_C.mp hd
    rw [he,eval_C] at hx
    exact False.elim <| hf (he.trans (hx ▸ C_0))
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero f hd
  have hlt := totalDegree_pderiv_lt (Nat.pos_of_ne_zero hd) i
  obtain ⟨J, hJ, hwall⟩ := exists_line_jumps (pderiv i f) hi
  let JJ a v := if restrictLine a v f = 0 then J a v else (restrictLine a v f).roots.toFinset
  refine ⟨JJ, ?_, ?_⟩
  · intro a v
    dsimp only [JJ]
    split_ifs
    · exact (hJ ..).trans hlt.le
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (natDegree_restrictLine_le ..))
  · intro x hx
    have hrestrict {a v : σ → k} {t : k} (ht : a + t • v = x) (hn : t ∉ JJ a v) :
        restrictLine a v f = 0 := by
      by_contra hr
      exact hn <| by simpa [JJ, hr, Polynomial.mem_roots hr, Polynomial.IsRoot, eval_restrictLine, ht] using hx
    by_cases hdx : eval x (pderiv i f) = 0
    · obtain ⟨w, hw, hl⟩ := hwall x hdx
      refine ⟨w, hw, ?_⟩
      intro a v t ht hn
      exact hl a v t ht (by simpa [JJ, hrestrict ht hn] using hn)
    · refine ⟨fun j ↦ eval x (pderiv j f), ?_, ?_⟩
      · exact fun h ↦ hdx (congrFun h i)
      · intro a v t ht hn
        have h := derivative_restrictLine f a v
        rw [hrestrict ht hn, Polynomial.derivative_zero] at h
        have he := congrArg (Polynomial.eval t) h
        simpa [Polynomial.eval_finsetSum, eval_restrictLine, ht, mul_comm] using he.symm
termination_by f.totalDegree
variable {ι : Type*}
theorem exists_marked_points (f : MvPolynomial σ k) (hf : f ≠ 0) (a v : ι → σ → k) :
    ∃ J : ι → Finset (σ → k),
      (∀ l, (J l).card ≤ f.totalDegree) ∧
      ∀ x, eval x f = 0 → ∃ w : σ → k, w ≠ 0 ∧
        ∀ l, (∃ t : k, a l + t • v l = x) → x ∉ J l → ∑ i, w i * v l i = 0 := by
  classical
  obtain ⟨j, hj, hplane⟩ := exists_line_jumps f hf
  refine ⟨fun l ↦ (j (a l) (v l)).image (fun t ↦ a l + t • v l),
    fun l ↦ Finset.card_image_le.trans (hj ..), ?_⟩
  intro x hx
  obtain ⟨w, hw, h⟩ := hplane x hx
  refine ⟨w,hw,?_⟩
  rintro l ⟨t,ht⟩ hnot
  exact h _ _ t ht (fun hmem ↦ hnot (Finset.mem_image.mpr ⟨t,hmem,ht⟩))
private theorem clippedPairs_le [DecidableEq ι] (I J : Finset ι) (E : Finset (ι × ι))
    (hj : J ⊆ I) (he : E ⊆ I ×ˢ I) (T : ℕ) (ht : 2*T ≤ I.card)
    (hc : T < (I \ J).card → ∀ e ∈ E, e.1 ∈ J ∨ e.2 ∈ J) :
    E.card ≤ 2*I.card*J.card := by
  by_cases h : T < (I \ J).card
  · have hsub : E ⊆ (I ×ˢ J) ∪ (J ×ˢ I) := by
      intro e hmem
      obtain ⟨hi,hi'⟩ := Finset.mem_product.mp (he hmem)
      rcases hc h e hmem with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1,hi'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi,h2⟩)
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le ..
      _ = _ := by simp only [Finset.card_product]; ring
  · have hcard := Finset.card_sdiff_add_card_eq_card hj
    have hle : I.card ≤ 2*J.card := by omega
    calc
      _ ≤ _ := Finset.card_le_card he
      _ = I.card*I.card := Finset.card_product ..
      _ ≤ I.card*(2*J.card) := Nat.mul_le_mul_left _ hle
      _ = _ := by ring
theorem wall_goodPairs_le [DecidableEq ι]
    (f : MvPolynomial σ k) (hf : f ≠ 0) (a v : ι → σ → k)
    (P : Finset (σ → k)) (L : Finset ι) (I : (σ → k) → Finset ι)
    (E : (σ → k) → Finset (ι × ι)) (T r : ℕ)
    (hwall : ∀ x ∈ P, eval x f = 0)
    (hI : ∀ x ∈ P, I x ⊆ L)
    (hInc : ∀ x ∈ P, ∀ l ∈ I x, ∃ t : k, a l + t • v l = x)
    (hE : ∀ x ∈ P, E x ⊆ I x ×ˢ I x)
    (hr : ∀ x ∈ P, 2*T ≤ (I x).card ∧ (I x).card ≤ r)
    (hclip : ∀ x ∈ P, ∀ U ⊆ I x, ∀ w : σ → k, w ≠ 0 →
      (∀ l ∈ U, ∑ i, w i * v l i = 0) → T < U.card →
      ∀ e ∈ E x, e.1 ∉ U ∨ e.2 ∉ U) :
    ∑ x ∈ P, (E x).card ≤ 2*r*L.card*f.totalDegree := by
  classical
  obtain ⟨J, hJ, hplane⟩ := exists_marked_points f hf a v
  let mark x := (I x).filter (fun l ↦ x ∈ J l)
  have hmarks : ∑ x ∈ P, (mark x).card ≤ L.card * f.totalDegree := by
    calc
      _ ≤ ∑ x ∈ P, (L.filter fun l ↦ x ∈ J l).card := by
        apply Finset.sum_le_sum; intro x hx
        exact Finset.card_le_card <| Finset.filter_subset_filter _ (hI x hx)
      _ = ∑ l ∈ L, (P.filter fun x ↦ x ∈ J l).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ _l ∈ L, f.totalDegree := by
        apply Finset.sum_le_sum; intro l _
        exact (Finset.card_le_card (fun x h ↦ (Finset.mem_filter.mp h).2)).trans (hJ l)
      _ = _ := by simp
  calc
    _ ≤ ∑ x ∈ P, 2*r*(mark x).card := by
      apply Finset.sum_le_sum; intro x hx
      refine (clippedPairs_le (I x) (mark x) (E x) (Finset.filter_subset ..) (hE x hx) T
        (hr x hx).1 ?_).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hr x hx).2))
      obtain ⟨w, hw, h⟩ := hplane x (hwall x hx)
      have hu : ∀ l ∈ I x \ mark x, ∑ i, w i * v l i = 0 := by
        intro l hl
        obtain ⟨hil, hn⟩ := Finset.mem_sdiff.mp hl
        exact h l (hInc x hx l hil) (fun hm ↦ hn (Finset.mem_filter.mpr ⟨hil,hm⟩))
      intro hbig e he
      have hii := Finset.mem_product.mp (hE x hx he)
      rcases hclip x hx _ Finset.sdiff_subset w hw hu hbig e he with h1 | h2
      · exact Or.inl (by_contra fun h' ↦ h1 (Finset.mem_sdiff.mpr ⟨hii.1,h'⟩))
      · exact Or.inr (by_contra fun h' ↦ h2 (Finset.mem_sdiff.mpr ⟨hii.2,h'⟩))
    _ = 2*r*(∑ x ∈ P, (mark x).card) := (Finset.mul_sum ..).symm
    _ ≤ 2*r*(L.card*f.totalDegree) := Nat.mul_le_mul_left _ hmarks
    _ = _ := by ring
end Erdos1083.WallJump
end
end File_WallJump

section File_CellIncidence
/-  # A finite open-cell point--line bound -/
namespace Erdos1083.CellIncidence
open scoped BigOperators Finset
variable {α κ ι : Type*}
private theorem sq_sub_one_le_offDiag_card (S : Finset α) :
    (S.card - 1)^2 ≤ S.offDiag.card := by
  rw [Finset.offDiag_card]
  cases h : S.card with
  | zero => simp
  | succ m => simp [Nat.succ_mul, pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_succ m)
theorem sum_line_surpluses_sq (P : Finset α) (L : Finset ι) (A : ι → Finset α)
    (hsubset : ∀ l ∈ L, A l ⊆ P)
    (hpair : ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ A l, ∀ y ∈ A l, x ≠ y →
      x ∈ A l' → y ∈ A l' → l = l') :
    ∑ l ∈ L, ((A l).card - 1)^2 ≤ P.card ^ 2 := by
  classical
  let T (l : ι) := (A l).offDiag
  have hdis : (L : Set ι).PairwiseDisjoint T := by
    intro l hl l' hl' hne
    refine Finset.disjoint_left.mpr ?_
    intro xy h h'
    obtain ⟨hx,hy,hne'⟩ := Finset.mem_offDiag.mp h
    obtain ⟨hx',hy',-⟩ := Finset.mem_offDiag.mp h'
    exact hne (hpair _ hl _ hl' _ hx _ hy hne' hx' hy')
  have hTU : L.biUnion T ⊆ P ×ˢ P := by
    intro xy h
    obtain ⟨l,hl,ht⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hx,hy,-⟩ := Finset.mem_offDiag.mp ht
    exact Finset.mem_product.mpr ⟨hsubset l hl hx,hsubset l hl hy⟩
  calc
    _ ≤ ∑ l ∈ L, (T l).card := Finset.sum_le_sum (fun l _ ↦ sq_sub_one_le_offDiag_card (A l))
    _ = _ := (Finset.card_biUnion hdis).symm
    _ ≤ (P ×ˢ P).card := Finset.card_le_card hTU
    _ = _ := by simp [sq]
theorem open_surplus_sq_le (S : Finset κ) (L : Finset ι) (C : κ → Finset α)
    (A : κ → ι → Finset α) (hsub : ∀ i ∈ S, ∀ l ∈ L, A i l ⊆ C i)
    (hpair : ∀ i ∈ S, ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ A i l, ∀ y ∈ A i l, x ≠ y →
      x ∈ A i l' → y ∈ A i l' → l = l') :
    let hit := (S ×ˢ L).filter fun il ↦ (A il.1 il.2).Nonempty
    (∑ il ∈ hit, ((A il.1 il.2).card-1))^2 ≤ hit.card * ∑ i ∈ S, (C i).card^2 := by
  classical
  dsimp only
  let H := (S ×ˢ L).filter fun il ↦ (A il.1 il.2).Nonempty
  let b (il : κ × ι) := (A il.1 il.2).card-1
  have hsq : ∑ il ∈ H, (b il)^2 ≤ ∑ i ∈ S, (C i).card ^ 2 := by
    calc
      _ ≤ ∑ il ∈ S ×ˢ L, (b il)^2 := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ = _ := Finset.sum_product ..
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦ sum_line_surpluses_sq (C i) L (A i) (hsub i hi) (hpair i hi)
  exact (sq_sum_le_card_mul_sum_sq : (∑ il ∈ H, b il)^2 ≤ H.card * ∑ il ∈ H, (b il)^2).trans
    (Nat.mul_le_mul_left _ hsq)
theorem balanced_surplus_sq (S : Finset κ) (L : Finset ι) (C : κ → Finset α)
    (A : κ → ι → Finset α) (M B W : ℕ)
    (hC : ∑ i ∈ S, (C i).card ≤ M) (hbal : ∀ i ∈ S, B*(C i).card ≤ M)
    (hvis : ∀ l ∈ L, (S.filter (fun i ↦ (A i l).Nonempty)).card ≤ W)
    (hsub : ∀ i ∈ S, ∀ l ∈ L, A i l ⊆ C i)
    (hpair : ∀ i ∈ S, ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ A i l, ∀ y ∈ A i l, x ≠ y →
      x ∈ A i l' → y ∈ A i l' → l = l') :
    let I := ∑ i ∈ S, ∑ l ∈ L, (A i l).card
    B*(I-W*L.card)^2 ≤ W*L.card*M^2 := by
  classical
  let H := (S ×ˢ L).filter fun il ↦ (A il.1 il.2).Nonempty
  have hH : H.card ≤ W*L.card := by
    calc
      _ = ∑ l ∈ L, (S.filter (fun i ↦ (A i l).Nonempty)).card := by
        simp_rw [H, Finset.card_filter, Finset.sum_product]; exact Finset.sum_comm
      _ ≤ ∑ _l ∈ L, W := Finset.sum_le_sum hvis
      _ = _ := by simp [Nat.mul_comm]
  let b (il : κ × ι) := (A il.1 il.2).card-1
  have hsum : (∑ il ∈ H, b il) + H.card = ∑ i ∈ S, ∑ l ∈ L, (A i l).card := by
    calc
      _ = ∑ il ∈ H, (b il + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ il ∈ H, (A il.1 il.2).card := by
        apply Finset.sum_congr rfl; intro il hi
        have hpos := (Finset.mem_filter.mp hi).2.card_pos
        dsimp [b]; omega
      _ = ∑ il ∈ S ×ˢ L, (A il.1 il.2).card := by
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro il hil hn
        change il ∉ (S ×ˢ L).filter _ at hn
        simp_all [Finset.not_nonempty_iff_eq_empty]
      _ = _ := Finset.sum_product ..
  have hB : B * (∑ i ∈ S, (C i).card^2) ≤ M^2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ S, M * (C i).card := Finset.sum_le_sum fun i hi ↦ by
        rw [sq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (hbal i hi)
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left M hC
  have hsq := open_surplus_sq_le S L C A hsub hpair
  change (∑ il ∈ H, b il)^2 ≤ H.card * ∑ i ∈ S, (C i).card^2 at hsq
  dsimp only
  calc
    _ ≤ B * (∑ il ∈ H, b il)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ B * (H.card * ∑ i ∈ S, (C i).card^2) := Nat.mul_le_mul_left _ hsq
    _ = H.card * (B * ∑ i ∈ S, (C i).card^2) := by ring
    _ ≤ _ := Nat.mul_le_mul hH hB
end Erdos1083.CellIncidence
end File_CellIncidence

section File_RichLineBins
/-  # A cubical bound for bins of clipped line intersections in three-space -/
noncomputable section
namespace Erdos1083.RichLineBins
open MvPolynomial WallJump Erdos1083.Partition
open scoped Finset BigOperators
abbrev Pt := Fin 3 → ℝ
private theorem card_signs_one_variable {J : Type*} [Fintype J] (p : J → Polynomial ℝ)
    (S : Finset (J → Bool)) (realize : ∀ b ∈ S, ∃ t : ℝ, ∀ j,
      if b j then 0 < (p j).eval t else (p j).eval t < 0) :
    S.card ≤ (∏ j, p j).natDegree + 1 := by
  classical
  by_cases hs : S.Nonempty; swap; simp_all
  obtain ⟨b0,hb0⟩ := hs
  choose! t ht using realize
  let Q := ∏ j,p j
  have hne (b) (hb : b ∈ S) (i) : (p i).eval (t b) ≠ 0 := by
    specialize ht b hb i
    cases h : b i <;> simp [h] at ht <;> linarith
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ he ↦ hne b0 hb0 i (by simp [he])
  let R := Q.roots.toFinset
  let F (u : ℝ) := R.filter (· < u)
  have hR : R.card ≤ Q.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have root {u v : ℝ} (huv : u ≤ v) {i : J}
      (hflip : ((p i).eval u < 0 ∧ 0 < (p i).eval v) ∨
        (0 < (p i).eval u ∧ (p i).eval v < 0)) : (F u).card < (F v).card := by
    have hr : ∃ z ∈ Set.Icc u v, (p i).eval z = 0 := by
      rcases hflip with he | he
      · exact intermediate_value_Icc huv (p i).continuous.continuousOn ⟨he.1.le,he.2.le⟩
      · exact intermediate_value_Icc' huv (p i).continuous.continuousOn ⟨he.2.le,he.1.le⟩
    obtain ⟨z,hz,hze⟩ := hr
    have hzv : z < v := lt_of_le_of_ne hz.2 <| by rintro rfl; rcases hflip with h|h <;> linarith
    have hzR : z ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr <| by
      change (∏ j, p j).eval z = 0
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) hze)
    have hsub : F u ⊆ F v := fun z hz ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans_le huv⟩
    apply Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hsub).2 ?_
    exact ⟨z,Finset.mem_filter.mpr ⟨hzR,hzv⟩, fun hz' ↦ hz.1.not_gt (Finset.mem_filter.mp hz').2⟩
  have hinj {b c} (hb : b ∈ S) (hc : c ∈ S) (hbc : t b ≤ t c) (h : (F (t b)).card = (F (t c)).card) : b=c := by
    funext i
    have h1 := ht b hb i; have h2 := ht c hc i
    cases e : b i <;> cases e' : c i <;> try rfl
    · exact False.elim <| h.not_lt (root hbc (i:=i) (Or.inl ⟨by simpa [e] using h1, by simpa [e'] using h2⟩))
    · exact False.elim <| h.not_lt (root hbc (i:=i) (Or.inr ⟨by simpa [e] using h1, by simpa [e'] using h2⟩))
  calc
    _ ≤ (Finset.range (Q.natDegree+1)).card := Finset.card_le_card_of_injOn (fun b ↦ (F (t b)).card)
      (fun _ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_filter_le ..).trans hR))) fun b hb c hc h ↦ by
        rcases le_total (t b) (t c) with ht | ht
        · exact hinj hb hc ht h
        · exact (hinj hc hb ht h.symm).symm
    _ = _ := by simp [Q]
private theorem exists_scale (n r : ℕ) (hr : 0 < r) (hn : r ≤ n) :
    ∃ j : ℕ, 32*n ≤ 2^j*r ∧ 2^j*r ≤ 128*n := by
  let q := 128*n/r
  have hq : q ≠ 0 := by
    have : r ≤ 128*n := by omega
    exact Nat.ne_of_gt ((Nat.one_le_div_iff hr).mpr this)
  have h₁ := Nat.pow_log_le_self 2 hq
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  rw [pow_succ] at h₂
  obtain h := (Nat.div_lt_iff_lt_mul hr).mp h₂
  exact ⟨Nat.log 2 q, by nlinarith, Nat.mul_le_of_le_div r _ _ h₁⟩
private theorem dyadic_partition (P : Finset Pt) (j : ℕ) :
    ∃ (p : Fin (j*3) → MvPolynomial (Fin 3) ℝ),
      (∀ i, p i ≠ 0) ∧ (∑ i, (p i).totalDegree) ≤ 18*(2^j) ∧
      let O := P.filter (fun x ↦ eval x (∏ i, p i) ≠ 0)
      let sig := fun x i ↦ decide (0 < eval x (p i))
      ∀ b, (2^j)^3*(O.filter (fun x ↦ sig x = b)).card ≤ P.card := by
  classical
  have hD : DenseProjection (Set.univ : Set Pt) (id : Fin 3 → Fin 3) := by
    intro p h; apply MvPolynomial.funext; intro z; simpa using h z (Set.mem_univ z)
  obtain ⟨p,hp,hd,hc⟩ := exists_polynomial_partition Tucker.cube_antipodal_zero
    (by decide : 0<3) _ _ hD P j
  refine ⟨p,fun i he ↦ ?_, ?_, ?_⟩
  · obtain ⟨x,_,hx⟩ := hp i; simp [he] at hx
  · norm_num at hd ⊢; omega
  · dsimp only
    intro b
    refine (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)).trans (hc b)
    intro x hx
    obtain ⟨hx,hs⟩ := Finset.mem_filter.mp hx
    obtain ⟨hpx,hO⟩ := Finset.mem_filter.mp hx
    change eval x (∏ i, p i) ≠ 0 at hO
    rw [map_prod,Finset.prod_ne_zero_iff] at hO
    refine Finset.mem_filter.mpr ⟨hpx,fun i ↦ ?_⟩
    have h := congrFun hs i
    change decide (0 < eval x (p i)) = b i at h
    cases hi : b i with
    | false => simp only [Bool.false_eq_true,reduceIte]; exact lt_of_le_of_ne (not_lt.mp (by simpa [hi] using h)) (hO i (Finset.mem_univ _))
    | true => simpa [hi] using h
private theorem open_solver (n r B O M I N : ℕ) (hb : 0 < B)
    (hBr : 32*n ≤ B*r) (hBr' : B*r ≤ 128*n) (hN : N ≤ n^2)
    (hO : M ≤ 2*O) (hI : O*r ≤ I)
    (hcs : B^3*(I-19*B*N)^2 ≤ 19*B*N*M^2) : M*r^2 ≤ 10000*n^3 := by
  let z := I-19*B*N
  have h₁ : (B*z)^2 ≤ (5*n*M)^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=B) _ hb
    calc B*(B*z)^2 = B^3*z^2 := by ring
         _ ≤ 19*B*N*M^2 := hcs
         _ ≤ 19*B*n^2*M^2 := by gcongr
         _ ≤ B*(5*n*M)^2 := by ring_nf; omega
  have h₂ : B*z ≤ 5*n*M := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1 h₁
  have hI' : I ≤ z + 19*B*N := by dsimp [z]; omega
  have h₃ : B*(r*M) ≤ 10*(n*M) + 38*(B*(B*N)) := by
    calc
      _ ≤ B*(r*(2*O)) := Nat.mul_le_mul_left _ <| Nat.mul_le_mul_left _ hO
      _ = 2*B*(O*r) := by ring
      _ ≤ 2*B*I := Nat.mul_le_mul_left _ hI
      _ ≤ 2*B*(z+19*B*N) := Nat.mul_le_mul_left _ hI'
      _ = 2*(B*z) + 38*(B*(B*N)) := by ring
      _ ≤ _ := by
        rw [show 10*(n*M)=2*(5*n*M) by ring]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h₂) _
  have h₄ : 32*(n*M) ≤ B*(r*M) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right M hBr
  have h₅ : B*(r*M) ≤ 76*(B*(B*N)) := by omega
  have h₆ : r*M ≤ 76*(B*N) := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_left_comm] using h₅) hb
  calc
    M*r^2 = (r*M)*r := by ring
    _ ≤ (76*(B*N))*r := Nat.mul_le_mul_right _ h₆
    _ = 76*(B*r)*N := by ring
    _ ≤ 76*(128*n)*n^2 := by gcongr
    _ ≤ _ := by ring_nf; omega
theorem clipped_bin_bound {ι : Type*} [DecidableEq ι]
    (P : Finset Pt) (L : Finset ι) (a v : ι → Pt) (I : Pt → Finset ι)
    (E : Pt → Finset (ι × ι)) (n r T e : ℕ)
    (hrpos : 0 < r) (hrn : r ≤ n) (hTr : 2*T ≤ r) (hN : L.card ≤ n^2)
    (hr : ∀ x ∈ P, r ≤ (I x).card ∧ (I x).card ≤ 2*r)
    (hEcard : ∀ x ∈ P, e ≤ (E x).card) (hE : ∀ x ∈ P, E x ⊆ I x ×ˢ I x)
    (hI : ∀ x ∈ P, I x ⊆ L)
    (hInc : ∀ x ∈ P, ∀ l ∈ I x, ∃ t : ℝ, a l + t • v l = x)
    (huniq : ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      l ∈ I x → l ∈ I y → l' ∈ I x → l' ∈ I y → l=l')
    (hclip : ∀ x ∈ P, ∀ U ⊆ I x, ∀ w : Pt, w ≠ 0 →
      (∀ l ∈ U, ∑ i, w i * v l i = 0) → T < U.card →
      ∀ z ∈ E x, z.1 ∉ U ∨ z.2 ∉ U) :
    P.card * e ≤ 40000*n^3 := by
  classical
  obtain ⟨j,hBr,hBr'⟩ := exists_scale n r hrpos hrn
  let B := 2^j
  have hB : 0 < B := by dsimp [B]; positivity
  change 32*n ≤ B*r at hBr
  change B*r ≤ 128*n at hBr'
  obtain ⟨p,hp,hD,hbalance⟩ := dyadic_partition P j
  let f := ∏ i,p i
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i
  have hfD : f.totalDegree ≤ 18*B := (totalDegree_finsetProd ..).trans hD
  let O := P.filter (fun x ↦ eval x f ≠ 0)
  let W := P.filter (fun x ↦ eval x f = 0)
  have hWO : W.card + O.card = P.card := Finset.card_filter_add_card_filter_not _
  by_cases hW : P.card ≤ 2*W.card
  · have hWsub : W ⊆ P := Finset.filter_subset ..
    have hwall := wall_goodPairs_le f hf a v W L I E T (2*r) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun x hx ↦ hI x (hWsub hx)) (fun x hx ↦ hInc x (hWsub hx)) (fun x hx ↦ hE x (hWsub hx))
      (fun x hx ↦ ⟨hTr.trans (hr x (hWsub hx)).1, (hr x (hWsub hx)).2⟩) (fun x hx ↦ hclip x (hWsub hx))
    have hel : W.card*e ≤ ∑ x ∈ W, (E x).card := by
      simpa using (Finset.sum_le_sum fun x hx ↦ hEcard x (hWsub hx))
    calc
      _ ≤ (2*W.card)*e := Nat.mul_le_mul_right _ hW
      _ = 2*(W.card*e) := by ring
      _ ≤ 2*(2*(2*r)*L.card*f.totalDegree) := Nat.mul_le_mul_left _ (hel.trans hwall)
      _ ≤ 2*(2*(2*r)*n^2*(18*B)) := by gcongr
      _ = 144*(B*r)*n^2 := by ring
      _ ≤ 144*(128*n)*n^2 := by gcongr
      _ ≤ _ := by ring_nf; omega
  · let sig (x : Pt) (i : Fin (j*3)) := decide (0 < eval x (p i))
    let C (b : Fin (j*3) → Bool) := O.filter (fun x ↦ sig x = b)
    let A b l := (C b).filter (fun x ↦ l ∈ I x)
    let S : Finset (Fin (j*3) → Bool) := Finset.univ
    have hC : ∑ b ∈ S, (C b).card = O.card := by simp [S,C,Finset.sum_card_fiberwise_eq_card_filter]
    have hsub {b x} (h : x ∈ C b) : x ∈ P := (Finset.mem_filter.mp ((Finset.mem_filter.mp h).1)).1
    have hline : ∀ l ∈ L, (S.filter (fun b ↦ (A b l).Nonempty)).card ≤ 19*B := by
      intro l hl
      let q i := restrictLine (a l) (v l) (p i)
      have ht : ∀ b ∈ S.filter (fun b ↦ (A b l).Nonempty), ∃ t : ℝ, ∀ i,
           if b i then 0 < (q i).eval t else (q i).eval t < 0 := by
        intro b hb
        obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hb).2
        obtain ⟨hcx,hil⟩ := Finset.mem_filter.mp hx
        obtain ⟨t,ht⟩ := hInc x (hsub hcx) l hil
        obtain ⟨hox,hsig⟩ := Finset.mem_filter.mp hcx
        have ho : eval x (∏ i,p i) ≠ 0 := (Finset.mem_filter.mp hox).2
        rw [map_prod,Finset.prod_ne_zero_iff] at ho
        refine ⟨t,fun i ↦ ?_⟩
        dsimp only [q]
        rw [eval_restrictLine,ht]
        have hs := congrFun hsig i
        change decide (0 < eval x (p i)) = b i at hs
        cases hh : b i with
        | false => exact lt_of_le_of_ne (not_lt.mp (by simpa [hh] using hs)) (ho i (Finset.mem_univ _))
        | true => simpa [hh] using hs
      have hu := card_signs_one_variable q _ ht
      have hq : (∏ i,q i).natDegree ≤ 18*B := (Polynomial.natDegree_prod_le ..).trans
        ((Finset.sum_le_sum fun i _ ↦ natDegree_restrictLine_le (p i) (a l) (v l)).trans hD)
      omega
    let Iopen := ∑ b ∈ S, ∑ l ∈ L, (A b l).card
    have hcs := CellIncidence.balanced_surplus_sq S L C A P.card (B^3) (19*B)
      (hC.le.trans (Finset.card_filter_le ..)) (fun b _ ↦ hbalance b) hline (fun b _ l _ ↦ Finset.filter_subset ..)
      (by
        intro b _ l hl l' hl' x hx y hy hxy hx' hy'
        obtain ⟨hcx,hil⟩ := Finset.mem_filter.mp hx
        obtain ⟨hcy,hjl⟩ := Finset.mem_filter.mp hy
        exact huniq l hl l' hl' x (hsub hcx) y (hsub hcy) hxy hil hjl
          (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hy').2)
    have hiopen : O.card*r ≤ Iopen := by
      rw [← hC,Finset.sum_mul]
      apply Finset.sum_le_sum; intro b _
      calc
        (C b).card*r ≤ ∑ x ∈ C b, (I x).card := by simpa using Finset.sum_le_sum (fun x hx ↦ (hr x (hsub hx)).1)
        _ = ∑ x ∈ C b, (L.filter (fun l ↦ l ∈ I x)).card := by
          apply Finset.sum_congr rfl; intro x hx
          congr 1
          ext l
          simp only [Finset.mem_filter]
          exact ⟨fun h ↦ ⟨hI x (hsub hx) h,h⟩,And.right⟩
        _ = ∑ l ∈ L, (A b l).card := by simp_rw [A,Finset.card_filter]; exact Finset.sum_comm
    have ho : P.card ≤ 2*O.card := by omega
    have hbound := open_solver n r B O.card P.card Iopen L.card hB hBr hBr' hN ho hiopen hcs
    obtain ⟨x,hx⟩ : P.Nonempty := by_contra fun h ↦ hW (by simp [Finset.not_nonempty_iff_eq_empty.mp h])
    have he : e ≤ 4*r^2 := calc
      e ≤ (I x ×ˢ I x).card := (hEcard x hx).trans (Finset.card_le_card (hE x hx))
      _ ≤ (2*r)*(2*r) := by rw [Finset.card_product]; exact Nat.mul_le_mul (hr x hx).2 (hr x hx).2
      _ = _ := by ring
    calc _ ≤ P.card*(4*r^2) := Nat.mul_le_mul_left _ he
         _ = 4*(P.card*r^2) := by ring
         _ ≤ 4*(10000*n^3) := Nat.mul_le_mul_left _ hbound
         _ = _ := by ring
theorem clipped_rich_bound {ι : Type*} [DecidableEq ι]
    (P : Finset Pt) (L : Finset ι) (a v : ι → Pt) (I : Pt → Finset ι)
    (E : Pt → Finset (ι × ι)) (n T : ℕ)
    (hN : L.card ≤ n^2) (hr : ∀ x ∈ P, 4*T ≤ (I x).card ∧ (I x).card ≤ n)
    (hE : ∀ x ∈ P, E x ⊆ I x ×ˢ I x) (hI : ∀ x ∈ P, I x ⊆ L)
    (hInc : ∀ x ∈ P, ∀ l ∈ I x, ∃ t : ℝ, a l + t • v l = x)
    (huniq : ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      l ∈ I x → l ∈ I y → l' ∈ I x → l' ∈ I y → l=l')
    (hclip : ∀ x ∈ P, ∀ U ⊆ I x, ∀ w : Pt, w ≠ 0 →
      (∀ l ∈ U, ∑ i, w i * v l i = 0) → T < U.card →
      ∀ z ∈ E x, z.1 ∉ U ∨ z.2 ∉ U) :
    ∑ x ∈ P, (E x).card ≤ ((Nat.log 2 n+1)*(Nat.log 2 (n^2)+1))*(80000*n^3) := by
  classical
  let Y := P.filter (fun x ↦ (E x).card ≠ 0)
  let B := Finset.range (Nat.log 2 n+1) ×ˢ Finset.range (Nat.log 2 (n^2)+1)
  let g (x : Pt) := (Nat.log 2 (I x).card,Nat.log 2 (E x).card)
  let V (b : ℕ×ℕ) := Y.filter (fun x ↦ g x = b)
  have hei {x} (hx : x ∈ P) : (E x).card ≤ (I x).card^2 := by
    simpa [sq] using Finset.card_le_card (hE x hx)
  have hkey : ∀ x ∈ Y, g x ∈ B := by
    intro x hx
    have hp := (Finset.mem_filter.mp hx).1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) (hr x hp).2)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) ((hei hp).trans (Nat.pow_le_pow_left (hr x hp).2 _))))⟩
  have hbin {b : ℕ×ℕ} : ∑ x ∈ V b,(E x).card ≤ 80000*n^3 := by
    by_cases hb : (V b).Nonempty; swap; simp_all
    obtain ⟨x₀,h₀⟩ := hb
    have hsub : V b ⊆ P := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
    have hbounds {x} (hx : x ∈ V b) :
        (2^b.1 ≤ (I x).card ∧ (I x).card ≤ 2*(2^b.1)) ∧
        (2^b.2 ≤ (E x).card ∧ (E x).card ≤ 2*(2^b.2)) := by
      have hepos := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hipos : (I x).card ≠ 0 := fun h ↦ hepos (by simpa [h] using hei (hsub hx))
      have hk := (Finset.mem_filter.mp hx).2
      change g x = b at hk
      rw [← hk]
      change (2 ^ Nat.log 2 (I x).card ≤ _ ∧ _ ≤ 2*2^Nat.log 2 (I x).card) ∧
        (2 ^ Nat.log 2 (E x).card ≤ _ ∧ _ ≤ 2*2^Nat.log 2 (E x).card)
      exact ⟨⟨Nat.pow_log_le_self _ hipos,by simpa [pow_succ, Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1<2) (I x).card).le⟩,
        ⟨Nat.pow_log_le_self _ hepos,by simpa [pow_succ, Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1<2) (E x).card).le⟩⟩
    have h₁ := (hbounds h₀).1
    have hr₀ := hr _ (hsub h₀)
    have hrT : 2*T ≤ 2^b.1 := by omega
    have hsingle := clipped_bin_bound (V b) L a v I E n (2^b.1) T (2^b.2)
      (by positivity) (h₁.1.trans hr₀.2) hrT hN (fun _ hx ↦ (hbounds hx).1) (fun _ hx ↦ (hbounds hx).2.1)
      (fun x hx ↦ hE x (hsub hx)) (fun x hx ↦ hI x (hsub hx)) (fun x hx ↦ hInc x (hsub hx))
      (fun l hl l' hl' x hx y hy ↦ huniq l hl l' hl' x (hsub hx) y (hsub hy))
      (fun x hx ↦ hclip x (hsub hx))
    calc
      _ ≤ ∑ _x ∈ V b, 2*(2^b.2) := Finset.sum_le_sum fun _ hx ↦ (hbounds hx).2.2
      _ = 2*((V b).card*(2^b.2)) := by simp; ring
      _ ≤ 2*(40000*n^3) := Nat.mul_le_mul_left _ hsingle
      _ = _ := by ring
  calc
    _ = ∑ x ∈ Y, (E x).card := (Finset.sum_filter_ne_zero ..).symm
    _ = ∑ b ∈ B, ∑ x ∈ V b, (E x).card := (Finset.sum_fiberwise_of_maps_to hkey _).symm
    _ ≤ ∑ _b ∈ B, 80000*n^3 := Finset.sum_le_sum fun _ _ ↦ hbin
    _ = _ := by simp [B]
end Erdos1083.RichLineBins
end
end File_RichLineBins

section File_SegmentEnergy
/-  # Energy of retained segments via line charts -/
noncomputable section
namespace Erdos1083.SegmentEnergy
open scoped Finset BigOperators
abbrev Pt := Fin 3 → ℝ
variable {X ι κ : Type*}
def On (base dir : ι → Pt) (p : Pt) (z : ι) : Prop := ∃ t : ℝ, base z + t • dir z = p
def star (L : Finset ι) (base dir : ι → Pt) (p : Pt) : Finset ι := by
  classical exact L.filter (On base dir p)
@[simp] lemma mem_star {L : Finset ι} {base dir : ι → Pt} {p z} :
    z ∈ star L base dir p ↔ z ∈ L ∧ On base dir p z := by classical simp [star]
def lowEdges (L : Finset ι) (base dir : ι → Pt) (s : ℕ) : Finset (ι × ι) := by
  classical exact L.offDiag.filter (fun z ↦ ∃ p, On base dir p z.1 ∧ On base dir p z.2 ∧
    (star L base dir p).card < s)
@[simp] lemma mem_lowEdges {L : Finset ι} {base dir : ι → Pt} {s z} :
    z ∈ lowEdges L base dir s ↔ z.1 ∈ L ∧ z.2 ∈ L ∧ z.1 ≠ z.2 ∧ ∃ p,
      On base dir p z.1 ∧ On base dir p z.2 ∧ (star L base dir p).card < s := by
  classical simp [lowEdges,and_assoc]
private theorem collisions_lower [DecidableEq κ] (S : Finset κ) (D : Finset ι) (len : ι → κ)
    (hs : ∀ z ∈ D, len z ∈ S) :
    D.card^2 ≤ S.card*((D ×ˢ D).filter fun z : ι×ι ↦ len z.1 = len z.2).card := by
  classical
  let f i := (D.filter fun x ↦ len x = i).card
  let Z := (D ×ˢ D).filter fun z ↦ len z.1 = len z.2
  have hD : D.card = ∑ i ∈ S, f i := Finset.card_eq_sum_card_fiberwise hs
  have hZ : Z.card = ∑ i ∈ S, (f i)^2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ι×ι ↦ len z.1) (s:=Z) (t:=S)
      (fun z hz ↦ hs _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)]
    apply Finset.sum_congr rfl; intro i _
    let A := D.filter (fun x ↦ len x=i)
    have hz : Z.filter (fun z ↦ len z.1=i) = A ×ˢ A := by
      ext ⟨x,y⟩; simp [Z,A]; aesop
    rw [hz,Finset.card_product,sq]
  change D.card^2 ≤ S.card*Z.card
  rw [hD,hZ]
  exact sq_sum_le_card_mul_sum_sq
theorem good_energy (P : Finset X) (D : Finset (X×X)) (hD : D ⊆ P.offDiag)
    (len : X×X → κ) (S : Finset κ) (hS : ∀ z ∈ D, len z ∈ S)
    (base dir : (X×X) → Pt) (T : ℕ)
    (hcover : ∀ u ∈ D, ∀ w ∈ D, len u=len w →
      ∃ p, On base dir p (u.1,w.1) ∧ On base dir p (u.2,w.2))
    (hstar : ∀ p, (star (P ×ˢ P) base dir p).card ≤ P.card)
    (huniq : ∀ z ∈ P ×ˢ P, ∀ z' ∈ P ×ˢ P, ∀ p q, p ≠ q →
      On base dir p z → On base dir q z → On base dir p z' → On base dir q z' → z=z')
    (hclip : ∀ p, ∀ U ⊆ star (P ×ˢ P) base dir p, ∀ w : Pt, w ≠ 0 →
      (∀ z ∈ U, ∑ i, w i * dir z i = 0) → T < U.card →
      ∀ z ∈ U, ∀ z' ∈ U, (z.1,z'.1) ∉ D) :
    D.card^2 ≤ S.card * ((lowEdges (P ×ˢ P) base dir (4*T)).card +
      ((Nat.log 2 P.card + 1)*(Nat.log 2 (P.card^2) + 1))*(80000*P.card^3)) := by
  classical
  let L := P ×ˢ P
  let I := star L base dir
  let C := (D ×ˢ D).filter (fun z ↦ len z.1 = len z.2)
  let sw := Equiv.prodProdProdComm X X X X
  let Z := C.map sw.toEmbedding
  have hZ {u : (X×X)×(X×X)} : u ∈ Z →
      (u.1.1,u.2.1) ∈ D ∧ (u.1.2,u.2.2) ∈ D ∧ len (u.1.1,u.2.1)=len (u.1.2,u.2.2) := by
    rintro hu
    obtain ⟨⟨⟨a,c⟩,b,d⟩,hc,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨hd,he⟩ := Finset.mem_filter.mp hc
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hd
    exact ⟨ha,hb,he⟩
  have hh (u) (hu : u ∈ Z) := hcover _ (hZ hu).1 _ (hZ hu).2.1 (hZ hu).2.2
  choose! point hits using hh
  let G := Z.image point
  let H := G.filter (fun p ↦ 4*T ≤ (I p).card)
  let E (p : Pt) := Z.filter (fun z ↦ point z = p)
  have hmeta {z} (hz : z ∈ Z) : z.1 ∈ L ∧ z.2 ∈ L ∧ z.1 ≠ z.2 := by
    obtain ⟨ha,hc,hne⟩ := Finset.mem_offDiag.mp (hD (hZ hz).1)
    obtain ⟨hb,hd,-⟩ := Finset.mem_offDiag.mp (hD (hZ hz).2.1)
    exact ⟨Finset.mem_product.mpr ⟨ha,hb⟩,Finset.mem_product.mpr ⟨hc,hd⟩,fun he ↦ hne (congrArg (a₁:=z.1) (a₂:=z.2) (fun x : X×X ↦ x.1) he)⟩
  have hpair {p z} (hz : z ∈ E p) : z.1 ∈ I p ∧ z.2 ∈ I p := by
    obtain ⟨hu,hpt⟩ := Finset.mem_filter.mp hz
    subst p
    exact ⟨mem_star.mpr ⟨(hmeta hu).1,(hits z hu).1⟩,mem_star.mpr ⟨(hmeta hu).2.1,(hits z hu).2⟩⟩
  have hH := RichLineBins.clipped_rich_bound H L base dir I E P.card T (by simp [L,sq])
    (fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2,hstar p⟩)
    (fun _ _ _ h ↦ Finset.mem_product.mpr (hpair h)) (fun _ _ _ h ↦ (mem_star.mp h).1)
    (fun _ _ _ h ↦ (mem_star.mp h).2)
    (fun l hl l' hl' p _ q _ hne h1 h2 h3 h4 ↦ huniq l hl l' hl' p q hne
      (mem_star.mp h1).2 (mem_star.mp h2).2 (mem_star.mp h3).2 (mem_star.mp h4).2)
    (fun p _ U hu w hw hv hU z hz ↦ not_and_or.mp (fun he ↦
      hclip p U hu w hw hv hU z.1 he.1 z.2 he.2 (hZ (Finset.mem_filter.mp hz).1).1))
  let Low := Z.filter (fun u ↦ ¬(4*T ≤ (I (point u)).card))
  have hLow : Low ⊆ lowEdges L base dir (4*T) := by
    intro u hu
    obtain ⟨hZ,hlo⟩ := Finset.mem_filter.mp hu
    exact mem_lowEdges.mpr ⟨(hmeta hZ).1,(hmeta hZ).2.1,(hmeta hZ).2.2,
      point u,(hits u hZ).1,(hits u hZ).2,lt_of_not_ge hlo⟩
  have heq : ∑ p ∈ H, (E p).card = (Z.filter (fun u ↦ 4*T ≤ (I (point u)).card)).card := by
    rw [show (∑ p ∈ H, (E p).card) = (Z.filter (fun u ↦ point u ∈ H)).card from Finset.sum_card_fiberwise_eq_card_filter ..]
    congr 1
    apply Finset.filter_congr
    intro z hz
    exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem point hz,h⟩⟩
  have hcover' : Z.card = Low.card + ∑ p ∈ H, (E p).card := by
    rw [heq, add_comm]; exact (Finset.card_filter_add_card_filter_not _).symm
  have hlower : D.card^2 ≤ S.card*Z.card := by
    simpa only [Z,Finset.card_map,C] using collisions_lower S D len hS
  rw [hcover'] at hlower
  exact hlower.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Finset.card_le_card hLow) hH))
theorem many_good_or_small (n s d bad M : ℕ) (hpart : n*n = n + d + bad)
    (hm : M ≤ 2*(s+1))
    (hb : (bad : ℝ) ≤ 3000000*(n:ℝ)^2/100000000 + 4*n*M) :
    n ≤ 32*(s+1) ∨ n^2 ≤ 2*d := by
  by_cases hs : n ≤ 32*(s+1)
  · exact Or.inl hs
  apply Or.inr
  have hn : (32:ℝ)*((s:ℝ)+1) < n := by exact_mod_cast lt_of_not_ge hs
  have hpart' : (n:ℝ)*(n:ℝ) = (n:ℝ) + d + bad := by exact_mod_cast hpart
  have hm' : (M:ℝ) ≤ 2*((s:ℝ)+1) := by exact_mod_cast hm
  have hs0 : (0:ℝ) ≤ s := by positivity
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hn1 : (32:ℝ) ≤ n := by linarith
  exact_mod_cast (show (n:ℝ)^2 ≤ 2*(d:ℝ) by
    nlinarith only [hb,hpart',mul_nonneg hn0 (sub_nonneg.mpr hm'),
      mul_nonneg hn0 (sub_nonneg.mpr hn.le),mul_nonneg hn0 (sub_nonneg.mpr hn1)])
theorem many_good_or_small_finset [DecidableEq X] (P : Finset X) (B : Finset (X×X)) (hB : B ⊆ P.offDiag)
    (s M : ℕ) (hm : M ≤ 2*(s+1))
    (hb : (B.card : ℝ) ≤ 3000000*(P.card:ℝ)^2/100000000 + 4*P.card*M) :
    P.card ≤ 32*(s+1) ∨ P.card^2 ≤ 2*(P.offDiag \ B).card := by
  classical
  apply many_good_or_small _ _ _ _ M _ hm hb
  have h := Finset.card_sdiff_add_card_eq_card hB
  rw [Finset.offDiag_card] at h
  have hnn : P.card ≤ P.card * P.card := by
    cases h : P.card with | zero => simp | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega
theorem palette_linear_log (n s d low K : ℕ) (hgood : n^2 ≤ 2*d)
    (hlow : low ≤ K*n^3)
    (henergy : d^2 ≤ s*(low + ((Nat.log 2 n+1)*(Nat.log 2 (n^2)+1))*(80000*n^3))) :
    n ≤ 4*s*(K+80000*((Nat.log 2 n+1)*(Nat.log 2 (n^2)+1))) := by
  by_cases hn : n=0
  · simp [hn]
  let H := (Nat.log 2 n+1)*(Nat.log 2 (n^2)+1)
  change n ≤ 4*s*(K+80000*H)
  apply Nat.le_of_mul_le_mul_right (c:=n^3) _ (pow_pos (Nat.pos_of_ne_zero hn) _)
  calc
    n*n^3 = (n^2)*(n^2) := by ring
    _ ≤ (2*d)*(2*d) := Nat.mul_le_mul hgood hgood
    _ = 4*(d^2) := by ring
    _ ≤ 4*(s*(low+H*(80000*n^3))) := Nat.mul_le_mul_left _ henergy
    _ ≤ 4*(s*(K*n^3+H*(80000*n^3))) := by gcongr
    _ = _ := by ring
theorem uniform_palette (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n s : ℕ, (n ≤ 32*(s+1) ∨
      n ≤ 4*s*(K+80000*((Nat.log 2 n+1)*(Nat.log 2 (n^2)+1)))) →
      (n:ℝ) ≤ C*((s:ℝ)+1)^(1+ε) := by
  let θ := ε/(1+ε)
  have hθ : 0 < θ := div_pos hε (by linarith)
  let a := θ/2
  have ha : 0<a := half_pos hθ
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (a*Real.log 2)⁻¹
  have hA : 0 < A := inv_pos.mpr (mul_pos ha h2)
  let c := (K:ℝ)+80000*((A+1)*(2*A+1))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨max 32 ((4*c)^(1+ε)),le_trans (by norm_num) (le_max_left ..),?_⟩
  intro n s H
  set y : ℝ := s+1
  have hy : 1 ≤ y := by dsimp only [y]; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have he : 0 < 1+ε := by linarith
  have hyPow : 0 ≤ y^(1+ε) := Real.rpow_nonneg (by linarith) _
  rcases H with H | H
  · have h : (n:ℝ) ≤ 32*y := by dsimp only [y]; exact_mod_cast H
    refine h.trans <| mul_le_mul (le_max_left ..) ?_ (by linarith) (le_trans (by norm_num) (le_max_left ..))
    simpa using (Real.rpow_le_rpow_of_exponent_le hy (by linarith : (1:ℝ) ≤ 1+ε))
  by_cases hn : n=0
  · rw [hn,Nat.cast_zero]; exact mul_nonneg (le_trans (by norm_num) (le_max_left ..)) hyPow
  have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let X := (n:ℝ)^a
  have hX : 1 ≤ X := Real.one_le_rpow hn1 ha.le
  have hlog : Real.logb 2 n ≤ A*X := by
    unfold Real.logb
    calc _ ≤ ((n:ℝ)^a/a)/Real.log 2 := by gcongr; exact Real.log_le_rpow_div hn0.le ha
         _ = _ := by dsimp [A,X]; ring
  have l₁ : (Nat.log 2 n : ℝ) ≤ A*X :=
    (by simpa using Real.natLog_le_logb n 2 : (Nat.log 2 n:ℝ) ≤ Real.logb 2 n).trans hlog
  have l₂ : (Nat.log 2 (n^2) : ℝ) ≤ 2*A*X := by
    have h := Real.natLog_le_logb (n^2) 2
    push_cast at h
    rw [Real.logb_pow] at h
    norm_num at h
    linarith
  have hl₁ : (Nat.log 2 n:ℝ)+1 ≤ (A+1)*X := by linarith
  have hl₂ : (Nat.log 2 (n^2):ℝ)+1 ≤ (2*A+1)*X := by linarith
  have hl := mul_le_mul hl₁ hl₂ (by positivity) (by positivity)
  have hxx : X*X=(n:ℝ)^θ := by
    change (n:ℝ)^a*(n:ℝ)^a=(n:ℝ)^θ
    rw [← Real.rpow_add hn0]
    congr 1; dsimp [a]; ring
  have hnθ : 1 ≤ (n:ℝ)^θ := Real.one_le_rpow hn1 hθ.le
  have habs : (K:ℝ)+80000*(((Nat.log 2 n:ℝ)+1)*((Nat.log 2 (n^2):ℝ)+1)) ≤ c*(n:ℝ)^θ := by
    calc _ ≤ (K:ℝ)*(n:ℝ)^θ+80000*(((A+1)*X)*((2*A+1)*X)) := by gcongr; exact le_mul_of_one_le_right (by positivity) hnθ
         _ = _ := by rw [← hxx]; dsimp [c]; ring
  have H' : (n:ℝ) ≤ 4*(s:ℝ)*((K:ℝ)+80000*(((Nat.log 2 n:ℝ)+1)*((Nat.log 2 (n^2):ℝ)+1))) := by exact_mod_cast H
  have hprod : (n:ℝ)^(1-θ)*(n:ℝ)^θ ≤ (4*c*y)*(n:ℝ)^θ := by
    calc _ = (n:ℝ) := by rw [← Real.rpow_add hn0]; ring_nf; simp
         _ ≤ _ := H'.trans (mul_le_mul_of_nonneg_left habs (by positivity))
         _ ≤ _ := by dsimp [y]; nlinarith [Real.rpow_nonneg hn0.le θ, mul_nonneg hc (Real.rpow_nonneg hn0.le θ)]
  have hsub := le_of_mul_le_mul_right hprod (Real.rpow_pos_of_pos hn0 θ)
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) hsub he.le
  rw [← Real.rpow_mul hn0.le, show (1-θ)*(1+ε)=1 by dsimp [θ]; field_simp; ring, Real.rpow_one,
      Real.mul_rpow (mul_nonneg (by norm_num) hc) (by linarith)] at hfinal
  exact hfinal.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hyPow)
theorem cap_of_counts (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n s d bad M low : ℕ,
    n*n = n+d+bad → M ≤ 2*(s+1) →
    (bad:ℝ) ≤ 3000000*(n:ℝ)^2/100000000 + 4*n*M →
    low ≤ K*n^3 → d^2 ≤ s*(low + ((Nat.log 2 n+1)*(Nat.log 2 (n^2)+1))*(80000*n^3)) →
    (n:ℝ) ≤ C*((s:ℝ)+1)^(1+ε) := by
  obtain ⟨C,hC,H⟩ := uniform_palette K hε
  refine ⟨C,hC,?_⟩
  intro n s d bad M low hp hm hb hl he
  apply H
  exact (many_good_or_small n s d bad M hp hm hb).imp_right
    (fun h ↦ palette_linear_log n s d low K h hl he)
end Erdos1083.SegmentEnergy
end
end File_SegmentEnergy

section File_PhysicalRows
/-  Dense directed rows after physical carrier, bad-pin and bad-axis removal. -/
namespace Erdos1083.PhysicalRows
open Finset
open scoped RealInnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
variable {X : Type*}
def row (P : Finset X) (S : Finset (X×X)) (p : X) : Finset X := P.filter (fun x => (p,x) ∈ S)
def kept (P G : Finset X) (discard : Finset (X×X)) (exclude : X → Finset X) :=
  P.offDiag.filter fun e => e.1 ∈ G ∧ e ∉ discard ∧ e.2 ∉ exclude e.1
lemma mem_kept {P G : Finset X} {discard : Finset (X×X)} {exclude : X → Finset X} {p x : X} :
    (p,x) ∈ kept P G discard exclude ↔
    (p ∈ P ∧ x ∈ P ∧ p≠x) ∧ p ∈ G ∧ (p,x) ∉ discard ∧ x ∉ exclude p := by
  simp only [kept, mem_filter, mem_offDiag]
theorem kept_subset (P G : Finset X) (D : Finset (X×X)) (B : X → Finset X) : kept P G D B ⊆ P.offDiag :=
  filter_subset ..
theorem row_avoids (P G : Finset X) (D : Finset (X×X)) (B : X → Finset X) (p : X) :
    ∀ x ∈ row P (kept P G D B) p, x ∉ B p :=
  fun _ hx => (mem_kept.mp (mem_filter.mp hx).2).2.2.2
def fiber {A : Type*} (P : Finset X) (S : Finset (X×X)) (p : X) (f : X → A) (a : A) : ℕ :=
  ((row P S p).filter (fun x => f x=a)).card
theorem rectangle_le (P G : Finset X) (discard : Finset (X×X)) (exclude : X → Finset X) (hG : G ⊆ P) :
    G.card * P.card ≤ (kept P G discard exclude).card + discard.card + P.card + ∑ p ∈ G,(exclude p).card := by
  classical
  let B := G.biUnion (fun p => (exclude p).image (Prod.mk p))
  have hB : B.card ≤ ∑ p ∈ G,(exclude p).card := card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  have hcov : G ×ˢ P ⊆ ((kept P G discard exclude ∪ discard) ∪ P.diag) ∪ B := by
    intro ⟨p,x⟩ hpx
    obtain ⟨hp,hx⟩ := mem_product.mp hpx
    by_cases he : x ∈ exclude p
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ he⟩)
    apply mem_union_left
    by_cases hdiag : p = x
    · exact mem_union_right _ (mem_diag.mpr ⟨hG hp,hdiag⟩)
    apply mem_union_left
    by_cases hd : (p,x) ∈ discard
    · exact mem_union_right _ hd
    exact mem_union_left _ (mem_kept.mpr ⟨⟨hG hp,hx,hdiag⟩,hp,hd,he⟩)
  have hc := card_le_card hcov
  rw [card_product] at hc
  refine hc.trans ((card_union_le ..).trans (Nat.add_le_add ?_ hB))
  exact (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (by rw [diag_card]))
theorem dense_of_budget (P G : Finset X) (discard : Finset (X×X)) (exclude : X → Finset X) (hG : G ⊆ P)
    {s t : ℕ} (hGbig : P.card ≤ 2*G.card) (ht : 100000000 ≤ t) (hn : 256*(s+1) ≤ P.card)
    (hd : (discard.card:ℝ) ≤ 3000000*(P.card:ℝ)^2/t+4*P.card*(2*(s:ℝ)+1))
    (hr : ∀ p ∈ G, (exclude p).card*8 ≤ P.card) : P.card^2 ≤ 4*(kept P G discard exclude).card := by
  have h := rectangle_le P G discard exclude hG
  have hsize := card_le_card hG
  have hrow : (∑p ∈ G,(exclude p).card)*8 ≤ G.card*P.card := by
    rw [sum_mul]
    simpa using sum_le_sum hr
  have hh : (G.card:ℝ)*P.card ≤ (kept P G discard exclude).card+discard.card+P.card+∑p ∈ G,((exclude p).card:ℝ) := by exact_mod_cast h
  have hs : 256*((s:ℝ)+1) ≤ P.card := by exact_mod_cast hn
  have hrows : (∑p ∈ G,((exclude p).card:ℝ))*8 ≤ (G.card:ℝ)*P.card := by exact_mod_cast hrow
  have hpin : (P.card:ℝ) ≤ 2*G.card := by exact_mod_cast hGbig
  have hGle : (G.card:ℝ) ≤ P.card := by exact_mod_cast hsize
  have ht' : (100000000:ℝ) ≤ t := by exact_mod_cast ht
  have hsep : 3000000*(P.card:ℝ)^2/t ≤ (P.card:ℝ)^2/32 := by
    apply (div_le_iff₀ (by linarith : (0:ℝ)<t)).mpr
    nlinarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg (P.card:ℝ))]
  have hS : (0:ℝ) ≤ s := by positivity
  have ha := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) P.card)
  have hb := mul_le_mul_of_nonneg_right hpin (Nat.cast_nonneg (α:=ℝ) P.card)
  have hc := mul_le_mul_of_nonneg_right hGle (Nat.cast_nonneg (α:=ℝ) P.card)
  have hsn : (0:ℝ) ≤ s*(P.card:ℝ) := by positivity
  exact_mod_cast (show (P.card:ℝ)^2 ≤ 4*(kept P G discard exclude).card by nlinarith)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def unitVec (v : E) : E := ‖v‖⁻¹ • v
theorem smul_unitVec (v : E) : ‖v‖ • unitVec v = v := by
  by_cases hv : v=0
  · simp [hv,unitVec]
  · rw [unitVec,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
private lemma scaled_of_same_unit {v w : E} (h : unitVec v = unitVec w) : ∃ t : ℝ, v = t • w := by
  refine ⟨‖v‖*‖w‖⁻¹,?_⟩
  rw [mul_smul]
  change v = ‖v‖ • unitVec w
  rw [←h, smul_unitVec]
private lemma affine_line_of_same_unit {p x y : E} (h : unitVec (y-p) = unitVec (x-p)) :
    y ∈ affineSpan ℝ ({p,x}:Set E) := by
  obtain ⟨t,ht⟩ := scaled_of_same_unit h
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  exact ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ←ht,sub_add_cancel]⟩
theorem affine_fibers (P G : Finset E) (exclude : E → Finset E) (t : ℕ) (p u : E) :
    fiber P (kept P G (RichLinePrune.discarded P t) exclude) p (fun x => unitVec (x-p)) u ≤ t := by
  let S := kept P G (RichLinePrune.discarded P t) exclude
  let F := (row P S p).filter (fun x => unitVec (x-p)=u)
  change F.card ≤ t
  by_cases hF : F.Nonempty
  · obtain ⟨x,hx⟩ := hF
    have hx' := mem_filter.mp hx
    have hpx : (p,x) ∈ S := (mem_filter.mp hx'.1).2
    have hk := mem_filter.mp hpx
    have ht : ¬ t ≤ (P.filter (· ∈ affineSpan ℝ ({p,x}:Set E))).card := fun hc => hk.2.2.1
      (mem_filter.mpr ⟨hk.1,hc⟩)
    exact (card_le_card (show F ⊆ P.filter (· ∈ affineSpan ℝ ({p,x}:Set E)) from fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,
        affine_line_of_same_unit ((mem_filter.mp hy).2.trans hx'.2.symm)⟩)).trans (Nat.le_of_lt (not_le.mp ht))
  · simp [not_nonempty_iff_eq_empty.mp hF]
theorem affine_dense (P G : Finset E) (exclude : E → Finset E) {t : ℕ} (hG : G ⊆ P)
    (hGbig : P.card ≤ 2*G.card) (ht : 100000000 ≤ t) (hn : 256*(distinctDistances P+1) ≤ P.card)
    (hr : ∀ p ∈ G, (exclude p).card*8 ≤ P.card) :
    P.card^2 ≤ 4*(kept P G (RichLinePrune.discarded P t) exclude).card :=
  dense_of_budget P G _ exclude hG hGbig ht hn
    (PalettePrune.affine_discarded_bound PlanarST.partition2D _ (by omega)) hr
section Sphere
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
def tangentDir (p x : F) := unitVec (x-⟪p,x⟫ • p)
private lemma great_line_of_same_unit {p x y : F} (h : tangentDir p y = tangentDir p x) :
    y ∈ Submodule.span ℝ ({p,x}:Set F) := by
  obtain ⟨t,ht⟩ := scaled_of_same_unit h
  apply Submodule.mem_span_pair.mpr
  refine ⟨⟪p,y⟫ - t*⟪p,x⟫, t,?_⟩
  have hh : y = t • (x-⟪p,x⟫ • p) + ⟪p,y⟫ • p := sub_eq_iff_eq_add.mp ht
  calc _ = t • (x-⟪p,x⟫ • p) + ⟪p,y⟫ • p := by module
       _ = _ := hh.symm
theorem spherical_fibers (P G : Finset F) (exclude : F → Finset F) (t : ℕ) (p u : F) :
    fiber P (kept P G (ProjectivePrune.prDiscarded P t) exclude) p (tangentDir p) u ≤ t := by
  let S := kept P G (ProjectivePrune.prDiscarded P t) exclude
  let F' := (row P S p).filter (fun x => tangentDir p x=u)
  change F'.card ≤ t
  by_cases hF : F'.Nonempty
  · obtain ⟨x,hx⟩ := hF
    have hx' := mem_filter.mp hx
    have hpx : (p,x) ∈ S := (mem_filter.mp hx'.1).2
    have hk := mem_filter.mp hpx
    have ht : ¬ t ≤ (P.filter (· ∈ Submodule.span ℝ ({p,x}:Set F))).card := fun hc => hk.2.2.1
      (mem_filter.mpr ⟨hk.1,hc⟩)
    exact (card_le_card (show F' ⊆ P.filter (· ∈ Submodule.span ℝ ({p,x}:Set F)) from fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,
        great_line_of_same_unit ((mem_filter.mp hy).2.trans hx'.2.symm)⟩)).trans (Nat.le_of_lt (not_le.mp ht))
  · simp [not_nonempty_iff_eq_empty.mp hF]
theorem spherical_dense (P G : Finset F) (hunit : ∀ x ∈ P, ‖x‖ = 1)
    (hanti : ∀ x ∈ P, -x ∉ P) (exclude : F → Finset F) {t : ℕ} (hG : G ⊆ P)
    (hGbig : P.card ≤ 2*G.card) (ht : 100000000 ≤ t) (hn : 256*(distinctDistances P+1) ≤ P.card)
    (hr : ∀ p ∈ G, (exclude p).card*8 ≤ P.card) :
    P.card^2 ≤ 4*(kept P G (ProjectivePrune.prDiscarded P t) exclude).card :=
  dense_of_budget P G _ exclude hG hGbig ht hn
    (PalettePrune.projective_discarded_bound PlanarST.partition2D _ hunit hanti (by omega)) hr
end Sphere
end
end Erdos1083.PhysicalRows
end File_PhysicalRows

