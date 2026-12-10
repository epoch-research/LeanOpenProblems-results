import FormalConjecturesUtil

/-!
# Finite ham-sandwich wrappers and strict sign-cell partitions of the plane

The only ham-sandwich input is the proposition `Erdos104.Ham.Partition.OddGeneric`.
Rows are indexed by *labels*, not by distinct vectors. Zeros are not counted on either side.

* `bisect_families_euclidean` and `bisect_indexed` give Euclidean unit normals for
  arbitrary finite families, including empty ones. `bisect_families` uses the Pi norm.
* `polynomial_partition_depth` gives one bounded-degree polynomial per binary split.
* `polynomial_partition H A k` produces `P : Fin t → Polynomial ℝ[X]` and a certificate
  `h : IsPartition A k P`. Put `F := compound P`. Use `h.nonzero`, `h.small b`,
  and `h.degree.mv_totalDegree` (or `h.degree.outer` and `h.degree.coeff`).
* `off_zero_iff`, `leftover_iff`, and `card_partition` give disjoint exhaustive
  accounting. No connectedness or bound on the zero-set population is required.
-/

namespace Erdos104.Ham.Partition

noncomputable section
open scoped Classical Topology
open Finset Filter Polynomial

universe u

abbrev Vec (d : ℕ) := Fin d → ℝ

def GeneralPosition {α : Type*} {d : ℕ} (V : α → Vec d) : Prop :=
  ∀ h : Fin d → α, Function.Injective h → LinearIndependent ℝ (fun j => V (h j))

def fiber {n : ℕ} {α : Type*} [Fintype α] (col : α → Fin n) (i : Fin n) : Finset α :=
  univ.filter fun a => col a = i

/-- Explicit generic parity input at a fixed number of colors. -/
def OddGeneric (n : ℕ) : Prop :=
  ∀ (α : Type u) [Fintype α] [Nonempty α] (col : α → Fin n),
    (∀ i, Odd (fiber col i).card) → ∀ V : α → Vec (n + 1), GeneralPosition V →
    ∃ θ : Vec (n + 1), θ ≠ 0 ∧ ∀ i,
      2 * ((fiber col i).filter (fun a => 0 < θ ⬝ᵥ V a)).card ≤ (fiber col i).card ∧
      2 * ((fiber col i).filter (fun a => θ ⬝ᵥ V a < 0)).card ≤ (fiber col i).card

/-- A weak bisection: zero values are unconstrained. This makes the condition closed. -/
def Bisects {ι α : Type*} (S : ι → Finset α) (f : α → ℝ) : Prop :=
  ∀ i, ((S i).filter (fun a => 0 < f a)).card ≤ (S i).card / 2 ∧
       ((S i).filter (fun a => f a < 0)).card ≤ (S i).card / 2

/-- A single polynomial interpolation in the configuration space, with a Vandermonde
endpoint, is in general position except at finitely many interpolation parameters. -/
theorem dense_generalPosition (α : Type*) [Fintype α] (d : ℕ) :
    Dense {V : α → Vec d | GeneralPosition V} := by
  classical
  let z (a : α) : ℝ := ((Fintype.equivFin α a).val : ℝ)
  have hz : Function.Injective z :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin α).injective)
  intro V
  let W (t : ℝ) (a : α) (j : Fin d) := (1-t) * V a j + t * (z a)^j.val
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hW0 : W 0 = V := by ext; simp [W]
  refine mem_closure_of_tendsto (b := 𝓝[≠] (0 : ℝ)) (f := W)
    (hW0 ▸ hW.continuousAt.continuousWithinAt.tendsto) ?_
  suffices H : ∀ᶠ t : ℝ in cofinite, ∀ e : Fin d ↪ α,
      (Matrix.of fun i j => W t (e i) j).det ≠ 0 by
    filter_upwards [H.filter_mono (nhdsNE_le_cofinite 0)] with t ht
    intro h hh
    exact Matrix.linearIndependent_rows_of_det_ne_zero (ht ⟨h, hh⟩)
  apply Filter.eventually_all.mpr
  intro e
  let M : Matrix (Fin d) (Fin d) ℝ[X] := Matrix.of fun i j =>
    (1-X) * C (V (e i) j) + X * C ((z (e i))^j.val)
  have hEval (t : ℝ) : M.det.eval t = (Matrix.of fun i j => W t (e i) j).det := by
    change evalRingHom t M.det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, M, W]
  have hM : M.det ≠ 0 := by
    intro h
    have hx := hEval 1
    rw [h, eval_zero] at hx
    apply Matrix.det_vandermonde_ne_zero_iff.mpr (hz.comp e.injective)
    convert hx.symm using 2
    ext i j; simp [W, Matrix.vandermonde_apply]
  filter_upwards [(finite_setOfPred_isRoot hM).compl_mem_cofinite] with t ht
  rw [← hEval]
  exact ht

/-- At a limit point, all of its strict inequalities still hold in a neighborhood.
Hence an upper bound on the strict count passes to the limit. -/
private theorem isClosed_count {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (g : X → α → ℝ) (hg : ∀ a, Continuous (fun x => g x a)) (m : ℕ) :
    IsClosed {x | (s.filter fun a => 0 < g x a).card ≤ m} := by
  classical
  apply isClosed_iff_frequently.mpr
  intro x hx
  let t := s.filter fun a => 0 < g x a
  have H : ∀ᶠ y in 𝓝 x, ∀ a ∈ t, 0 < g y a := by
    apply (Filter.eventually_all_finset t).mpr
    exact fun a ha => continuousAt_const.eventually_lt (hg a).continuousAt (mem_filter.mp ha).2
  obtain ⟨y, hy, hxy⟩ := (hx.and_eventually H).exists
  exact (card_le_card (t := s.filter (fun a => 0 < g y a))
    (fun a (ha : a ∈ t) => mem_filter.mpr ⟨(mem_filter.mp ha).1, hxy a ha⟩)).trans hy

/-- Existence of a unit normal bisecting fixed finite sets is closed in the family
of vectors. The projection is closed because the second coordinate is compact. -/
theorem isClosed_unit_bisection {ι α : Type*} {d : ℕ} (S : ι → Finset α) :
    IsClosed {V : α → Vec d | ∃ θ : Vec d, ‖θ‖ = 1 ∧ Bisects S (fun a => θ ⬝ᵥ V a)} := by
  classical
  let U := Metric.sphere (0 : Vec d) 1
  let F (p : (α → Vec d) × U) (a : α) := (p.2 : Vec d) ⬝ᵥ p.1 a
  have hc (a : α) : Continuous (fun p => F p a) := by
    unfold F dotProduct
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_apply i).comp ((continuous_apply a).comp continuous_fst))
  have hb : IsClosed {p | Bisects S (F p)} := by
    simp only [Bisects, Set.ofPred_forall, Set.ofPred_and]
    apply isClosed_iInter; intro i
    refine (isClosed_count _ _ hc _).inter ?_
    simpa using (isClosed_count (S i) (fun p a => -F p a) (fun a => (hc a).neg) ((S i).card / 2))
  have h := isClosedMap_fst_of_compactSpace _ hb
  convert h using 1
  ext V
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨(V, ⟨c, by simpa [U, Metric.mem_sphere] using hc⟩), h, rfl⟩
  · rintro ⟨⟨w,c⟩,h,rfl⟩
    exact ⟨c, by simp [U], h⟩

private theorem bisects_pos_smul {ι α : Type*} {d : ℕ} (S : ι → Finset α)
    (V : α → Vec d) {c : Vec d} (h : Bisects S (fun a => c ⬝ᵥ V a)) {r : ℝ} (hr : 0 < r) :
    Bisects S (fun a => (r • c) ⬝ᵥ V a) := by
  simpa only [Bisects, smul_dotProduct, smul_pos_iff_of_pos_left hr,
    smul_neg_iff_of_pos_left hr] using h

/-- General-position-to-degenerate transfer, with a normalized output. -/
theorem bisect_of_general {ι α : Type*} [Fintype α] {d : ℕ} (S : ι → Finset α)
    (H : ∀ W : α → Vec d, GeneralPosition W → ∃ c : Vec d,
      c ≠ 0 ∧ Bisects S (fun a => c ⬝ᵥ W a)) (V : α → Vec d) :
    ∃ c : Vec d, ‖c‖ = 1 ∧ Bisects S (fun a => c ⬝ᵥ V a) := by
  apply (isClosed_unit_bisection S).closure_subset_iff.mpr _ (dense_generalPosition α d V)
  intro W hW
  obtain ⟨c, hn, hc⟩ := H W hW
  exact ⟨(‖c‖⁻¹ : ℝ) • c, norm_smul_inv_norm (𝕜 := ℝ) hn,
    bisects_pos_smul S W hc (inv_pos.mpr (norm_pos_iff.mpr hn))⟩

/-- Two labeled copies of each original point and one extra label in each color.
The extra vector is set to zero in the *limit* configuration. -/
private abbrev Pads {n : ℕ} {α : Type*} (S : Fin n → Finset α) :=
  (i : Fin n) × Option (Bool × ↥(S i))

private theorem card_pad_fiber {n : ℕ} {α : Type*} (S : Fin n → Finset α) (i : Fin n) :
    (fiber (Sigma.fst : Pads S → Fin n) i).card = 2 * (S i).card + 1 := by
  classical
  have E : fiber (Sigma.fst : Pads S → Fin n) i = univ.map (Function.Embedding.sigmaMk i) := by
    ext ⟨j,p⟩
    constructor
    · intro hp
      have hj : j = i := (mem_filter.mp hp).2
      subst j
      exact mem_map.mpr ⟨p, mem_univ _, rfl⟩
    · intro hp
      obtain ⟨q, _, he⟩ := mem_map.mp hp
      exact mem_filter.mpr ⟨mem_univ _, (congrArg Sigma.fst he).symm⟩
  simp [E]

private theorem card_pad_lower {n : ℕ} {α : Type*} (S : Fin n → Finset α) (i : Fin n)
    (P : α → Prop) (Q : Pads S → Prop)
    (h : ∀ b (a : S i), P a → Q ⟨i, some (b,a)⟩) :
    2 * ((S i).filter P).card ≤ ((fiber (Sigma.fst : Pads S → Fin n) i).filter Q).card := by
  classical
  let e (p : Bool × ↥((S i).filter P)) : ↥((fiber (Sigma.fst : Pads S → Fin n) i).filter Q) :=
    let a : S i := ⟨p.2.val, (mem_filter.mp p.2.property).1⟩
    ⟨⟨i, some (p.1, a)⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩,
                             h p.1 a (mem_filter.mp p.2.property).2⟩⟩
  have he : Function.Injective e := by
    intro p q hpq
    have E := Option.some.inj (sigma_mk_injective (β := fun j => Option (Bool × ↥(S j))) (i := i)
      (congrArg Subtype.val hpq))
    exact Prod.ext (congrArg (fun x : Bool × ↥(S i) => x.1) E)
      (Subtype.ext (congrArg (fun t => (t.2 : α)) E))
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] using
    Fintype.card_le_of_injective e he

/-- Arbitrary finite sets of labels, possibly overlapping, possibly empty; no
finiteness requirement on the ambient label type `α`. Repeated vectors are allowed.
The norm here is Lean's usual (sup) norm on `Fin (n+1) → ℝ`. -/
theorem bisect_families {n : ℕ} (H : OddGeneric.{u} n) {α : Type u}
    (S : Fin n → Finset α) (V : α → Vec (n + 1)) :
    ∃ θ : Vec (n + 1), ‖θ‖ = 1 ∧ Bisects S (fun a => θ ⬝ᵥ V a) := by
  classical
  rcases n with _ | n
  · exact ⟨1, norm_one, fun i => i.elim0⟩
  let col : Pads S → Fin (n+1) := Sigma.fst
  let : Nonempty (Pads S) := ⟨⟨0, none⟩⟩
  let W (p : Pads S) : Vec (n + 1 + 1) := p.2.elim 0 (fun v => V v.2)
  have hcard (i) : (fiber col i).card = 2 * (S i).card + 1 := card_pad_fiber S i
  have hodd (i) : Odd (fiber col i).card := ⟨(S i).card, hcard i⟩
  obtain ⟨θ, hθ, hB⟩ := bisect_of_general (fiber col) (fun W' hW' => by
    obtain ⟨c,hc,h⟩ := H (Pads S) col hodd W' hW'
    refine ⟨c,hc,fun i => ?_⟩
    exact ⟨(Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [mul_comm] using (h i).1),
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [mul_comm] using (h i).2)⟩) W
  refine ⟨θ, hθ, fun i => ?_⟩
  have hp := card_pad_lower S i (fun a => 0 < θ ⬝ᵥ V a) (fun a => 0 < θ ⬝ᵥ W a)
    (fun _ _ h => h)
  have hm := card_pad_lower S i (fun a => θ ⬝ᵥ V a < 0) (fun a => θ ⬝ᵥ W a < 0)
    (fun _ _ h => h)
  obtain ⟨h₁,h₂⟩ := hB i
  rw [hcard] at h₁ h₂
  change 2 * _ ≤ ((fiber col i).filter _).card at hp hm
  simp only at h₁ h₂ ⊢
  constructor <;> omega

/-- Euclidean unit-normal formulation on the same coordinate type. -/
theorem bisect_families_euclidean {n : ℕ} (H : OddGeneric.{u} n) {α : Type u}
    (S : Fin n → Finset α) (V : α → Vec (n + 1)) :
    ∃ θ : Vec (n + 1), (∑ j, θ j ^ 2) = 1 ∧ Bisects S (fun a => θ ⬝ᵥ V a) := by
  classical
  obtain ⟨c, hnorm, hB⟩ := bisect_families H S V
  have hn : c ≠ 0 := by intro hc; simp [hc] at hnorm
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by contrapose! hn; exact funext hn
  let s := ∑ i, c i ^ 2
  have hs : 0 < s := Finset.sum_pos' (fun i _ => sq_nonneg (c i))
    ⟨j, mem_univ j, sq_pos_of_ne_zero hj⟩
  let r := (Real.sqrt s)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  refine ⟨r • c, ?_, bisects_pos_smul S V hB hr⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  change (Real.sqrt s)⁻¹ ^ 2 * s = 1
  rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']

/-- List form: each color has its own finite (possibly empty) index type and its own
vector map. In particular this counts repetitions with their multiplicities. -/
theorem bisect_indexed {n : ℕ} (H : OddGeneric.{u} n) (I : Fin n → Type u)
    [∀ i, Fintype (I i)] (V : (i : Fin n) → I i → Vec (n+1)) :
    ∃ θ : Vec (n+1), (∑ j, θ j^2) = 1 ∧ ∀ i,
      (univ.filter (fun a : I i => 0 < θ ⬝ᵥ V i a)).card ≤ Fintype.card (I i) / 2 ∧
      (univ.filter (fun a : I i => θ ⬝ᵥ V i a < 0)).card ≤ Fintype.card (I i) / 2 := by
  let S (i : Fin n) := univ.map (Function.Embedding.sigmaMk (β := I) i)
  let W (a : (i : Fin n) × I i) := V a.1 a.2
  obtain ⟨θ,hu,h⟩ := bisect_families_euclidean H S W
  refine ⟨θ,hu,fun i => ?_⟩
  have he (j) (a : I j) : W (Function.Embedding.sigmaMk (β := I) j a) = V j a := rfl
  simpa only [S, filter_map, card_map, card_univ, Function.comp_def, he] using h i

/- Polynomials with controlled total degree. -/

abbrev BP := Polynomial ℝ[X]
abbrev Point := ℝ × ℝ

def val₂ (p : BP) (z : Point) : ℝ := p.eval₂ (evalRingHom z.1) z.2

/-- Every nonzero coefficient of `X^x Y^y` has `x+y ≤ d`. This total-degree
certificate directly supplies the two `natDegree` bounds for a bivariate resultant. -/
def DegreeLE (p : BP) (d : ℕ) : Prop :=
  ∀ x y, (p.coeff y).coeff x ≠ 0 → x + y ≤ d

namespace DegreeLE

theorem mono {p : BP} {d D : ℕ} (h : DegreeLE p d) (hd : d ≤ D) : DegreeLE p D :=
  fun x y hxy => (h x y hxy).trans hd

theorem outer {p : BP} {d : ℕ} (h : DegreeLE p d) : p.natDegree ≤ d := by
  by_cases hp : p = 0
  · simp [hp]
  let q := p.coeff p.natDegree
  have hq : q ≠ 0 := mem_support_iff.mp (natDegree_mem_support_of_nonzero hp)
  have := h q.natDegree p.natDegree (mem_support_iff.mp (natDegree_mem_support_of_nonzero hq))
  omega

theorem coeff {p : BP} {d : ℕ} (h : DegreeLE p d) (y : ℕ) : (p.coeff y).natDegree ≤ d := by
  by_cases hy : p.coeff y = 0
  · simp [hy]
  have := h _ y (mem_support_iff.mp (natDegree_mem_support_of_nonzero hy))
  omega

theorem monomial₂ (a b : ℕ) (r : ℝ) :
    DegreeLE (monomial b (monomial a r)) (a+b) := by
  intro x y h
  by_cases h₁ : a = x <;> by_cases h₂ : b = y <;> simp_all [coeff_monomial]

theorem one : DegreeLE 1 0 := by
  simpa only [← Polynomial.C_1, ← monomial_zero_left] using monomial₂ 0 0 1

theorem sum {ι : Type*} (s : Finset ι) (P : ι → BP) {d : ℕ}
    (h : ∀ i ∈ s, DegreeLE (P i) d) : DegreeLE (∑ i ∈ s, P i) d := by
  intro x y hxy
  rw [finsetSum_coeff, finsetSum_coeff] at hxy
  obtain ⟨i, hi, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  exact h i hi x y hxy

theorem mul {p q : BP} {d e : ℕ} (hp : DegreeLE p d) (hq : DegreeLE q e) :
    DegreeLE (p*q) (d+e) := by
  intro x y hxy
  rw [coeff_mul, finsetSum_coeff] at hxy
  obtain ⟨⟨b,b'⟩, hy, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  simp only at h
  rw [coeff_mul] at h
  obtain ⟨⟨a,a'⟩, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h₁ := hp a b (left_ne_zero_of_mul h)
  have h₂ := hq a' b' (right_ne_zero_of_mul h)
  have : a + a' = x := by simpa using hx
  have : b + b' = y := by simpa using hy
  omega

theorem prod {ι : Type*} (s : Finset ι) (P : ι → BP) (d : ι → ℕ)
    (h : ∀ i ∈ s, DegreeLE (P i) (d i)) : DegreeLE (∏ i ∈ s, P i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Conversion to Mathlib's standard multivariate total degree. -/
theorem mv_totalDegree {p : BP} {d : ℕ} (h : DegreeLE p d) :
    (Bivariate.equivMvPolynomial ℝ p).totalDegree ≤ d := by
  conv_lhs => arg 1; arg 2; rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro y hy
  rw [map_mul, map_pow, Bivariate.equivMvPolynomial_X]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X_pow]
  let q := p.coeff y
  have hq : q ≠ 0 := mem_support_iff.mp hy
  have hxy := h q.natDegree y (mem_support_iff.mp (natDegree_mem_support_of_nonzero hq))
  apply le_trans _ hxy
  apply Nat.add_le_add_right
  change (Bivariate.equivMvPolynomial ℝ (C q)).totalDegree ≤ q.natDegree
  conv_lhs => arg 1; arg 2; arg 2; rw [q.as_sum_support_C_mul_X_pow]
  rw [map_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro x hx
  simp only [map_mul, map_pow, Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using q.le_natDegree_of_mem_supp x hx)

end DegreeLE

private def pack {m L : ℕ} (e : Fin m ↪ Fin (L+1) × Fin (L+1)) (c : Vec m) : BP :=
  ∑ i, monomial (e i).2.val (monomial (e i).1.val (c i))

private theorem pack_coeff {m L : ℕ} (e : Fin m ↪ Fin (L+1) × Fin (L+1)) (c : Vec m)
    (i : Fin m) : ((pack e c).coeff (e i).2.val).coeff (e i).1.val = c i := by
  rw [pack, finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    by_cases ha : (e j).1 = (e i).1
    · have hb : (e j).2 ≠ (e i).2 := fun hb => hji (e.injective (Prod.ext ha hb))
      simp [coeff_monomial, Fin.val_eq_val, hb]
    · by_cases hb : (e j).2 = (e i).2 <;> simp [coeff_monomial, Fin.val_eq_val, ha, hb]
  · simp

private theorem pack_degree {m L : ℕ} (e : Fin m ↪ Fin (L+1) × Fin (L+1)) (c : Vec m) :
    DegreeLE (pack e c) (2*L) := by
  apply DegreeLE.sum
  intro j _
  exact (DegreeLE.monomial₂ _ _ _).mono (by have := (e j).1.isLt; have := (e j).2.isLt; omega)

private theorem pack_val {m L : ℕ} (e : Fin m ↪ Fin (L+1) × Fin (L+1)) (c : Vec m) (p : Point) :
    val₂ (pack e c) p = c ⬝ᵥ (fun j => p.1^(e j).1.val * p.2^(e j).2.val) := by
  simp [val₂, pack, eval₂_finsetSum, eval₂_monomial, eval_monomial, dotProduct, mul_assoc]

/-- A single polynomial bisecting `n` finite plane sets, using `n+1` distinct
rectangular monomials with each exponent at most `⌊√n⌋`. -/
theorem bisect_polynomial {n : ℕ} (H : OddGeneric.{0} n) (S : Fin n → Finset Point) :
    ∃ p : BP, p ≠ 0 ∧ DegreeLE p (2*n.sqrt) ∧ Bisects S (val₂ p) := by
  let e : Fin (n+1) ↪ Fin (n.sqrt+1) × Fin (n.sqrt+1) :=
    (Fin.castLEEmb (Nat.succ_le_succ_sqrt n)).trans finProdFinEquiv.symm.toEmbedding
  let V (p : Point) (j : Fin (n+1)) := p.1^(e j).1.val * p.2^(e j).2.val
  obtain ⟨c, hn, hc⟩ := bisect_families H S V
  refine ⟨pack e c, ?_, pack_degree e c, ?_⟩
  · intro h
    have hz : c = 0 := funext fun j => by simpa [h] using (pack_coeff e c j).symm
    simp [hz] at hn
  · simpa only [Bisects, pack_val] using hc

/- Strict sign cells; openness does not require the cells to be connected. -/

/-- `true` is strictly positive and `false` is strictly negative. -/
def StrictSide (b : Bool) (r : ℝ) : Prop := if b then 0 < r else r < 0

private theorem side_ne_zero {b : Bool} {r : ℝ} (h : StrictSide b r) : r ≠ 0 := by
  cases b <;> simp [StrictSide] at h <;> first | exact h.ne | exact h.ne'

def region {t : ℕ} (P : Fin t → BP) (b : Fin t → Bool) : Set Point :=
  {z | ∀ j, StrictSide (b j) (val₂ (P j) z)}

def cell {t : ℕ} (A : Finset Point) (P : Fin t → BP) (b : Fin t → Bool) : Finset Point :=
  A.filter (· ∈ region P b)

@[simp] theorem mem_cell {t : ℕ} {A : Finset Point} {P : Fin t → BP} {b : Fin t → Bool}
    {z : Point} : z ∈ cell A P b ↔ z ∈ A ∧ z ∈ region P b := mem_filter

/-- The single polynomial whose zero set is the full discarded boundary. -/
def compound {t : ℕ} (P : Fin t → BP) : BP := ∏ j, P j

@[fun_prop] theorem continuous_val₂ (p : BP) : Continuous (val₂ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    change Continuous (fun z : Point => (p+q).eval₂ (evalRingHom z.1) z.2)
    simpa only [val₂, eval₂_add] using (show Continuous (fun z => val₂ p z + val₂ q z) from hp.add hq)
  | monomial n r =>
    change Continuous (fun z : Point => (monomial n r).eval₂ (evalRingHom z.1) z.2)
    simp only [eval₂_monomial, coe_evalRingHom]
    exact (r.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem isOpen_region {t : ℕ} (P : Fin t → BP) (b : Fin t → Bool) : IsOpen (region P b) := by
  rw [region, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  cases hb : b j
  · exact isOpen_lt (continuous_val₂ _) continuous_const
  · exact isOpen_lt continuous_const (continuous_val₂ _)

theorem compound_ne_zero {t : ℕ} {P : Fin t → BP} (h : ∀ j, P j ≠ 0) : compound P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => h j)

private theorem val₂_compound_ne_zero {t : ℕ} (P : Fin t → BP) (z : Point) :
    val₂ (compound P) z ≠ 0 ↔ ∀ j, val₂ (P j) z ≠ 0 := by
  simp [val₂, compound, eval₂_finsetProd, Finset.prod_ne_zero_iff]

theorem val₂_ne_zero_of_mem_region {t : ℕ} {P : Fin t → BP} {z : Point} {b : Fin t → Bool}
    (h : z ∈ region P b) : val₂ (compound P) z ≠ 0 :=
  (val₂_compound_ne_zero P z).mpr (fun j => side_ne_zero (h j))

/-- Each point off the compound zero set has exactly one strict sign pattern. -/
theorem off_zero_iff {t : ℕ} (P : Fin t → BP) (z : Point) :
    val₂ (compound P) z ≠ 0 ↔ ∃! b, z ∈ region P b := by
  rw [val₂_compound_ne_zero]
  constructor
  · intro h
    let b (j : Fin t) := decide (0 < val₂ (P j) z)
    have hb : z ∈ region P b := by
      intro j
      by_cases hp : 0 < val₂ (P j) z
      · simp [StrictSide, b, hp]
      · simpa [StrictSide, b, hp] using lt_of_le_of_ne (not_lt.mp hp) (h j)
    refine ⟨b, hb, fun c hc => funext fun j => ?_⟩
    have h₁ := hb j; have h₂ := hc j
    cases he : c j <;> cases hf : b j <;> simp_all [StrictSide] <;> linarith
  · rintro ⟨b, hb, _⟩ j
    exact side_ne_zero (hb j)

/-- Points of `A` outside all the strict cells are *exactly* its boundary points. -/
theorem leftover_iff {t : ℕ} (A : Finset Point) (P : Fin t → BP) {z : Point} (hz : z ∈ A) :
    val₂ (compound P) z = 0 ↔ ∀ b, z ∉ cell A P b := by
  constructor
  · exact fun h _ hb => val₂_ne_zero_of_mem_region (mem_cell.mp hb).2 h
  · intro h
    by_contra hn
    obtain ⟨b,hb,_⟩ := (off_zero_iff P z).mp hn
    exact h b (mem_filter.mpr ⟨hz,hb⟩)

/-- Exact accounting: all input points occur once, either on the boundary or in
one of the (possibly empty, possibly disconnected) strict open cells. -/
theorem card_partition {t : ℕ} (A : Finset Point) (P : Fin t → BP) :
    A.card = (A.filter (fun z => val₂ (compound P) z = 0)).card + ∑ b, (cell A P b).card := by
  classical
  have hc : univ.biUnion (cell A P) = A.filter (fun z => val₂ (compound P) z ≠ 0) := by
    ext z
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_cell]
    constructor
    · rintro ⟨b,hA,hb⟩; exact ⟨hA,val₂_ne_zero_of_mem_region hb⟩
    · rintro ⟨hA, hn⟩
      obtain ⟨b,hb,_⟩ := (off_zero_iff P z).mp hn
      exact ⟨b,hA,hb⟩
  have hd : ((univ : Finset (Fin t → Bool)) : Set _).PairwiseDisjoint (cell A P) := by
    intro b _ c _ hbc
    apply Finset.disjoint_left.mpr
    intro z hb hc
    obtain ⟨_, _, hu⟩ := (off_zero_iff P z).mp (val₂_ne_zero_of_mem_region (mem_cell.mp hb).2)
    exact hbc ((hu b (mem_cell.mp hb).2).trans (hu c (mem_cell.mp hc).2).symm)
  rw [← Finset.card_biUnion hd, hc]
  exact (Finset.card_filter_add_card_filter_not _).symm

private theorem cell_snoc {t : ℕ} (A : Finset Point) (P : Fin t → BP) (p : BP)
    (b : Fin (t+1) → Bool) :
    cell A (Fin.snoc (α := fun _ => BP) P p) b =
      (cell A P (fun j => b j.castSucc)).filter (fun z => StrictSide (b (Fin.last t)) (val₂ p z)) := by
  ext z
  simp only [mem_cell, mem_filter]
  simp only [region, Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    and_assoc]

/-- Degree cost of the `j`th cut (with `2^j` current colors). -/
def stepDegree (j : ℕ) : ℕ := 2 * (2^j).sqrt

/-- Exact depth-controlled form: every strict sign-pattern population is at most
`⌊|A|/2^t⌋` and each individual factor has the stated degree. -/
theorem polynomial_partition_depth (H : ∀ n, OddGeneric.{0} n) (A : Finset Point) (t : ℕ) :
    ∃ P : Fin t → BP, (∀ j, P j ≠ 0 ∧ DegreeLE (P j) (stepDegree j.val)) ∧
      ∀ b, (cell A P b).card ≤ A.card / 2^t := by
  classical
  induction t with
  | zero =>
    refine ⟨Fin.elim0, fun j => j.elim0, fun b => ?_⟩
    simp [cell, region]
  | succ t ih =>
    obtain ⟨P,hP,hsmall⟩ := ih
    let E : (Fin t → Bool) ≃ Fin (2^t) := Fintype.equivFinOfCardEq (by simp)
    let S (i : Fin (2^t)) := cell A P (E.symm i)
    obtain ⟨p,hp,hd,hB⟩ := bisect_polynomial (H (2^t)) S
    refine ⟨Fin.snoc (α := fun _ => BP) P p, ?_, fun b => ?_⟩
    · rw [Fin.forall_fin_succ']
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, stepDegree] using
        And.intro hP (And.intro hp hd)
    · let c (j : Fin t) := b j.castSucc
      have hb := hB (E c)
      simp only [S, Equiv.symm_apply_apply] at hb
      rw [cell_snoc]
      apply le_trans (b := (cell A P c).card / 2)
      · cases he : b (Fin.last t)
        · exact hb.2
        · exact hb.1
      · simpa only [pow_succ, Nat.div_div_eq_div_mul] using Nat.div_le_div_right (c := 2) (hsmall c)

/- Sum the costs two levels at a time, then stop at the first suitable power of four. -/

private theorem two_pow_sq (r : ℕ) : (2 : ℕ)^(2*r) = (2^r)^2 := by
  rw [Nat.mul_comm 2 r, pow_mul]

private theorem two_pow_twice (r : ℕ) : (2 : ℕ)^(2*r) = 4^r := by rw [pow_mul]; norm_num

private theorem stepDegree_even (r : ℕ) : stepDegree (2*r) = 2*2^r := by
  simp [stepDegree, two_pow_sq, Nat.sqrt_eq']

private theorem stepDegree_odd (r : ℕ) : stepDegree (2*r+1) ≤ 4*2^r := by
  have H : (2^r : ℕ)^2 * 2 ≤ (2*2^r)^2 := by
    calc _ ≤ (2^r)^2 * 4 := Nat.mul_le_mul_left _ (by decide)
         _ = _ := by ring
  have h := Nat.sqrt_le_sqrt H
  rw [Nat.sqrt_eq'] at h
  rw [stepDegree, pow_succ, two_pow_sq]
  omega

private theorem sum_stepDegree_pairs (r : ℕ) :
    (∑ j ∈ range (2*r), stepDegree j) + 6 ≤ 6*2^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, stepDegree_even, pow_succ]
    have := stepDegree_odd r
    omega

private theorem choose_depth (N k : ℕ) :
    ∃ r : ℕ, N / 2^(2*r) ≤ k ∧ 2^(2*r) ≤ max 1 (4*(N/(k+1))) ∧
      (∑ j ∈ range (2*r), stepDegree j) ≤ 12*(N/(k+1)).sqrt := by
  let q := N/(k+1)
  have cap (r) (hr : q < 2^(2*r)) : N / 2^(2*r) ≤ k := by
    have hN := (Nat.div_lt_iff_lt_mul (k := k+1) (by omega)).mp hr
    have hN' : N < (k+1) * 2^(2*r) := by simpa only [Nat.mul_comm] using hN
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hN')
  by_cases hq : q = 0
  · exact ⟨0, cap 0 (by simp [hq]), by simp, by simp⟩
  let l := Nat.log 4 q
  have hlo : 4^l ≤ q := Nat.pow_log_le_self 4 hq
  have hhi : q < 4^(l+1) := Nat.lt_pow_succ_log_self (by decide) q
  have hs : 2^l ≤ q.sqrt := Nat.le_sqrt'.mpr (by rwa [← two_pow_sq, two_pow_twice])
  refine ⟨l+1, cap _ (by rwa [two_pow_twice]), ?_, ?_⟩
  · rw [two_pow_twice, pow_succ]
    apply le_trans _ (le_max_right ..)
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left 4 hlo
  · have := sum_stepDegree_pairs (l+1)
    rw [pow_succ] at this
    change _ ≤ 12*q.sqrt
    omega

/-- Certificate for one finite sign-cell partition. The zero set is not subject to a
population bound. Both `k = 0` and `|A| ≤ k` are included. -/
structure IsPartition (A : Finset Point) (k : ℕ) {t : ℕ} (P : Fin t → BP) : Prop where
  factor : ∀ j, P j ≠ 0 ∧ DegreeLE (P j) (stepDegree j.val)
  degree : DegreeLE (compound P) (12 * (A.card / (k+1)).sqrt)
  patterns : 2^t ≤ max 1 (4 * (A.card / (k+1)))
  population : ∀ b, (cell A P b).card ≤ A.card / 2^t
  capacity : A.card / 2^t ≤ k

theorem IsPartition.small {A : Finset Point} {k t : ℕ} {P : Fin t → BP}
    (h : IsPartition A k P) (b : Fin t → Bool) : (cell A P b).card ≤ k :=
  (h.population b).trans h.capacity

theorem IsPartition.nonzero {A : Finset Point} {k t : ℕ} {P : Fin t → BP}
    (h : IsPartition A k P) : compound P ≠ 0 := compound_ne_zero fun j => (h.factor j).1

/-- The usual degree bound expressed with denominator `k`, for positive `k`. -/
theorem IsPartition.degree_div {A : Finset Point} {k t : ℕ} {P : Fin t → BP}
    (h : IsPartition A k P) (hk : 0 < k) : DegreeLE (compound P) (12 * (A.card / k).sqrt) :=
  h.degree.mono (Nat.mul_le_mul_left 12 (Nat.sqrt_le_sqrt (Nat.div_le_div_left (by omega) hk)))

/-- The finite Guth–Katz strict sign-cell theorem, conditional only on odd generic
ham-sandwich bisection. The product is nonzero; its total degree is at most
`12 * ⌊√⌊|A|/(k+1)⌋⌋`. Its strict cells are open and have population at most `k`;
`leftover_iff` identifies *all* remaining input points with its zeros. -/
theorem polynomial_partition (H : ∀ n, OddGeneric.{0} n) (A : Finset Point) (k : ℕ) :
    ∃ (t : ℕ) (P : Fin t → BP), IsPartition A k P := by
  obtain ⟨r, hcap, hnum, hsum⟩ := choose_depth A.card k
  obtain ⟨P, hp, hpop⟩ := polynomial_partition_depth H A (2*r)
  refine ⟨2*r, P, ⟨hp, ?_, hnum, hpop, hcap⟩⟩
  apply (DegreeLE.prod univ P (fun j => stepDegree j.val) (fun j _ => (hp j).2)).mono
  simpa only [Fin.sum_univ_eq_sum_range] using hsum

/-- If some boundary points are *prescribed in advance*, one extra polynomial
can force their vanishing. Bisecting a singleton forces a zero at that point. -/
theorem vanishing_polynomial (B : Finset Point) (H : OddGeneric.{0} B.card) :
    ∃ g : BP, g ≠ 0 ∧ DegreeLE g (2*B.card.sqrt) ∧ ∀ z ∈ B, val₂ g z = 0 := by
  let S (i : Fin B.card) : Finset Point := {(B.equivFin.symm i).val}
  obtain ⟨g,hn,hd,hB⟩ := bisect_polynomial H S
  refine ⟨g,hn,hd,fun z hz => ?_⟩
  have h := hB (B.equivFin ⟨z,hz⟩)
  simp only [S, Equiv.symm_apply_apply, card_singleton] at h
  by_contra he
  rcases lt_or_gt_of_ne he with hm | hp
  · exact hm.not_ge (by simpa using h.2)
  · exact hp.not_ge (by simpa using h.1)

/-- Optional prescribed-boundary form: ordinary leftovers cost nothing; forcing a
specified set `B` costs at most an additional `2√|B|` in total degree. -/
theorem polynomial_partition_with_boundary (H : ∀ n, OddGeneric.{0} n)
    (A B : Finset Point) (k : ℕ) :
    ∃ (t : ℕ) (P : Fin t → BP), compound P ≠ 0 ∧
      DegreeLE (compound P) (12 * ((A \ B).card / (k+1)).sqrt + 2*B.card.sqrt) ∧
      (∀ z ∈ B, val₂ (compound P) z = 0) ∧ ∀ b, (cell A P b).card ≤ k := by
  obtain ⟨t,P,hP⟩ := polynomial_partition H (A \ B) k
  obtain ⟨g,hg,hd,hB⟩ := vanishing_polynomial B (H B.card)
  let Q := Fin.snoc (α := fun _ : Fin (t+1) => BP) P g
  have he : compound Q = compound P * g := by
    rw [compound, Fin.prod_univ_castSucc]; simp [Q, compound]
  refine ⟨t+1, Q, he ▸ mul_ne_zero hP.nonzero hg, he ▸ hP.degree.mul hd, ?_, ?_⟩
  · intro z hz
    simp only [he, val₂, eval₂_mul]
    rw [show g.eval₂ (evalRingHom z.1) z.2 = 0 from hB z hz, mul_zero]
  · intro b
    rw [show Q = Fin.snoc (α := fun _ : Fin (t+1) => BP) P g from rfl, cell_snoc]
    apply le_trans _ (hP.small (fun j => b j.castSucc))
    apply card_le_card
    intro z hz
    obtain ⟨hzA, hzg⟩ := mem_filter.mp hz
    obtain ⟨hzA, hzP⟩ := mem_cell.mp hzA
    exact mem_cell.mpr ⟨mem_sdiff.mpr ⟨hzA, fun hzB => side_ne_zero hzg (hB z hzB)⟩, hzP⟩

end
end Erdos104.Ham.Partition
