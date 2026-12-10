import Submission.WeakSMT.LocalChart

namespace Erdos104.Disc
open LaurentSeries Filter MvPolynomial
open Fuchs (val₂)
variable {K F V : Type*} [Field K] [Field F]
local notation "R" => PowerSeries F
local notation "L" => LaurentSeries F
local notation "emb" => HahnSeries.ofPowerSeries ℤ F
local notation "Δ" => LaurentSeries.derivative F
local notation "π" => (PowerSeries.X : R)
noncomputable abbrev pole (x : L) := (-x.order).toNat

lemma pole_zero : pole (0 : L) = 0 := by simp [pole]
lemma pole_add (x y : L) : pole (x+y) ≤ max (pole x) (pole y) := by
  rcases eq_or_ne (x+y) 0 with hh|hh
  · simp [hh,pole_zero]
  · have h := HahnSeries.min_order_le_order_add hh
    dsimp only [pole]
    omega

lemma pole_mul (x y : L) : pole (x*y) ≤ pole x + pole y := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp [pole_zero]
  rcases eq_or_ne y 0 with rfl|hy
  · simp [pole_zero]
  simp only [pole, HahnSeries.order_mul hx hy]
  omega

lemma pole_pow (x : L) (d : ℕ) : pole (x^d) ≤ d * pole x := by
  induction d with
  | zero => simp [pole]
  | succ k hk => simpa [pow_succ,Nat.add_mul] using (pole_mul (x^k) x).trans (Nat.add_le_add_right hk _)

lemma pole_deriv (x : L) : pole (Δ x) ≤ 2 * pole x := by
  rcases le_or_gt 0 x.order with hx|hx
  · obtain ⟨u,rfl⟩ : ∃ u : R, x = emb u := ⟨_,positive_part hx⟩
    rw [coe_deriv]
    have h := emb_order_nonneg (PowerSeries.derivative F u)
    dsimp [pole]
    omega
  · by_cases hd : Δ x = 0
    · simp [hd,pole_zero]
    have hh := (HahnSeries.coeff_order_eq_zero.not.mpr hd)
    let z := (Δ x).order
    change (Δ x).coeff z ≠ 0 at hh
    rw [LaurentSeries.derivative_apply,hasseDeriv_coeff] at hh
    have hc : x.coeff (z+1) ≠ 0 := by
      intro hh'; exact hh (by rw [Nat.cast_one, hh', smul_zero])
    have ho := HahnSeries.order_le_of_coeff_ne_zero hc
    change (-z).toNat ≤ _
    dsimp only [pole]
    omega

lemma pole_sum {ι : Type*} (t : Finset ι) (f : ι → L) (m : ℕ) (h : ∀ i ∈ t, pole (f i) ≤ m) :
    pole (∑ i ∈ t, f i) ≤ m := by
  classical
  induction t using Finset.induction with
  | empty => simp [pole_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (pole_add _ _).trans (max_le (h _ (by simp)) (ih fun i hit => h _ (by simp [hit])))

/-- The only global input is a finite divisor support and equality of the
total zero and pole degrees. Local maps are into Laurent series over the
same coefficient field; the derivative's change of frame has finite support. -/
structure Atlas (K F V : Type*) [Field K] [Field F] where
  D : K → K
  c : V → Chart K F D
  h : K → ℕ
  hzero (s : K) : h s = ∑ᶠ v, ((c v).e s).order.toNat
  hpole (s : K) : h s = ∑ᶠ v, pole ((c v).e s)
  loc (s : K) : ∀ᶠ v in cofinite, ((c v).e s).order=0
  ram : ∀ᶠ v in cofinite, (c v).lam.order=0

namespace Atlas
variable (G : Atlas K F V)

lemma finite_order (a : K) : {v | ((G.c v).e a).order≠0}.Finite :=
  Filter.eventually_cofinite.mp (G.loc a)

lemma finite_poles (a : K) : (Function.support fun v => pole ((G.c v).e a)).Finite := by
  apply (G.finite_order a).subset
  intro v hv ho
  exact hv (by simp [pole,ho])

lemma finite_zeros (a : K) : (Function.support fun v => ((G.c v).e a).order.toNat).Finite := by
  apply (G.finite_order a).subset
  intro v hv ho
  exact hv (by simp [ho])

lemma sum_le_all {A : Type*} (T : Finset A) (f : A → ℕ) (hf : (Function.support f).Finite) :
    ∑ i ∈ T, f i ≤ ∑ᶠ i, f i := by
  classical
  have h' := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_union_left (s₂:=hf.toFinset) (s₁:=T))
  rw [finsum_eq_sum_of_support_subset f (s := T ∪ hf.toFinset) (by
    intro i hi; exact Finset.mem_union_right T (hf.mem_toFinset.mpr hi))]
  exact h'

lemma sum_pole_le (T : Finset V) (x : K) : ∑ v ∈ T, pole ((G.c v).e x) ≤ G.h x := by
  rw [G.hpole]; exact sum_le_all _ _ (G.finite_poles _)

lemma sum_zero_le (T : Finset V) (x : K) : ∑ v ∈ T, ((G.c v).e x).order.toNat ≤ G.h x := by
  rw [G.hzero]; exact sum_le_all _ _ (G.finite_zeros _)

lemma exists_poles (x : K) : ∃ T : Finset V, G.h x = ∑ v ∈ T, pole ((G.c v).e x) := by
  classical
  refine ⟨(G.finite_poles x).toFinset,?_⟩
  rw [G.hpole, finsum_eq_sum_of_support_subset (fun v => pole ((G.c v).e x)) (s := (G.finite_poles x).toFinset) (by simp)]

lemma deriv_height : ∃ C₀ : ℕ, ∀ x, G.h (G.D x) ≤ 2*G.h x+C₀ := by
  classical
  let C₀ := ∑ᶠ v, pole ((G.c v).lam)
  refine ⟨C₀, fun x => ?_⟩
  obtain ⟨T,hT⟩ := G.exists_poles (G.D x)
  rw [hT]
  calc
    _ ≤ ∑ v ∈ T, (pole ((G.c v).lam) + 2*pole ((G.c v).e x)) := by
      gcongr with v
      rw [(G.c v).compat]
      exact (pole_mul _ _).trans (Nat.add_le_add_left (pole_deriv _) _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      have h₁ := G.sum_pole_le T x
      have h₂ : (∑ v ∈ T, pole ((G.c v).lam)) ≤ C₀ := by
        apply sum_le_all
        apply (Filter.eventually_cofinite.mp G.ram).subset
        intro v hv h
        exact hv (by simp [pole,h])
      omega

end Atlas
end Erdos104.Disc
