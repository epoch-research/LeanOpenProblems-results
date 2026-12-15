import Submission.WallBounds

/-!
# Coordinate-Tower Polynomial Partitioning and Main Theorem for Erdős Problem 1083

This file completes the proof of `Erdos1083.erdos_1083` by combining:
1. The 1-variable polynomial root bound (`card_roots_polySpan_one_le`) and the `Frozen`
   unfrozen-coordinate base case (`card_rich_le_of_all_frozen`);
2. The coordinate tower (`flatProjS`, `coordTwo`, `coordOne`, `coordY`, `coordZ`) parameterized
   by a coordinate permutation `π : Fin m ≃ Fin m`, along with pullback and chain-rule lemmas;
3. The wall stratification and Jacobian elimination step from Stage `s + 1` to Stage `s`
   (and from the Top Stage `coordVec` to Stage `m - 1`);
4. The inner Stage `s` induction and outer unfrozen-coordinate induction yielding the sharp
   dyadic `k`-rich incidence bound and the main theorem `Erdos1083.erdos_1083`.
-/

suppress_compilation

namespace Erdos1083

open scoped EuclideanGeometry Finset InnerProductSpace BigOperators
open Finset

/- ### 1. 1-Variable Polynomial Root Bound and `Frozen` Base Case -/

open Classical in
/-- Any nonzero polynomial `q ∈ polySpan 1 D` has at most `D` roots in `Fin 1 → ℝ`. -/
theorem card_roots_polySpan_one_le {D : ℕ} {q : (Fin 1 → ℝ) → ℝ}
    (hq : q ∈ polySpan 1 D) (hq_nz : ∃ u₀ : Fin 1 → ℝ, q u₀ ≠ 0)
    (Y : Finset (Fin 1 → ℝ)) (hY : ∀ y ∈ Y, q y = 0) :
    #Y ≤ D := by
  obtain ⟨d₀, v, c₀, r, hd₀_le, hc₀, hr, hmonic⟩ := exists_shear_monic hq hq_nz
  let Y' : Finset (Fin 1 → ℝ) := Y.image (shear (-v))
  have hcard_eq : #Y' = #Y := Finset.card_image_of_injective Y (shear_injective (-v))
  have hY'_pow : ∀ i : Fin 0, (fun y : Y' ↦ (y.1 i.castSucc) ^ (0 + 1)) ∈ lowDegSpan Y' 0 :=
    fun i ↦ Fin.elim0 i
  have hY'_last : (fun y : Y' ↦ (y.1 (Fin.last 0)) ^ d₀) ∈ lowDegSpanLastLt Y' d₀ d₀ := by
    have hfun_eq : (fun y : Y' ↦ (y.1 (Fin.last 0)) ^ d₀) = (fun y : Y' ↦ r y.1) := by
      ext ⟨y, hy⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have h0 : q (shear v (shear (-v) x)) = 0 := by
        rw [shear_shear_neg]
        exact hY x hx
      have hm := hmonic (shear (-v) x)
      rw [h0, mul_zero, sub_eq_zero] at hm
      exact hm
    rw [hfun_eq]
    exact polySpanLastLt_restrict_mem_lowDegSpanLastLt Y' hr
  have hbound := card_le_mul_pow_of_pow_mem_lowDegSpan Y' hY'_pow hY'_last
  rw [hcard_eq, pow_zero, mul_one] at hbound
  exact hbound.trans hd₀_le

/-- A coordinate `c : Fin m` is `D`-frozen on `(F, Z)` wrt an incidence relation `inc` if for
every flat `f ∈ F`, there is a nonzero 1-variable polynomial `q ∈ polySpan 1 D` vanishing on the
`c`-th `x`-coordinate of every point `z ∈ Z` with `inc f z`. -/
def FrozenInc {m : ℕ} (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    (c : Fin m) (D : ℕ)
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (Z : Finset (ℝ^m × ℝ^(m + 1))) : Prop :=
  ∀ f ∈ F, ∃ q ∈ polySpan 1 D, (∃ u₀ : Fin 1 → ℝ, q u₀ ≠ 0) ∧
    ∀ z ∈ Z, inc f z → q (fun _ ↦ z.1.ofLp c) = 0

/-- `FrozenInc` is monotone in `D` and hereditary for refined incidences `inc' → inc` and subsets
`F' ⊆ F`, `Z' ⊆ Z`. -/
lemma FrozenInc.mono {m D₁ D₂ : ℕ}
    {inc' inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop} {c : Fin m}
    {F' F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} {Z' Z : Finset (ℝ^m × ℝ^(m + 1))}
    (hD : D₁ ≤ D₂) (hinc : ∀ f z, inc' f z → inc f z) (hF : F' ⊆ F) (hZ : Z' ⊆ Z)
    (h : FrozenInc inc c D₁ F Z) :
    FrozenInc inc' c D₂ F' Z' := by
  intro f hf
  obtain ⟨q, hq_mem, hq_nz, hq_zero⟩ := h f (hF hf)
  exact ⟨q, polySpan_mono hD hq_mem, hq_nz,
    fun z hz hinc' ↦ hq_zero z (hZ hz) (hinc f z hinc')⟩

open Classical in
/-- If all `m` coordinates `c : Fin m` are `D`-frozen on `(F, Z)` wrt `inc`, then each flat `f ∈ F`
is `inc`-incident to at most `D ^ m` points of `Z`. -/
theorem card_flat_inter_le_pow_of_all_frozen {m D : ℕ}
    {inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop}
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} {Z : Finset (ℝ^m × ℝ^(m + 1))}
    (hinc_flat : ∀ f ∈ F, ∀ z ∈ Z, inc f z → z ∈ Flat f.1 f.2)
    (hfrozen : ∀ c : Fin m, FrozenInc inc c D F Z) {f : ℝ^(m + 1) × ℝ^(m + 1)} (hf : f ∈ F) :
    #{z ∈ Z | inc f z} ≤ D ^ m := by
  let Zf := {z ∈ Z | inc f z}
  let S : Fin m → Finset ℝ := fun c ↦ Zf.image (fun z ↦ z.1.ofLp c)
  have hS_le : ∀ c : Fin m, #(S c) ≤ D := by
    intro c
    obtain ⟨q, hq_mem, hq_nz, hq_zero⟩ := hfrozen c f hf
    let Y : Finset (Fin 1 → ℝ) := (S c).image (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t))
    have hinj : Function.Injective (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) := by
      intro t₁ t₂ h
      exact congr_fun h 0
    have hcard : #Y = #(S c) := Finset.card_image_of_injective (S c) hinj
    rw [← hcard]
    refine card_roots_polySpan_one_le hq_mem hq_nz Y fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
    rw [Finset.mem_filter] at hz
    exact hq_zero z hz.1 hz.2
  let proj : ℝ^m × ℝ^(m + 1) → (Fin m → ℝ) := fun z c ↦ z.1.ofLp c
  have hproj_inj : Set.InjOn proj Zf := by
    intro z₁ hz₁ z₂ hz₂ h
    rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
    have hx : z₁.1 = z₂.1 := by
      ext c
      exact congr_fun h c
    refine Prod.ext hx ?_
    rw [mem_flat_iff.mp (hinc_flat f hf z₁ hz₁.1 hz₁.2),
      mem_flat_iff.mp (hinc_flat f hf z₂ hz₂.1 hz₂.2), hx]
  have hsub : Zf.image proj ⊆ Fintype.piFinset S := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
    rw [Fintype.mem_piFinset]
    intro c
    exact Finset.mem_image_of_mem _ hz
  calc #Zf = #(Zf.image proj) := (Finset.card_image_of_injOn hproj_inj).symm
    _ ≤ #(Fintype.piFinset S) := Finset.card_le_card hsub
    _ = ∏ c : Fin m, #(S c) := Fintype.card_piFinset S
    _ ≤ ∏ _c : Fin m, D := Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun c _ ↦ hS_le c)
    _ = D ^ m := by simp

open Classical in
/-- **All-Frozen Base Case**: If all `m` coordinates `c : Fin m` are `D`-frozen on `(F, Z)` wrt
`inc` and every point `z ∈ Z` is `inc`-incident to at least `k` flats in `F`, then
`#Z * k ≤ D ^ m * #F`. -/
theorem card_rich_le_of_all_frozen {m D k : ℕ}
    {inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop}
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (Z : Finset (ℝ^m × ℝ^(m + 1)))
    (hinc_flat : ∀ f ∈ F, ∀ z ∈ Z, inc f z → z ∈ Flat f.1 f.2)
    (hrich : ∀ z ∈ Z, k ≤ #{f ∈ F | inc f z})
    (hfrozen : ∀ c : Fin m, FrozenInc inc c D F Z) :
    #Z * k ≤ D ^ m * #F := by
  calc #Z * k = ∑ _z ∈ Z, k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ Z, #{f ∈ F | inc f z} := Finset.sum_le_sum hrich
    _ = ∑ f ∈ F, #{z ∈ Z | inc f z} := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _f ∈ F, D ^ m :=
        Finset.sum_le_sum fun f hf ↦ card_flat_inter_le_pow_of_all_frozen hinc_flat hfrozen hf
    _ = D ^ m * #F := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/- ### 2. Multivariable Chain Rule on `polySpan` and Coordinate Tower Maps -/

open Classical in
lemma pderiv_zero {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    pderiv j (0 : (Fin n → ℝ) → ℝ) x = 0 := by
  simp [pderiv]

open Classical in
lemma pderiv_add {n K : ℕ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (hf₁ : f₁ ∈ polySpan n K) (hf₂ : f₂ ∈ polySpan n K) (j : Fin n) (x : Fin n → ℝ) :
    pderiv j (f₁ + f₂) x = pderiv j f₁ x + pderiv j f₂ x := by
  have hd := (polySpan_hasDerivAt_pderiv hf₁ j x).add (polySpan_hasDerivAt_pderiv hf₂ j x)
  exact hd.deriv

open Classical in
lemma pderiv_smul {n K : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : f ∈ polySpan n K) (j : Fin n) (x : Fin n → ℝ) :
    pderiv j (c • f) x = c * pderiv j f x := by
  have hd := (polySpan_hasDerivAt_pderiv hf j x).const_mul c
  exact hd.deriv

open Classical in
lemma pderiv_spaceMonom {n : ℕ} (α : Fin n → ℕ) (j : Fin n) (x : Fin n → ℝ) :
    pderiv j (spaceMonom α) x =
      ((α j : ℝ) * (x j) ^ (α j - 1)) * ∏ i ∈ Finset.univ.erase j, (x i) ^ (α i) := by
  let C : ℝ := ∏ i ∈ Finset.univ.erase j, (x i) ^ (α i)
  have hfun : (fun t : ℝ ↦ spaceMonom α (Function.update x j t)) = fun t : ℝ ↦ t ^ (α j) * C := by
    ext t
    simp only [spaceMonom]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hd : HasDerivAt (fun t : ℝ ↦ spaceMonom α (Function.update x j t))
      (((α j : ℝ) * (x j) ^ (α j - 1)) * C) (x j) := by
    rw [hfun]
    exact (hasDerivAt_pow (α j) (x j)).mul_const C
  exact hd.deriv

open Classical in
/-- Multivariable chain rule for any polynomial `H ∈ polySpan n K` composed with a differentiable
curve `γ : ℝ → (Fin n → ℝ)`. -/
theorem polySpan_hasDerivAt_comp {n K : ℕ} {H : (Fin n → ℝ) → ℝ} (hH : H ∈ polySpan n K)
    (γ : ℝ → (Fin n → ℝ)) (γ' : Fin n → ℝ) (t₀ : ℝ)
    (hγ : ∀ j : Fin n, HasDerivAt (fun t ↦ γ t j) (γ' j) t₀) :
    HasDerivAt (fun t ↦ H (γ t)) (∑ j : Fin n, γ' j * pderiv j H (γ t₀)) t₀ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hH
  · rintro _ ⟨α, _, rfl⟩
    have hd := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
      (f := fun j t ↦ (γ t j) ^ (α j))
      (f' := fun j ↦ (α j : ℝ) * (γ t₀ j) ^ (α j - 1) * γ' j) (x := t₀)
      (fun j _ ↦ (hγ j).pow (α j))
    have heq : (∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, (γ t₀ i) ^ (α i)) •
        ((α j : ℝ) * (γ t₀ j) ^ (α j - 1) * γ' j)) =
        ∑ j : Fin n, γ' j * pderiv j (spaceMonom α) (γ t₀) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pderiv_spaceMonom, smul_eq_mul]
      ring
    rwa [heq] at hd
  · simp only [Pi.zero_apply, pderiv_zero, mul_zero, Finset.sum_const_zero]
    exact hasDerivAt_const t₀ 0
  · intro f₁ f₂ hf₁ hf₂ ih₁ ih₂
    have heq : (∑ j : Fin n, γ' j * pderiv j (f₁ + f₂) (γ t₀)) =
        (∑ j : Fin n, γ' j * pderiv j f₁ (γ t₀)) + (∑ j : Fin n, γ' j * pderiv j f₂ (γ t₀)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pderiv_add hf₁ hf₂, mul_add]
    rw [heq]
    exact ih₁.add ih₂
  · intro c f hf ih
    have heq : (∑ j : Fin n, γ' j * pderiv j (c • f) (γ t₀)) =
        c * (∑ j : Fin n, γ' j * pderiv j f (γ t₀)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pderiv_smul c hf]
      ring
    rw [heq]
    exact ih.const_mul c

open Classical in
/-- Partial derivative of `u ↦ H (Φ u)` with respect to `u k`, when each component `Φ · j` has
derivative `Φ' j` wrt `u k`. -/
lemma pderiv_comp_eq_sum {m n K : ℕ} {H : (Fin n → ℝ) → ℝ} (hH : H ∈ polySpan n K)
    (Φ : (Fin m → ℝ) → (Fin n → ℝ)) (k : Fin m) (u : Fin m → ℝ) (Φ' : Fin n → ℝ)
    (hΦ : ∀ j : Fin n, HasDerivAt (fun t : ℝ ↦ Φ (Function.update u k t) j) (Φ' j) (u k)) :
    pderiv k (fun v ↦ H (Φ v)) u = ∑ j : Fin n, Φ' j * pderiv j H (Φ u) := by
  have hd := (polySpan_hasDerivAt_comp hH (fun t ↦ Φ (Function.update u k t)) Φ' (u k) hΦ).deriv
  simpa [pderiv, Function.update_eq_self] using hd

/-- Linear coordinate monomial `u ↦ u i` belongs to `polySpan n 1`. -/
lemma coord_mem_polySpan (n : ℕ) (i : Fin n) :
    (fun u : Fin n → ℝ ↦ u i) ∈ polySpan n 1 := by
  classical
  have heq : (fun u : Fin n → ℝ ↦ u i) = spaceMonom (Pi.single i 1) := by
    ext u
    simp only [spaceMonom]
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [heq]
  refine Submodule.subset_span ⟨Pi.single i 1, ?_, rfl⟩
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Affine function `u ↦ c₀ + c₁ * u i` belongs to `polySpan n 1`. -/
lemma affine_coord_mem_polySpan (n : ℕ) (c₀ c₁ : ℝ) (i : Fin n) :
    (fun u : Fin n → ℝ ↦ c₀ + c₁ * u i) ∈ polySpan n 1 := by
  have heq : (fun u : Fin n → ℝ ↦ c₀ + c₁ * u i) =
      c₀ • (1 : (Fin n → ℝ) → ℝ) + c₁ • (fun u : Fin n → ℝ ↦ u i) := by
    ext u; simp
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ c₀ (one_mem_polySpan n 1))
    (Submodule.smul_mem _ c₁ (coord_mem_polySpan n i))

/-- Projection of `z.1` onto `n` coordinates specified by `emb : Fin n → Fin m`. -/
def flatProjEmb {m n : ℕ} (emb : Fin n → Fin m) (z : ℝ^m × ℝ^(m + 1)) : Fin n → ℝ :=
  fun i ↦ z.1.ofLp (emb i)

@[simp]
lemma flatProjEmb_lastCases_castSucc {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (z : ℝ^m × ℝ^(m + 1)) (i : Fin (s + 1)) :
    flatProjEmb (Fin.lastCases c emb) z i.castSucc = flatProjEmb emb z i := by
  simp [flatProjEmb]

@[simp]
lemma flatProjEmb_lastCases_last {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (z : ℝ^m × ℝ^(m + 1)) :
    flatProjEmb (Fin.lastCases c emb) z (Fin.last (s + 1)) = z.1.ofLp c := by
  simp [flatProjEmb]

/-- The `2n`-coordinate map `(x_{emb 0}, ..., x_{emb (n-1)}, y_{emb 0}, ..., y_{emb (n-1)})`. -/
def coordTwo {m n : ℕ} (emb : Fin n → Fin m) (z : ℝ^m × ℝ^(m + 1)) : Fin (n + n) → ℝ :=
  Fin.addCases (fun i ↦ z.1.ofLp (emb i)) (fun i ↦ z.2.ofLp (emb i).castSucc)

/-- Parameterization of `coordTwo emb` on `Flat f.1 f.2` in terms of `u = flatProjEmb emb z`. -/
def flatCoordTwo {m n : ℕ} (emb : Fin n → Fin m) (f : ℝ^(m + 1) × ℝ^(m + 1))
    (u : Fin n → ℝ) : Fin (n + n) → ℝ :=
  Fin.addCases u (fun i ↦
    (f.2.ofLp (emb i).castSucc + f.1.ofLp (emb i).castSucc) +
      (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) * u i)

lemma coordTwo_eq_flatCoordTwo {m n : ℕ} (emb : Fin n → Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ Flat f.1 f.2) :
    coordTwo emb z = flatCoordTwo emb f (flatProjEmb emb z) := by
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
  · simp only [coordTwo, flatCoordTwo, Fin.addCases_left, flatProjEmb]
  · simp only [coordTwo, flatCoordTwo, Fin.addCases_right, flatProjEmb]
    have hz_eq : z.2 = (flatParam f.1 f.2 z.1).2 := mem_flat_iff.mp hz
    rw [hz_eq, flatParam_snd_castSucc]

lemma flatCoordTwo_mem_polySpan {m n : ℕ} (emb : Fin n → Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) (idx : Fin (n + n)) :
    (fun u : Fin n → ℝ ↦ flatCoordTwo emb f u idx) ∈ polySpan n 1 := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
  · simp only [flatCoordTwo, Fin.addCases_left]
    exact coord_mem_polySpan n i
  · simp only [flatCoordTwo, Fin.addCases_right]
    exact affine_coord_mem_polySpan n
      (f.2.ofLp (emb i).castSucc + f.1.ofLp (emb i).castSucc)
      (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) i

/-- General `(2s + 3)`-coordinate flat parameterization extending `flatCoordTwo emb f` by an
affine function `a₀ + a₁ * u (Fin.last (s + 1))` in the last coordinate. -/
def flatCoordExt {m s : ℕ} (emb : Fin (s + 1) → Fin m) (f : ℝ^(m + 1) × ℝ^(m + 1))
    (a₀ a₁ : ℝ) (u : Fin (s + 2) → ℝ) : Fin (((s + 1) + (s + 1)) + 1) → ℝ :=
  Fin.lastCases (a₀ + a₁ * u (Fin.last (s + 1)))
    (flatCoordTwo emb f (fun i ↦ u i.castSucc))

lemma flatCoordExt_mem_polySpan {m s : ℕ} (emb : Fin (s + 1) → Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) (a₀ a₁ : ℝ) (idx : Fin (((s + 1) + (s + 1)) + 1)) :
    (fun u : Fin (s + 2) → ℝ ↦ flatCoordExt emb f a₀ a₁ u idx) ∈ polySpan (s + 2) 1 := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) idx
  · simp only [flatCoordExt, Fin.lastCases_last]
    exact affine_coord_mem_polySpan (s + 2) a₀ a₁ (Fin.last (s + 1))
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp only [flatCoordExt, flatCoordTwo, Fin.lastCases_castSucc, Fin.addCases_left]
      exact coord_mem_polySpan (s + 2) i.castSucc
    · simp only [flatCoordExt, flatCoordTwo, Fin.lastCases_castSucc, Fin.addCases_right]
      exact affine_coord_mem_polySpan (s + 2)
        (f.2.ofLp (emb i).castSucc + f.1.ofLp (emb i).castSucc)
        (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) i.castSucc

lemma comp_flatCoordExt_mem_polySpan {m s K : ℕ} (emb : Fin (s + 1) → Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) (a₀ a₁ : ℝ)
    {H : (Fin (((s + 1) + (s + 1)) + 1) → ℝ) → ℝ}
    (hH : H ∈ polySpan (((s + 1) + (s + 1)) + 1) K) :
    (fun u : Fin (s + 2) → ℝ ↦ H (flatCoordExt emb f a₀ a₁ u)) ∈ polySpan (s + 2) K :=
  comp_mem_polySpan (fun idx u ↦ flatCoordExt emb f a₀ a₁ u idx)
    (flatCoordExt_mem_polySpan emb f a₀ a₁) hH

open Classical in
/-- Chain rule for `H ∘ flatCoordExt` with respect to the last variable `u (Fin.last (s + 1))`. -/
lemma pderiv_last_comp_flatCoordExt {m s K : ℕ} (emb : Fin (s + 1) → Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) (a₀ a₁ : ℝ)
    {H : (Fin (((s + 1) + (s + 1)) + 1) → ℝ) → ℝ}
    (hH : H ∈ polySpan (((s + 1) + (s + 1)) + 1) K) (u : Fin (s + 2) → ℝ) :
    pderiv (Fin.last (s + 1)) (fun v ↦ H (flatCoordExt emb f a₀ a₁ v)) u =
      a₁ * pderiv (Fin.last ((s + 1) + (s + 1))) H (flatCoordExt emb f a₀ a₁ u) := by
  let j_last : Fin (((s + 1) + (s + 1)) + 1) := Fin.last ((s + 1) + (s + 1))
  let Φ' : Fin (((s + 1) + (s + 1)) + 1) → ℝ := Pi.single j_last a₁
  have hΦ : ∀ j : Fin (((s + 1) + (s + 1)) + 1),
      HasDerivAt (fun t : ℝ ↦ flatCoordExt emb f a₀ a₁ (Function.update u (Fin.last (s + 1)) t) j)
        (Φ' j) (u (Fin.last (s + 1))) := by
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [flatCoordExt, Fin.lastCases_last, Function.update_self, Φ', j_last,
        Pi.single_eq_same]
      have hd := ((hasDerivAt_id (u (Fin.last (s + 1)))).const_mul a₁).const_add a₀
      simpa using hd
    · have hconst : (fun t : ℝ ↦ flatCoordExt emb f a₀ a₁
          (Function.update u (Fin.last (s + 1)) t) k.castSucc) =
          fun _ ↦ flatCoordTwo emb f (fun i ↦ u i.castSucc) k := by
        ext t
        simp only [flatCoordExt, Fin.lastCases_castSucc]
        congr 1
        ext i
        exact Function.update_of_ne (Fin.castSucc_ne_last i) _ _
      rw [hconst]
      simp only [Φ', j_last, Pi.single_eq_of_ne (Fin.castSucc_ne_last k)]
      exact hasDerivAt_const _ _
  rw [pderiv_comp_eq_sum hH (flatCoordExt emb f a₀ a₁) (Fin.last (s + 1)) u Φ' hΦ]
  rw [Finset.sum_eq_single j_last]
  · simp [Φ', j_last]
  · intro j _ hj; simp [Φ', hj]
  · intro h'; exact absurd (Finset.mem_univ _) h'

open Classical in
/-- Iterated last-coordinate derivative of `H ∘ flatCoordExt`. -/
lemma iter_pderiv_last_comp_flatCoordExt {m s K : ℕ} (emb : Fin (s + 1) → Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) (a₀ a₁ : ℝ) (r : ℕ)
    {H : (Fin (((s + 1) + (s + 1)) + 1) → ℝ) → ℝ}
    (hH : H ∈ polySpan (((s + 1) + (s + 1)) + 1) K) :
    (pderiv (Fin.last (s + 1)))^[r] (fun v ↦ H (flatCoordExt emb f a₀ a₁ v)) =
      fun u ↦ a₁ ^ r *
        ((pderiv (Fin.last ((s + 1) + (s + 1))))^[r] H) (flatCoordExt emb f a₀ a₁ u) := by
  induction r generalizing H with
  | zero =>
    ext u; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : pderiv (Fin.last (s + 1)) (fun v ↦ H (flatCoordExt emb f a₀ a₁ v)) =
        a₁ • (fun v ↦ pderiv (Fin.last ((s + 1) + (s + 1))) H (flatCoordExt emb f a₀ a₁ v)) := by
      ext u
      exact pderiv_last_comp_flatCoordExt emb f a₀ a₁ hH u
    have hdH_mem : pderiv (Fin.last ((s + 1) + (s + 1))) H ∈
        polySpan (((s + 1) + (s + 1)) + 1) K :=
      iter_pderiv_mem_polySpan (Fin.last ((s + 1) + (s + 1))) 1 hH
    have hcomp_mem : (fun v ↦ pderiv (Fin.last ((s + 1) + (s + 1))) H (flatCoordExt emb f a₀ a₁ v)) ∈
        polySpan (s + 2) K :=
      comp_flatCoordExt_mem_polySpan emb f a₀ a₁ hdH_mem
    have hsmul_iter : ∀ (k : ℕ) {G : (Fin (s + 2) → ℝ) → ℝ}, G ∈ polySpan (s + 2) K →
        (pderiv (Fin.last (s + 1)))^[k] (a₁ • G) = a₁ • (pderiv (Fin.last (s + 1)))^[k] G := by
      intro k
      induction k with
      | zero => intro G _; rfl
      | succ k ihk =>
        intro G hG
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ihk hG]
        ext u
        exact pderiv_smul a₁ (iter_pderiv_mem_polySpan (Fin.last (s + 1)) k hG) (Fin.last (s + 1)) u
    rw [hstep, hsmul_iter r hcomp_mem, ih hdH_mem]
    ext u
    simp only [Pi.smul_apply, smul_eq_mul, pow_succ']
    ring

open Classical in
/-- Chain rule for `H ∘ flatCoordExt` with respect to an earlier variable `u i.castSucc`
(`i : Fin (s + 1)`). -/
lemma pderiv_castSucc_comp_flatCoordExt {m s K : ℕ} (emb : Fin (s + 1) → Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) (a₀ a₁ : ℝ) (i : Fin (s + 1))
    {H : (Fin (((s + 1) + (s + 1)) + 1) → ℝ) → ℝ}
    (hH : H ∈ polySpan (((s + 1) + (s + 1)) + 1) K) (u : Fin (s + 2) → ℝ) :
    pderiv i.castSucc (fun v ↦ H (flatCoordExt emb f a₀ a₁ v)) u =
      pderiv (Fin.castAdd (s + 1) i).castSucc H (flatCoordExt emb f a₀ a₁ u) +
        (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) *
          pderiv (Fin.natAdd (s + 1) i).castSucc H (flatCoordExt emb f a₀ a₁ u) := by
  let j₁ : Fin (((s + 1) + (s + 1)) + 1) := (Fin.castAdd (s + 1) i).castSucc
  let j₂ : Fin (((s + 1) + (s + 1)) + 1) := (Fin.natAdd (s + 1) i).castSucc
  let wm : ℝ := f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)
  let Φ' : Fin (((s + 1) + (s + 1)) + 1) → ℝ := Pi.single j₁ 1 + Pi.single j₂ wm
  have hj₁₂ : j₁ ≠ j₂ := by
    intro h
    have hval := congr_arg Fin.val h
    simp only [j₁, j₂, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have hΦ : ∀ j : Fin (((s + 1) + (s + 1)) + 1),
      HasDerivAt (fun t : ℝ ↦ flatCoordExt emb f a₀ a₁ (Function.update u i.castSucc t) j)
        (Φ' j) (u i.castSucc) := by
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have hconst : (fun t : ℝ ↦ flatCoordExt emb f a₀ a₁
          (Function.update u i.castSucc t) (Fin.last ((s + 1) + (s + 1)))) =
          fun _ ↦ a₀ + a₁ * u (Fin.last (s + 1)) := by
        ext t
        simp only [flatCoordExt, Fin.lastCases_last,
          Function.update_of_ne (Fin.castSucc_ne_last i).symm]
      rw [hconst]
      have h0 : Φ' (Fin.last ((s + 1) + (s + 1))) = 0 := by
        simp only [Φ', Pi.add_apply]
        rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm, add_zero]
      rw [h0]
      exact hasDerivAt_const _ _
    · refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k
      · by_cases hli : l = i
        · subst hli
          have hfun : (fun t : ℝ ↦ flatCoordExt emb f a₀ a₁
              (Function.update u l.castSucc t) (Fin.castAdd (s + 1) l).castSucc) = id := by
            ext t
            simp only [flatCoordExt, flatCoordTwo, Fin.lastCases_castSucc, Fin.addCases_left,
              Function.update_self, id]
          have hval : Φ' (Fin.castAdd (s + 1) l).castSucc = 1 := by
            simp only [Φ', Pi.add_apply]
            rw [Pi.single_eq_same, Pi.single_eq_of_ne hj₁₂, add_zero]
          rw [hfun, hval]
          exact hasDerivAt_id _
        · have hne_cs : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_inj.mp h)
          have hconst : (fun t : ℝ ↦ flatCoordExt emb f a₀ a₁
              (Function.update u i.castSucc t) (Fin.castAdd (s + 1) l).castSucc) =
              fun _ ↦ u l.castSucc := by
            ext t
            simp only [flatCoordExt, flatCoordTwo, Fin.lastCases_castSucc, Fin.addCases_left,
              Function.update_of_ne hne_cs]
          have hne₁ : (Fin.castAdd (s + 1) l).castSucc ≠ j₁ := by
            intro h
            exact hli (Fin.castAdd_inj.mp (Fin.castSucc_inj.mp h))
          have hne₂ : (Fin.castAdd (s + 1) l).castSucc ≠ j₂ := by
            intro h
            have hval := congr_arg Fin.val h
            simp only [j₂, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd] at hval
            omega
          have hval : Φ' (Fin.castAdd (s + 1) l).castSucc = 0 := by
            simp only [Φ', Pi.add_apply]
            rw [Pi.single_eq_of_ne hne₁, Pi.single_eq_of_ne hne₂, add_zero]
          rw [hconst, hval]
          exact hasDerivAt_const _ _
      · by_cases hli : l = i
        · subst hli
          let vc : ℝ := f.2.ofLp (emb l).castSucc + f.1.ofLp (emb l).castSucc
          have hfun : (fun t : ℝ ↦ flatCoordExt emb f a₀ a₁
              (Function.update u l.castSucc t) (Fin.natAdd (s + 1) l).castSucc) =
              fun t ↦ vc + wm * t := by
            ext t
            simp only [flatCoordExt, flatCoordTwo, Fin.lastCases_castSucc, Fin.addCases_right,
              Function.update_self, vc, wm]
          have hval : Φ' (Fin.natAdd (s + 1) l).castSucc = wm := by
            simp only [Φ', Pi.add_apply]
            rw [Pi.single_eq_of_ne hj₁₂.symm, Pi.single_eq_same, zero_add]
          rw [hfun, hval]
          simpa using ((hasDerivAt_id (u l.castSucc)).const_mul wm).const_add vc
        · have hne_cs : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_inj.mp h)
          let vc : ℝ := f.2.ofLp (emb l).castSucc + f.1.ofLp (emb l).castSucc
          have hconst : (fun t : ℝ ↦ flatCoordExt emb f a₀ a₁
              (Function.update u i.castSucc t) (Fin.natAdd (s + 1) l).castSucc) =
              fun _ ↦ vc + wm * u l.castSucc := by
            ext t
            simp only [flatCoordExt, flatCoordTwo, Fin.lastCases_castSucc, Fin.addCases_right,
              Function.update_of_ne hne_cs, vc, wm]
          have hne₁ : (Fin.natAdd (s + 1) l).castSucc ≠ j₁ := by
            intro h
            have hval := congr_arg Fin.val h
            simp only [j₁, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd] at hval
            omega
          have hne₂ : (Fin.natAdd (s + 1) l).castSucc ≠ j₂ := by
            intro h
            have hval := congr_arg Fin.val h
            simp only [j₂, Fin.val_castSucc, Fin.val_natAdd] at hval
            exact hli (Fin.ext (by omega))
          have hval : Φ' (Fin.natAdd (s + 1) l).castSucc = 0 := by
            simp only [Φ', Pi.add_apply]
            rw [Pi.single_eq_of_ne hne₁, Pi.single_eq_of_ne hne₂, add_zero]
          rw [hconst, hval]
          exact hasDerivAt_const _ _
  rw [pderiv_comp_eq_sum hH (flatCoordExt emb f a₀ a₁) i.castSucc u Φ' hΦ]
  simp only [Φ', Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j₁]
    · simp only [Pi.single_eq_same, one_mul, j₁]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [Finset.sum_eq_single j₂]
    · simp only [Pi.single_eq_same, j₂, wm]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h'; exact absurd (Finset.mem_univ _) h'

/-- The three `(2s + 3)`-coordinate maps extending `coordTwo emb` by `x_c`, `y_c`, and `x_c + y_c`. -/
def coordOne {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (z : ℝ^m × ℝ^(m + 1)) : Fin (((s + 1) + (s + 1)) + 1) → ℝ :=
  Fin.lastCases (z.1.ofLp c) (coordTwo emb z)

def coordY {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (z : ℝ^m × ℝ^(m + 1)) : Fin (((s + 1) + (s + 1)) + 1) → ℝ :=
  Fin.lastCases (z.2.ofLp c.castSucc) (coordTwo emb z)

def coordZ {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (z : ℝ^m × ℝ^(m + 1)) : Fin (((s + 1) + (s + 1)) + 1) → ℝ :=
  Fin.lastCases (z.1.ofLp c + z.2.ofLp c.castSucc) (coordTwo emb z)

/-- The corresponding flat parameterizations as specializations of `flatCoordExt`. -/
def flatCoordOne {m s : ℕ} (emb : Fin (s + 1) → Fin m) (f : ℝ^(m + 1) × ℝ^(m + 1)) :
    (Fin (s + 2) → ℝ) → (Fin (((s + 1) + (s + 1)) + 1) → ℝ) :=
  flatCoordExt emb f 0 1

def flatCoordY {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m) (f : ℝ^(m + 1) × ℝ^(m + 1)) :
    (Fin (s + 2) → ℝ) → (Fin (((s + 1) + (s + 1)) + 1) → ℝ) :=
  flatCoordExt emb f (f.2.ofLp c.castSucc + f.1.ofLp c.castSucc)
    (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m))

def flatCoordZ {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m) (f : ℝ^(m + 1) × ℝ^(m + 1)) :
    (Fin (s + 2) → ℝ) → (Fin (((s + 1) + (s + 1)) + 1) → ℝ) :=
  flatCoordExt emb f (f.2.ofLp c.castSucc + f.1.ofLp c.castSucc)
    (1 + (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)))

lemma coordOne_eq_flatCoordOne {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ Flat f.1 f.2) :
    coordOne emb c z = flatCoordOne emb f (flatProjEmb (Fin.lastCases c emb) z) := by
  ext idx
  refine Fin.lastCases ?_ (fun j ↦ ?_) idx
  · simp [coordOne, flatCoordOne, flatCoordExt]
  · simp only [coordOne, flatCoordOne, flatCoordExt, Fin.lastCases_castSucc,
      flatProjEmb_lastCases_castSucc]
    exact congr_fun (coordTwo_eq_flatCoordTwo emb f hz) j

lemma coordY_eq_flatCoordY {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ Flat f.1 f.2) :
    coordY emb c z = flatCoordY emb c f (flatProjEmb (Fin.lastCases c emb) z) := by
  ext idx
  refine Fin.lastCases ?_ (fun j ↦ ?_) idx
  · simp only [coordY, flatCoordY, flatCoordExt, Fin.lastCases_last, flatProjEmb_lastCases_last]
    have hz_eq : z.2 = (flatParam f.1 f.2 z.1).2 := mem_flat_iff.mp hz
    rw [hz_eq, flatParam_snd_castSucc]
  · simp only [coordY, flatCoordY, flatCoordExt, Fin.lastCases_castSucc,
      flatProjEmb_lastCases_castSucc]
    exact congr_fun (coordTwo_eq_flatCoordTwo emb f hz) j

lemma coordZ_eq_flatCoordZ {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ Flat f.1 f.2) :
    coordZ emb c z = flatCoordZ emb c f (flatProjEmb (Fin.lastCases c emb) z) := by
  ext idx
  refine Fin.lastCases ?_ (fun j ↦ ?_) idx
  · simp only [coordZ, flatCoordZ, flatCoordExt, Fin.lastCases_last, flatProjEmb_lastCases_last]
    have hz_eq : z.2 = (flatParam f.1 f.2 z.1).2 := mem_flat_iff.mp hz
    rw [hz_eq, flatParam_snd_castSucc]
    ring
  · simp only [coordZ, flatCoordZ, flatCoordExt, Fin.lastCases_castSucc,
      flatProjEmb_lastCases_castSucc]
    exact congr_fun (coordTwo_eq_flatCoordTwo emb f hz) j

/-- Full `(2m + 1)`-coordinate flat parameterization at the Top Stage. -/
def flatCoordTop {m : ℕ} (f : ℝ^(m + 1) × ℝ^(m + 1)) (u : Fin m → ℝ) :
    Fin (m + (m + 1)) → ℝ :=
  coordVec (flatParam f.1 f.2 (WithLp.toLp 2 u))

lemma coordVec_eq_flatCoordTop {m : ℕ} (f : ℝ^(m + 1) × ℝ^(m + 1))
    {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ Flat f.1 f.2) :
    coordVec z = flatCoordTop f z.1.ofLp := by
  have hz_eq : z = flatParam f.1 f.2 (WithLp.toLp 2 z.1.ofLp) := by
    refine Prod.ext rfl ?_
    exact mem_flat_iff.mp hz
  exact congr_arg coordVec hz_eq

lemma flatCoordTop_mem_polySpan {m : ℕ} (f : ℝ^(m + 1) × ℝ^(m + 1))
    (idx : Fin (m + (m + 1))) :
    (fun u : Fin m → ℝ ↦ flatCoordTop f u idx) ∈ polySpan m 1 :=
  coordVec_flatParam_mem_polySpan f.1 f.2 idx

lemma comp_flatCoordTop_mem_polySpan {m K : ℕ} (f : ℝ^(m + 1) × ℝ^(m + 1))
    {H : (Fin (m + (m + 1)) → ℝ) → ℝ} (hH : H ∈ polySpan (m + (m + 1)) K) :
    (fun u : Fin m → ℝ ↦ H (flatCoordTop f u)) ∈ polySpan m K :=
  comp_mem_polySpan (fun idx u ↦ flatCoordTop f u idx) (flatCoordTop_mem_polySpan f) hH

open Classical in
/-- Chain rule for `H ∘ flatCoordTop` with respect to coordinate `i : Fin m`. -/
lemma pderiv_comp_flatCoordTop {m K : ℕ} (f : ℝ^(m + 1) × ℝ^(m + 1)) (i : Fin m)
    {H : (Fin (m + (m + 1)) → ℝ) → ℝ} (hH : H ∈ polySpan (m + (m + 1)) K)
    (u : Fin m → ℝ) :
    pderiv i (fun v ↦ H (flatCoordTop f v)) u =
      pderiv (Fin.castAdd (m + 1) i) H (flatCoordTop f u) +
        (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) *
          pderiv (Fin.natAdd m i.castSucc) H (flatCoordTop f u) -
        (f.2.ofLp i.castSucc - f.1.ofLp i.castSucc) *
          pderiv (Fin.natAdd m (Fin.last m)) H (flatCoordTop f u) := by
  let j₁ : Fin (m + (m + 1)) := Fin.castAdd (m + 1) i
  let j₂ : Fin (m + (m + 1)) := Fin.natAdd m i.castSucc
  let j₃ : Fin (m + (m + 1)) := Fin.natAdd m (Fin.last m)
  let wm : ℝ := f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)
  let wi : ℝ := f.2.ofLp i.castSucc - f.1.ofLp i.castSucc
  let Φ' : Fin (m + (m + 1)) → ℝ :=
    Pi.single j₁ 1 + Pi.single j₂ wm + Pi.single j₃ (-wi)
  have hj₁₂ : j₁ ≠ j₂ := by
    intro h; have hv := congr_arg Fin.val h
    simp only [j₁, j₂, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc] at hv; omega
  have hj₁₃ : j₁ ≠ j₃ := by
    intro h; have hv := congr_arg Fin.val h
    simp only [j₁, j₃, Fin.val_castAdd, Fin.val_natAdd, Fin.val_last] at hv; omega
  have hj₂₃ : j₂ ≠ j₃ := by
    intro h; have hv := congr_arg Fin.val h
    simp only [j₂, j₃, Fin.val_natAdd, Fin.val_castSucc, Fin.val_last] at hv; omega
  have hΦ : ∀ j : Fin (m + (m + 1)),
      HasDerivAt (fun t : ℝ ↦ flatCoordTop f (Function.update u i t) j) (Φ' j) (u i) := by
    intro j
    refine Fin.addCases (fun l ↦ ?_) (fun k ↦ ?_) j
    · by_cases hli : l = i
      · subst hli
        have hfun : (fun t : ℝ ↦ flatCoordTop f (Function.update u l t) (Fin.castAdd (m + 1) l)) =
            id := by
          ext t
          simp only [flatCoordTop, coordVec, Fin.addCases_left, flatParam, Function.update_self, id]
        have hval : Φ' (Fin.castAdd (m + 1) l) = 1 := by
          simp only [Φ', Pi.add_apply]
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hj₁₂, Pi.single_eq_of_ne hj₁₃]
          ring
        rw [hfun, hval]
        exact hasDerivAt_id _
      · have hconst : (fun t : ℝ ↦ flatCoordTop f (Function.update u i t) (Fin.castAdd (m + 1) l)) =
            fun _ ↦ u l := by
          ext t
          simp only [flatCoordTop, coordVec, Fin.addCases_left, flatParam, Function.update_of_ne hli]
        have hne₁ : Fin.castAdd (m + 1) l ≠ j₁ := fun h ↦ hli (Fin.castAdd_inj.mp h)
        have hne₂ : Fin.castAdd (m + 1) l ≠ j₂ := by
          intro h; have hv := congr_arg Fin.val h
          simp only [j₂, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc] at hv; omega
        have hne₃ : Fin.castAdd (m + 1) l ≠ j₃ := by
          intro h; have hv := congr_arg Fin.val h
          simp only [j₃, Fin.val_castAdd, Fin.val_natAdd, Fin.val_last] at hv; omega
        have hval : Φ' (Fin.castAdd (m + 1) l) = 0 := by
          simp only [Φ', Pi.add_apply]
          rw [Pi.single_eq_of_ne hne₁, Pi.single_eq_of_ne hne₂, Pi.single_eq_of_ne hne₃]
          ring
        rw [hconst, hval]
        exact hasDerivAt_const _ _
    · refine Fin.lastCases ?_ (fun l ↦ ?_) k
      · let vm : ℝ := f.2.ofLp (Fin.last m) + f.1.ofLp (Fin.last m)
        let C : ℝ := ∑ l ∈ Finset.univ.erase i,
          (f.2.ofLp l.castSucc - f.1.ofLp l.castSucc) * u l
        have hfun : (fun t : ℝ ↦ flatCoordTop f (Function.update u i t) (Fin.natAdd m (Fin.last m))) =
            fun t ↦ (vm - C) + (-wi) * t := by
          ext t
          simp only [flatCoordTop, coordVec, Fin.addCases_right, flatParam_snd_last]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [Function.update_self, vm, wi]
          have hsum_eq : ∑ l ∈ Finset.univ.erase i,
              (f.2.ofLp l.castSucc - f.1.ofLp l.castSucc) * Function.update u i t l = C := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
          rw [hsum_eq]
          ring
        have hval : Φ' (Fin.natAdd m (Fin.last m)) = -wi := by
          simp only [Φ', Pi.add_apply]
          rw [Pi.single_eq_of_ne hj₁₃.symm, Pi.single_eq_of_ne hj₂₃.symm, Pi.single_eq_same]
          ring
        rw [hfun, hval]
        simpa using ((hasDerivAt_id (u i)).const_mul (-wi)).const_add (vm - C)
      · by_cases hli : l = i
        · subst hli
          let vc : ℝ := f.2.ofLp l.castSucc + f.1.ofLp l.castSucc
          have hfun : (fun t : ℝ ↦ flatCoordTop f (Function.update u l t) (Fin.natAdd m l.castSucc)) =
              fun t ↦ vc + wm * t := by
            ext t
            simp only [flatCoordTop, coordVec, Fin.addCases_right, flatParam_snd_castSucc,
              Function.update_self, vc, wm]
          have hval : Φ' (Fin.natAdd m l.castSucc) = wm := by
            simp only [Φ', Pi.add_apply]
            rw [Pi.single_eq_of_ne hj₁₂.symm, Pi.single_eq_same, Pi.single_eq_of_ne hj₂₃]
            ring
          rw [hfun, hval]
          simpa using ((hasDerivAt_id (u l)).const_mul wm).const_add vc
        · let vc : ℝ := f.2.ofLp l.castSucc + f.1.ofLp l.castSucc
          have hconst : (fun t : ℝ ↦ flatCoordTop f (Function.update u i t) (Fin.natAdd m l.castSucc)) =
              fun _ ↦ vc + wm * u l := by
            ext t
            simp only [flatCoordTop, coordVec, Fin.addCases_right, flatParam_snd_castSucc,
              Function.update_of_ne hli, vc, wm]
          have hne₁ : Fin.natAdd m l.castSucc ≠ j₁ := by
            intro h; have hv := congr_arg Fin.val h
            simp only [j₁, Fin.val_natAdd, Fin.val_castAdd, Fin.val_castSucc] at hv; omega
          have hne₂ : Fin.natAdd m l.castSucc ≠ j₂ := by
            intro h; have hv := congr_arg Fin.val h
            simp only [j₂, Fin.val_natAdd, Fin.val_castSucc] at hv
            exact hli (Fin.ext (by omega))
          have hne₃ : Fin.natAdd m l.castSucc ≠ j₃ := by
            intro h; have hv := congr_arg Fin.val h
            simp only [j₃, Fin.val_natAdd, Fin.val_castSucc, Fin.val_last] at hv; omega
          have hval : Φ' (Fin.natAdd m l.castSucc) = 0 := by
            simp only [Φ', Pi.add_apply]
            rw [Pi.single_eq_of_ne hne₁, Pi.single_eq_of_ne hne₂, Pi.single_eq_of_ne hne₃]
            ring
          rw [hconst, hval]
          exact hasDerivAt_const _ _
  rw [pderiv_comp_eq_sum hH (flatCoordTop f) i u Φ' hΦ]
  simp only [Φ', Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hs₁ : ∑ j : Fin (m + (m + 1)),
      (Pi.single j₁ (1 : ℝ) : Fin (m + (m + 1)) → ℝ) j * pderiv j H (flatCoordTop f u) =
      pderiv j₁ H (flatCoordTop f u) := by
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hs₂ : ∑ j : Fin (m + (m + 1)),
      (Pi.single j₂ wm : Fin (m + (m + 1)) → ℝ) j * pderiv j H (flatCoordTop f u) =
      wm * pderiv j₂ H (flatCoordTop f u) := by
    rw [Finset.sum_eq_single j₂]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hs₃ : ∑ j : Fin (m + (m + 1)),
      (Pi.single j₃ (-wi) : Fin (m + (m + 1)) → ℝ) j * pderiv j H (flatCoordTop f u) =
      -wi * pderiv j₃ H (flatCoordTop f u) := by
    rw [Finset.sum_eq_single j₃]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hs₁, hs₂, hs₃]
  dsimp [j₁, j₂, j₃, wm, wi]
  ring

/-- If `z ∈ Flat a p` and all `m` tangent directional derivatives of `Hyperplane α beta c` vanish,
then `Flat a p ⊆ Hyperplane α beta (⟪α, z.1⟫_ℝ + ⟪beta, z.2⟫_ℝ)`. -/
lemma flat_subset_hyperplane_of_tangent_eq_zero {m : ℕ} {a p : ℝ^(m + 1)}
    {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ Flat a p) {α : ℝ^m} {beta : ℝ^(m + 1)}
    (htang : ∀ i : Fin m,
      α.ofLp i + (p.ofLp (Fin.last m) - a.ofLp (Fin.last m)) * beta.ofLp i.castSucc -
        (p.ofLp i.castSucc - a.ofLp i.castSucc) * beta.ofLp (Fin.last m) = 0) :
    Flat a p ⊆ Hyperplane α beta (⟪α, z.1⟫_ℝ + ⟪beta, z.2⟫_ℝ) := by
  intro w hw
  rw [mem_flat_iff] at hz hw
  change ⟪α, w.1⟫_ℝ + ⟪beta, w.2⟫_ℝ = ⟪α, z.1⟫_ℝ + ⟪beta, z.2⟫_ℝ
  have hwz : w.2 - z.2 = -skewAct (w.1 - z.1) (p - a) := by
    rw [hw, hz]
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change (p + a - skewAct w.1 (p - a)).ofLp (Fin.last m) -
        (p + a - skewAct z.1 (p - a)).ofLp (Fin.last m) =
        -(skewAct (w.1 - z.1) (p - a)).ofLp (Fin.last m)
      rw [PiLp.sub_apply, PiLp.sub_apply, skewAct_ofLp_last, skewAct_ofLp_last, skewAct_ofLp_last]
      simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    · simp only [PiLp.sub_apply, PiLp.neg_apply, skewAct_ofLp_castSucc]
      ring
  have hdiff : (⟪α, w.1⟫_ℝ + ⟪beta, w.2⟫_ℝ) - (⟪α, z.1⟫_ℝ + ⟪beta, z.2⟫_ℝ) =
      ⟪α, w.1 - z.1⟫_ℝ + ⟪beta, w.2 - z.2⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right]
    ring
  have hzero : ⟪α, w.1 - z.1⟫_ℝ + ⟪beta, w.2 - z.2⟫_ℝ = 0 := by
    rw [hwz, inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial,
      dotProduct, dotProduct, Fin.sum_univ_castSucc, skewAct_ofLp_last]
    simp only [skewAct_ofLp_castSucc, PiLp.sub_apply]
    have hsum_last : (∑ i : Fin m, (p.ofLp i.castSucc - a.ofLp i.castSucc) *
        (w.1.ofLp i - z.1.ofLp i)) * beta.ofLp (Fin.last m) =
        ∑ i : Fin m, (w.1.ofLp i - z.1.ofLp i) *
          ((p.ofLp i.castSucc - a.ofLp i.castSucc) * beta.ofLp (Fin.last m)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_last, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := htang i
    calc (w.1.ofLp i - z.1.ofLp i) * α.ofLp i +
        -(-(p.ofLp (Fin.last m) - a.ofLp (Fin.last m)) * (w.1.ofLp i - z.1.ofLp i) *
            beta.ofLp i.castSucc +
          (w.1.ofLp i - z.1.ofLp i) *
            ((p.ofLp i.castSucc - a.ofLp i.castSucc) * beta.ofLp (Fin.last m)))
        = (w.1.ofLp i - z.1.ofLp i) *
            (α.ofLp i + (p.ofLp (Fin.last m) - a.ofLp (Fin.last m)) * beta.ofLp i.castSucc -
              (p.ofLp i.castSucc - a.ofLp i.castSucc) * beta.ofLp (Fin.last m)) := by ring
      _ = (w.1.ofLp i - z.1.ofLp i) * 0 := by rw [hi]
      _ = 0 := mul_zero _
  linarith

open Classical in
/-- At any point `z` where the full gradient of `H ∈ polySpan (m + (m + 1)) K` is nonzero, at most
`2 * distinctDistances P + 1` flats `f ∈ P ×ˢ P` through `z` can have vanishing restricted
gradient `∀ i : Fin m, pderiv i (H ∘ flatCoordTop f) z.1.ofLp = 0`. -/
theorem card_flats_through_point_pderiv_top_eq_zero_le {m K : ℕ} (P : Finset (ℝ^(m + 1)))
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P)
    (z : ℝ^m × ℝ^(m + 1)) {H : (Fin (m + (m + 1)) → ℝ) → ℝ}
    (hH : H ∈ polySpan (m + (m + 1)) K)
    (hgrad_nz : ∃ j : Fin (m + (m + 1)), pderiv j H (coordVec z) ≠ 0) :
    #{f ∈ F | z ∈ Flat f.1 f.2 ∧
      ∀ i : Fin m, pderiv i (fun v ↦ H (flatCoordTop f v)) z.1.ofLp = 0} ≤
      2 * distinctDistances P + 1 := by
  let α : ℝ^m := WithLp.toLp 2 (fun i : Fin m ↦ pderiv (Fin.castAdd (m + 1) i) H (coordVec z))
  let beta : ℝ^(m + 1) :=
    WithLp.toLp 2 (fun j : Fin (m + 1) ↦ pderiv (Fin.natAdd m j) H (coordVec z))
  have hαβ : (α, beta) ≠ (0, 0) := by
    rcases hgrad_nz with ⟨j, hj⟩
    intro h0
    rcases Prod.mk.injEq α beta 0 0 ▸ h0 with ⟨hα0, hβ0⟩
    revert hj
    refine Fin.addCases (fun i hj ↦ ?_) (fun k hj ↦ ?_) j
    · exact hj (congr_fun (congr_arg WithLp.ofLp hα0) i)
    · exact hj (congr_fun (congr_arg WithLp.ofLp hβ0) k)
  refine (Finset.card_le_card ?_).trans
    (card_flats_through_point_subset_hyperplane_le P hgen z
      (c := ⟪α, z.1⟫_ℝ + ⟪beta, z.2⟫_ℝ) hαβ)
  intro f hf
  simp only [Finset.mem_filter] at hf ⊢
  refine ⟨hF hf.1, hf.2.1, ?_⟩
  refine flat_subset_hyperplane_of_tangent_eq_zero hf.2.1 fun i ↦ ?_
  have hi := hf.2.2 i
  rw [pderiv_comp_flatCoordTop f i hH z.1.ofLp, ← coordVec_eq_flatCoordTop f hf.2.1] at hi
  exact hi

/- ### 3. `coordYOnly`, Slope Quadratic Root Bound, and Wall Stratification Lemmas -/

/-- The `(s + 2)`-coordinate map `(x_{emb 0}, ..., x_{emb s}, y_c)`. -/
def coordYOnly {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (z : ℝ^m × ℝ^(m + 1)) : Fin (s + 2) → ℝ :=
  Fin.lastCases (z.2.ofLp c.castSucc) (flatProjEmb emb z)

/-- Flat parameterization of `coordYOnly emb c` in terms of `u = flatProjEmb (Fin.lastCases c emb) z`. -/
def flatCoordYOnly {m s : ℕ} (c : Fin m) (f : ℝ^(m + 1) × ℝ^(m + 1))
    (u : Fin (s + 2) → ℝ) : Fin (s + 2) → ℝ :=
  Fin.lastCases
    ((f.2.ofLp c.castSucc + f.1.ofLp c.castSucc) +
      (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) * u (Fin.last (s + 1)))
    (fun i ↦ u i.castSucc)

lemma coordYOnly_eq_flatCoordYOnly {m s : ℕ} (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ Flat f.1 f.2) :
    coordYOnly emb c z = flatCoordYOnly c f (flatProjEmb (Fin.lastCases c emb) z) := by
  ext idx
  refine Fin.lastCases ?_ (fun i ↦ ?_) idx
  · simp only [coordYOnly, flatCoordYOnly, Fin.lastCases_last, flatProjEmb_lastCases_last]
    have hz_eq : z.2 = (flatParam f.1 f.2 z.1).2 := mem_flat_iff.mp hz
    rw [hz_eq, flatParam_snd_castSucc]
  · simp only [coordYOnly, flatCoordYOnly, Fin.lastCases_castSucc, flatProjEmb_lastCases_castSucc]

lemma flatCoordYOnly_mem_polySpan {m s : ℕ} (c : Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) (idx : Fin (s + 2)) :
    (fun u : Fin (s + 2) → ℝ ↦ flatCoordYOnly c f u idx) ∈ polySpan (s + 2) 1 := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) idx
  · simp only [flatCoordYOnly, Fin.lastCases_last]
    exact affine_coord_mem_polySpan (s + 2)
      (f.2.ofLp c.castSucc + f.1.ofLp c.castSucc)
      (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) (Fin.last (s + 1))
  · simp only [flatCoordYOnly, Fin.lastCases_castSucc]
    exact coord_mem_polySpan (s + 2) i.castSucc

lemma comp_flatCoordYOnly_mem_polySpan {m s K : ℕ} (c : Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) {H : (Fin (s + 2) → ℝ) → ℝ} (hH : H ∈ polySpan (s + 2) K) :
    (fun u : Fin (s + 2) → ℝ ↦ H (flatCoordYOnly c f u)) ∈ polySpan (s + 2) K :=
  comp_mem_polySpan (fun idx u ↦ flatCoordYOnly c f u idx) (flatCoordYOnly_mem_polySpan c f) hH

open Classical in
lemma pderiv_last_comp_flatCoordYOnly {m s K : ℕ} (c : Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) {H : (Fin (s + 2) → ℝ) → ℝ}
    (hH : H ∈ polySpan (s + 2) K) (u : Fin (s + 2) → ℝ) :
    pderiv (Fin.last (s + 1)) (fun v ↦ H (flatCoordYOnly c f v)) u =
      (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) *
        pderiv (Fin.last (s + 1)) H (flatCoordYOnly c f u) := by
  let j_last : Fin (s + 2) := Fin.last (s + 1)
  let wm : ℝ := f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)
  let Φ' : Fin (s + 2) → ℝ := Pi.single j_last wm
  have hΦ : ∀ j : Fin (s + 2),
      HasDerivAt (fun t : ℝ ↦ flatCoordYOnly c f (Function.update u j_last t) j)
        (Φ' j) (u j_last) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [flatCoordYOnly, Fin.lastCases_last, j_last, Function.update_self, Φ',
        Pi.single_eq_same]
      simpa using ((hasDerivAt_id (u (Fin.last (s + 1)))).const_mul wm).const_add
        (f.2.ofLp c.castSucc + f.1.ofLp c.castSucc)
    · have hconst : (fun t : ℝ ↦ flatCoordYOnly c f (Function.update u j_last t) i.castSucc) =
          fun _ ↦ u i.castSucc := by
        ext t
        simp only [flatCoordYOnly, Fin.lastCases_castSucc, j_last,
          Function.update_of_ne (Fin.castSucc_ne_last i)]
      rw [hconst]
      simp only [Φ', j_last, Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
      exact hasDerivAt_const _ _
  rw [pderiv_comp_eq_sum hH (flatCoordYOnly c f) j_last u Φ' hΦ]
  rw [Finset.sum_eq_single j_last]
  · simp [Φ', j_last, wm]
  · intro j _ hj; simp [Φ', hj]
  · intro h'; exact absurd (Finset.mem_univ _) h'

open Classical in
lemma pderiv_castSucc_comp_flatCoordYOnly {m s K : ℕ} (c : Fin m)
    (f : ℝ^(m + 1) × ℝ^(m + 1)) (i : Fin (s + 1)) {H : (Fin (s + 2) → ℝ) → ℝ}
    (hH : H ∈ polySpan (s + 2) K) (u : Fin (s + 2) → ℝ) :
    pderiv i.castSucc (fun v ↦ H (flatCoordYOnly c f v)) u =
      pderiv i.castSucc H (flatCoordYOnly c f u) := by
  let Φ' : Fin (s + 2) → ℝ := Pi.single i.castSucc 1
  have hΦ : ∀ j : Fin (s + 2),
      HasDerivAt (fun t : ℝ ↦ flatCoordYOnly c f (Function.update u i.castSucc t) j)
        (Φ' j) (u i.castSucc) := by
    intro j
    refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · have hconst : (fun t : ℝ ↦ flatCoordYOnly c f (Function.update u i.castSucc t)
          (Fin.last (s + 1))) =
          fun _ ↦ (f.2.ofLp c.castSucc + f.1.ofLp c.castSucc) +
            (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) * u (Fin.last (s + 1)) := by
        ext t
        simp only [flatCoordYOnly, Fin.lastCases_last,
          Function.update_of_ne (Fin.castSucc_ne_last i).symm]
      rw [hconst]
      simp only [Φ', Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
      exact hasDerivAt_const _ _
    · by_cases hli : l = i
      · subst hli
        have hfun : (fun t : ℝ ↦ flatCoordYOnly c f (Function.update u l.castSucc t) l.castSucc) =
            id := by
          ext t
          simp only [flatCoordYOnly, Fin.lastCases_castSucc, Function.update_self, id]
        rw [hfun]
        simp only [Φ', Pi.single_eq_same]
        exact hasDerivAt_id _
      · have hne : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_inj.mp h)
        have hconst : (fun t : ℝ ↦ flatCoordYOnly c f (Function.update u i.castSucc t) l.castSucc) =
            fun _ ↦ u l.castSucc := by
          ext t
          simp only [flatCoordYOnly, Fin.lastCases_castSucc, Function.update_of_ne hne]
        rw [hconst]
        simp only [Φ', Pi.single_eq_of_ne hne]
        exact hasDerivAt_const _ _
  rw [pderiv_comp_eq_sum hH (flatCoordYOnly c f) i.castSucc u Φ' hΦ]
  rw [Finset.sum_eq_single i.castSucc]
  · simp [Φ']
  · intro j _ hj; simp [Φ', hj]
  · intro h'; exact absurd (Finset.mem_univ _) h'

open Classical in
/-- Any quadratic `a₂ * w ^ 2 + a₁ * w + a₀ = 0` with `a₂ ≠ 0 ∨ a₁ ≠ 0 ∨ a₀ ≠ 0` has at most `2`
real roots in any finite set `S : Finset ℝ`. -/
lemma card_roots_quadratic_le_two {a₂ a₁ a₀ : ℝ} (hnz : a₂ ≠ 0 ∨ a₁ ≠ 0 ∨ a₀ ≠ 0)
    (S : Finset ℝ) (hS : ∀ w ∈ S, a₂ * w ^ 2 + a₁ * w + a₀ = 0) :
    #S ≤ 2 := by
  by_cases h0 : S.Nonempty
  · rcases h0 with ⟨w₀, hw₀⟩
    rw [← Finset.card_erase_add_one hw₀]
    by_cases h1 : (S.erase w₀).Nonempty
    · rcases h1 with ⟨w₁, hw₁⟩
      have hw₁_ne : w₁ ≠ w₀ := (Finset.mem_erase.mp hw₁).1
      have hw₁_S : w₁ ∈ S := (Finset.mem_erase.mp hw₁).2
      have hsub : S.erase w₀ ⊆ {w₁} := by
        intro w₂ hw₂
        rw [Finset.mem_singleton]
        by_contra hw₂_ne₁
        have hw₂_ne₀ : w₂ ≠ w₀ := (Finset.mem_erase.mp hw₂).1
        have hw₂_S : w₂ ∈ S := (Finset.mem_erase.mp hw₂).2
        have eq₀ := hS w₀ hw₀
        have eq₁ := hS w₁ hw₁_S
        have eq₂ := hS w₂ hw₂_S
        have ha₂_mul : (w₁ - w₀) * (w₂ - w₀) * (w₂ - w₁) * a₂ = 0 := by
          linear_combination (w₁ - w₀) * eq₂ - (w₂ - w₀) * eq₁ + (w₂ - w₁) * eq₀
        have hd₁₀ : w₁ - w₀ ≠ 0 := sub_ne_zero.mpr hw₁_ne
        have hd₂₀ : w₂ - w₀ ≠ 0 := sub_ne_zero.mpr hw₂_ne₀
        have hd₂₁ : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr hw₂_ne₁
        have ha₂ : a₂ = 0 := by
          rcases mul_eq_zero.mp ha₂_mul with h | ha₂
          · exact False.elim ( mul_ne_zero (mul_ne_zero hd₁₀ hd₂₀) hd₂₁ h )
          · exact ha₂
        have ha₁_mul : (w₁ - w₀) * a₁ = 0 := by
          linear_combination eq₁ - eq₀ - (w₁ ^ 2 - w₀ ^ 2) * ha₂
        have ha₁ : a₁ = 0 := (mul_eq_zero.mp ha₁_mul).resolve_left hd₁₀
        have ha₀ : a₀ = 0 := by
          linear_combination eq₀ - w₀ ^ 2 * ha₂ - w₀ * ha₁
        rcases hnz with h | h | h
        · exact h ha₂
        · exact h ha₁
        · exact h ha₀
      have hle1 : #(S.erase w₀) ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h1]
      simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp h0]
    simp

open Classical in
/-- For a generic point set `P`, distinct flats in `F ⊆ P ×ˢ P` passing through a common point `z`
have distinct slopes `(f.2 - f.1).ofLp (Fin.last m)`. Consequently, at most `2` flats in `F`
through `z` can have slopes satisfying a nontrivial quadratic equation. -/
theorem card_flats_through_point_quadratic_slope_le_two {m : ℕ} (P : Finset (ℝ^(m + 1)))
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P)
    (z : ℝ^m × ℝ^(m + 1)) {a₂ a₁ a₀ : ℝ} (hnz : a₂ ≠ 0 ∨ a₁ ≠ 0 ∨ a₀ ≠ 0) :
    #{f ∈ F | z ∈ Flat f.1 f.2 ∧
      a₂ * (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) ^ 2 +
        a₁ * (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) + a₀ = 0} ≤ 2 := by
  let Ef := {f ∈ F | z ∈ Flat f.1 f.2 ∧
    a₂ * (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) ^ 2 +
      a₁ * (f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)) + a₀ = 0}
  let slope : ℝ^(m + 1) × ℝ^(m + 1) → ℝ := fun f ↦ f.2.ofLp (Fin.last m) - f.1.ofLp (Fin.last m)
  have hinj : Set.InjOn slope Ef := by
    intro f₁ hf₁ f₂ hf₂ hslope
    rw [Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
    by_contra hne
    rcases Finset.mem_product.mp (hF hf₁.1) with ⟨ha₁, hp₁⟩
    rcases Finset.mem_product.mp (hF hf₂.1) with ⟨ha₂, hp₂⟩
    have hdiff_eq : f₁.2 - f₁.1 = f₂.2 - f₂.1 := by
      by_contra hdiff_ne
      exact hgen f₁.1 ha₁ f₁.2 hp₁ f₂.1 ha₂ f₂.2 hp₂ hdiff_ne hslope
    have hempty := flat_inter_eq_empty_of_sub_eq hdiff_eq hne
    have hz_inter : z ∈ Flat f₁.1 f₁.2 ∩ Flat f₂.1 f₂.2 := ⟨hf₁.2.1, hf₂.2.1⟩
    rw [hempty] at hz_inter
    exact hz_inter
  rw [← Finset.card_image_of_injOn hinj]
  refine card_roots_quadratic_le_two hnz (Ef.image slope) fun w hw ↦ ?_
  rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
  exact (Finset.mem_filter.mp hf).2.2

open Classical in
/-- At any point `z` where `H₁ ∈ polySpan (((s + 1) + (s + 1)) + 1) K₁` has a nonzero partial
derivative wrt one of the first `2(s + 1)` coordinates (`k.castSucc`) and `H₂ ∈ polySpan (s + 2) K₂`
has a nonzero partial derivative wrt `Fin.last (s + 1)`, at most `2` flats `f ∈ F` through `z`
can have vanishing Jacobian determinant for `(H₁ ∘ flatCoordOne emb f, H₂ ∘ flatCoordYOnly c f)`. -/
theorem card_flats_through_point_jacDet_eq_zero_le_two {m s K₁ K₂ : ℕ}
    (P : Finset (ℝ^(m + 1)))
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P)
    (emb : Fin (s + 1) → Fin m) (c : Fin m) (z : ℝ^m × ℝ^(m + 1))
    {H₁ : (Fin (((s + 1) + (s + 1)) + 1) → ℝ) → ℝ}
    (hH₁ : H₁ ∈ polySpan (((s + 1) + (s + 1)) + 1) K₁)
    {H₂ : (Fin (s + 2) → ℝ) → ℝ} (hH₂ : H₂ ∈ polySpan (s + 2) K₂)
    (i : Fin (s + 1))
    (h₁_nz : pderiv (Fin.castAdd (s + 1) i).castSucc H₁ (coordOne emb c z) ≠ 0 ∨
      pderiv (Fin.natAdd (s + 1) i).castSucc H₁ (coordOne emb c z) ≠ 0)
    (h₂_nz : pderiv (Fin.last (s + 1)) H₂ (coordYOnly emb c z) ≠ 0) :
    #{f ∈ F | z ∈ Flat f.1 f.2 ∧
      jacDet i.castSucc (Fin.last (s + 1))
        (fun v ↦ H₁ (flatCoordOne emb f v))
        (fun v ↦ H₂ (flatCoordYOnly c f v))
        (flatProjEmb (Fin.lastCases c emb) z) = 0} ≤ 2 := by
  let α₁ := pderiv (Fin.castAdd (s + 1) i).castSucc H₁ (coordOne emb c z)
  let β₁ := pderiv (Fin.natAdd (s + 1) i).castSucc H₁ (coordOne emb c z)
  let γ₁ := pderiv (Fin.last ((s + 1) + (s + 1))) H₁ (coordOne emb c z)
  let α₂ := pderiv i.castSucc H₂ (coordYOnly emb c z)
  let γ₂ := pderiv (Fin.last (s + 1)) H₂ (coordYOnly emb c z)
  have hquad_nz : β₁ * γ₂ ≠ 0 ∨ α₁ * γ₂ ≠ 0 ∨ -(γ₁ * α₂) ≠ 0 := by
    rcases h₁_nz with hα₁ | hβ₁
    · exact Or.inr (Or.inl (mul_ne_zero hα₁ h₂_nz))
    · exact Or.inl (mul_ne_zero hβ₁ h₂_nz)
  refine (Finset.card_le_card ?_).trans
    (card_flats_through_point_quadratic_slope_le_two P hgen hF z hquad_nz)
  intro f hf
  simp only [Finset.mem_filter] at hf ⊢
  refine ⟨hf.1, hf.2.1, ?_⟩
  have hjac := hf.2.2
  let u := flatProjEmb (Fin.lastCases c emb) z
  have hd₁_i := pderiv_castSucc_comp_flatCoordExt emb f 0 1 i hH₁ u
  have hd₁_last := pderiv_last_comp_flatCoordExt emb f 0 1 hH₁ u
  have hd₂_i := pderiv_castSucc_comp_flatCoordYOnly c f i hH₂ u
  have hd₂_last := pderiv_last_comp_flatCoordYOnly c f hH₂ u
  change pderiv i.castSucc (fun v ↦ H₁ (flatCoordOne emb f v)) u *
      pderiv (Fin.last (s + 1)) (fun v ↦ H₂ (flatCoordYOnly c f v)) u -
      pderiv (Fin.last (s + 1)) (fun v ↦ H₁ (flatCoordOne emb f v)) u *
      pderiv i.castSucc (fun v ↦ H₂ (flatCoordYOnly c f v)) u = 0 at hjac
  rw [flatCoordOne, hd₁_i, hd₁_last, hd₂_i, hd₂_last,
    ← flatCoordOne, ← coordOne_eq_flatCoordOne emb c f hf.2.1,
    ← coordYOnly_eq_flatCoordYOnly emb c f hf.2.1] at hjac
  dsimp only [α₁, β₁, γ₁, α₂, γ₂]
  linear_combination hjac

open Classical in
/-- If `P ∈ polySpan (n + 1) (D + 1)`, then every partial derivative `pderiv j P` belongs to
`polySpan (n + 1) D` (degree drops by 1). -/
lemma pderiv_mem_polySpan_pred {n D : ℕ} (j : Fin (n + 1))
    {P : (Fin (n + 1) → ℝ) → ℝ} (hP : P ∈ polySpan (n + 1) (D + 1)) :
    pderiv j P ∈ polySpan (n + 1) D := by
  suffices h : ∃ dP ∈ polySpan (n + 1) D, ∀ x : Fin (n + 1) → ℝ,
      HasDerivAt (fun t : ℝ ↦ P (Function.update x j t)) (dP x) (x j) by
    rcases h with ⟨dP, hdP_mem, hdP_deriv⟩
    have heq : pderiv j P = dP := funext fun x ↦ (hdP_deriv x).deriv
    rwa [heq]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨α, hα, rfl⟩
    by_cases h0 : α j = 0
    · refine ⟨0, Submodule.zero_mem _, fun x ↦ ?_⟩
      let C : ℝ := ∏ i ∈ Finset.univ.erase j, (x i) ^ (α i)
      have hfun : (fun t : ℝ ↦ spaceMonom α (Function.update x j t)) = fun _ ↦ C := by
        ext t
        simp only [spaceMonom]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          Function.update_self, h0, pow_zero, one_mul]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hfun]
      simpa using hasDerivAt_const (x j) C
    · have hpos : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr h0
      let β : Fin (n + 1) → ℕ := Function.update α j (α j - 1)
      have hβ : ∑ i : Fin (n + 1), β i ≤ D := by
        have h1 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ j)
        have h2 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
        have h3 : ∑ i ∈ Finset.univ.erase j, β i = ∑ i ∈ Finset.univ.erase j, α i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
        have hβj : β j = α j - 1 := Function.update_self j (α j - 1) α
        omega
      refine ⟨(α j : ℝ) • spaceMonom β,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, hβ, rfl⟩), fun x ↦ ?_⟩
      let C : ℝ := ∏ i ∈ Finset.univ.erase j, (x i) ^ (α i)
      have hfun : (fun t : ℝ ↦ spaceMonom α (Function.update x j t)) =
          fun t ↦ t ^ (α j) * C := by
        ext t
        simp only [spaceMonom]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      have hval : ((α j : ℝ) • spaceMonom β) x =
          ((α j : ℝ) * (x j) ^ (α j - 1)) * C := by
        simp only [Pi.smul_apply, smul_eq_mul, spaceMonom, mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [β, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hfun, hval]
      exact (hasDerivAt_pow (α j) (x j)).mul_const C
  · refine ⟨0, Submodule.zero_mem _, fun x ↦ ?_⟩
    simpa using hasDerivAt_const (x j) (0 : ℝ)
  · rintro f₁ f₂ _ _ ⟨df₁, hdf₁, h₁⟩ ⟨df₂, hdf₂, h₂⟩
    refine ⟨df₁ + df₂, Submodule.add_mem _ hdf₁ hdf₂, fun x ↦ (h₁ x).add (h₂ x)⟩
  · rintro a f₁ _ ⟨df₁, hdf₁, h₁⟩
    refine ⟨a • df₁, Submodule.smul_mem _ a hdf₁, fun x ↦ (h₁ x).const_mul a⟩

open Classical in
/-- If all partial derivatives of `P ∈ polySpan n D` vanish identically on `ℝ^n`, then `P` is
constant (`∀ x, P x = P 0`). -/
lemma apply_eq_zero_apply_of_forall_pderiv_eq_zero {n D : ℕ} {P : (Fin n → ℝ) → ℝ}
    (hP : P ∈ polySpan n D) (h0 : ∀ j : Fin n, ∀ x : Fin n → ℝ, pderiv j P x = 0)
    (x : Fin n → ℝ) : P x = P 0 := by
  let γ : ℝ → (Fin n → ℝ) := fun t j ↦ t * x j
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ P (γ s)) 0 t := by
    intro t
    have hd := polySpan_hasDerivAt_comp hP γ x t fun j ↦ by
      simpa using (hasDerivAt_id t).mul_const (x j)
    have hsum0 : (∑ j : Fin n, x j * pderiv j P (γ t)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [h0 j (γ t), mul_zero]
    rwa [hsum0] at hd
  have hconst := is_const_of_deriv_eq_zero
    (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv) 1 0
  have hγ1 : γ 1 = x := by ext j; simp [γ]
  have hγ0 : γ 0 = 0 := by ext j; simp [γ]
  simpa [hγ1, hγ0] using hconst

open Classical in
/-- If `H ∈ polySpan (n + 1) D` has `∀ k : Fin n, ∀ x, pderiv k.castSucc H x = 0`, then `H`
depends only on its last coordinate `Fin.last n`, and `t ↦ H (Fin.lastCases (t 0) 0)` belongs
to `polySpan 1 D`. -/
lemma mem_polySpan_one_of_forall_pderiv_castSucc_eq_zero {n D : ℕ}
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : H ∈ polySpan (n + 1) D)
    (h0 : ∀ k : Fin n, ∀ x : Fin (n + 1) → ℝ, pderiv k.castSucc H x = 0) :
    (fun t : Fin 1 → ℝ ↦ H (Fin.lastCases (t 0) 0)) ∈ polySpan 1 D ∧
      ∀ x : Fin (n + 1) → ℝ, H x = H (Fin.lastCases (x (Fin.last n)) 0) := by
  constructor
  · let evalLast : ((Fin (n + 1) → ℝ) → ℝ) →ₗ[ℝ] ((Fin 1 → ℝ) → ℝ) :=
      { toFun := fun g t ↦ g (Fin.lastCases (t 0) 0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    change evalLast H ∈ polySpan 1 D
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hH
    · rintro _ ⟨α, hα, rfl⟩
      by_cases hall0 : ∀ k : Fin n, α k.castSucc = 0
      · let β : Fin 1 → ℕ := fun _ ↦ α (Fin.last n)
        have hβ : ∑ i : Fin 1, β i ≤ D := by
          simp only [β, Fin.sum_univ_one]
          rw [Fin.sum_univ_castSucc] at hα
          omega
        have heq : evalLast (spaceMonom α) = spaceMonom β := by
          ext t
          simp only [evalLast, LinearMap.coe_mk, AddHom.coe_mk, spaceMonom, β]
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_one]
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Pi.zero_apply]
          have hprod1 : (∏ k : Fin n, (0 : ℝ) ^ (α k.castSucc)) = 1 := by
            refine Finset.prod_eq_one fun k _ ↦ ?_
            rw [hall0 k, pow_zero]
          rw [hprod1, one_mul]
        rw [heq]
        exact Submodule.subset_span ⟨β, hβ, rfl⟩
      · push Not at hall0
        rcases hall0 with ⟨k₀, hk₀⟩
        have heq : evalLast (spaceMonom α) = 0 := by
          ext t
          simp only [evalLast, LinearMap.coe_mk, AddHom.coe_mk, spaceMonom, Pi.zero_apply]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀.castSucc),
            Fin.lastCases_castSucc, Pi.zero_apply, zero_pow hk₀, zero_mul]
        rw [heq]
        exact Submodule.zero_mem _
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro f₁ f₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c f₁ _ h₁; rw [map_smul]; exact Submodule.smul_mem _ c h₁
  · intro x
    let γ : ℝ → (Fin (n + 1) → ℝ) :=
      fun s ↦ Fin.lastCases (x (Fin.last n)) (fun k ↦ s * x k.castSucc)
    let γ' : Fin (n + 1) → ℝ := Fin.lastCases 0 (fun k ↦ x k.castSucc)
    have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ H (γ t)) 0 s := by
      intro s
      have hd := polySpan_hasDerivAt_comp hH γ γ' s fun j ↦ by
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [γ, γ', Fin.lastCases_last]
          exact hasDerivAt_const s (x (Fin.last n))
        · simp only [γ, γ', Fin.lastCases_castSucc]
          simpa using (hasDerivAt_id s).mul_const (x k.castSucc)
      have hsum0 : (∑ j : Fin (n + 1), γ' j * pderiv j H (γ s)) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [γ', Fin.lastCases_last, zero_mul, add_zero, Fin.lastCases_castSucc]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [h0 k (γ s), mul_zero]
      rwa [hsum0] at hd
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) 1 0
    have hγ1 : γ 1 = x := by
      ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [γ]
    have hγ0 : γ 0 = Fin.lastCases (x (Fin.last n)) 0 := by
      ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [γ]
    simpa [hγ1, hγ0] using hconst

/-- Stage `s` hypothesis: for every flat `f ∈ F`, there is a nonzero polynomial
`q ∈ polySpan (s + 1) D` vanishing on `flatProjEmb emb z` for all `z ∈ Z` with `inc f z`. -/
def StageHypInc {m s : ℕ} (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    (emb : Fin (s + 1) → Fin m) (D : ℕ)
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (Z : Finset (ℝ^m × ℝ^(m + 1))) : Prop :=
  ∀ f ∈ F, ∃ q ∈ polySpan (s + 1) D, (∃ u₀ : Fin (s + 1) → ℝ, q u₀ ≠ 0) ∧
    ∀ z ∈ Z, inc f z → q (flatProjEmb emb z) = 0

lemma StageHypInc.mono {m s D₁ D₂ : ℕ}
    {inc' inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop}
    {emb : Fin (s + 1) → Fin m}
    {F' F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} {Z' Z : Finset (ℝ^m × ℝ^(m + 1))}
    (hD : D₁ ≤ D₂) (hinc : ∀ f z, inc' f z → inc f z) (hF : F' ⊆ F) (hZ : Z' ⊆ Z)
    (h : StageHypInc inc emb D₁ F Z) :
    StageHypInc inc' emb D₂ F' Z' := by
  intro f hf
  obtain ⟨q, hq_mem, hq_nz, hq_zero⟩ := h f (hF hf)
  exact ⟨q, polySpan_mono hD hq_mem, hq_nz,
    fun z hz hinc' ↦ hq_zero z (hZ hz) (hinc f z hinc')⟩

/-- At Stage `s = 0`, `StageHypInc inc emb D F Z` is equivalent to `FrozenInc inc (emb 0) D F Z`. -/
lemma stageHypInc_zero_iff_frozenInc {m D : ℕ}
    (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    (emb : Fin 1 → Fin m) (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (Z : Finset (ℝ^m × ℝ^(m + 1))) :
    StageHypInc inc emb D F Z ↔ FrozenInc inc (emb 0) D F Z := by
  have heq : ∀ z : ℝ^m × ℝ^(m + 1), flatProjEmb emb z = (fun _ : Fin 1 ↦ z.1.ofLp (emb 0)) := by
    intro z
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  simp only [StageHypInc, FrozenInc, heq]

open Classical in
/-- If `H ∈ polySpan (((s + 1) + (s + 1)) + 1) D` is nonzero, vanishes on `coordOne emb c z` for all
`z ∈ W`, and has `∀ k, ∀ x, pderiv k.castSucc H x = 0`, then `FrozenInc inc c D F W` holds. -/
lemma frozenInc_of_forall_pderiv_castSucc_eq_zero {m s D : ℕ}
    (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (W : Finset (ℝ^m × ℝ^(m + 1)))
    {H : (Fin (((s + 1) + (s + 1)) + 1) → ℝ) → ℝ}
    (hH : H ∈ polySpan (((s + 1) + (s + 1)) + 1) D)
    (hH_nz : ∃ x₀ : Fin (((s + 1) + (s + 1)) + 1) → ℝ, H x₀ ≠ 0)
    (hW : ∀ z ∈ W, H (coordOne emb c z) = 0)
    (h0 : ∀ k : Fin ((s + 1) + (s + 1)),
      ∀ x : Fin (((s + 1) + (s + 1)) + 1) → ℝ, pderiv k.castSucc H x = 0) :
    FrozenInc inc c D F W := by
  obtain ⟨hq_mem, hH_eq⟩ := mem_polySpan_one_of_forall_pderiv_castSucc_eq_zero hH h0
  rcases hH_nz with ⟨x₀, hx₀⟩
  let q : (Fin 1 → ℝ) → ℝ := fun t ↦ H (Fin.lastCases (t 0) 0)
  have hq_nz : ∃ u₀ : Fin 1 → ℝ, q u₀ ≠ 0 := by
    refine ⟨fun _ ↦ x₀ (Fin.last ((s + 1) + (s + 1))), ?_⟩
    dsimp [q]
    rwa [← hH_eq x₀]
  intro f _
  refine ⟨q, hq_mem, hq_nz, fun z hz _ ↦ ?_⟩
  dsimp [q]
  have hz0 := hW z hz
  rw [hH_eq (coordOne emb c z)] at hz0
  simpa [coordOne] using hz0

open Classical in
/-- The subset of flats in `F` that are `inc`-incident to at least one point of `signCell Z coord g σ`. -/
noncomputable def cellFlatsInc {m A r : ℕ}
    (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1)))
    (Z : Finset (ℝ^m × ℝ^(m + 1))) (coord : ℝ^m × ℝ^(m + 1) → (Fin A → ℝ))
    (g : Fin r → (Fin A → ℝ) → ℝ) (σ : Fin r → Bool) :
    Finset (ℝ^(m + 1) × ℝ^(m + 1)) :=
  F.filter (fun f ↦ ((signCell Z coord g σ).filter (fun z ↦ inc f z)).Nonempty)

open Classical in
lemma card_cellFlatsInc_through_eq {m A r : ℕ}
    (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1)))
    (Z : Finset (ℝ^m × ℝ^(m + 1))) (coord : ℝ^m × ℝ^(m + 1) → (Fin A → ℝ))
    (g : Fin r → (Fin A → ℝ) → ℝ) (σ : Fin r → Bool)
    {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ signCell Z coord g σ) :
    #{f ∈ cellFlatsInc inc F Z coord g σ | inc f z} = #{f ∈ F | inc f z} := by
  congr 1
  ext f
  simp only [cellFlatsInc, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hf, _⟩, hfl⟩
    exact ⟨hf, hfl⟩
  · rintro ⟨hf, hfl⟩
    refine ⟨⟨hf, ⟨z, Finset.mem_filter.mpr ⟨hz, hfl⟩⟩⟩, hfl⟩

open Classical in
/-- Cellular incidence sum bound for `cellFlatsInc` on a zero-locus `StageHypInc inc emb D₀ F Z`. -/
theorem sum_card_cellFlatsInc_on_zero_le {m A s r D D₀ : ℕ}
    (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (Z : Finset (ℝ^m × ℝ^(m + 1)))
    (hinc_flat : ∀ f ∈ F, ∀ z ∈ Z, inc f z → z ∈ Flat f.1 f.2)
    (coord : ℝ^m × ℝ^(m + 1) → (Fin A → ℝ))
    (emb : Fin (s + 1) → Fin m)
    (flatCoord : ℝ^(m + 1) × ℝ^(m + 1) → (Fin (s + 1) → ℝ) → (Fin A → ℝ))
    (hcompat : ∀ f ∈ F, ∀ z ∈ Z, z ∈ Flat f.1 f.2 → coord z = flatCoord f (flatProjEmb emb z))
    (hdeg1 : ∀ f ∈ F, ∀ j : Fin A, (fun u : Fin (s + 1) → ℝ ↦ flatCoord f u j) ∈ polySpan (s + 1) 1)
    (d : Fin r → ℕ) (g : Fin r → (Fin A → ℝ) → ℝ)
    (hg : ∀ c : Fin r, g c ∈ polySpan A (d c)) (hD : ∑ c : Fin r, d c ≤ D)
    (hq : StageHypInc inc emb D₀ F Z) :
    ∑ σ : Fin r → Bool, #(cellFlatsInc inc F Z coord g σ) ≤
      D₀ ^ 2 * (2 * (D + 2 * D₀) + 1) ^ s * #F := by
  let M_flat := D₀ ^ 2 * (2 * (D + 2 * D₀) + 1) ^ s
  let P_inc : Finset ((Fin r → Bool) × (ℝ^(m + 1) × ℝ^(m + 1))) :=
    (Finset.univ ×ˢ F).filter (fun q ↦ q.2 ∈ cellFlatsInc inc F Z coord g q.1)
  have hsum1 : ∑ σ : Fin r → Bool, #(cellFlatsInc inc F Z coord g σ) = #P_inc := by
    have hmaps : ∀ q ∈ P_inc, q.1 ∈ (Finset.univ : Finset (Fin r → Bool)) :=
      fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have heq : cellFlatsInc inc F Z coord g σ = (P_inc.filter (fun q ↦ q.1 = σ)).image Prod.snd := by
      ext f
      simp only [P_inc, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro hf
        exact ⟨(σ, f), ⟨⟨(Finset.mem_filter.mp hf).1, hf⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨σ', f'⟩, ⟨⟨_, hf'⟩, rfl⟩, rfl⟩
        exact hf'
    rw [heq, Finset.card_image_of_injOn]
    intro q₁ hq₁ q₂ hq₂ h2
    simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    exact Prod.ext (hq₁.2.trans hq₂.2.symm) h2
  have hsum2 : #P_inc ≤ ∑ _f ∈ F, M_flat := by
    have hmaps : ∀ q ∈ P_inc, q.2 ∈ F :=
      fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    let S_f : Finset (Fin r → Bool) :=
      Finset.univ.filter (fun σ ↦ f ∈ cellFlatsInc inc F Z coord g σ)
    have hfiber_eq : #(P_inc.filter (fun q ↦ q.2 = f)) = #S_f := by
      have heq : S_f = (P_inc.filter (fun q ↦ q.2 = f)).image Prod.fst := by
        ext σ
        simp only [S_f, P_inc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_image]
        constructor
        · intro hσ
          exact ⟨(σ, f), ⟨⟨hf, hσ⟩, rfl⟩, rfl⟩
        · rintro ⟨⟨σ', f'⟩, ⟨⟨_, hσ'⟩, rfl⟩, rfl⟩
          exact hσ'
      rw [heq, Finset.card_image_of_injOn]
      intro q₁ hq₁ q₂ hq₂ h1
      simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
      exact Prod.ext h1 (hq₁.2.trans hq₂.2.symm)
    rw [hfiber_eq]
    have hne : ∀ σ ∈ S_f, ((signCell Z coord g σ).filter (fun z ↦ inc f z)).Nonempty := by
      intro σ hσ
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).2).2
    choose w hw using hne
    have hw_cell : ∀ σ : S_f, w σ.1 σ.2 ∈ signCell Z coord g σ.1 :=
      fun σ ↦ (Finset.mem_filter.mp (hw σ.1 σ.2)).1
    have hw_inc : ∀ σ : S_f, inc f (w σ.1 σ.2) :=
      fun σ ↦ (Finset.mem_filter.mp (hw σ.1 σ.2)).2
    have hw_Z : ∀ σ : S_f, w σ.1 σ.2 ∈ Z :=
      fun σ ↦ (Finset.mem_filter.mp (hw_cell σ)).1
    have hw_flat : ∀ σ : S_f, w σ.1 σ.2 ∈ Flat f.1 f.2 :=
      fun σ ↦ hinc_flat f hf (w σ.1 σ.2) (hw_Z σ) (hw_inc σ)
    let X : Finset (Fin (s + 1) → ℝ) := S_f.attach.image (fun σ ↦ flatProjEmb emb (w σ.1 σ.2))
    have hsign_of_mem : ∀ (σ : S_f) (c : Fin r),
        (σ.1 c = true ↔ 0 < g c (flatCoord f (flatProjEmb emb (w σ.1 σ.2)))) ∧
          g c (flatCoord f (flatProjEmb emb (w σ.1 σ.2))) ≠ 0 := by
      intro σ c
      have hz := (Finset.mem_filter.mp (hw_cell σ)).2 c
      rw [hcompat f hf (w σ.1 σ.2) (hw_Z σ) (hw_flat σ)] at hz
      cases hσc : σ.1 c
      · rw [hσc, if_neg Bool.false_ne_true] at hz
        exact ⟨⟨fun h ↦ absurd h Bool.false_ne_true, fun hpos ↦ absurd hpos (not_lt_of_gt hz)⟩,
          ne_of_lt hz⟩
      · rw [hσc, if_pos rfl] at hz
        exact ⟨⟨fun _ ↦ hz, fun _ ↦ rfl⟩, ne_of_gt hz⟩
    have hinj : Set.InjOn (fun σ : S_f ↦ flatProjEmb emb (w σ.1 σ.2)) S_f.attach := by
      intro σ₁ _ σ₂ _ hproj_eq
      dsimp at hproj_eq
      ext c
      rw [Bool.eq_iff_iff, (hsign_of_mem σ₁ c).1, (hsign_of_mem σ₂ c).1, hproj_eq]
    have hcard_X : #S_f = #X := by
      rw [← Finset.card_attach, ← Finset.card_image_of_injOn hinj]
    rw [hcard_X]
    rcases hq f hf with ⟨q, hq_span, hq_nz, hq_zero⟩
    let h : Fin r → (Fin (s + 1) → ℝ) → ℝ := fun c u ↦ g c (flatCoord f u)
    have hh : ∀ c ∈ (Finset.univ : Finset (Fin r)), h c ∈ polySpan (s + 1) (d c) :=
      fun c _ ↦ comp_mem_polySpan (fun j u ↦ flatCoord f u j) (hdeg1 f hf) (hg c)
    have hD_univ : ∑ c ∈ (Finset.univ : Finset (Fin r)), d c ≤ D := hD
    refine card_sign_cells_on_zero_le Finset.univ d h hh hD_univ hq_span hq_nz X ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨σ, _, rfl⟩
      exact hq_zero (w σ.1 σ.2) (hw_Z σ) (hw_inc σ)
    · intro x hx c _
      rcases Finset.mem_image.mp hx with ⟨σ, _, rfl⟩
      exact (hsign_of_mem σ c).2
    · intro x₁ hx₁ x₂ hx₂ hsep
      rcases Finset.mem_image.mp hx₁ with ⟨σ₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨σ₂, _, rfl⟩
      have hσ_eq : σ₁ = σ₂ := by
        ext c
        rw [Bool.eq_iff_iff, (hsign_of_mem σ₁ c).1, (hsign_of_mem σ₂ c).1]
        exact hsep c (Finset.mem_univ c)
      rw [hσ_eq]
  rw [hsum1]
  refine hsum2.trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- Heavy/light cellular sum inequality for `cellFlatsInc`. -/
theorem sum_signCell_le_of_cellFlatsInc_sum_le {m A r k : ℕ} {P : Finset (ℝ^(m + 1))}
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P)
    (Z : Finset (ℝ^m × ℝ^(m + 1)))
    (hinc_flat : ∀ f ∈ F, ∀ z ∈ Z, inc f z → z ∈ Flat f.1 f.2)
    (hk : 1 ≤ k) (hZ : ∀ z ∈ Z, k ≤ #{f ∈ F | inc f z})
    (coord : ℝ^m × ℝ^(m + 1) → (Fin A → ℝ)) (g : Fin r → (Fin A → ℝ) → ℝ)
    (hbisect : ∀ σ : Fin r → Bool, 2 ^ r * #(signCell Z coord g σ) ≤ #Z)
    {C_flat K γ : ℝ}
    (hsum_all : (∑ σ : Fin r → Bool, (#(cellFlatsInc inc F Z coord g σ) : ℝ)) ≤ C_flat * (#F : ℝ))
    (hK0 : 0 ≤ K) (hγ : 1 < γ)
    (hind : ∀ σ : Fin r → Bool, k ^ 2 ≤ 2 * #(cellFlatsInc inc F Z coord g σ) →
      (#(signCell Z coord g σ) : ℝ) ≤ K * (#(cellFlatsInc inc F Z coord g σ) : ℝ) ^ γ) :
    (∑ σ : Fin r → Bool, (#(signCell Z coord g σ) : ℝ)) ≤
      2 * (C_flat * (#F : ℝ)) / (k : ℝ) +
        ((#Z : ℝ) / (2 : ℝ) ^ r) ^ (1 - 1 / γ) * K ^ (1 / γ) * (C_flat * (#F : ℝ)) := by
  let M : (Fin r → Bool) → ℝ := fun σ ↦ (#(signCell Z coord g σ) : ℝ)
  let N : (Fin r → Bool) → ℝ := fun σ ↦ (#(cellFlatsInc inc F Z coord g σ) : ℝ)
  let L : Finset (Fin r → Bool) :=
    Finset.univ.filter (fun σ ↦ #(signCell Z coord g σ) * k ≤ 2 * #(cellFlatsInc inc F Z coord g σ))
  let H : Finset (Fin r → Bool) :=
    Finset.univ.filter (fun σ ↦ ¬(#(signCell Z coord g σ) * k ≤ 2 * #(cellFlatsInc inc F Z coord g σ)))
  have hsplit : (∑ σ : Fin r → Bool, M σ) = (∑ σ ∈ L, M σ) + (∑ σ ∈ H, M σ) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ ↦ #(signCell Z coord g σ) * k ≤ 2 * #(cellFlatsInc inc F Z coord g σ)) M).symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hL_bound : (∑ σ ∈ L, M σ) ≤ 2 * (C_flat * (#F : ℝ)) / (k : ℝ) := by
    have hL_each : ∀ σ ∈ L, M σ ≤ (2 / (k : ℝ)) * N σ := by
      intro σ hσ
      have hle : M σ * (k : ℝ) ≤ 2 * N σ := by
        dsimp [M, N]
        exact_mod_cast (Finset.mem_filter.mp hσ).2
      rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
      exact hle
    have hsum_L : (∑ σ ∈ L, M σ) ≤ (2 / (k : ℝ)) * (∑ σ : Fin r → Bool, N σ) := by
      calc (∑ σ ∈ L, M σ) ≤ ∑ σ ∈ L, (2 / (k : ℝ)) * N σ := Finset.sum_le_sum hL_each
        _ = (2 / (k : ℝ)) * ∑ σ ∈ L, N σ := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / (k : ℝ)) * ∑ σ : Fin r → Bool, N σ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_univ_sum_of_nonneg fun σ ↦ Nat.cast_nonneg _
    calc (∑ σ ∈ L, M σ)
        ≤ (2 / (k : ℝ)) * (C_flat * (#F : ℝ)) :=
          hsum_L.trans (mul_le_mul_of_nonneg_left hsum_all (by positivity))
      _ = 2 * (C_flat * (#F : ℝ)) / (k : ℝ) := by ring
  have hH_bound : (∑ σ ∈ H, M σ) ≤
      ((#Z : ℝ) / (2 : ℝ) ^ r) ^ (1 - 1 / γ) * K ^ (1 / γ) * (C_flat * (#F : ℝ)) := by
    have hM_max : ∀ σ ∈ H, M σ ≤ (#Z : ℝ) / (2 : ℝ) ^ r := by
      intro σ _
      rw [le_div_iff₀ (by positivity), mul_comm]
      dsimp [M]
      exact_mod_cast hbisect σ
    have hMN : ∀ σ ∈ H, M σ ≤ K * (N σ) ^ γ := by
      intro σ hσ
      have hnot : ¬(#(signCell Z coord g σ) * k ≤ 2 * #(cellFlatsInc inc F Z coord g σ)) :=
        (Finset.mem_filter.mp hσ).2
      have hFσ_sub : cellFlatsInc inc F Z coord g σ ⊆ P ×ˢ P :=
        (Finset.filter_subset _ F).trans hF
      have hZσ_rich : ∀ z ∈ signCell Z coord g σ,
          k ≤ #{f ∈ cellFlatsInc inc F Z coord g σ | z ∈ Flat f.1 f.2} := by
        intro z hz
        have h1 : k ≤ #{f ∈ cellFlatsInc inc F Z coord g σ | inc f z} := by
          rw [card_cellFlatsInc_through_eq inc F Z coord g σ hz]
          exact hZ z (Finset.mem_filter.mp hz).1
        refine h1.trans (Finset.card_le_card fun f hf ↦ ?_)
        simp only [Finset.mem_filter] at hf ⊢
        exact ⟨hf.1, hinc_flat f (Finset.mem_of_mem_filter f hf.1) z
          (Finset.mem_filter.mp hz).1 hf.2⟩
      rcases card_rich_finset_mul_le_two_mul_or_sq_le hgen hFσ_sub (signCell Z coord g σ)
          hZσ_rich with hlight | hheavy
      · exact absurd hlight hnot
      · exact hind σ hheavy
    have hcells := sum_cells_le_of_rpow_bound H M N
      (fun σ _ ↦ Nat.cast_nonneg _) hM_max hK0 (fun σ _ ↦ Nat.cast_nonneg _) hγ hMN
    refine hcells.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · exact (Finset.sum_le_univ_sum_of_nonneg fun σ ↦ Nat.cast_nonneg _).trans hsum_all
    · refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hK0 _)
  rw [hsplit]
  exact add_le_add hL_bound hH_bound

open Classical in
/-- **Top Stage → Stage `m - 1` Transition on Smooth Stratum**: Given `H ∈ polySpan ((s + 1) + (s + 2)) D`
vanishing on `coordVec z` with `∃ j, pderiv j H (coordVec z) ≠ 0` for all `z ∈ W_reg`, refines
`inc` to `inc'` losing at most `2 * distinctDistances P + 1` flats per point of `W_reg` and
establishing `StageHypInc inc' π D F W_reg` for any coordinate permutation `π : Fin (s + 1) ≃ Fin (s + 1)`. -/
theorem exists_stageHypInc_top_reg {s D : ℕ} (P : Finset (ℝ^(s + 2)))
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last (s + 1)) ≠ (q - b).ofLp (Fin.last (s + 1)))
    (inc : (ℝ^(s + 2) × ℝ^(s + 2)) → (ℝ^(s + 1) × ℝ^(s + 2)) → Prop)
    {F : Finset (ℝ^(s + 2) × ℝ^(s + 2))} (hF : F ⊆ P ×ˢ P)
    (W_reg : Finset (ℝ^(s + 1) × ℝ^(s + 2)))
    (hinc_flat : ∀ f ∈ F, ∀ z ∈ W_reg, inc f z → z ∈ Flat f.1 f.2)
    (π : Fin (s + 1) ≃ Fin (s + 1))
    {H : (Fin ((s + 1) + (s + 2)) → ℝ) → ℝ} (hH : H ∈ polySpan ((s + 1) + (s + 2)) D)
    (hW_zero : ∀ z ∈ W_reg, H (coordVec z) = 0)
    (hW_grad : ∀ z ∈ W_reg, ∃ j : Fin ((s + 1) + (s + 2)), pderiv j H (coordVec z) ≠ 0) :
    ∃ inc' : (ℝ^(s + 2) × ℝ^(s + 2)) → (ℝ^(s + 1) × ℝ^(s + 2)) → Prop,
      (∀ f z, inc' f z → inc f z) ∧
      (∀ z ∈ W_reg, #{f ∈ F | inc f z} ≤ #{f ∈ F | inc' f z} + (2 * distinctDistances P + 1)) ∧
      StageHypInc inc' π D F W_reg := by
  let inc' : (ℝ^(s + 2) × ℝ^(s + 2)) → (ℝ^(s + 1) × ℝ^(s + 2)) → Prop :=
    fun f z ↦ inc f z ∧ ∃ i : Fin (s + 1), pderiv i (fun v ↦ H (flatCoordTop f v)) z.1.ofLp ≠ 0
  refine ⟨inc', fun _ _ h ↦ h.1, ?_, ?_⟩
  · intro z hz
    have hbad := card_flats_through_point_pderiv_top_eq_zero_le P hgen hF z hH (hW_grad z hz)
    have hsub : {f ∈ F | inc f z} ⊆ {f ∈ F | inc' f z} ∪
        {f ∈ F | z ∈ Flat f.1 f.2 ∧
          ∀ i : Fin (s + 1), pderiv i (fun v ↦ H (flatCoordTop f v)) z.1.ofLp = 0} := by
      intro f hf
      rw [Finset.mem_union]
      simp only [Finset.mem_filter] at hf ⊢
      by_cases hex : ∃ i : Fin (s + 1), pderiv i (fun v ↦ H (flatCoordTop f v)) z.1.ofLp ≠ 0
      · exact Or.inl ⟨hf.1, hf.2, hex⟩
      · push Not at hex
        exact Or.inr ⟨hf.1, hinc_flat f hf.1 z hz hf.2, hex⟩
    have hle := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hbad _))
    convert hle using 2 <;> [rfl; congr]
  · intro f hf
    by_cases hne : ∃ z ∈ W_reg, inc' f z
    · rcases hne with ⟨z₀, hz₀_W, hz₀_inc, i₀, hi₀_nz⟩
      let q : (Fin (s + 1) → ℝ) → ℝ :=
        fun u ↦ H (flatCoordTop f (fun i ↦ u (π.symm i)))
      have hq_mem : q ∈ polySpan (s + 1) D := by
        refine comp_mem_polySpan (fun i u ↦ u (π.symm i))
          (fun i ↦ coord_mem_polySpan (s + 1) (π.symm i))
          (comp_flatCoordTop_mem_polySpan f hH)
      have hq_nz : ∃ u₀ : Fin (s + 1) → ℝ, q u₀ ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have htop0 : (fun v ↦ H (flatCoordTop f v)) = 0 := by
          ext v
          have h := hall0 (fun i ↦ v (π i))
          dsimp [q] at h
          simpa using h
        rw [htop0, pderiv_zero] at hi₀_nz
        exact hi₀_nz rfl
      refine ⟨q, hq_mem, hq_nz, fun z hz hinc' ↦ ?_⟩
      dsimp [q, flatProjEmb]
      have harg : (fun i : Fin (s + 1) ↦ z.1.ofLp (π (π.symm i))) = z.1.ofLp := by
        ext i; simp
      rw [harg, ← coordVec_eq_flatCoordTop f (hinc_flat f hf z hz hinc'.1)]
      exact hW_zero z hz
    · push Not at hne
      refine ⟨1, one_mem_polySpan (s + 1) D, ⟨0, one_ne_zero⟩,
        fun z hz hinc' ↦ False.elim (hne z hz hinc')⟩

open Classical in
/-- **Stage `s + 1` → Stage `s` Jacobian Elimination Transition**: Given `H₁` on `coordOne emb c`
and `H₂` on `coordYOnly emb c` vanishing on `W` with `(α₁_i, β₁_i) ≠ (0, 0)` and `γ₂ ≠ 0`,
refines `inc` to `inc'` losing at most `2` flats per point of `W` and establishing
`StageHypInc inc' emb (4 ^ (2 * D) * D) F W`. -/
theorem exists_stageHypInc_of_jacDet {m s D : ℕ} (P : Finset (ℝ^(m + 1)))
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P)
    (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (W : Finset (ℝ^m × ℝ^(m + 1)))
    (hinc_flat : ∀ f ∈ F, ∀ z ∈ W, inc f z → z ∈ Flat f.1 f.2)
    {H₁ : (Fin (((s + 1) + (s + 1)) + 1) → ℝ) → ℝ}
    (hH₁ : H₁ ∈ polySpan (((s + 1) + (s + 1)) + 1) D)
    {H₂ : (Fin (s + 2) → ℝ) → ℝ} (hH₂ : H₂ ∈ polySpan (s + 2) D)
    (i : Fin (s + 1))
    (hW_zero₁ : ∀ z ∈ W, H₁ (coordOne emb c z) = 0)
    (hW_nz₁ : ∀ z ∈ W, pderiv (Fin.castAdd (s + 1) i).castSucc H₁ (coordOne emb c z) ≠ 0 ∨
      pderiv (Fin.natAdd (s + 1) i).castSucc H₁ (coordOne emb c z) ≠ 0)
    (hW_zero₂ : ∀ z ∈ W, H₂ (coordYOnly emb c z) = 0)
    (hW_nz₂ : ∀ z ∈ W, pderiv (Fin.last (s + 1)) H₂ (coordYOnly emb c z) ≠ 0) :
    ∃ inc' : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop,
      (∀ f z, inc' f z → inc f z) ∧
      (∀ z ∈ W, #{f ∈ F | inc f z} ≤ #{f ∈ F | inc' f z} + 2) ∧
      StageHypInc inc' emb (4 ^ (2 * D) * D) F W := by
  let inc' : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop :=
    fun f z ↦ inc f z ∧
      jacDet i.castSucc (Fin.last (s + 1))
        (fun v ↦ H₁ (flatCoordOne emb f v))
        (fun v ↦ H₂ (flatCoordYOnly c f v))
        (flatProjEmb (Fin.lastCases c emb) z) ≠ 0
  refine ⟨inc', fun _ _ h ↦ h.1, ?_, ?_⟩
  · intro z hz
    have hbad := card_flats_through_point_jacDet_eq_zero_le_two P hgen hF emb c z hH₁ hH₂ i
      (hW_nz₁ z hz) (hW_nz₂ z hz)
    have hsub : {f ∈ F | inc f z} ⊆ {f ∈ F | inc' f z} ∪
        {f ∈ F | z ∈ Flat f.1 f.2 ∧
          jacDet i.castSucc (Fin.last (s + 1))
            (fun v ↦ H₁ (flatCoordOne emb f v))
            (fun v ↦ H₂ (flatCoordYOnly c f v))
            (flatProjEmb (Fin.lastCases c emb) z) = 0} := by
      intro f hf
      rw [Finset.mem_union]
      simp only [Finset.mem_filter] at hf ⊢
      by_cases hjac : jacDet i.castSucc (Fin.last (s + 1))
          (fun v ↦ H₁ (flatCoordOne emb f v))
          (fun v ↦ H₂ (flatCoordYOnly c f v))
          (flatProjEmb (Fin.lastCases c emb) z) ≠ 0
      · exact Or.inl ⟨hf.1, hf.2, hjac⟩
      · push Not at hjac
        exact Or.inr ⟨hf.1, hinc_flat f hf.1 z hz hf.2, hjac⟩
    have hle := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hbad _))
    convert hle using 2 <;> [rfl; congr]
  · intro f hf
    let A : (Fin (s + 2) → ℝ) → ℝ := fun v ↦ H₁ (flatCoordOne emb f v)
    let B : (Fin (s + 2) → ℝ) → ℝ := fun v ↦ H₂ (flatCoordYOnly c f v)
    have hA_mem : A ∈ polySpanLastLt (s + 1) D (D + 1) :=
      polySpan_le_polySpanLastLt (s + 1) D (comp_flatCoordExt_mem_polySpan emb f 0 1 hH₁)
    have hB_mem : B ∈ polySpanLastLt (s + 1) D (D + 1) :=
      polySpan_le_polySpanLastLt (s + 1) D (comp_flatCoordYOnly_mem_polySpan c f hH₂)
    let X : Set (Fin (s + 2) → ℝ) :=
      {u | A u = 0 ∧ B u = 0 ∧ jacDet i.castSucc (Fin.last (s + 1)) A B u ≠ 0}
    obtain ⟨q_ext, hq_ext_mem, ⟨x₀, hx₀⟩, hq_ext_zero⟩ :=
      exists_polySpanLastLt_one_of_jacDet_ne_zero i (2 * D) (by omega) le_rfl le_rfl
        hA_mem hB_mem X (fun _ hu ↦ hu)
    obtain ⟨hq_mem, hq_eq⟩ := polySpanLastLt_one_comp_lastCases hq_ext_mem
    let q : (Fin (s + 1) → ℝ) → ℝ := fun u ↦ q_ext (Fin.lastCases 0 u)
    have hq_nz : ∃ u₀ : Fin (s + 1) → ℝ, q u₀ ≠ 0 := by
      refine ⟨fun l ↦ x₀ l.castSucc, ?_⟩
      dsimp [q]
      rwa [← hq_eq x₀]
    refine ⟨q, hq_mem, hq_nz, fun z hz hinc' ↦ ?_⟩
    have hz_flat : z ∈ Flat f.1 f.2 := hinc_flat f hf z hz hinc'.1
    let u := flatProjEmb (Fin.lastCases c emb) z
    have hAu : A u = 0 := by
      dsimp [A, u]
      rw [← coordOne_eq_flatCoordOne emb c f hz_flat]
      exact hW_zero₁ z hz
    have hBu : B u = 0 := by
      dsimp [B, u]
      rw [← coordYOnly_eq_flatCoordYOnly emb c f hz_flat]
      exact hW_zero₂ z hz
    have huX : u ∈ X := ⟨hAu, hBu, hinc'.2⟩
    have h0 := hq_ext_zero u huX
    rw [hq_eq u] at h0
    have hinit : (fun l : Fin (s + 1) ↦ u l.castSucc) = flatProjEmb emb z := by
      ext l
      exact flatProjEmb_lastCases_castSucc emb c z l
    rw [hinit] at h0
    exact h0

open Classical in
/-- If `H ∈ polySpan (s + 2) D` is nonzero, vanishes on `coordYOnly emb c z` for all `z ∈ W`, and has
`∀ x, pderiv (Fin.last (s + 1)) H x = 0`, then `StageHypInc inc emb D F W` holds immediately. -/
lemma stageHypInc_of_pderiv_last_eq_zero {m s D : ℕ}
    (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (W : Finset (ℝ^m × ℝ^(m + 1)))
    {H : (Fin (s + 2) → ℝ) → ℝ}
    (hH : H ∈ polySpan (s + 2) D)
    (hH_nz : ∃ x₀ : Fin (s + 2) → ℝ, H x₀ ≠ 0)
    (hW : ∀ z ∈ W, H (coordYOnly emb c z) = 0)
    (h0 : ∀ x : Fin (s + 2) → ℝ, pderiv (Fin.last (s + 1)) H x = 0) :
    StageHypInc inc emb D F W := by
  let q : (Fin (s + 1) → ℝ) → ℝ := fun u ↦ H (Fin.lastCases 0 u)
  have hq_mem : q ∈ polySpan (s + 1) D := by
    refine comp_mem_polySpan (fun idx (u : Fin (s + 1) → ℝ) ↦ Fin.lastCases (0 : ℝ) u idx)
      (fun idx ↦ ?_) hH
    refine Fin.lastCases ?_ (fun i ↦ ?_) idx
    · simp only [Fin.lastCases_last]
      exact Submodule.zero_mem _
    · simp only [Fin.lastCases_castSucc]
      exact coord_mem_polySpan (s + 1) i
  have hH_eq : ∀ x : Fin (s + 2) → ℝ, H x = q (fun i ↦ x i.castSucc) := by
    intro x
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun r : ℝ ↦ H (Function.update x (Fin.last (s + 1)) r)) 0 t := by
      intro t
      have hd := polySpan_hasDerivAt_pderiv hH (Fin.last (s + 1))
        (Function.update x (Fin.last (s + 1)) t)
      simp only [Function.update_idem, Function.update_self, h0] at hd
      exact hd
    have hconst := is_const_of_deriv_eq_zero
      (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv) (x (Fin.last (s + 1))) 0
    have h1 : Function.update x (Fin.last (s + 1)) (x (Fin.last (s + 1))) = x :=
      Function.update_eq_self _ _
    have h2 : Function.update x (Fin.last (s + 1)) 0 = Fin.lastCases 0 (fun i ↦ x i.castSucc) := by
      ext idx
      refine Fin.lastCases ?_ (fun i ↦ ?_) idx
      · simp
      · simp
    dsimp [q]
    rw [← h1, hconst, h1, h2]
  rcases hH_nz with ⟨x₀, hx₀⟩
  have hq_nz : ∃ u₀ : Fin (s + 1) → ℝ, q u₀ ≠ 0 := by
    refine ⟨fun i ↦ x₀ i.castSucc, ?_⟩
    rwa [← hH_eq x₀]
  intro f _
  refine ⟨q, hq_mem, hq_nz, fun z hz _ ↦ ?_⟩
  have hz0 := hW z hz
  rw [hH_eq (coordYOnly emb c z)] at hz0
  simpa [coordYOnly] using hz0

open Classical in
/-- **Smooth Wall Stratification Bound-Transfer Lemma**: If `H ∈ polySpan (n + 1) d` (`d ≤ D`) is a
nonzero polynomial vanishing on `coord z` for all `z ∈ W_wall`, and any subset `W_reg ⊆ W_wall` on
which a polynomial `H' ∈ polySpan (n + 1) D` vanishes with `pderiv j H' ≠ 0` has `#W_reg ≤ B`, then
`#W_wall ≤ d * (n + 1) * B`. -/
lemma card_le_mul_of_smooth_strata_bound {α : Type*} {n D d : ℕ} (hd : d ≤ D)
    (coord : α → (Fin (n + 1) → ℝ)) (W_wall : Finset α)
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : H ∈ polySpan (n + 1) d)
    (hH_nz : ∃ x₀ : Fin (n + 1) → ℝ, H x₀ ≠ 0)
    (hW_zero : ∀ z ∈ W_wall, H (coord z) = 0)
    {B : ℝ} (hB : 0 ≤ B)
    (h_step : ∀ (H' : (Fin (n + 1) → ℝ) → ℝ), H' ∈ polySpan (n + 1) D →
      ∀ W_reg ⊆ W_wall, ∀ j : Fin (n + 1),
        (∀ z ∈ W_reg, H' (coord z) = 0) →
        (∀ z ∈ W_reg, pderiv j H' (coord z) ≠ 0) →
        (#W_reg : ℝ) ≤ B) :
    (#W_wall : ℝ) ≤ (d : ℝ) * (n + 1 : ℝ) * B := by
  induction d generalizing W_wall H with
  | zero =>
    rcases hH_nz with ⟨x₀, hx₀⟩
    have hempty : W_wall = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have h0 := hW_zero z hz
      rw [polySpan_zero_apply_eq hH (coord z) x₀] at h0
      exact hx₀ h0
    rw [hempty]
    simp
  | succ d ih =>
    by_cases hall0 : ∀ j : Fin (n + 1), ∀ x : Fin (n + 1) → ℝ, pderiv j H x = 0
    · rcases hH_nz with ⟨x₀, hx₀⟩
      have hempty : W_wall = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have h0 := hW_zero z hz
        rw [apply_eq_zero_apply_of_forall_pderiv_eq_zero hH hall0 (coord z),
          ← apply_eq_zero_apply_of_forall_pderiv_eq_zero hH hall0 x₀] at h0
        exact hx₀ h0
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · push Not at hall0
      rcases hall0 with ⟨j₀, x₁, hx₁⟩
      let W_sing := W_wall.filter (fun z ↦ ∀ j : Fin (n + 1), pderiv j H (coord z) = 0)
      let W_reg : Fin (n + 1) → Finset α :=
        fun j ↦ W_wall.filter (fun z ↦ pderiv j H (coord z) ≠ 0)
      have hsub : W_wall ⊆ W_sing ∪ Finset.univ.biUnion W_reg := by
        intro z hz
        rw [Finset.mem_union, Finset.mem_biUnion]
        by_cases hsing : ∀ j : Fin (n + 1), pderiv j H (coord z) = 0
        · exact Or.inl (Finset.mem_filter.mpr ⟨hz, hsing⟩)
        · push Not at hsing
          rcases hsing with ⟨j, hj⟩
          exact Or.inr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hz, hj⟩⟩
      have hsing_le : (#W_sing : ℝ) ≤ (d : ℝ) * (n + 1 : ℝ) * B := by
        refine ih (Nat.le_of_succ_le hd) W_sing (pderiv_mem_polySpan_pred j₀ hH) ⟨x₁, hx₁⟩
          (fun z hz ↦ (Finset.mem_filter.mp hz).2 j₀)
          (fun H' hH' W' hW' j h0 hnz ↦
            h_step H' hH' W' (hW'.trans (Finset.filter_subset _ _)) j h0 hnz)
      have hreg_le : ∀ j : Fin (n + 1), (#(W_reg j) : ℝ) ≤ B := by
        intro j
        exact h_step H (polySpan_mono hd hH) (W_reg j) (Finset.filter_subset _ _) j
          (fun z hz ↦ hW_zero z (Finset.mem_filter.mp hz).1)
          (fun z hz ↦ (Finset.mem_filter.mp hz).2)
      have hcard_nat : #W_wall ≤ #W_sing + ∑ j : Fin (n + 1), #(W_reg j) := by
        calc #W_wall ≤ #(W_sing ∪ Finset.univ.biUnion W_reg) := Finset.card_le_card hsub
          _ ≤ #W_sing + #(Finset.univ.biUnion W_reg) := Finset.card_union_le _ _
          _ ≤ #W_sing + ∑ j : Fin (n + 1), #(W_reg j) :=
            Nat.add_le_add_left (Finset.card_biUnion_le) _
      have hcard_real : (#W_wall : ℝ) ≤ (#W_sing : ℝ) + ∑ j : Fin (n + 1), (#(W_reg j) : ℝ) := by
        exact_mod_cast hcard_nat
      have hsum_reg : (∑ j : Fin (n + 1), (#(W_reg j) : ℝ)) ≤ (n + 1 : ℝ) * B := by
        calc (∑ j : Fin (n + 1), (#(W_reg j) : ℝ))
            ≤ ∑ _j : Fin (n + 1), B := Finset.sum_le_sum fun j _ ↦ hreg_le j
          _ = (n + 1 : ℝ) * B := by simp
      calc (#W_wall : ℝ)
          ≤ (#W_sing : ℝ) + ∑ j : Fin (n + 1), (#(W_reg j) : ℝ) := hcard_real
        _ ≤ (d : ℝ) * (n + 1 : ℝ) * B + (n + 1 : ℝ) * B := add_le_add hsing_le hsum_reg
        _ = ((d + 1 : ℕ) : ℝ) * (n + 1 : ℝ) * B := by push_cast; ring

open Classical in
/-- **`castSucc` Wall Stratification Bound-Transfer Lemma**: Stratifies `H ∈ polySpan (((s + 1) + (s + 1)) + 1) d`
on `coordOne emb c` by its `castSucc` partial derivatives, terminating in `FrozenInc inc c D F` when
all `castSucc` derivatives vanish identically. -/
lemma card_le_mul_of_castSucc_strata_bound {m s D d : ℕ} (hd : d ≤ D)
    (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (W_wall : Finset (ℝ^m × ℝ^(m + 1)))
    {H : (Fin (((s + 1) + (s + 1)) + 1) → ℝ) → ℝ}
    (hH : H ∈ polySpan (((s + 1) + (s + 1)) + 1) d)
    (hH_nz : ∃ x₀ : Fin (((s + 1) + (s + 1)) + 1) → ℝ, H x₀ ≠ 0)
    (hW_zero : ∀ z ∈ W_wall, H (coordOne emb c z) = 0)
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (h_base : ∀ W₀ ⊆ W_wall, FrozenInc inc c D F W₀ → (#W₀ : ℝ) ≤ B₀)
    (h_step : ∀ (H' : (Fin (((s + 1) + (s + 1)) + 1) → ℝ) → ℝ),
      H' ∈ polySpan (((s + 1) + (s + 1)) + 1) D →
      ∀ W_reg ⊆ W_wall, ∀ i : Fin (s + 1),
        (∀ z ∈ W_reg, H' (coordOne emb c z) = 0) →
        (∀ z ∈ W_reg, pderiv (Fin.castAdd (s + 1) i).castSucc H' (coordOne emb c z) ≠ 0 ∨
          pderiv (Fin.natAdd (s + 1) i).castSucc H' (coordOne emb c z) ≠ 0) →
        (#W_reg : ℝ) ≤ B₁) :
    (#W_wall : ℝ) ≤ B₀ + (d : ℝ) * (s + 1 : ℝ) * B₁ := by
  induction d generalizing W_wall H with
  | zero =>
    rcases hH_nz with ⟨x₀, hx₀⟩
    have hempty : W_wall = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have h0 := hW_zero z hz
      rw [polySpan_zero_apply_eq hH (coordOne emb c z) x₀] at h0
      exact hx₀ h0
    rw [hempty]
    simp [hB₀]
  | succ d ih =>
    by_cases hall0 : ∀ k : Fin ((s + 1) + (s + 1)),
        ∀ x : Fin (((s + 1) + (s + 1)) + 1) → ℝ, pderiv k.castSucc H x = 0
    · have hfrozen : FrozenInc inc c D F W_wall :=
        frozenInc_of_forall_pderiv_castSucc_eq_zero inc emb c F W_wall
          (polySpan_mono hd hH) hH_nz hW_zero hall0
      have h0 := h_base W_wall Finset.Subset.rfl hfrozen
      have hnonneg : 0 ≤ (((d + 1 : ℕ) : ℝ) * (s + 1 : ℝ) * B₁) := by positivity
      linarith
    · push Not at hall0
      rcases hall0 with ⟨k₀, x₁, hx₁⟩
      let W_sing := W_wall.filter (fun z ↦ ∀ i : Fin (s + 1),
        pderiv (Fin.castAdd (s + 1) i).castSucc H (coordOne emb c z) = 0 ∧
        pderiv (Fin.natAdd (s + 1) i).castSucc H (coordOne emb c z) = 0)
      let W_reg : Fin (s + 1) → Finset (ℝ^m × ℝ^(m + 1)) :=
        fun i ↦ W_wall.filter (fun z ↦
          pderiv (Fin.castAdd (s + 1) i).castSucc H (coordOne emb c z) ≠ 0 ∨
          pderiv (Fin.natAdd (s + 1) i).castSucc H (coordOne emb c z) ≠ 0)
      have hsub : W_wall ⊆ W_sing ∪ Finset.univ.biUnion W_reg := by
        intro z hz
        rw [Finset.mem_union, Finset.mem_biUnion]
        by_cases hsing : ∀ i : Fin (s + 1),
            pderiv (Fin.castAdd (s + 1) i).castSucc H (coordOne emb c z) = 0 ∧
            pderiv (Fin.natAdd (s + 1) i).castSucc H (coordOne emb c z) = 0
        · exact Or.inl (Finset.mem_filter.mpr ⟨hz, hsing⟩)
        · push Not at hsing
          rcases hsing with ⟨i, hi⟩
          exact Or.inr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hz, by tauto⟩⟩
      have hsing_zero : ∀ z ∈ W_sing, pderiv k₀.castSucc H (coordOne emb c z) = 0 := by
        intro z hz
        have hboth := (Finset.mem_filter.mp hz).2
        refine Fin.addCases (fun i ↦ (hboth i).1) (fun i ↦ (hboth i).2) k₀
      have hsing_le : (#W_sing : ℝ) ≤ B₀ + (d : ℝ) * (s + 1 : ℝ) * B₁ := by
        refine ih (Nat.le_of_succ_le hd) W_sing (pderiv_mem_polySpan_pred k₀.castSucc hH)
          ⟨x₁, hx₁⟩ hsing_zero
          (fun W₀ hW₀ hfr ↦ h_base W₀ (hW₀.trans (Finset.filter_subset _ _)) hfr)
          (fun H' hH' W' hW' i h0 hnz ↦
            h_step H' hH' W' (hW'.trans (Finset.filter_subset _ _)) i h0 hnz)
      have hreg_le : ∀ i : Fin (s + 1), (#(W_reg i) : ℝ) ≤ B₁ := by
        intro i
        exact h_step H (polySpan_mono hd hH) (W_reg i) (Finset.filter_subset _ _) i
          (fun z hz ↦ hW_zero z (Finset.mem_filter.mp hz).1)
          (fun z hz ↦ (Finset.mem_filter.mp hz).2)
      have hcard_nat : #W_wall ≤ #W_sing + ∑ i : Fin (s + 1), #(W_reg i) := by
        calc #W_wall ≤ #(W_sing ∪ Finset.univ.biUnion W_reg) := Finset.card_le_card hsub
          _ ≤ #W_sing + #(Finset.univ.biUnion W_reg) := Finset.card_union_le _ _
          _ ≤ #W_sing + ∑ i : Fin (s + 1), #(W_reg i) :=
            Nat.add_le_add_left (Finset.card_biUnion_le) _
      have hcard_real : (#W_wall : ℝ) ≤ (#W_sing : ℝ) + ∑ i : Fin (s + 1), (#(W_reg i) : ℝ) := by
        exact_mod_cast hcard_nat
      have hsum_reg : (∑ i : Fin (s + 1), (#(W_reg i) : ℝ)) ≤ (s + 1 : ℝ) * B₁ := by
        calc (∑ i : Fin (s + 1), (#(W_reg i) : ℝ))
            ≤ ∑ _i : Fin (s + 1), B₁ := Finset.sum_le_sum fun i _ ↦ hreg_le i
          _ = (s + 1 : ℝ) * B₁ := by simp
      calc (#W_wall : ℝ)
          ≤ (#W_sing : ℝ) + ∑ i : Fin (s + 1), (#(W_reg i) : ℝ) := hcard_real
        _ ≤ (B₀ + (d : ℝ) * (s + 1 : ℝ) * B₁) + (s + 1 : ℝ) * B₁ := add_le_add hsing_le hsum_reg
        _ = B₀ + ((d + 1 : ℕ) : ℝ) * (s + 1 : ℝ) * B₁ := by push_cast; ring

open Classical in
/-- **`last` Wall Stratification Bound-Transfer Lemma**: Stratifies `H ∈ polySpan (s + 2) d`
on `coordYOnly emb c` by `pderiv (Fin.last (s + 1))`, terminating in `StageHypInc inc emb D F`
when the last partial derivative vanishes identically. -/
lemma card_le_mul_of_last_strata_bound {m s D d : ℕ} (hd : d ≤ D)
    (inc : (ℝ^(m + 1) × ℝ^(m + 1)) → (ℝ^m × ℝ^(m + 1)) → Prop)
    (emb : Fin (s + 1) → Fin m) (c : Fin m)
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (W_wall : Finset (ℝ^m × ℝ^(m + 1)))
    {H : (Fin (s + 2) → ℝ) → ℝ}
    (hH : H ∈ polySpan (s + 2) d)
    (hH_nz : ∃ x₀ : Fin (s + 2) → ℝ, H x₀ ≠ 0)
    (hW_zero : ∀ z ∈ W_wall, H (coordYOnly emb c z) = 0)
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (h_base : ∀ W₀ ⊆ W_wall, StageHypInc inc emb D F W₀ → (#W₀ : ℝ) ≤ B₀)
    (h_step : ∀ (H' : (Fin (s + 2) → ℝ) → ℝ),
      H' ∈ polySpan (s + 2) D →
      ∀ W_reg ⊆ W_wall,
        (∀ z ∈ W_reg, H' (coordYOnly emb c z) = 0) →
        (∀ z ∈ W_reg, pderiv (Fin.last (s + 1)) H' (coordYOnly emb c z) ≠ 0) →
        (#W_reg : ℝ) ≤ B₁) :
    (#W_wall : ℝ) ≤ B₀ + (d : ℝ) * B₁ := by
  induction d generalizing W_wall H with
  | zero =>
    rcases hH_nz with ⟨x₀, hx₀⟩
    have hempty : W_wall = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have h0 := hW_zero z hz
      rw [polySpan_zero_apply_eq hH (coordYOnly emb c z) x₀] at h0
      exact hx₀ h0
    rw [hempty]
    simp [hB₀]
  | succ d ih =>
    by_cases hall0 : ∀ x : Fin (s + 2) → ℝ, pderiv (Fin.last (s + 1)) H x = 0
    · have hstage : StageHypInc inc emb D F W_wall :=
        stageHypInc_of_pderiv_last_eq_zero inc emb c F W_wall
          (polySpan_mono hd hH) hH_nz hW_zero hall0
      have h0 := h_base W_wall Finset.Subset.rfl hstage
      have hnonneg : 0 ≤ (((d + 1 : ℕ) : ℝ) * B₁) := by positivity
      linarith
    · push Not at hall0
      rcases hall0 with ⟨x₁, hx₁⟩
      let W_sing := W_wall.filter (fun z ↦ pderiv (Fin.last (s + 1)) H (coordYOnly emb c z) = 0)
      let W_reg := W_wall.filter (fun z ↦ pderiv (Fin.last (s + 1)) H (coordYOnly emb c z) ≠ 0)
      have hsub : W_wall ⊆ W_sing ∪ W_reg := by
        intro z hz
        rw [Finset.mem_union]
        by_cases hsing : pderiv (Fin.last (s + 1)) H (coordYOnly emb c z) = 0
        · exact Or.inl (Finset.mem_filter.mpr ⟨hz, hsing⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hz, hsing⟩)
      have hsing_le : (#W_sing : ℝ) ≤ B₀ + (d : ℝ) * B₁ := by
        refine ih (Nat.le_of_succ_le hd) W_sing
          (pderiv_mem_polySpan_pred (Fin.last (s + 1)) hH) ⟨x₁, hx₁⟩
          (fun z hz ↦ (Finset.mem_filter.mp hz).2)
          (fun W₀ hW₀ hst ↦ h_base W₀ (hW₀.trans (Finset.filter_subset _ _)) hst)
          (fun H' hH' W' hW' h0 hnz ↦
            h_step H' hH' W' (hW'.trans (Finset.filter_subset _ _)) h0 hnz)
      have hreg_le : (#W_reg : ℝ) ≤ B₁ := by
        exact h_step H (polySpan_mono hd hH) W_reg (Finset.filter_subset _ _)
          (fun z hz ↦ hW_zero z (Finset.mem_filter.mp hz).1)
          (fun z hz ↦ (Finset.mem_filter.mp hz).2)
      have hcard_nat : #W_wall ≤ #W_sing + #W_reg :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcard_real : (#W_wall : ℝ) ≤ (#W_sing : ℝ) + (#W_reg : ℝ) := by
        exact_mod_cast hcard_nat
      calc (#W_wall : ℝ)
          ≤ (#W_sing : ℝ) + (#W_reg : ℝ) := hcard_real
        _ ≤ (B₀ + (d : ℝ) * B₁) + B₁ := add_le_add hsing_le hreg_le
        _ = B₀ + ((d + 1 : ℕ) : ℝ) * B₁ := by push_cast; ring

end Erdos1083
