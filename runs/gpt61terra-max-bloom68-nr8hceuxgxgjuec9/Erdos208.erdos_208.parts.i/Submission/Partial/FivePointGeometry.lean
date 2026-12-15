import Submission.Partial.FivePoint

/-!
Linear-algebra and geometric consequences of the five-point determinant
estimate. This is partial independent work and does not import the specification.
-/

namespace Independent208FivePointGeometry

open Independent208FivePoint

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- For an arbitrary family of rows over Q, if every square minor of full
width vanishes, the rows have a common nonzero rational null vector. There is
no finiteness assumption on the family of rows. -/
theorem common_kernel_of_all_minors_zero {ι : Type*} {n : ℕ}
    (v : ι → Fin n → ℚ)
    (hzero : ∀ f : Fin n → ι, (Matrix.of fun i j => v (f i) j).det = 0) :
    ∃ c : Fin n → ℚ, c ≠ 0 ∧ ∀ x, ∑ j, v x j * c j = 0 := by
  classical
  let W : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range v)
  have hW : W ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank ℚ W = n := by
      rw [htop]
      simp [Module.finrank_fintype_fun_eq_card]
    have hbase := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
    change ∃ f : Fin (Module.finrank ℚ W) → (Fin n → ℚ),
      (∀ i, f i ∈ Set.range v) ∧
        Submodule.span ℚ (Set.range f) = W ∧ LinearIndependent ℚ f at hbase
    rw [hdim] at hbase
    obtain ⟨f, hfmem, hfspan, hfind⟩ := hbase
    have hex : ∀ i, ∃ x, v x = f i := by simpa only [Set.mem_range] using hfmem
    choose g hg using hex
    have hf : f = fun i => v (g i) := funext (fun i => (hg i).symm)
    have hli : LinearIndependent ℚ (fun i => v (g i)) := by rw [← hf]; exact hfind
    let M : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun i j => v (g i) j)
    have hM : M.transpose.det = 0 := by
      rw [Matrix.det_transpose]
      exact hzero g
    obtain ⟨w, hwne, hwzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
    have hcomb : (∑ i, w i • v (g i)) = 0 := by
      ext j
      have hz := congrFun hwzero j
      simpa [M, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using hz
    have hw : ∀ i, w i = 0 := Fintype.linearIndependent_iff.mp hli w hcomb
    apply hwne
    funext i
    simpa using hw i
  have hann : W.dualAnnihilator ≠ ⊥ := by
    intro h
    exact hW (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  obtain ⟨φ, hφmem, hφne⟩ := W.dualAnnihilator.ne_bot_iff.mp hann
  let c : Fin n → ℚ := fun i => φ ((Pi.basisFun ℚ (Fin n)) i)
  have hc : c ≠ 0 := by
    intro hc0
    apply hφne
    apply (Pi.basisFun ℚ (Fin n)).ext
    intro i
    have hi := congrFun hc0 i
    simpa [c] using hi
  refine ⟨c, hc, ?_⟩
  intro x
  have hx : v x ∈ W := Submodule.subset_span ⟨x, rfl⟩
  have hz : φ (v x) = 0 := (Submodule.mem_dualAnnihilator φ).mp hφmem (v x) hx
  have hsum : φ (v x) = ∑ i, v x i * c i := by
    have hb := (Pi.basisFun ℚ (Fin n)).sum_repr (v x)
    conv_lhs => rw [← hb]
    simp [Pi.basisFun_repr, c]
  linarith

/-- A determinant cell admits one nonzero rational auxiliary relation
`A₀ + A₁ d + A₂ d² + (B₀+B₁d)k = 0` for *all* its points. The index type
may be infinite; no assumption on prime or squarefree roots is used. -/
theorem common_auxiliary_curve_of_small {ι : Type*}
    (D L X H : ℝ) (d k : ι → ℤ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hroot : ∀ x, D ≤ (d x : ℝ) ∧ (d x : ℝ) ≤ 2*D)
    (hspan : ∀ x y, |(d x : ℝ) - (d y : ℝ)| ≤ L)
    (herr : ∀ x, |(d x : ℝ)^2*(k x : ℝ)-X| ≤ H)
    (hsmall : X^2*L^10 + 400*X*H*L^6*D^4 + 640*H^2*L^4*D^6 < D^10) :
    ∃ A₀ A₁ A₂ B₀ B₁ : ℚ,
      (A₀ ≠ 0 ∨ A₁ ≠ 0 ∨ A₂ ≠ 0 ∨ B₀ ≠ 0 ∨ B₁ ≠ 0) ∧
      ∀ x, A₀ + A₁*(d x : ℚ) + A₂*(d x : ℚ)^2 +
        (B₀+B₁*(d x : ℚ))*(k x : ℚ) = 0 := by
  let v : ι → Fin 5 → ℚ := fun x =>
    ![1, (d x : ℚ), (d x : ℚ)^2, (k x : ℚ), (d x : ℚ)*(k x : ℚ)]
  have hall (f : Fin 5 → ι) : (Matrix.of fun i j => v (f i) j).det = 0 := by
    let di : Fin 5 → ℤ := d ∘ f
    let ki : Fin 5 → ℤ := k ∘ f
    have hz : (witnessMatrix di ki).det = 0 :=
      five_point_det_zero_of_small D L X H di ki hD hL hX hH
        (fun i => hroot (f i)) (fun i j => hspan (f i) (f j))
        (fun i => herr (f i)) hsmall
    have hcast : (((witnessMatrix di ki).det : ℤ) : ℚ) = 0 := by exact_mod_cast hz
    rw [Int.cast_det] at hcast
    have hmatrix : (witnessMatrix di ki).map (fun z : ℤ => (z : ℚ)) =
        (Matrix.of fun i j => v (f i) j) := by
      ext i j
      fin_cases j <;> simp [v, witnessMatrix, di, ki]
    rwa [hmatrix] at hcast
  obtain ⟨c, hc, hv⟩ := common_kernel_of_all_minors_zero v hall
  refine ⟨c 0, c 1, c 2, c 3, c 4, ?_, ?_⟩
  · by_contra hn
    push_neg at hn
    apply hc
    funext i
    fin_cases i <;> simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2]
  · intro x
    have hx := hv x
    simp only [Fin.sum_univ_five] at hx
    simp [v] at hx
    linarith

/-- A finite rational vector has a common nonzero integral multiplier. -/
lemma clear_rational_vector_denominators {n : ℕ} (c : Fin n → ℚ) :
    ∃ q : ℤ, q ≠ 0 ∧ ∃ a : Fin n → ℤ, ∀ i, (a i : ℚ) = (q : ℚ)*c i := by
  classical
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) c
  have hq0 : (q : ℤ) ≠ 0 := nonZeroDivisors.ne_zero q.property
  have hex (i : Fin n) : ∃ a : ℤ, (a : ℚ) = (q : ℚ)*c i := by
    obtain ⟨a, ha⟩ := hq i
    refine ⟨a, ?_⟩
    simpa [Algebra.smul_def] using ha
  choose a ha using hex
  exact ⟨q, hq0, a, ha⟩

/-- Integer version of the common-kernel theorem. The same fixed nonzero
integer vector works for every row in an arbitrary (possibly infinite) family. -/
theorem common_integer_kernel_of_all_minors_zero {ι : Type*} {n : ℕ}
    (v : ι → Fin n → ℤ)
    (hzero : ∀ f : Fin n → ι, (Matrix.of fun i j => v (f i) j).det = 0) :
    ∃ c : Fin n → ℤ, c ≠ 0 ∧ ∀ x, ∑ j, v x j * c j = 0 := by
  classical
  let vQ : ι → Fin n → ℚ := fun x j => v x j
  have hzeroQ (f : Fin n → ι) : (Matrix.of fun i j => vQ (f i) j).det = 0 := by
    have hh : (((Matrix.of fun i j => v (f i) j).det : ℤ) : ℚ) = 0 := by
      exact_mod_cast hzero f
    rw [Int.cast_det] at hh
    have heq : (Matrix.of fun i j => v (f i) j).map (fun z : ℤ => (z : ℚ)) =
        (Matrix.of fun i j => vQ (f i) j) := by ext i j; rfl
    rwa [heq] at hh
  obtain ⟨cQ, hcQ, hvQ⟩ := common_kernel_of_all_minors_zero vQ hzeroQ
  obtain ⟨q, hq, c, hc⟩ := clear_rational_vector_denominators cQ
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hcne : c ≠ 0 := by
    intro hc0
    apply hcQ
    funext i
    have hi : (c i : ℚ) = 0 := by rw [hc0]; simp
    have hi' : (q : ℚ)*cQ i = 0 := by rw [← hc i]; exact hi
    exact (mul_eq_zero.mp hi').resolve_left hqQ
  refine ⟨c, hcne, ?_⟩
  intro x
  have hcast : (((∑ j, v x j*c j) : ℤ) : ℚ) = 0 := by
    calc
      _ = ∑ j, (v x j : ℚ)*((q : ℚ)*cQ j) := by simp only [Int.cast_sum, Int.cast_mul, hc]
      _ = (q : ℚ)*(∑ j, vQ x j*cQ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [vQ]
        ring
      _ = 0 := by rw [hvQ x, mul_zero]
  exact_mod_cast hcast

/-- The nondividing-linear-factor case is controlled by one fixed integer
resultant. The identity includes the case `B(d)=0` without any division. -/
theorem resultant_identity (a₀ a₁ a₂ b₀ b₁ d k : ℤ)
    (hcurve : a₀+a₁*d+a₂*d^2+(b₀+b₁*d)*k = 0) :
    a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2 =
      (b₀+b₁*d)*(a₂*(b₀-b₁*d)-a₁*b₁-b₁^2*k) := by
  have hi : a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2 =
      (b₀+b₁*d)*(a₂*(b₀-b₁*d)-a₁*b₁-b₁^2*k) +
        b₁^2*(a₀+a₁*d+a₂*d^2+(b₀+b₁*d)*k) := by ring
  rw [hcurve] at hi
  simpa using hi

theorem resultant_dvd (a₀ a₁ a₂ b₀ b₁ d k : ℤ)
    (hcurve : a₀+a₁*d+a₂*d^2+(b₀+b₁*d)*k = 0) :
    (b₀+b₁*d) ∣ (a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2) :=
  ⟨a₂*(b₀-b₁*d)-a₁*b₁-b₁^2*k,
    resultant_identity a₀ a₁ a₂ b₀ b₁ d k hcurve⟩

/-- An integer auxiliary relation simultaneously holds for every witness in a
cell satisfying the five-point smallness condition. -/
theorem common_integer_auxiliary_curve_of_small {ι : Type*}
    (D L X H : ℝ) (d k : ι → ℤ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hroot : ∀ x, D ≤ (d x : ℝ) ∧ (d x : ℝ) ≤ 2*D)
    (hspan : ∀ x y, |(d x : ℝ) - (d y : ℝ)| ≤ L)
    (herr : ∀ x, |(d x : ℝ)^2*(k x : ℝ)-X| ≤ H)
    (hsmall : X^2*L^10 + 400*X*H*L^6*D^4 + 640*H^2*L^4*D^6 < D^10) :
    ∃ A₀ A₁ A₂ B₀ B₁ : ℤ,
      (A₀ ≠ 0 ∨ A₁ ≠ 0 ∨ A₂ ≠ 0 ∨ B₀ ≠ 0 ∨ B₁ ≠ 0) ∧
      ∀ x, A₀ + A₁*d x + A₂*(d x)^2 + (B₀+B₁*d x)*k x = 0 := by
  let v : ι → Fin 5 → ℤ := fun x =>
    ![1, d x, (d x)^2, k x, d x*k x]
  have hall (f : Fin 5 → ι) : (Matrix.of fun i j => v (f i) j).det = 0 := by
    let di : Fin 5 → ℤ := d ∘ f
    let ki : Fin 5 → ℤ := k ∘ f
    have hz := five_point_det_zero_of_small D L X H di ki hD hL hX hH
        (fun i => hroot (f i)) (fun i j => hspan (f i) (f j))
        (fun i => herr (f i)) hsmall
    have hm : Matrix.of (fun i j => v (f i) j) = witnessMatrix di ki := by
      ext i j
      fin_cases j <;> simp [v, witnessMatrix, di, ki]
    rwa [hm]
  obtain ⟨c, hc, hv⟩ := common_integer_kernel_of_all_minors_zero v hall
  refine ⟨c 0, c 1, c 2, c 3, c 4, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    apply hc
    funext i
    fin_cases i <;> simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2]
  · intro x
    have hx := hv x
    simp only [Fin.sum_univ_five] at hx
    simp [v] at hx
    linarith

end Independent208FivePointGeometry
