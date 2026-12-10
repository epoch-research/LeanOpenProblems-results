import Submission.E773.WeylSlice9

/-!
# Horizontal residue slices

Partition a finite lattice set by row and horizontal residue. For a horizontally convex set,
any nonempty part is indexed by an entire integer interval.
-/

namespace E773.GramMinor29

/-- Every row of `S` contains all lattice points between any two of its points. -/
def HorizontalConvex (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ {a b x y : ℤ}, (a, y) ∈ S → (b, y) ∈ S → a ≤ x → x ≤ b → (x, y) ∈ S

/-- On a live fiber, Euclidean quotient gives interval coordinates, with inverse `t ↦ (Q*t+r,y)`. -/
private theorem live_fiber_interval {S : Finset (ℤ × ℤ)} (hS : HorizontalConvex S)
    {Q y r : ℤ} (hQ : 0 < Q) (hr : 0 ≤ r ∧ r < Q)
    (hne : (S.filter fun z => (z.2, z.1 % Q) = (y, r)).Nonempty) (F : ℤ × ℤ → ℂ) :
    ∃ lo hi : ℤ, lo ≤ hi ∧
      (∀ t : ℤ, t ∈ Finset.Icc lo hi ↔ (Q * t + r, y) ∈ S) ∧
      (∑ z ∈ S with (z.2, z.1 % Q) = (y, r), F z) =
        ∑ t ∈ Finset.Icc lo hi, F (Q * t + r, y) := by
  let P := S.filter fun z => (z.2, z.1 % Q) = (y, r)
  let idx (z : ℤ × ℤ) := z.1 / Q
  let pt (t : ℤ) := (Q * t + r, y)
  have back (z : ℤ × ℤ) (hz : z ∈ P) : pt (idx z) = z := by
    have he : (z.2, z.1 % Q) = (y, r) := (Finset.mem_filter.mp hz).2
    obtain ⟨hy, hm⟩ := Prod.mk.inj he
    exact Prod.ext (by simpa only [pt, idx, ← hm] using Int.mul_ediv_add_emod z.1 Q) hy.symm
  have forth (t : ℤ) : idx (pt t) = t := by
    change (Q * t + r) / Q = t
    rw [Int.mul_add_ediv_left _ _ hQ.ne', Int.ediv_eq_zero_of_lt hr.1 hr.2, add_zero]
  let T := P.image idx
  have hT : T.Nonempty := hne.image idx
  have mem_T (t : ℤ) : t ∈ T ↔ pt t ∈ S := by
    constructor
    · intro ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      rw [back z hz]
      exact (Finset.mem_filter.mp hz).1
    · intro ht
      have hp : pt t ∈ P := Finset.mem_filter.mpr ⟨ht, by simp [pt, Int.emod_eq_of_lt hr.1 hr.2]⟩
      exact Finset.mem_image.mpr ⟨pt t, hp, forth t⟩
  let lo := T.min' hT
  let hi := T.max' hT
  have hlo : pt lo ∈ S := (mem_T lo).mp (T.min'_mem hT)
  have hhi : pt hi ∈ S := (mem_T hi).mp (T.max'_mem hT)
  have interval (t : ℤ) : t ∈ Finset.Icc lo hi ↔ pt t ∈ S := by
    rw [Finset.mem_Icc]
    constructor
    · rintro ⟨hlt, hth⟩
      exact hS hlo hhi (add_le_add_left (mul_le_mul_of_nonneg_left hlt hQ.le) r)
        (add_le_add_left (mul_le_mul_of_nonneg_left hth hQ.le) r)
    · intro ht
      exact ⟨T.min'_le t ((mem_T t).mpr ht), T.le_max' t ((mem_T t).mpr ht)⟩
  refine ⟨lo, hi, T.min'_le_max' hT, interval, ?_⟩
  have heq : Finset.Icc lo hi = T := Finset.ext fun t => (interval t).trans (mem_T t).symm
  change (∑ z ∈ P, F z) = ∑ t ∈ Finset.Icc lo hi, F (pt t)
  rw [heq, Finset.sum_image]
  · exact Finset.sum_congr rfl fun z hz => congrArg F (back z hz).symm
  · intro z hz w hw h
    exact (back z hz).symm.trans ((congrArg pt h).trans (back w hw))

/-- One occupied row and residue carries at least the total norm divided by the number of
possible row-residue labels. Its full parameter set, not just a subset, is `Icc lo hi`. -/
theorem exists_residue_interval {S : Finset (ℤ × ℤ)} (hne : S.Nonempty) (hS : HorizontalConvex S)
    {q : ℕ} (hq : 0 < q) (F : ℤ × ℤ → ℂ) :
    ∃ y r lo hi : ℤ, 0 ≤ r ∧ r < (q : ℤ) ∧ lo ≤ hi ∧
      (∀ t : ℤ, t ∈ Finset.Icc lo hi ↔ ((q : ℤ) * t + r, y) ∈ S) ∧
      ‖∑ z ∈ S, F z‖ ≤ (((S.image Prod.snd).card * q : ℕ) : ℝ) *
        ‖∑ t ∈ Finset.Icc lo hi, F ((q : ℤ) * t + r, y)‖ := by
  classical
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  let label (z : ℤ × ℤ) := (z.2, z.1 % (q : ℤ))
  let L := S.image label
  let G (a : ℤ × ℤ) := ∑ z ∈ S with label z = a, F z
  have hgrid : L ⊆ (S.image Prod.snd) ×ˢ Finset.Ico (0 : ℤ) (q : ℤ) := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz,
      Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hq'.ne', Int.emod_lt_of_pos _ hq'⟩⟩
  have hcard : L.card ≤ (S.image Prod.snd).card * q := by
    simpa only [Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast] using
      Finset.card_le_card hgrid
  obtain ⟨⟨y, r⟩, hyr, hmax⟩ := L.exists_max_image (fun a => ‖G a‖) (hne.image label)
  have hr : 0 ≤ r ∧ r < (q : ℤ) := Finset.mem_Ico.mp (Finset.mem_product.mp (hgrid hyr)).2
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hyr
  obtain ⟨lo, hi, hle, hmem, hsum⟩ := live_fiber_interval hS hq' hr
    ⟨z, Finset.mem_filter.mpr ⟨hz, he⟩⟩ F
  have htotal : (∑ a ∈ L, G a) = ∑ z ∈ S, F z :=
    Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem label hz) F
  refine ⟨y, r, lo, hi, hr.1, hr.2, hle, hmem, ?_⟩
  change G (y, r) = _ at hsum
  rw [← hsum, ← htotal]
  calc
    ‖∑ a ∈ L, G a‖ ≤ ∑ _a ∈ L, ‖G (y, r)‖ := norm_sum_le_of_le L hmax
    _ = (L.card : ℝ) * ‖G (y, r)‖ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (norm_nonneg _)

/-- A horizontal coordinate bound controls the length of any exact residue slice. -/
theorem slice_length_le {S : Finset (ℤ × ℤ)} {N q : ℕ} (hq : 0 < q) {y r lo hi : ℤ}
    (hN : ∀ z ∈ S, |z.1| ≤ 2 * (N : ℤ))
    (hmem : ∀ t : ℤ, t ∈ Finset.Icc lo hi ↔ ((q : ℤ) * t + r, y) ∈ S) :
    (Finset.Icc lo hi).card ≤ (4 * N) / q + 1 := by
  by_cases h : lo ≤ hi
  · have hl := (abs_le.mp (hN _ ((hmem lo).mp (Finset.mem_Icc.mpr ⟨le_rfl, h⟩)))).1
    have hh := (abs_le.mp (hN _ ((hmem hi).mp (Finset.mem_Icc.mpr ⟨h, le_rfl⟩)))).2
    change -(2 * (N : ℤ)) ≤ (q : ℤ) * lo + r at hl
    change (q : ℤ) * hi + r ≤ 2 * (N : ℤ) at hh
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    have hspan : hi - lo ≤ 4 * (N : ℤ) / (q : ℤ) := by
      apply (Int.le_ediv_iff_mul_le hq').mpr
      linarith only [hl, hh]
    rw [Int.card_Icc, Int.toNat_le]
    push_cast
    omega
  · simp [Finset.Icc_eq_empty_of_lt (lt_of_not_ge h)]

/-- A vertical coordinate bound controls the number of occupied rows. -/
theorem row_count_le {S : Finset (ℤ × ℤ)} {N : ℕ} (hN : ∀ z ∈ S, |z.2| ≤ 2 * (N : ℤ)) :
    (S.image Prod.snd).card ≤ 4 * N + 1 := by
  have hsub : S.image Prod.snd ⊆ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr (abs_le.mp (hN z hz))
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ = _ := by rw [Int.card_Icc]; omega


/-- The Fourier character `exp (2π i x)` used by the scalar inverse. -/
noncomputable abbrev E : ℝ → ℂ := WeylSlice9.phase

theorem E_add (x y : ℝ) : E (x + y) = E x * E y := WeylSlice9.phase_add x y

@[simp] theorem norm_E (x : ℝ) : ‖E x‖ = 1 := WeylSlice9.norm_phase x

/-- A large quadratic sum on any closed integer interval of at most `X` points
forces a rational approximation to its leading coefficient, at scale `X⁻²`. -/
theorem weyl_interval29 {X M : ℕ} (hX : 0 < X) (hM : 0 < M)
    (lo hi : ℤ) (a b : ℝ) (hcard : (Finset.Icc lo hi).card ≤ X)
    (hsize : 256 * M ^ 4 ≤ X)
    (hlarge : (X : ℝ) ≤ (M : ℝ) * ‖∑ n ∈ Finset.Icc lo hi, E (a * (n : ℝ) ^ 2 + b * n)‖) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 128 * M ^ 2 ∧
      ∃ m : ℤ, |(t : ℝ) * a - (m : ℝ)| * (X : ℝ) ^ 2 ≤ 256 * (M : ℝ) ^ 4 := by
  rw [← Finset.Ico_add_one_right_eq_Icc lo hi] at hcard hlarge
  have hMp : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨t, m, ht, hden, herr⟩ := WeylSlice9.quadratic_inverse_Ico (X := X) lo (hi + 1) a b M
    (by exact_mod_cast (show 1 ≤ M from hM)) (by exact_mod_cast hsize) hcard
    ((div_le_iff₀ hMp).mpr (by simpa only [mul_comm (M : ℝ)] using hlarge))
  exact ⟨t, ht, by exact_mod_cast hden, m, (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hX) 2)).mp herr⟩

open Finset

/-- On each horizontal residue class, only a constant factor (of modulus at most one), a
quadratic perturbation of `H`, and unrestricted linear and constant frequencies remain. -/
def Rows (S : Finset (ℤ × ℤ)) (q N : ℕ) (H G : ℝ) (F : ℤ × ℤ → ℂ) : Prop :=
  ∀ y ∈ S.image Prod.snd, ∀ r : ℤ, 0 ≤ r → r < (q:ℤ) → ∃ (A B C : ℝ) (v : ℂ),
    ‖v‖ ≤ 1 ∧ |A-H| * (N:ℝ)^2 ≤ G ∧ ∀ x : ℤ, (x,y) ∈ S → x % (q:ℤ) = r →
      F (x,y) = v * E (A * (x:ℝ)^2 + B*x + C)

/-- The constant phase and residue factor do not increase the quadratic sum's norm. -/
lemma norm_residue_sum_le {lo hi y r : ℤ} {q : ℕ} {A B C : ℝ} {v : ℂ} {F : ℤ × ℤ → ℂ}
    (hv : ‖v‖ ≤ 1) (hval : ∀ t ∈ Icc lo hi, F ((q:ℤ)*t+r,y) =
      v * E (A * ((q:ℝ)*t+r)^2 + B*((q:ℝ)*t+r) + C)) :
    ‖∑ t ∈ Icc lo hi, F ((q:ℤ)*t+r,y)‖ ≤ ‖∑ t ∈ Icc lo hi,
      E (((q:ℝ)^2*A) * (t:ℝ)^2 + ((2*A*r+B)*q)*t)‖ := by
  let T₁ := v * E (A*(r:ℝ)^2 + B*r + C)
  have hT₁ : ‖T₁‖ ≤ 1 := by simpa only [T₁,norm_mul,norm_E,mul_one] using hv
  have hs : (∑ t ∈ Icc lo hi, F ((q:ℤ)*t+r,y)) = T₁ * ∑ t ∈ Icc lo hi,
      E (((q:ℝ)^2*A) * (t:ℝ)^2 + ((2*A*r+B)*q)*t) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [hval t ht]
    dsimp only [T₁]
    rw [mul_assoc, ← E_add]
    congr 2
    ring
  rw [hs,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hT₁

/-- Passing back from the residue parameter `t` to `x=q*t+r` loses `q²` in the denominator
but *no* factor `q` in the normalized approximation radius. -/
lemma undo_stride {A H G B N X q t m : ℝ} (hq : 0 < q) (ht : 1 ≤ t)
    (hN : 0 ≤ N) (_hX : 0 ≤ X) (hNqX : N ≤ X*q) (hA : |A-H| *N^2 ≤ G)
    (hm : |t*(q^2*A)-m| *X^2 ≤ B) :
    |H - m/(t*q^2)| * N^2 ≤ G + B := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hden : 0 < t*q^2 := by positivity
  have hab : |A - m/(t*q^2)| = |t*(q^2*A)-m| / (t*q^2) := by
    rw [← abs_of_pos hden, ← abs_div]
    congr 1
    rw [abs_of_pos hden]
    field_simp
  have hh := abs_sub_le H A (m/(t*q^2))
  rw [abs_sub_comm H A] at hh
  calc
    |H - m/(t*q^2)| * N^2 ≤ (|A-H|+|A-m/(t*q^2)|)*N^2 := by gcongr
    _ = |A-H| *N^2+|A-m/(t*q^2)| *N^2 := add_mul ..
    _ ≤ G+|A-m/(t*q^2)| *(X*q)^2 := by gcongr
    _ = G+(|t*(q^2*A)-m| *X^2)/t := by rw [hab]; field_simp
    _ ≤ G+|t*(q^2*A)-m| *X^2 := by
      gcongr
      exact div_le_self (by positivity) ht
    _ ≤ _ := by linarith

/-- A large sum for the model on a horizontally convex lattice gate forces its central
quadratic coefficient to be major. No compactness, summation over unbounded radii, or
asymptotic theorem enters. -/
theorem major_of_large_model {N M q : ℕ} {S : Finset (ℤ × ℤ)} {H G : ℝ} {F : ℤ × ℤ → ℂ}
    (hq : 0 < q) (hqN : q ≤ N) (hM : 0 < M) (hscale : 256 * (25*M)^4 ≤ 4*N/q + 1)
    (hconv : HorizontalConvex S)
    (hbox : ∀ z ∈ S, |z.1| ≤ 2*(N:ℤ) ∧ |z.2| ≤ 2*(N:ℤ))
    (hrows : Rows S q N H G F) (hlarge : (N:ℝ)^2 ≤ (M:ℝ)*‖∑ z ∈ S, F z‖) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 128*(25*M)^2*q^2 ∧ ∃ b : ℤ,
      |H-b/(s:ℝ)| *(N:ℝ)^2 ≤ G + 256*((25*M:ℕ):ℝ)^4 := by
  have hN : 0 < N := hq.trans_le hqN
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hne : S.Nonempty := by
    by_contra! h
    simp [h] at hlarge
    omega
  let X := 4*N/q+1
  obtain ⟨y,r,lo,hi,hr0,hrq,hle,hmem,hsum⟩ := exists_residue_interval hne hconv hq F
  have hy : y ∈ S.image Prod.snd := Finset.mem_image.mpr
    ⟨((q:ℤ)*lo+r,y),(hmem lo).mp (mem_Icc.mpr ⟨le_rfl,hle⟩),rfl⟩
  obtain ⟨A,B,C,v,hv,hA,hval⟩ := hrows y hy r hr0 hrq
  let W := ‖∑ t ∈ Icc lo hi, E (((q:ℝ)^2*A)*(t:ℝ)^2+((2*A*r+B)*q)*t)‖
  have hW : ‖∑ t ∈ Icc lo hi, F ((q:ℤ)*t+r,y)‖ ≤ W := by
    apply norm_residue_sum_le (C := C) hv
    intro t ht
    have hr : ((q:ℤ)*t+r) % (q:ℤ) = r := by simp [Int.emod_eq_of_lt hr0 hrq]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      hval _ ((hmem t).mp ht) hr
  let R := (S.image Prod.snd).card
  have hrowsize : R ≤ 5*N := (row_count_le (fun z hz => (hbox z hz).2)).trans (by omega)
  have hXq : X*q ≤ 5*N := by
    dsimp only [X]
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (4*N) q
    omega
  have hRX : X * (R*q) ≤ 25*N^2 := calc
    _ = (X*q)*R := by ring
    _ ≤ (5*N)*(5*N) := Nat.mul_le_mul hXq hrowsize
    _ = _ := by ring
  have hT : (N:ℝ)^2 ≤ (M:ℝ)*((R*q:ℕ)*W) := hlarge.trans <| by
    gcongr
    exact hsum.trans (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))
  have htest : (X:ℝ) ≤ ((25*M:ℕ):ℝ)*W := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hN')).mp
    calc (X:ℝ)*(N:ℝ)^2 ≤ (X:ℝ)*((M:ℝ)*((R*q:ℕ)*W)) := by gcongr
         _ = ((X:ℝ)*(R*q:ℕ))*((M:ℝ)*W) := by ring
         _ ≤ (25*(N:ℝ)^2)*((M:ℝ)*W) := by
           exact mul_le_mul_of_nonneg_right (by exact_mod_cast hRX) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
         _ = _ := by push_cast; ring
  have hXpos : 0 < X := Nat.succ_pos _
  have hem := slice_length_le hq (fun z hz => (hbox z hz).1) hmem
  obtain ⟨t,ht,htbound,b,hb⟩ := weyl_interval29 hXpos (show 0 < 25*M by positivity)
    lo hi ((q:ℝ)^2*A) ((2*A*r+B)*q) hem hscale htest
  have hNX : N ≤ X*q := by
    have := Nat.lt_div_mul_add (a := 4*N) hq
    dsimp only [X]; rw [add_mul,one_mul]; omega
  refine ⟨t*q^2,by positivity,Nat.mul_le_mul_right _ htbound,b,?_⟩
  simp only [Nat.cast_mul, Nat.cast_pow]
  exact undo_stride hq' (by exact_mod_cast ht) hN'.le (Nat.cast_nonneg X) (by exact_mod_cast hNX)
    hA (by exact_mod_cast hb)

/-- For the exponential convention `exp (I * (2πx))`. -/
theorem E_eq_exp (x : ℝ) : E x = Complex.exp (Complex.I * ↑(2 * Real.pi * x)) := by
  change (Real.fourierChar x : ℂ) = _
  rw [Real.fourierChar_apply, mul_comm]

/-- A certified real error gives a normalized residual on the unit additive circle. -/
lemma major_torus_of_real {s N : ℕ} {b : ℤ} {H B : ℝ} (hs : 0 < s) (hN : 0 < N)
    (h : |H - b / (s:ℝ)| * (N:ℝ)^2 ≤ B) :
    ‖(s : ℤ) • (H : UnitAddCircle)‖ ≤ (s:ℝ)*(B/(N:ℝ)^2) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have he := (le_div_iff₀ (sq_pos_of_pos hN')).mpr h
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast, UnitAddCircle.norm_eq]
  apply (round_le _ b).trans
  have heq : (s:ℝ)*H-b = (s:ℝ)*(H-b/(s:ℝ)) := by field_simp
  rw [heq,abs_mul, abs_of_pos hs']
  exact mul_le_mul_of_nonneg_left he hs'.le

set_option exponentiation.threshold 50001 in
/-- Parameters for `N=M^50000`. The four quadratic / two linear budgets in a pair of selected
atoms only enter through the bound on the common residue denominator `q`. -/
theorem major3000_of_large_model {N M q : ℕ} {S : Finset (ℤ × ℤ)} {H G : ℝ} {F : ℤ × ℤ → ℂ}
    (hq : 0 < q) (hqB : q ≤ M^1320) (hM : 64 ≤ M) (hN : N = M^50000)
    (hconv : HorizontalConvex S) (hbox : ∀ z ∈ S, |z.1| ≤ 2*(N:ℤ) ∧ |z.2| ≤ 2*(N:ℤ))
    (hG : G ≤ 2*(M:ℝ)^220) (hrows : Rows S q N H G F)
    (hlarge : (N:ℝ)^2 ≤ (M:ℝ)*‖∑ z ∈ S, F z‖) :
    ∃ s : ℕ, 0 < s ∧ s ≤ M^3000 ∧
      ‖(s : ℤ) • (H : UnitAddCircle)‖ ≤ (s:ℝ)*((M:ℝ)^3000/(N:ℝ)^2) := by
  have hM' : 0 < M := by omega
  have h256 : 256 ≤ M^2 := le_trans (by decide : 256 ≤ 64^2) (Nat.pow_le_pow_left hM 2)
  have h25 : 25*M ≤ M^2 := by rw [pow_two]; exact Nat.mul_le_mul_right M (by omega)
  have herr : 256*(25*M)^4 ≤ M^10 := calc
    256*(25*M)^4 ≤ M^2*(M^2)^4 := Nat.mul_le_mul h256 (Nat.pow_le_pow_left h25 4)
    _ = _ := by rw [← pow_mul, ← pow_add]
  have h1p : M^1320 ≤ M^50000 := Nat.pow_le_pow_right hM' (by decide)
  have hqN : q ≤ N := hqB.trans (h1p.trans_eq hN.symm)
  have hscale : 256*(25*M)^4 ≤ 4*N/q+1 := by
    apply (le_trans herr)
    apply Nat.le_succ_of_le
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc M^10*q ≤ M^10*M^1320 := Nat.mul_le_mul_left _ hqB
         _ = M^(10+1320) := (pow_add ..).symm
         _ ≤ M^50000 := Nat.pow_le_pow_right hM' (by decide)
         _ = N := hN.symm
         _ ≤ _ := by omega
  obtain ⟨s,hs,hden,b,hB⟩ := major_of_large_model hq hqN hM' hscale hconv hbox hrows hlarge
  have hden' : s ≤ M^3000 := hden.trans <| calc
    128*(25*M)^2*q^2 ≤ M^2*(M^2)^2*(M^1320)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h25 2)) (Nat.pow_le_pow_left hqB 2)
    _ = M^((2+2*2)+1320*2) := by rw [pow_add, pow_add, pow_mul, pow_mul]
    _ ≤ _ := pow_le_pow_right' hM' (by decide)
  have herr' : G+256*((25*M:ℕ):ℝ)^4 ≤ (M:ℝ)^3000 := by
    have h1 : 256*((25*M:ℕ):ℝ)^4 ≤ (M:ℝ)^220 := by
      exact_mod_cast herr.trans (pow_le_pow_right' hM' (by decide : 10 ≤ 220))
    calc G+256*((25*M:ℕ):ℝ)^4 ≤ 2*(M:ℝ)^220+(M:ℝ)^220 := add_le_add hG h1
         _ = 3*(M:ℝ)^220 := by ring
         _ ≤ (M:ℝ)^1*(M:ℝ)^220 := by
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           rw [pow_one]; exact_mod_cast (show 3 ≤ M by omega)
         _ = (M:ℝ)^(1+220) := (pow_add ..).symm
         _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ M from hM')) (by decide : 1+220 ≤ 3000)
  exact ⟨s,hs,hden',major_torus_of_real hs (hq.trans_le hqN) (hB.trans herr')⟩

end E773.GramMinor29
