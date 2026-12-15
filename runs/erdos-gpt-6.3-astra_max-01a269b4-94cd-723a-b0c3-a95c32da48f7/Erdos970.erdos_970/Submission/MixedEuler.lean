import Submission.AuxDef

/-!
# A harmonic majorant for the mixed weight

The weight need not itself be multiplicative: its factor at a missing prime can
be different from 1. We instead expand a finite product of local sums and inject
`seg x` into its exponent vectors. This also handles a zero local factor at 2.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset
namespace Mixed

lemma fac_bounds (D : Finset ℕ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    0 ≤ mixFac D p n ∧ mixFac D p n ≤ 1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h' : (1:ℝ) ≤ (p:ℝ) - 1 := by linarith
  have hv : 0 ≤ 1 / ((p:ℝ)-1) := by positivity
  have hw : 1 / ((p:ℝ)-1) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
    linarith
  unfold mixFac
  split_ifs <;> constructor <;> linarith

lemma wt_nonneg (z : ℕ) (D : Finset ℕ) (n : ℕ) : 0 ≤ mixWt z D n :=
  prod_nonneg fun _ hp ↦ (fac_bounds D (Nat.prime_of_mem_primesBelow hp) n).1

lemma wt_le_one (z : ℕ) (D : Finset ℕ) (n : ℕ) : mixWt z D n ≤ 1 :=
  prod_le_one (fun _ hp ↦ (fac_bounds D (Nat.prime_of_mem_primesBelow hp) n).1)
    fun _ hp ↦ (fac_bounds D (Nat.prime_of_mem_primesBelow hp) n).2

/-- The factor of `mixWt` at a prime `p`, extended trivially for `p ≥ z`. -/
private def localWt (z : ℕ) (D : Finset ℕ) (p n : ℕ) : ℝ :=
  if p < z then mixFac D p n else 1

private lemma local_nonneg (z : ℕ) (D : Finset ℕ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    0 ≤ localWt z D p n := by
  unfold localWt
  split
  · exact (fac_bounds D hp n).1
  · exact zero_le_one

private lemma local_eq (z : ℕ) (D : Finset ℕ) (p : ℕ) {m n : ℕ} (h : p ∣ m ↔ p ∣ n) :
    localWt z D p m = localWt z D p n := by
  simp only [localWt, mixFac, h]

/-- The harmonic contribution of a local exponent. -/
private def piece (z : ℕ) (D : Finset ℕ) (p i : ℕ) : ℝ :=
  localWt z D p (p ^ i) / (p:ℝ) ^ i

private lemma piece_nonneg (z : ℕ) (D : Finset ℕ) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 ≤ piece z D p i :=
  div_nonneg (local_nonneg z D hp _) (by positivity)

/-- Both kinds of sieving have local harmonic mass exactly 1 below `z`. -/
private lemma local_identity (z : ℕ) (D : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    localWt z D p p / ((p:ℝ)-1) + localWt z D p 1 =
      if z ≤ p then (p:ℝ) / (p-1) else 1 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  by_cases hzp : z ≤ p
  · simp only [localWt, not_lt.mpr hzp, if_false, hzp, if_true]
    field_simp
    ring
  · simp only [localWt, lt_of_not_ge hzp, if_true, mixFac, dvd_refl, hp.not_dvd_one,
      if_false, hzp]
    split <;> ring

private lemma sum_piece (z : ℕ) (D : Finset ℕ) {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ i ∈ range (K+1), piece z D p i ≤ if z ≤ p then (p:ℝ) / (p-1) else 1 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hg := hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h)
  have hsum : ∑ i ∈ range K, (p:ℝ)⁻¹ ^ i ≤ (1 - (p:ℝ)⁻¹)⁻¹ :=
    (hg.summable.sum_le_tsum (range K) (fun _ _ ↦ by positivity)).trans_eq hg.tsum_eq
  rw [sum_range_succ', ← local_identity z D hp]
  have hzero : piece z D p 0 = localWt z D p 1 := by simp [piece]
  rw [hzero]
  apply add_le_add_left
  calc
    _ = localWt z D p p / (p:ℝ) * ∑ i ∈ range K, (p:ℝ)⁻¹ ^ i := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      have he : p ∣ p ^ (i+1) ↔ p ∣ p := iff_of_true (dvd_pow_self _ (by omega)) dvd_rfl
      rw [piece, local_eq z D p he, pow_succ, inv_pow]
      ring
    _ ≤ localWt z D p p / (p:ℝ) * (1 - (p:ℝ)⁻¹)⁻¹ :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg (local_nonneg z D hp _) hp0.le)
    _ = _ := by field_simp

/-- Recover a number from its exponent vector, extending by zero on missing primes. -/
private lemma recover {n : ℕ} {x : ℝ} (hn : n ∈ seg x) :
    (∏ p ∈ pr 0 x, p ^ n.factorization p) = n := by
  obtain ⟨hn0, hnx⟩ := mem_seg.mp hn
  have hsub : n.primeFactors ⊆ pr 0 x := by
    intro p hp
    obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_pr.mpr ⟨hp, Nat.cast_pos.mpr hp.pos,
      le_trans (by exact_mod_cast Nat.le_of_dvd hn0 hpn : (p:ℝ) ≤ n) hnx⟩
  refine Eq.trans (prod_subset hsub ?_).symm (Nat.prod_primeFactors_pow_factorization hn0.ne').symm
  intro p hp hpn
  have hnd : ¬p ∣ n := fun h ↦ hpn (Nat.mem_primeFactors.mpr ⟨(mem_pr.mp hp).1, h, hn0.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]

private lemma prod_piece {x : ℝ} {z n : ℕ} (hz : (z:ℝ) ≤ x) (D : Finset ℕ) (hn : n ∈ seg x) :
    (∏ p ∈ pr 0 x, piece z D p (n.factorization p)) = mixWt z D n / n := by
  have hsub : (pr 0 x).filter (· < z) = Nat.primesBelow z := by
    ext p
    rw [mem_filter, mem_pr, Nat.mem_primesBelow]
    refine ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun ⟨hlt, hp⟩ ↦ ⟨⟨hp, Nat.cast_pos.mpr hp.pos, ?_⟩, hlt⟩⟩
    exact le_trans (by exact_mod_cast hlt.le : (p:ℝ) ≤ z) hz
  simp only [piece, prod_div_distrib]
  congr 1
  · rw [mixWt, ← hsub, prod_filter]
    refine prod_congr rfl fun p hp ↦ local_eq z D p ?_
    have hp' := (mem_pr.mp hp).1
    exact ⟨fun hd ↦ hd.trans ((hp'.pow_dvd_iff_le_factorization (mem_seg.mp hn).1.ne').mpr le_rfl),
      fun hd ↦ dvd_pow_self _ (hp'.factorization_pos_of_dvd (mem_seg.mp hn).1.ne' hd).ne'⟩
  · exact_mod_cast recover hn

/-- Expand the product over primes as a sum over a box of exponent vectors. -/
theorem euler : MixEuler := by
  intro x z hz D
  classical
  let P := pr 0 x
  let K : ℕ → ℕ := fun p ↦ (seg x).sup (fun n ↦ n.factorization p)
  let t : ℕ → Finset ℕ := fun p ↦ range (K p + 1)
  let e : ℕ → (p : ℕ) → p ∈ P → ℕ := fun n p _ ↦ n.factorization p
  let F : ((p : ℕ) → p ∈ P → ℕ) → ℝ :=
    fun u ↦ ∏ p ∈ P.attach, piece z D p.val (u p.val p.property)
  have hinj : Set.InjOn e ↑(seg x) := by
    intro n hn m hm he
    calc
      n = ∏ p ∈ P, p ^ n.factorization p := (recover hn).symm
      _ = ∏ p ∈ P, p ^ m.factorization p := by
        refine prod_congr rfl fun p hp ↦ ?_
        exact congrArg (fun u ↦ p ^ u) (congrFun (congrFun he p) hp)
      _ = m := recover hm
  have hsub : (seg x).image e ⊆ P.pi t := by
    intro u hu
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hu
    exact mem_pi.mpr fun p _ ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun k : ℕ ↦
      k.factorization p) hn))
  calc
    _ = ∑ u ∈ (seg x).image e, F u := by
      rw [sum_image hinj]
      refine sum_congr rfl fun n hn ↦ ?_
      exact (prod_piece hz D hn).symm.trans
        (prod_attach P (fun p ↦ piece z D p (n.factorization p))).symm
    _ ≤ ∑ u ∈ P.pi t, F u := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ ?_
      exact prod_nonneg fun p _ ↦ piece_nonneg z D (mem_pr.mp p.property).1 _
    _ = ∏ p ∈ P, ∑ i ∈ t p, piece z D p i := (prod_sum P t (piece z D)).symm
    _ ≤ ∏ p ∈ P, if z ≤ p then (p:ℝ) / (p-1) else 1 := by
      refine prod_le_prod ?_ fun p hp ↦ sum_piece z D (mem_pr.mp hp).1 (K p)
      exact fun p hp ↦ sum_nonneg fun _ _ ↦ piece_nonneg z D (mem_pr.mp hp).1 _
    _ = _ := (prod_filter _ _).symm

end Mixed

theorem mix_euler : MixEuler := Mixed.euler

end E970
