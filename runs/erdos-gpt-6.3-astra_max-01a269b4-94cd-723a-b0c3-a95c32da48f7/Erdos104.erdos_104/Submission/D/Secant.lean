import Submission.D.Patch

/-! A countable implicit-patch cover of triples on non-ruled secants. -/
noncomputable section
namespace Erdos104.D

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def nonruled (m : V →L[ℝ] ℝ) (P : V → ℝ) (x y z : V) :=
  m x ≠ m y ∧ m y ≠ m z ∧ m z ≠ m x ∧
  (m y-m z) • x + (m z-m x) • y + (m x-m y) • z = 0 ∧
  P x = 0 ∧ P y = 0 ∧ P z = 0 ∧ ∃ t : ℝ, P (x + t • (y-x)) ≠ 0

namespace Secant
open scoped ContDiff

variable {P : V → ℝ}

/-- Successive derivatives in the base point, holding the direction fixed. -/
def jet (P : V → ℝ) : ℕ → V × V → ℝ
  | 0 => fun p => P p.1
  | n + 1 => fun p => fderiv ℝ (jet P n) p (p.2, 0)

lemma jet_smooth (hp : AnalyticOnNhd ℝ P Set.univ) (n : ℕ) : ContDiff ℝ ∞ (jet P n) := by
  induction n with
  | zero => exact hp.contDiff.comp contDiff_fst
  | succ n ih =>
    exact (contDiff_infty_iff_fderiv.mp ih).2.clm_apply (contDiff_snd.prodMk contDiff_const)

lemma line_deriv (x v : V) (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

lemma jet_deriv (hp : AnalyticOnNhd ℝ P Set.univ) (n : ℕ) (x d v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => jet P n (x + s • v, d))
      (fderiv ℝ (jet P n) (x + t • v, d) (v, 0)) t := by
  have h := (contDiff_infty_iff_fderiv.mp (jet_smooth hp n)).1
  exact (h _).hasFDerivAt.comp_hasDerivAt t ((line_deriv x v t).prodMk (hasDerivAt_const t d))

lemma jet_line (hp : AnalyticOnNhd ℝ P Set.univ) (x d : V) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => P (x + t • d)) = fun t : ℝ => jet P n (x + t • d, d) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (jet_deriv hp n x d d t).deriv

/-- On a line not contained in the zero set, take the last vanishing jet before the
first nonzero derivative. -/
lemma jet_order (hp : AnalyticOnNhd ℝ P Set.univ) {x d : V} (hx : P x = 0)
    (hw : ∃ t : ℝ, P (x + t • d) ≠ 0) :
    ∃ n : ℕ, jet P n (x,d) = 0 ∧ jet P (n+1) (x,d) ≠ 0 := by
  let f := fun t : ℝ => P (x + t • d)
  have ha : ∀ t, AnalyticAt ℝ f t := fun t =>
    (hp _ (Set.mem_univ _)).comp (f := fun s : ℝ => x + s • d) (by fun_prop)
  have hfin : analyticOrderAt f 0 ≠ ⊤ := by
    rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 ha]
    obtain ⟨t, ht⟩ := hw
    exact fun h => ht (congrFun h t)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, analyticOrderAt f 0 = k :=
    ⟨_, (Nat.cast_analyticOrderNatAt hfin).symm⟩
  rcases k with _ | n
  · rw [Nat.cast_zero, (ha 0).analyticOrderAt_eq_zero] at hk
    exact (hk (by simp [f, hx])).elim
  · obtain ⟨hsmall, hbig⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha 0)).mp hk
    refine ⟨n, ?_⟩
    simpa [f, jet_line hp] using And.intro (hsmall n (Nat.lt_succ_self _)) hbig

variable {m : V →L[ℝ] ℝ} {x y z : V}

/-- The cyclic vector equation for collinearity. -/
def col (m : V →L[ℝ] ℝ) (x y z : V) : V :=
  (m y - m z) • x + (m z - m x) • y + (m x - m y) • z

lemma col_cycle (m : V →L[ℝ] ℝ) (x y z : V) : col m y z x = col m x y z := by
  unfold col
  ac_rfl

/-- Rebase the same line at another point and use the opposite pair as direction. -/
lemma rotate (h : col m x y z = 0) (hm : m y ≠ m z) (hw : ∃ t : ℝ, P (x + t • (y-x)) ≠ 0) :
    (∃ t : ℝ, P (x + t • (y-z)) ≠ 0) ∧ ∃ t : ℝ, P (y + t • (z-y)) ≠ 0 := by
  let a := (m y - m x) / (m y - m z)
  have ha : a • (y-z) = y-x := by
    apply smul_right_injective V (sub_ne_zero.mpr hm)
    dsimp only [a]
    rw [smul_smul, mul_div_cancel₀ _ (sub_ne_zero.mpr hm), ← sub_eq_zero]
    convert h using 1
    unfold col
    module
  obtain ⟨t, ht⟩ := hw
  constructor
  · refine ⟨t*a, ?_⟩
    rw [mul_smul, ha]
    exact ht
  · refine ⟨(1-t)*a, ?_⟩
    rw [mul_smul, ← neg_sub y z, smul_neg, ha,
      show y + (1-t) • (-(y-x)) = x + t • (y-x) by module]
    exact ht

/-- The derivative in the first slot, whose kernel is parallel to the opposite side
when the values of `m` there differ. -/
lemma col_deriv (m : V →L[ℝ] ℝ) (x y z v : V) :
    HasDerivAt (fun t : ℝ => col m (x + t • v) y z)
      ((m y - m z) • v - m v • (y-z)) 0 := by
  have he (t : ℝ) : col m (x + t • v) y z =
      col m x y z + t • ((m y - m z) • v - m v • (y-z)) := by
    unfold col
    rw [map_add, map_smul, smul_eq_mul]
    module
  simp_rw [he]
  exact line_deriv _ _ _

/-- The scalar equation detects the remaining direction of the vector kernel. -/
lemma detect (hp : AnalyticOnNhd ℝ P Set.univ) {n : ℕ} {v : V}
    (hm : m y ≠ m z) (hn : jet P (n+1) (x,y-z) ≠ 0)
    (hcol : HasDerivAt (fun t : ℝ => col m (x + t • v) y z) 0 0)
    (hjet : HasDerivAt (fun t : ℝ => jet P n (x + t • v, y-z)) 0 0) : v = 0 := by
  have he := sub_eq_zero.mp ((col_deriv m x y z v).unique hcol)
  have he' : (m y - m z) • (v, (0 : V)) = m v • (y-z, (0 : V)) := by
    ext <;> simp [he]
  have hd := jet_deriv hp n x (y-z) v 0
  rw [zero_smul, add_zero] at hd
  have hv : m v • jet P (n+1) (x,y-z) = 0 := by
    change m v • fderiv ℝ (jet P n) (x, y-z) (y-z,0) = 0
    rw [← map_smul, ← he', map_smul, hd.unique hjet, smul_zero]
  rw [(smul_eq_zero.mp hv).resolve_right hn, zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hm)

/-- At each point, differentiate along the direction supplied by the *other* two
points. Thus this direction is constant under variation of the point itself. -/
def eqns (m : V →L[ℝ] ℝ) (P : V → ℝ) (n : Triple ℕ) (p : Triple V) : V × Triple ℝ :=
  (col m p.1 p.2.1 p.2.2, jet P n.1 (p.1, p.2.1 - p.2.2),
    jet P n.2.1 (p.2.1, p.2.2 - p.1), jet P n.2.2 (p.2.2, p.1 - p.2.1))

def good (m : V →L[ℝ] ℝ) (P : V → ℝ) (n : Triple ℕ) : Set (Triple V) :=
  {p | m p.1 ≠ m p.2.1 ∧ m p.2.1 ≠ m p.2.2 ∧ m p.2.2 ≠ m p.1 ∧
    jet P (n.1+1) (p.1, p.2.1 - p.2.2) ≠ 0 ∧
    jet P (n.2.1+1) (p.2.1, p.2.2 - p.1) ≠ 0 ∧
    jet P (n.2.2+1) (p.2.2, p.1 - p.2.1) ≠ 0}

lemma smooth_eqns (hp : AnalyticOnNhd ℝ P Set.univ) (n : Triple ℕ) :
    ContDiff ℝ 1 (eqns m P n) := by
  have hj (k : ℕ) : ContDiff ℝ 1 (jet P k) := (jet_smooth hp k).of_le (by simp)
  unfold eqns col
  fun_prop

lemma open_good (hp : AnalyticOnNhd ℝ P Set.univ) (n : Triple ℕ) :
    IsOpen (good m P n) := by
  have hj (k : ℕ) := (jet_smooth hp k).continuous
  simp only [good, Set.ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_ne_fun | fun_prop

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

lemma dleft {f : ℝ → V × U} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => (f t).1) 0 0 :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := f 0)).comp_hasDerivAt 0 h

lemma dright {f : ℝ → V × U} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => (f t).2) 0 0 :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := f 0)).comp_hasDerivAt 0 h

lemma sees_eqns (hp : AnalyticOnNhd ℝ P Set.univ) {n : Triple ℕ} {p : Triple V}
    {L : Triple V →L[ℝ] V × Triple ℝ} (hL : HasFDerivAt (eqns m P n) L p)
    (hg : p ∈ good m P n) : Sees L := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hxy, hyz, hzx, hx, hy, hz⟩ := hg
  intro v
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    have h := hL.comp_hasDerivAt_of_eq 0 ((line_deriv x v 0).prodMk (hasDerivAt_const 0 (y,z)))
      (by simp)
    rw [show L (v, 0) = 0 from hv] at h
    exact detect hp hyz hx (dleft h) (dleft (dright h))
  · intro hv
    have h := hL.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 x).prodMk
      ((line_deriv y v 0).prodMk (hasDerivAt_const 0 z))) (by simp)
    rw [hv] at h
    apply detect hp hzx hy _ (dleft (dright (dright h)))
    simp_rw [col_cycle m x]
    exact dleft h
  · intro hv
    have h := hL.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 x).prodMk
      ((hasDerivAt_const 0 y).prodMk (line_deriv z v 0))) (by simp)
    rw [hv] at h
    apply detect hp hxy hz _ (dright (dright (dright h)))
    simp_rw [col_cycle m y, col_cycle m x y]
    exact dleft h

/-- The zero set with the open nondegeneracy conditions at fixed orders. -/
def locus (m : V →L[ℝ] ℝ) (P : V → ℝ) (n : Triple ℕ) : Set (Triple V) :=
  good m P n ∩ {p | eqns m P n p = 0}

lemma locallyClosed_locus (hp : AnalyticOnNhd ℝ P Set.univ) (n : Triple ℕ) :
    IsLocallyClosed (locus m P n) :=
  (open_good hp n).isLocallyClosed.inter
    (isClosed_eq (smooth_eqns hp n).continuous continuous_const).isLocallyClosed

lemma patch_locus (hp : AnalyticOnNhd ℝ P Set.univ) (n : Triple ℕ) (K : Set (Triple V))
    (hK : K ⊆ locus m P n) (hc : IsCompact K) : Patch K := by
  refine ⟨hc, ?_⟩
  intro p h
  have hd := (smooth_eqns (m := m) hp n).hasStrictFDerivAt (x := p) one_ne_zero
  exact ⟨_, _, hd, sees_eqns hp hd.hasFDerivAt (hK h).1, fun _ hq => (hK hq).2⟩

lemma mem_locus (hp : AnalyticOnNhd ℝ P Set.univ) (h : nonruled m P x y z) :
    ∃ n, (x,y,z) ∈ locus m P n := by
  obtain ⟨hxy, hyz, hzx, hc, hx, hy, hz, hw⟩ := h
  change col m x y z = 0 at hc
  have hc' := (col_cycle m x y z).trans hc
  have hc'' := (col_cycle m y z x).trans hc'
  obtain ⟨lx, hw'⟩ := rotate hc hyz hw
  obtain ⟨ly, hw''⟩ := rotate hc' hzx hw'
  have lz := (rotate hc'' hxy hw'').1
  obtain ⟨i, hi, hi'⟩ := jet_order hp hx lx
  obtain ⟨j, hj, hj'⟩ := jet_order hp hy ly
  obtain ⟨k, hk, hk'⟩ := jet_order hp hz lz
  exact ⟨(i,j,k), ⟨hxy, hyz, hzx, hi', hj', hk'⟩, Prod.ext hc (Prod.ext hi (Prod.ext hj hk))⟩

variable [FiniteDimensional ℝ V]

/-- Exhaust each locally closed set by compacts and enumerate the resulting family. -/
lemma cover_patches (Z : Triple ℕ → Set (Triple V)) (hl : ∀ n, IsLocallyClosed (Z n))
    (hpatch : ∀ n, ∀ K ⊆ Z n, IsCompact K → Patch K) :
    ∃ S : ℕ → Set (Triple V), (∀ n, Patch (S n)) ∧
      ∀ n, ∀ p ∈ Z n, ∃ k, p ∈ S k := by
  have hs (n : Triple ℕ) : IsSigmaCompact (Z n) := by
    have := (hl n).locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  choose K hK hU using hs
  obtain ⟨e, he⟩ := exists_surjective_nat (Triple ℕ × ℕ)
  refine ⟨fun i => K (e i).1 (e i).2, fun i => hpatch (e i).1 _ ?_ (hK _ _), ?_⟩
  · rw [← hU]
    exact Set.subset_iUnion _ _
  · intro n p hp
    rw [← hU, Set.mem_iUnion] at hp
    obtain ⟨j, hj⟩ := hp
    obtain ⟨i, hi⟩ := he (n,j)
    exact ⟨i, by simpa only [hi] using hj⟩

end Secant

variable [FiniteDimensional ℝ V]

theorem secant_cover (m : V →L[ℝ] ℝ) (P : V → ℝ) (hp : AnalyticOnNhd ℝ P Set.univ) :
    ∃ S : ℕ → Set (Triple V), (∀ n, Patch (S n)) ∧
      ∀ x y z : V, nonruled m P x y z → ∃ n, (x,y,z) ∈ S n := by
  obtain ⟨S, hS, hcover⟩ := Secant.cover_patches (Secant.locus m P)
    (Secant.locallyClosed_locus hp) (Secant.patch_locus hp)
  refine ⟨S, hS, ?_⟩
  intro x y z h
  obtain ⟨n, hn⟩ := Secant.mem_locus hp h
  exact hcover n (x,y,z) hn

end Erdos104.D
