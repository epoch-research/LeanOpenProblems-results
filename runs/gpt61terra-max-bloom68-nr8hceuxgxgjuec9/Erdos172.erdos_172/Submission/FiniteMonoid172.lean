import Mathlib
import Submission.ValuationColors172

/-!
Finite-monoid idempotent and saturation lemmas for the support-reservoir
argument.  The multiplicative map is only required to respect products of
positive naturals, so examples such as parity of Omega are included.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace FiniteMonoid172

/-- A common positive exponent makes every element of a finite monoid
idempotent.  We obtain it by applying finite-sums Hindman to the vector
of all powers simultaneously. -/
theorem common_idempotent_power {M : Type*} [Monoid M] [Finite M] :
    ∃ E : ℕ, 0 < E ∧ ∀ x : M, x^E * x^E = x^E := by
  classical
  let f : ℕ → (M → M) := fun n x => x^n
  obtain ⟨a, hpos, hinj, c, hc⟩ := ValuationColors172.exists_injective_mono_FS f
  have h0 (x : M) : x^(a.get 0) = c x := by
    have h := congrFun (hc {0} (by simp)) x
    simpa using h
  have h1 (x : M) : x^(a.get 1) = c x := by
    have h := congrFun (hc {1} (by simp)) x
    simpa using h
  have h01 (x : M) : x^(a.get 0 + a.get 1) = c x := by
    have h := congrFun (hc {0,1} (by simp)) x
    simpa using h
  refine ⟨a.get 0, hpos 0, ?_⟩
  intro x
  calc
    x^(a.get 0) * x^(a.get 0) = x^(a.get 0) * x^(a.get 1) := by
      congr 1
      exact (h0 x).trans (h1 x).symm
    _ = x^(a.get 0 + a.get 1) := (pow_add x _ _).symm
    _ = c x := h01 x
    _ = x^(a.get 0) := (h0 x).symm

/-- A positive representative if the target value is attained on a
positive natural; otherwise the harmless default `1`. -/
noncomputable def rep {M : Type*} (psi : ℕ → M) (c : M) : ℕ := by
  classical
  exact if h : ∃ x, 0 < x ∧ psi x = c then Classical.choose h else 1

theorem rep_pos {M : Type*} (psi : ℕ → M) (c : M) : 0 < rep psi c := by
  classical
  unfold rep
  split
  · exact (Classical.choose_spec ‹∃ x, 0 < x ∧ psi x = c›).1
  · exact Nat.zero_lt_one

theorem rep_value {M : Type*} (psi : ℕ → M) (x : ℕ) (hx : 0 < x) :
    psi (rep psi (psi x)) = psi x := by
  classical
  unfold rep
  have h : ∃ z, 0 < z ∧ psi z = psi x := ⟨x, hx, rfl⟩
  rw [dif_pos h]
  exact (Classical.choose_spec h).2

/-- Powers are respected by a positive-natural multiplicative map. -/
theorem map_pow {M : Type*} [Monoid M] (psi : ℕ → M)
    (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    {x : ℕ} (hx : 0 < x) (n : ℕ) : psi (x^n) = psi x ^ n := by
  induction n with
  | zero => simpa using hone
  | succ n ih =>
    rw [pow_succ, hmul (x^n) x (pow_pos hx _) hx, ih, pow_succ]

/-- Products of finitely many positive naturals are respected as well. -/
theorem map_finset_prod {M α : Type*} [CommMonoid M] [DecidableEq α]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (F : Finset α) (z : α → ℕ) (hz : ∀ i ∈ F, 0 < z i) :
    psi (∏ i ∈ F, z i) = ∏ i ∈ F, psi (z i) := by
  induction F using Finset.induction_on with
  | empty => simp [hone]
  | @insert i F hi ih =>
    have hi0 : 0 < z i := hz i (by simp)
    have hF0 : ∀ j ∈ F, 0 < z j := by intro j hj; exact hz j (by simp [hj])
    rw [Finset.prod_insert hi, hmul (z i) (∏ j ∈ F, z j) hi0 (Finset.prod_pos hF0),
      ih hF0, Finset.prod_insert hi]

/-- There is a positive base divisible by `base`, whose image is an
idempotent absorbing the `E`th power of every value of `psi` at a positive
integer.  `E` works simultaneously for all elements of the finite monoid. -/
theorem saturating_base {M : Type*} [CommMonoid M] [Finite M]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (base : ℕ) (hbase : 2 ≤ base) :
    ∃ E R : ℕ, 0 < E ∧ 2 ≤ R ∧ base ∣ R ∧
      (∀ x : M, x^E * x^E = x^E) ∧
      psi R * psi R = psi R ∧
      ∀ x : ℕ, 0 < x → psi x^E * psi R = psi R := by
  classical
  let : Fintype M := Fintype.ofFinite M
  obtain ⟨E, hEpos, hE⟩ := common_idempotent_power (M := M)
  let P : ℕ := ∏ c : M, rep psi c
  let R0 : ℕ := base * P
  let R : ℕ := R0^E
  have hPpos : 0 < P := Finset.prod_pos (fun c hc => rep_pos psi c)
  have hR0pos : 0 < R0 := mul_pos (by omega) hPpos
  have hRpos : 0 < R := pow_pos hR0pos E
  have hbasedvd0 : base ∣ R0 := dvd_mul_right base P
  have hbasedvd : base ∣ R := hbasedvd0.trans (dvd_pow_self R0 hEpos.ne')
  have hR2 : 2 ≤ R := hbase.trans (Nat.le_of_dvd hRpos hbasedvd)
  have hpsiR : psi R = psi R0 ^ E := map_pow psi hone hmul hR0pos E
  refine ⟨E, R, hEpos, hR2, hbasedvd, hE, ?_, ?_⟩
  · rw [hpsiR]
    exact hE (psi R0)
  · intro x hx
    have hrepdvd : rep psi (psi x) ∣ R0 := by
      apply dvd_mul_of_dvd_right _ base
      exact Finset.dvd_prod_of_mem (rep psi) (Finset.mem_univ (psi x))
    obtain ⟨y, hy⟩ := hrepdvd
    have hypos : 0 < y := by
      have h := hR0pos
      rw [hy] at h
      exact Nat.pos_of_mul_pos_left h
    have hpsi0 : psi R0 = psi x * psi y := by
      rw [hy, hmul _ _ (rep_pos psi _) hypos, rep_value psi x hx]
    calc
      psi x^E * psi R = psi x^E * (psi x^E * psi y^E) := by
        rw [hpsiR, hpsi0, mul_pow]
      _ = (psi x^E * psi x^E) * psi y^E := by rw [mul_assoc]
      _ = psi x^E * psi y^E := by rw [hE (psi x)]
      _ = psi R := by rw [hpsiR, hpsi0, mul_pow]

#print axioms common_idempotent_power
#print axioms map_pow
#print axioms map_finset_prod
#print axioms saturating_base

end FiniteMonoid172
