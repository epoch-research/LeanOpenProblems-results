import Submission.ArithmeticDefs

/-!
# Distribution of the affine array

The Chinese remainder theorem fixes the intercept and arranges that in row `a`
the two coefficients have common factor `d a`. After factoring it out, the
outer parameter selects the residue class of the inner progression uniformly.
-/

namespace Erdos172.Avg

open Finset

namespace Distribute

private lemma bd_const (c : ℝ) : Bd (fun _ ↦ c) := ⟨|c|, fun _ ↦ le_rfl⟩

private lemma mu_sum (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ i, Bd (f i)) :
    Bd (fun x ↦ ∑ i ∈ s, f i x) ∧ μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨bd_const 0, mu_const 0⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    refine ⟨?_, (mu_add (hf i) ih.1).trans (congrArg (μ (f i) + ·) ih.2)⟩
    obtain ⟨B, hB⟩ := hf i
    obtain ⟨C, hC⟩ := ih.1
    exact ⟨B+C, fun x ↦ (abs_add_le _ _).trans (add_le_add (hB x) (hC x))⟩

/-- Split a mean according to the residue of `b x`. -/
private lemma mu_split {N : ℕ} (hN : 0 < N) (b : ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i, Bd (f i)) :
    μ (fun x ↦ f (b x % N) x) =
      ∑ i ∈ range N, μ (fun x ↦ if b x % N = i then f i x else 0) := by
  have hb (i : ℕ) : Bd (fun x ↦ if b x % N = i then f i x else 0) := by
    obtain ⟨B, hB⟩ := hf i
    refine ⟨B, fun x ↦ ?_⟩
    dsimp only
    split
    · exact hB x
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hB x)
  rw [← (mu_sum (range N) _ hb).2]
  refine congrArg μ (funext fun x ↦ ?_)
  simp [Nat.mod_lt _ hN]

/-- When `u` is a unit modulo `N`, each inner progression occurs on exactly
one residue class of the outer variable. -/
private lemma mu_pair {N u : ℕ} (hN : 0 < N) (hu : u.Coprime N)
    {f : ℕ → ℝ} (hf : Bd f) :
    μ (fun t ↦ μ (fun k ↦ f (N*k + u*t))) = μ f := by
  let g (i : ℕ) := μ (fun k ↦ f (N*k + i))
  have hreduce : μ (fun t ↦ μ (fun k ↦ f (N*k + u*t))) = μ (fun t ↦ g (u*t % N)) := by
    refine congrArg μ (funext fun t ↦ ?_)
    dsimp only [g]
    rw [mu_affine hf hN, mu_affine hf hN, Nat.mod_mod]
  refine hreduce.trans ((mu_split hN (fun t ↦ u*t) (fun i _ ↦ g i) (fun i ↦ bd_const _)).trans ?_)
  refine Eq.trans ?_ (mu_split hN (fun x ↦ x) (fun _ ↦ f) (fun _ ↦ hf)).symm
  refine sum_congr rfl fun i hi ↦ ?_
  have hiN := Nat.mod_eq_of_lt (mem_range.mp hi)
  obtain ⟨y, hy, hyi⟩ := Nat.chineseRemainder hu 0 i
  obtain ⟨v, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hy
  have hv : (u*v) % N = i := Eq.trans hyi hiN
  have hclass (t : ℕ) : (u*t) % N = i ↔ t % N = v % N := by
    rw [← hv]
    change u*t ≡ u*v [MOD N] ↔ t ≡ v [MOD N]
    exact ⟨Nat.ModEq.cancel_left_of_coprime hu.symm, Nat.ModEq.mul_left u⟩
  simp_rw [hclass]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)
  rw [← mu_affine (bd_const (g i)) hN v, mu_const]
  simpa only [hiN] using mu_affine hf hN i

private lemma prob_pair {D N u r z : ℕ} (hD : 0 < D) (hN : 0 < N) (hu : u.Coprime N)
    (hr : r ≡ z [MOD D]) (f : ℕ → Prop) :
    μ (fun t ↦ prob (fun k ↦ f (r + D * (N*k + u*t)))) = prob (fun k ↦ f (z + D*k)) := by
  classical
  let F (x : ℕ) : ℝ := if f x then 1 else 0
  have hF : Bd F := by
    refine ⟨1, fun x ↦ ?_⟩
    unfold F
    split <;> norm_num
  have hg : Bd (fun x ↦ F (D*x + r)) := by
    obtain ⟨B, hB⟩ := hF
    exact ⟨B, fun _ ↦ hB _⟩
  simp_rw [add_comm r, add_comm z]
  refine (mu_pair hN hu hg).trans ?_
  change μ (fun x ↦ F (D*x + r)) = μ (fun x ↦ F (D*x + z))
  rw [mu_affine hF hD, mu_affine hF hD, show r % D = z % D from hr]

/-- A common prime would divide both `h + e a` and `h + e b`, but it is
larger than both indices, so their congruence would imply equality. -/
private lemma coprime_shift {A : Type} {e d : A → ℕ} {L h : ℕ} (he : Function.Injective e)
    (hsmall : ∀ p : ℕ, p.Prime → (∃ a, p ≤ e a) → p ∣ L)
    (hdL : ∀ a, Nat.Coprime (d a) L) (hh : ∀ a, d a ∣ h + e a)
    {a b : A} (hne : b ≠ a) : Nat.Coprime (h + e a) (d b) := by
  refine Nat.coprime_of_dvd fun p hp hpa hpb ↦ ?_
  have hpL := hp.coprime_iff_not_dvd.mp ((hdL b).of_dvd_left hpb)
  have hlt (j : A) : e j < p := lt_of_not_ge fun hj ↦ hpL (hsmall p hp ⟨j, hj⟩)
  have heq : e b ≡ e a [MOD p] := Nat.ModEq.add_left_cancel' h
    ((hpb.trans (hh b)).modEq_zero_nat.trans hpa.zero_modEq_nat)
  exact hne (he (heq.eq_of_lt_of_lt (hlt b) (hlt a)))

end Distribute

open Distribute

theorem distribute (A : Type) [Fintype A] (e : A → ℕ) (he : Function.Injective e)
    (L : ℕ) (hL : 0 < L) (hsmall : ∀ p : ℕ, p.Prime → (∃ a, p ≤ e a) → p ∣ L)
    (d z : A → ℕ) (hd : ∀ a, 0 < d a) (hdL : ∀ a, Nat.Coprime (d a) L)
    (hdd : ∀ a a', a ≠ a' → Nat.Coprime (d a) (d a'))
    (hz : ∀ a, Nat.ModEq L (z a) 1) :
    ∃ r h : ℕ, Nat.ModEq L r 1 ∧ ∀ a, ∀ f : ℕ → Prop,
      μ (fun t ↦ prob (fun k ↦ f (r + L * (((∏ j, d j)*k) + (h+e a)*t)))) =
      prob (fun k ↦ f (z a + L * d a * k)) := by
  classical
  have crt (w : A → ℕ) : ∃ x, ∀ a, x ≡ w a [MOD d a] := by
    obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset w d univ (fun a _ ↦ (hd a).ne')
      (fun {a} _ {b} _ hab ↦ hdd a b hab)
    exact ⟨x, fun a ↦ hx a (mem_univ a)⟩
  obtain ⟨r₀, hr₀⟩ := crt z
  have hc : Nat.Coprime (∏ j, d j) L := Nat.Coprime.prod_left fun j _ ↦ hdL j
  obtain ⟨r, hr, hrL⟩ := Nat.chineseRemainder hc r₀ 1
  obtain ⟨h, hh⟩ := crt (fun a ↦ d a * e a - e a)
  have hdiv (a : A) : d a ∣ h + e a := by
    refine Nat.modEq_zero_iff_dvd.mp (((hh a).add_right (e a)).trans ?_)
    rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (hd a))]
    exact (dvd_mul_right _ _).modEq_zero_nat
  refine ⟨r, h, hrL, fun a f ↦ ?_⟩
  have hrz : r ≡ z a [MOD L * d a] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (hdL a).symm).mp
      ⟨hrL.trans (hz a).symm, (hr.of_dvd (dvd_prod_of_mem d (mem_univ a))).trans (hr₀ a)⟩
  let N := ∏ j ∈ univ.erase a, d j
  have hN : 0 < N := prod_pos fun j _ ↦ hd j
  have hM : (∏ j, d j) = d a * N := (mul_prod_erase univ d (mem_univ a)).symm
  have hcop : Nat.Coprime (h + e a) N := Nat.Coprime.prod_right fun b hb ↦
    coprime_shift he hsmall hdL hdiv (mem_erase.mp hb).1
  obtain ⟨u, hu⟩ := hdiv a
  have huN : u.Coprime N := hcop.of_dvd_left (by rw [hu]; exact dvd_mul_left _ _)
  rw [hM, hu]
  simpa only [mul_add, mul_assoc] using prob_pair (Nat.mul_pos hL (hd a)) hN huN hrz f

end Erdos172.Avg
