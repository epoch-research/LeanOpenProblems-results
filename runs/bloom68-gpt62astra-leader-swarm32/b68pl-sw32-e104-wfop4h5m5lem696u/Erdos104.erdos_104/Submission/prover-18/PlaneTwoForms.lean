import Submission.PlaneRow
import Submission.BilinearQuota

/-! # Quota for a plane section supported on the union of two forms

At the false snapshot there are at most `3 * n` actual sites. Every mark has two
of its three distinct sites on the same form. Keeping the form and the pair of
roles fixed costs at most a factor of six in the number of marks.
-/

namespace Erdos104.PlaneRows
open Finset
open BilinearGerms (form)
open scoped ComplexConjugate Matrix
universe u

private theorem false_roster {I : Type u} [Fintype I] {n : ℕ} (R : Row I n) :
    ∃ P : Finset ℂ, P.card ≤ 3 * n ∧ ∀ r e, R.z false r e ∈ P := by
  classical
  let pairs (r : Fin 3) := univ.image (fun e ↦ (R.z false r e, R.z true r e))
  let sites (r : Fin 3) := (pairs r).image Prod.fst
  have size (r : Fin 3) : (sites r).card ≤ n := card_image_le.trans (R.size r)
  refine ⟨univ.biUnion sites, ?_, fun r e ↦ mem_biUnion.mpr ⟨r, mem_univ _, ?_⟩⟩
  · simpa using card_biUnion_le_card_mul univ sites n (fun r _ ↦ size r)
  · exact mem_image_of_mem Prod.fst (mem_image_of_mem _ (mem_univ e))

/-- Convert `1,z,w,zw` coefficients to `zw,z,w,1` coefficients. -/
private theorem quad_coeffs (c : Fin 4 → ℂ) (hc : c ≠ 0) :
    ∃ q : Fin 4 → ℂ, q ≠ 0 ∧ ∀ z : ℂ, PairedFront.quad q z (conj z) = form conj c z := by
  let q : Fin 4 → ℂ := ![c 3, c 1, c 2, c 0]
  refine ⟨q, fun h ↦ hc ?_, fun z ↦ ?_⟩
  · funext i
    fin_cases i
    · exact congrFun h 3
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 0
  · change c 3 * z * conj z + c 1 * z + c 2 * conj z + c 0 =
        c 0 + c 1 * z + c 2 * conj z + c 3 * z * conj z
    ac_rfl

/-- On this slice the two distinguished roles and their supporting form are global. -/
private theorem slice_bound {m N n : ℕ} (law : PairFrame.Law.{0,u} m N) (hn : N ≤ 3 * n)
    {I : Type u} [Fintype I] (R : Row I n) (r : Fin 3) (W : Finset I)
    (c : Fin 4 → ℂ) (hc : c ≠ 0) (h : ∀ e ∈ W, form conj c (R.z false r e) = 0 ∧
      form conj c (R.z false (r + 1) e) = 0) : m * W.card < (3 * n)^2 := by
  classical
  obtain ⟨P, hP, mem⟩ := false_roster R
  obtain ⟨c₁, hc₁, hform⟩ := quad_coeffs c hc
  let a (i : Fin 3) (e : W) := R.z false i e.val
  let o (e : W) := R.q false e.val
  have ne (e : W) {i j : Fin 3} (hij : i ≠ j) : a i e ≠ a j e :=
    fun he ↦ hij (R.proper false e.val (congrArg (fun z : ℂ ↦ z^2) he))
  have roles : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
  simpa only [Fintype.card_coe] using FrameSpecialize.complex_sites law hn P hP
    (a r) (a (r + 1)) (a (r + 2)) o (fun _ _ he ↦ Subtype.ext (R.inj he))
    (fun e ↦ ⟨mem _ e.val, mem _ e.val, mem _ e.val⟩)
    (fun e ↦ ⟨ne e (roles r).1, ne e (roles r).2.1, ne e (roles r).2.2⟩)
    (fun e ↦ ⟨R.unit false e.val _, R.unit false e.val _, R.unit false e.val _⟩)
    c₁ hc₁ (fun e ↦ by simpa only [hform] using h e.val e.property)

private theorem covered_pair (P : Bool → Fin 3 → Prop) (h : ∀ r, P false r ∨ P true r) :
    ∃ j : Bool × Fin 3, P j.1 j.2 ∧ P j.1 (j.2 + 1) := by
  rcases h 0 with a | a <;> rcases h 1 with b | b
  · exact ⟨(false, 0), a, b⟩
  · rcases h 2 with c | c
    · exact ⟨(false, 2), c, a⟩
    · exact ⟨(true, 1), b, c⟩
  · rcases h 2 with c | c
    · exact ⟨(false, 1), b, c⟩
    · exact ⟨(true, 2), c, a⟩
  · exact ⟨(true, 0), a, b⟩

/-- Uniform subquadratic bound when all the false sites belong to two nonzero forms.
No separation of sites across different marks or disjointness of the forms is required. -/
theorem two_forms (cap : ∀ m, ∃ N, PairFrame.Law.{0,u} m N) (d : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ (I : Type u) [Fintype I] (R : Row I n),
      (∃ c c' : Fin 4 → ℂ, c ≠ 0 ∧ c' ≠ 0 ∧ ∀ r e,
        form conj c (R.z false r e) = 0 ∨ form conj c' (R.z false r e) = 0) →
      d * Fintype.card I < n^2 := by
  classical
  obtain ⟨N, law⟩ := cap (3^2 * (6 * d))
  refine ⟨N, ?_⟩
  intro n hn I _ R
  rintro ⟨c, c', hc, hc', h⟩
  let coeff (b : Bool) : Fin 4 → ℂ := if b then c' else c
  have nz (b : Bool) : coeff b ≠ 0 := by cases b <;> assumption
  let hit (b : Bool) (r : Fin 3) (e : I) := form conj (coeff b) (R.z false r e) = 0
  let W (j : Bool × Fin 3) := univ.filter (fun e ↦ hit j.1 j.2 e ∧ hit j.1 (j.2 + 1) e)
  have cover : (univ : Finset I) ⊆ univ.biUnion W := by
    intro e _
    obtain ⟨j, hj⟩ := covered_pair (fun b r ↦ hit b r e) (fun r ↦ h r e)
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun j ↦ (W j).card) univ_nonempty
  have size : Fintype.card I ≤ 6 * (W k).card := by
    simpa using (card_le_card cover).trans (card_biUnion_le_card_mul univ W _ hk)
  have bound := slice_bound law (hn.trans (Nat.le_mul_of_pos_left n (by decide : 0 < 3)))
    R k.2 (W k) (coeff k.1) (nz _) (fun _ he ↦ (mem_filter.mp he).2)
  rw [mul_pow, Nat.mul_assoc] at bound
  calc
    d * Fintype.card I ≤ d * (6 * (W k).card) := Nat.mul_le_mul_left _ size
    _ = (6 * d) * (W k).card := by ac_rfl
    _ < n^2 := Nat.lt_of_mul_lt_mul_left bound

end Erdos104.PlaneRows
