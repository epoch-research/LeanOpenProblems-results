import Submission.PlaneBezout

/-! # Absolute and reflection-invariant heavy plane carriers

A bounded-degree irreducible plane curve with sufficiently many points over its
field of definition is irreducible after *any* field extension. Many pairs of
points on the carrier interchanged by one reflection force an entire symmetry.
-/

noncomputable section
open MvPolynomial Finset
namespace Erdos104.StaticCarriers

abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Coefficient-wise projection into the field of definition. No multiplicative
homomorphism back into that field is required. -/
def project (l : L →ₗ[k] k) (p : Plane L) : Plane k :=
  ∑ m ∈ p.support, monomial m (l (coeff m p))

lemma coeff_project (l : L →ₗ[k] k) (p : Plane L) {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) :
    coeff m (project l p) = l (coeff m p) := by
  classical
  simp [project,coeff_sum,coeff_monomial,hm]

lemma degree_project (l : L →ₗ[k] k) (p : Plane L) : (project l p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  exact fun m hm => (totalDegree_monomial_le ..).trans (le_totalDegree hm)

lemma project_eval (l : L →ₗ[k] k) (p : Plane L) (x : Fin 2 → k) :
    eval x (project l p) = l (eval ((algebraMap k L) ∘ x) p) := by
  simp only [project, map_sum, eval_monomial, eval_eq' ((algebraMap k L) ∘ x), Function.comp_apply]
  apply sum_congr rfl
  intro m hm
  rw [Finsupp.prod_fintype _ _ (by simp)]
  let a := ∏ i, x i ^ m i
  have ha : algebraMap k L a = ∏ i, (algebraMap k L (x i)) ^ m i := by simp [a]
  rw [← ha, mul_comm (coeff m p), ← Algebra.smul_def, l.map_smul, smul_eq_mul, mul_comm a]

private theorem exists_project_ne (p : Plane L) (hp : p ≠ 0) :
    ∃ l : L →ₗ[k] k, project l p ≠ 0 := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero k (mem_support_iff.mp hm)
  refine ⟨l, fun h => hl ?_⟩
  simp [← coeff_project l p hm, h]

lemma degree_basechange (p : Plane k) : (MvPolynomial.map (algebraMap k L) p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (algebraMap k L).injective]

private lemma positive_degree {K : Type*} [Field K] {p : Plane K} (hp : p ≠ 0) (hu : ¬ IsUnit p) :
    0 < p.totalDegree := by
  by_contra! hz
  rw [Nat.le_zero] at hz
  have hc := totalDegree_eq_zero_iff_eq_C.mp hz
  have hn : coeff 0 p ≠ 0 := fun h => hp (by simpa [h] using hc)
  exact hu (hc ▸ (isUnit_iff_ne_zero.mpr hn).map C)

/-- A finite witness set for geometric irreducibility of any irreducible plane curve. -/
theorem rich_absolute (p : Plane k) (hp : Irreducible p) (S : Finset (Fin 2 → k))
    (hs : ∀ x ∈ S, eval x p = 0) (hrich : p.totalDegree^2 < S.card) :
    Irreducible (MvPolynomial.map (algebraMap k L) p) := by
  have goalnz : MvPolynomial.map (algebraMap k L) p ≠ 0 := fun h => hp.ne_zero
    (MvPolynomial.map_injective _ (algebraMap k L).injective (by simpa using h))
  have hd := positive_degree hp.ne_zero hp.not_isUnit
  constructor
  · intro hu
    exact (Nat.ne_of_gt hd) ((degree_basechange (L := L) p).symm.trans
      (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
  intro f g he
  by_contra! hnu
  have hn : f*g ≠ 0 := he ▸ goalnz
  have hdf := positive_degree (left_ne_zero_of_mul hn) hnu.1
  have hdg := positive_degree (right_ne_zero_of_mul hn) hnu.2
  have hdd : p.totalDegree = f.totalDegree+g.totalDegree := by
    rw [← degree_basechange (L := L), he, totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  obtain ⟨l,hl⟩ := exists_project_ne (k := k) f (left_ne_zero_of_mul hn)
  obtain ⟨m,hm⟩ := exists_project_ne (k := k) g (right_ne_zero_of_mul hn)
  let t := project l f * project m g
  have hrel : IsRelPrime p t := hp.isRelPrime_iff_not_dvd.mpr fun h => by
    rcases hp.prime.dvd_mul.mp h with h|h
    · have := totalDegree_le_of_dvd_of_isDomain h hl
      have := degree_project l f; omega
    · have := totalDegree_le_of_dvd_of_isDomain h hm
      have := degree_project m g; omega
  have ht (x : S) : eval x.val t = 0 := by
    have h : eval (algebraMap k L ∘ x.val) (MvPolynomial.map (algebraMap k L) p) = 0 := by
      rw [← MvPolynomial.map_eval, hs x x.2, map_zero]
    rw [he, map_mul, mul_eq_zero] at h
    simp only [t,map_mul,project_eval]
    rcases h with h|h <;> simp [h]
  have hcap := PlaneBezout.card_le_product Subtype.val Subtype.val_injective p t hp.ne_zero
    (mul_ne_zero hl hm) hrel (fun x : S => hs x x.2) ht
  have hle : t.totalDegree ≤ p.totalDegree := (totalDegree_mul _ _).trans <|
    hdd ▸ Nat.add_le_add (degree_project l f) (degree_project m g)
  rw [Fintype.card_coe] at hcap
  nlinarith [Nat.mul_le_mul_left p.totalDegree hle]

/-- Linear substitutions do not increase total degree. -/
lemma aeval_affine_degree (z : Fin 2 → Plane k) (hz : ∀ i, (z i).totalDegree ≤ 1) (p : Plane k) :
    (aeval z p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  simp only [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd m.support _).trans ?_
  apply le_trans _ (le_totalDegree hm)
  unfold Finsupp.sum
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hz i))

/-- Reflection about `s/2` in split affine coordinates. -/
def mirror (s : Fin 2 → k) : Plane k →ₐ[k] Plane k := aeval (fun i => C (s i) - X i)

theorem mirror_involutive (s : Fin 2 → k) : Function.Involutive (mirror s) := by
  have hh : (mirror s).comp (mirror s) = AlgHom.id k (Plane k) := by ext i; simp [mirror]
  intro p
  exact DFunLike.congr_fun hh p

theorem eval_mirror (s x : Fin 2 → k) (p : Plane k) :
    eval x (mirror s p) = eval (s-x) p := by
  have h : (aeval x).comp (mirror s) = aeval (s-x) := by ext i; simp [mirror]
  simpa [aeval_eq_eval] using DFunLike.congr_fun h p

/-- A single reflection holds everywhere on an irreducible carrier as soon as it
holds on more than the squared-degree number of distinct carrier points. -/
theorem many_reflect (p : Plane k) (hp : Irreducible p) (s : Fin 2 → k) {I : Type*} [Fintype I]
    (x : I → Fin 2 → k) (hx : Function.Injective x) (hsize : p.totalDegree^2 < Fintype.card I)
    (h0 : ∀ i, eval (x i) p = 0) (h1 : ∀ i, eval (s - x i) p = 0) :
    ∀ a, eval a p = 0 → eval (s-a) p = 0 := by
  have hne : mirror s p ≠ 0 := fun h => hp.ne_zero ((mirror_involutive s).injective (by simpa using h))
  have hh : p ∣ mirror s p := by
    by_contra h
    have hc := PlaneBezout.card_le_product x hx p (mirror s p) hp.ne_zero hne
      (hp.isRelPrime_iff_not_dvd.mpr h) h0 (fun i => (eval_mirror s (x i) p).trans (h1 i))
    have hdd := aeval_affine_degree (fun i => C (s i) - X i) (fun _ => (totalDegree_sub _ _).trans (by simp)) p
    change (mirror s p).totalDegree ≤ p.totalDegree at hdd
    nlinarith [Nat.mul_le_mul_left p.totalDegree hdd]
  intro a ha
  have hq := map_dvd (eval a) hh
  rw [eval_mirror, ha] at hq
  exact zero_dvd_iff.mp hq

/-- If a carrier is invariant under two distinct reflections, its points lie on a
line in the displacement direction. Vertical lines are excluded by `hs`. -/
theorem actual_graph [CharZero k] (p : Plane k) (hp : Irreducible p) (o s t : Fin 2 → k)
    (ho : eval o p = 0) (hs : s 0 ≠ t 0)
    (h1 : ∀ a, eval a p = 0 → eval (s-a) p = 0) (h2 : ∀ a, eval a p = 0 → eval (t-a) p = 0) :
    ∀ a, eval a p = 0 → a 1 = ((t 1-s 1)/(t 0-s 0))*a 0 + (o 1-((t 1-s 1)/(t 0-s 0))*o 0) := by
  let l := (t 1-s 1)/(t 0-s 0)
  let j := o 1-l*o 0
  let q : Plane k := X 1 - C l*X 0 - C j
  have nq : q ≠ 0 := by
    intro h
    have he := congrArg (eval ![0,j+1]) h
    simp [q] at he
  have dq : q.totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans ?_
    apply max_le ((totalDegree_sub _ _).trans ?_) (by simp)
    apply max_le (by simp) ((totalDegree_mul _ _).trans (by simp))
  let b (n : ℕ) : Fin 2 → k := fun i => o i + n*(t i - s i)
  have orbit (n : ℕ) : eval (b n) p = 0 := by
    induction n with
    | zero => simpa [b] using ho
    | succ n ih =>
      have eq : b (n+1) = t-(s-b n) := by ext i; simp [b]; ring
      rw [eq]; exact h2 _ (h1 _ ih)
  have on (n : ℕ) : eval (b n) q = 0 := by
    simp only [q,map_sub,map_mul,eval_X,eval_C,b,l,j]
    field_simp [sub_ne_zero.mpr hs.symm]; ring
  have hdiv : p ∣ q := by
    by_contra h
    have hc := PlaneBezout.card_le_product (I := Fin (p.totalDegree+1)) (fun n => b n) (by
      intro i i' hi
      apply Fin.ext
      have h0 := congrFun hi 0
      apply Nat.cast_injective (R := k)
      exact mul_right_cancel₀ (sub_ne_zero.mpr hs.symm) (add_left_cancel h0)) p q hp.ne_zero nq
      (hp.isRelPrime_iff_not_dvd.mpr h) (fun _ => orbit _) (fun _ => on _)
    simp only [Fintype.card_fin] at hc
    have := hc.trans (Nat.mul_le_mul_left _ dq)
    simp at this
  intro a ha
  have hh := map_dvd (eval a) hdiv
  rw [ha, zero_dvd_iff] at hh
  simp [q] at hh
  change a 1 = l*a 0+j
  linear_combination hh

end Erdos104.StaticCarriers
