import Submission.AlgDefs

/-!
# Generic coefficients for a dense bipartite host

The coefficient space is uniform. Genericity is tested by the product of the
nonzero bounded-degree polynomials over the *fixed* prime field. For the edge
count we use the first two moments: one evaluation is uniform, and two
evaluations at distinct inputs are jointly uniform.
-/

namespace Erdos571

/-- The bipartite relation has a left copy and a right copy of the same vector space. -/
def hostRel {K : Type*} [CommSemiring K] {a b H t : ℕ} (C : CoIdx a H t → K)
    (u v : Fin b → K) : Prop := ∀ i, hostEval C i (pairArg u v) = 0

/-- Ordered edges between the two copies (no quotient by swapping endpoints). -/
abbrev HostEdges {K : Type*} [CommSemiring K] {a H t : ℕ} (b : ℕ) (C : CoIdx a H t → K) :=
  {uv : (Fin b → K) × (Fin b → K) // hostRel C uv.1 uv.2}

namespace AlgHost

open Finset MvPolynomial

/-- A field-independent upper bound on the total degree of the product of the
nonzero degree-`≤ D` tests. -/
noncomputable def testDegree (p : ℕ) [Fact p.Prime] (I : Type*) (D : ℕ) : ℕ :=
  Nat.card (restrictTotalDegree I (ZMod p) D) * D

private theorem exists_test (p : ℕ) [Fact p.Prime] (I : Type) [Finite I] (D : ℕ) :
    ∃ P : MvPolynomial I (ZMod p), P ≠ 0 ∧ P.totalDegree ≤ testDegree p I D ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (x : I → K),
        aeval x P ≠ 0 → IndepTo (p := p) x D := by
  classical
  let V := restrictTotalDegree I (ZMod p) D
  let : Finite V := Module.finite_of_finite (ZMod p)
  let : Fintype V := Fintype.ofFinite V
  let S := univ.filter (fun f : V => (f : MvPolynomial I (ZMod p)) ≠ 0)
  let P := ∏ f ∈ S, (f : MvPolynomial I (ZMod p))
  refine ⟨P, prod_ne_zero_iff.mpr (fun f hf => (mem_filter.mp hf).2), ?_, ?_⟩
  · calc
      P.totalDegree ≤ ∑ f ∈ S, (f : MvPolynomial I (ZMod p)).totalDegree :=
        totalDegree_finsetProd _ _
      _ ≤ ∑ _f ∈ S, D := sum_le_sum fun f _ => (mem_restrictTotalDegree I D _).mp f.property
      _ = S.card * D := by simp
      _ ≤ Nat.card V * D := Nat.mul_le_mul_right D (by
        simpa only [Nat.card_eq_fintype_card] using S.card_le_univ)
  · intro K _ _ x hn f hf hd hz
    let g : V := ⟨f, (mem_restrictTotalDegree I D f).mpr hd⟩
    apply hn
    rw [show P = ∏ f ∈ S, (f : MvPolynomial I (ZMod p)) from rfl, map_prod]
    exact prod_eq_zero (i := g) (mem_filter.mpr ⟨mem_univ _, hf⟩) hz

/-- Schwartz–Zippel after extending coefficients and reindexing the variables. -/
private theorem card_zeros_mul_le {p : ℕ} [Fact p.Prime] {I K : Type} [Fintype I] [DecidableEq I]
    [Field K] [Fintype K] [Algebra (ZMod p) K] (P : MvPolynomial I (ZMod p)) (hP : P ≠ 0) :
    Nat.card {x : I → K // aeval x P = 0} * Fintype.card K ≤
      P.totalDegree * Fintype.card (I → K) := by
  classical
  let e := Fintype.equivFin I
  let φ := algebraMap (ZMod p) K
  let Q := rename e (MvPolynomial.map φ P)
  have hm : MvPolynomial.map φ P ≠ 0 := fun hz => hP
    ((MvPolynomial.map_injective φ φ.injective) (by simpa only [map_zero] using hz))
  have hn : Q ≠ 0 := fun hz => hm ((rename_injective _ e.injective)
    (by simpa only [map_zero] using hz))
  have hd : Q.totalDegree ≤ P.totalDegree := (totalDegree_rename_le _ _).trans
    (Finset.sup_mono (MvPolynomial.support_map_subset φ P))
  have hs := schwartz_zippel_totalDegree hn (univ : Finset K)
  simp only [Fintype.piFinset_univ, card_univ] at hs
  have hq : (0 : ℚ≥0) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hc := (div_le_div_iff₀ (pow_pos hq _) hq).mp hs
  have hb : (univ.filter (fun y => eval y Q = 0)).card * Fintype.card K ≤
      Q.totalDegree * Fintype.card K ^ Fintype.card I := by exact_mod_cast hc
  have heval (x : I → K) : eval ((e.arrowCongr (Equiv.refl K)) x) Q = aeval x P := by
    rw [show Q = rename e (MvPolynomial.map φ P) from rfl, eval_rename]
    have hcomp : ((e.arrowCongr (Equiv.refl K)) x) ∘ e = x := by
      funext i; change x (e.symm (e i)) = x i; rw [e.symm_apply_apply]
    rw [hcomp, eval_map, aeval_def]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fun]
  have hcard : (univ.filter (fun x : I → K => aeval x P = 0)).card =
      (univ.filter (fun y => eval y Q = 0)).card :=
    card_equiv (e.arrowCongr (Equiv.refl K)) fun x => by simp [heval]
  rw [hcard]
  exact hb.trans (Nat.mul_le_mul_right _ hd)

/-- The fraction of coefficient tuples failing `IndepTo` is at most
`testDegree p I D / |K|` (stated without division). -/
theorem card_not_indepTo_mul_le (p : ℕ) [Fact p.Prime] (I K : Type) [Fintype I] [DecidableEq I]
    [Field K] [Fintype K] [Algebra (ZMod p) K] (D : ℕ) :
    Nat.card {x : I → K // ¬ IndepTo (p := p) x D} * Fintype.card K ≤
      testDegree p I D * Fintype.card (I → K) := by
  classical
  obtain ⟨P, hP, hd, htest⟩ := exists_test p I D
  have hle : Nat.card {x : I → K // ¬ IndepTo (p := p) x D} ≤
      Nat.card {x : I → K // aeval x P = 0} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_le_card (monotone_filter_right univ (fun x _ hx => by_contra fun hn => hx (htest K x hn)))
  exact ((Nat.mul_le_mul_right _ hle).trans (card_zeros_mul_le P hP)).trans
    (Nat.mul_le_mul_right _ hd)

/-- The first `d` directions already separate any particular two inputs. -/
private theorem exists_separating {p d H : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [Algebra (ZMod p) K] (hp : H ≤ p) (hd : d ≤ H) {w w' : Fin d → K} (hne : w ≠ w') :
    ∃ h : Fin H, linearArg h.val w ≠ linearArg h.val w' := by
  by_contra! hcoll
  have hi : Function.Injective (fun j : Fin d => (j.val : K)) := by
    intro i j he
    have he' : (i.val : ZMod p) = (j.val : ZMod p) :=
      (algebraMap (ZMod p) K).injective (by simpa only [map_natCast] using he)
    apply Fin.ext
    simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (i.isLt.trans_le (hd.trans hp)),
      Nat.mod_eq_of_lt (j.isLt.trans_le (hd.trans hp))] using he'
  have hz := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
    (v := fun j => w j - w' j) hi (fun i => by
      simpa only [linearArg, Fin.val_castLE, mul_sub, sum_sub_distrib, sub_eq_zero]
        using hcoll (Fin.castLE hd i))
  exact hne (funext fun j => sub_eq_zero.mp (congrFun hz j))

/-- All `a` evaluations at one input, as a homomorphism on the coefficient space. -/
private def evalHom {K : Type} [Field K] {d : ℕ} (a H t : ℕ) (w : Fin d → K) :
    (CoIdx a H t → K) →+ (Fin a → K) where
  toFun C i := hostEval C i w
  map_zero' := by funext i; simp [hostEval]
  map_add' C C' := by funext i; simp [hostEval, add_mul, sum_add_distrib]

private def slot {K : Type} [Field K] {a H t : ℕ} (h : Fin H) (j : Fin t) (y : Fin a → K)
    (c : CoIdx a H t) : K := if c.2.1 = h then if c.2.2 = j then y c.1 else 0 else 0

private theorem eval_slot {K : Type} [Field K] {a d H t : ℕ} (w : Fin d → K)
    (h : Fin H) (j : Fin t) (y : Fin a → K) (i : Fin a) :
    evalHom a H t w (slot h j y) i = y i * linearArg h.val w ^ j.val := by
  simp [evalHom, hostEval, slot, ite_mul, sum_ite_irrel]

private theorem surjective_eval {K : Type} [Field K] {a d H t : ℕ} (hH : 0 < H)
    (ht : 0 < t) (w : Fin d → K) : Function.Surjective (evalHom a H t w) := by
  intro y
  refine ⟨slot ⟨0, hH⟩ ⟨0, ht⟩ y, funext fun i => ?_⟩
  rw [eval_slot]; simp

/-- Prescribe arbitrary values at the two points by affine interpolation along
one separating direction, using only its constant and linear coefficients. -/
private theorem surjective_pair_eval {K : Type} [Field K] {a d H t : ℕ} (ht : 2 ≤ t)
    {w w' : Fin d → K} (h : Fin H) (hs : linearArg h.val w ≠ linearArg h.val w') :
    Function.Surjective ((evalHom a H t w).prod (evalHom a H t w')) := by
  rintro ⟨y, y'⟩
  let v (i : Fin a) := (y' i - y i) / (linearArg h.val w' - linearArg h.val w)
  let u (i : Fin a) := y i - v i * linearArg h.val w
  let j₀ : Fin t := ⟨0, by omega⟩
  let j₁ : Fin t := ⟨1, by omega⟩
  refine ⟨slot h j₀ u + slot h j₁ v, Prod.ext ?_ ?_⟩
  · funext i
    change evalHom a H t w (_ + _) i = y i
    rw [map_add, Pi.add_apply, eval_slot, eval_slot]
    simp [j₀, j₁, u]
  · funext i
    change evalHom a H t w' (_ + _) i = y' i
    rw [map_add, Pi.add_apply, eval_slot, eval_slot]
    have hv : v i * (linearArg h.val w' - linearArg h.val w) = y' i - y i :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hs.symm)
    simp only [j₀, j₁, pow_zero, pow_one, mul_one, u]
    linear_combination hv

open scoped BigOperators

/-- Uniform probability of the zero fiber of a surjective additive homomorphism. -/
private theorem expect_kernel {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    [DecidableEq B] (f : A →+ B) (hs : Function.Surjective f) :
    (𝔼 c : A, if f c = 0 then (1 : ℚ) else 0) = 1 / Fintype.card B := by
  classical
  have hk := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hs,
    Nat.card_congr (AddSubgroup.topEquiv (G := B)).toEquiv] at hk
  change Nat.card {c : A // f c = 0} * Nat.card B = Nat.card A at hk
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hk
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_eq_div_iff (by positivity) (by positivity),
    one_mul]
  exact_mod_cast hk

/-- Second-moment estimate for the number of vanishing evaluations. Off the
diagonal the indicators have product mean `r²`, where `r = 1 / |B|`. -/
private theorem variance_kernelCount {A B W : Type} [AddGroup A] [AddGroup B]
    [Fintype A] [Fintype B] [Fintype W] (f : W → A →+ B)
    (s₁ : ∀ w, Function.Surjective (f w))
    (s₂ : ∀ w v, w ≠ v → Function.Surjective ((f w).prod (f v))) :
    (𝔼 c : A, ((Nat.card {w : W // f w c = 0} : ℚ) - (Fintype.card W : ℚ) / Fintype.card B)^2)
      ≤ (Fintype.card W : ℚ) / Fintype.card B := by
  classical
  let hit (w : W) (c : A) : ℚ := if f w c = 0 then 1 else 0
  let X (c : A) := ∑ w, hit w c
  let r : ℚ := 1 / Fintype.card B
  let m := (Fintype.card W : ℚ) * r
  have hX (c : A) : (Nat.card {w : W // f w c = 0} : ℚ) = X c := by
    simp [X, hit, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hm : (Fintype.card W : ℚ) / Fintype.card B = m := by simp [m, r, div_eq_mul_inv]
  have hfirst (w : W) : (𝔼 c, hit w c) = r := expect_kernel _ (s₁ w)
  have hdiag (w : W) : (𝔼 c, hit w c * hit w c) = r := calc
    _ = 𝔼 c, hit w c := expect_congr rfl fun c _ => by
      by_cases h : f w c = 0 <;> simp [hit, h]
    _ = r := hfirst w
  have hoff (w v : W) (hne : w ≠ v) : (𝔼 c, hit w c * hit v c) = r^2 := calc
    _ = 𝔼 c, if ((f w).prod (f v)) c = 0 then (1 : ℚ) else 0 := by
      apply expect_congr rfl; intro c _
      by_cases h : f w c = 0 <;> by_cases h' : f v c = 0 <;>
        simp [hit, AddMonoidHom.prod_apply, Prod.ext_iff, h, h']
    _ = 1 / Fintype.card (B × B) := expect_kernel _ (s₂ w v hne)
    _ = r^2 := by simp [r, pow_two, Fintype.card_prod]
  have hmean : (𝔼 c, X c) = m := by simp [X, expect_sum_comm, hfirst, m, nsmul_eq_mul]
  have hsecond : (𝔼 c, (X c)^2) ≤ m + m^2 := calc
    _ = ∑ w : W, ∑ v : W, 𝔼 c, hit w c * hit v c := by
      simp only [X, pow_two, sum_mul_sum, expect_sum_comm]
    _ ≤ ∑ w : W, ∑ v : W, ((if v = w then r else 0) + r^2) :=
      sum_le_sum fun w _ => sum_le_sum fun v _ => by
        by_cases he : v = w
        · subst v; rw [hdiag, if_pos rfl]; linarith [sq_nonneg r]
        · rw [hoff w v (Ne.symm he), if_neg he, zero_add]
    _ = m + m^2 := by simp [sum_add_distrib, nsmul_eq_mul, m]; ring
  simp_rw [hX, hm]
  calc
    _ = (𝔼 c, (X c)^2) - 2 * (𝔼 c, X c) * m + m^2 := by
      simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
        ← mul_expect, Fintype.expect_const]
    _ ≤ m := by rw [hmean]; nlinarith

/-- If at least half the samples satisfy `G`, and the variance is at most the
mean `m > 8`, one of those samples has size at least `m / 2`. -/
private theorem exists_large_on {A : Type} [Fintype A] [Nonempty A] (X : A → ℚ)
    (m : ℚ) (hm : 8 < m) (hV : (𝔼 c, (X c - m)^2) ≤ m)
    (G : A → Prop) (hg : Nat.card {c : A // ¬ G c} * 2 ≤ Fintype.card A) :
    ∃ c : A, G c ∧ m ≤ X c * 2 := by
  classical
  have hhalf : (1 / 2 : ℚ) ≤ 𝔼 c : A, if G c then (1 : ℚ) else 0 := by
    have hc := card_filter_add_card_filter_not (s := univ) G
    rw [card_univ] at hc
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hg
    have hbig : Fintype.card A ≤ (univ.filter G).card * 2 := by omega
    rw [Fintype.expect_eq_sum_div_card, sum_boole, le_div_iff₀ (by positivity)]
    have hc' : (Fintype.card A : ℚ) ≤ (univ.filter G).card * 2 := by exact_mod_cast hbig
    linarith
  by_contra! hall
  have hpoint (c : A) : (if G c then (1 : ℚ) else 0) * (m^2 / 4) ≤ (X c - m)^2 := by
    by_cases h : G c
    · rw [if_pos h, one_mul]
      have hx := hall c h
      have hn : 0 ≤ m / 2 := by linarith
      have hle : m / 2 ≤ m - X c := by linarith
      nlinarith [pow_le_pow_left₀ hn hle 2]
    · simp [h, sq_nonneg]
  have hend : (1 / 2 : ℚ) * (m^2 / 4) ≤ m := calc
    _ ≤ (𝔼 c : A, if G c then (1 : ℚ) else 0) * (m^2 / 4) :=
      mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ = 𝔼 c : A, (if G c then (1 : ℚ) else 0) * (m^2 / 4) := expect_mul ..
    _ ≤ 𝔼 c : A, (X c - m)^2 := expect_le_expect fun c _ => hpoint c
    _ ≤ m := hV
  nlinarith [mul_pos (show 0 < m by linarith) (sub_pos.mpr hm)]

/-- Variance bound for the number of ordered bipartite host edges with uniform
coefficients. The center `|K|^(2*b-a)` is the exact mean. -/
theorem edge_variance {p a b H t : ℕ} [Fact p.Prime] (K : Type) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (ha : a ≤ 2*b) (hH : 0 < H) (ht : 2 ≤ t)
    (hp : H ≤ p) (hd : b+b ≤ H) :
    (𝔼 C : CoIdx a H t → K, ((Nat.card (HostEdges b C) : ℚ) - (Fintype.card K : ℚ)^(2*b-a))^2)
      ≤ (Fintype.card K : ℚ)^(2*b-a) := by
  classical
  let W := (Fin b → K) × (Fin b → K)
  let f (uv : W) := evalHom a H t (pairArg uv.1 uv.2)
  have h₁ (w : W) : Function.Surjective (f w) := surjective_eval hH (by omega) _
  have h₂ (w v : W) (hne : w ≠ v) : Function.Surjective ((f w).prod (f v)) := by
    have hne' : pairArg w.1 w.2 ≠ pairArg v.1 v.2 := fun he =>
      hne ((Fin.appendEquiv (α := K) b b).injective he)
    obtain ⟨h, hh⟩ := exists_separating hp hd hne'
    exact surjective_pair_eval ht h hh
  have hv := variance_kernelCount f h₁ h₂
  have he (C : CoIdx a H t → K) : Nat.card {w : W // f w C = 0} = Nat.card (HostEdges b C) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => funext_iff)
  have hcard : (Fintype.card W : ℚ) / Fintype.card (Fin a → K) = (Fintype.card K : ℚ)^(2*b-a) := by
    simp only [W, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    apply (div_eq_iff (by positivity)).mpr
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel ha, two_mul]
  simpa only [he, hcard] using hv

/-- A sufficient field order, independent of the extension degree. At this
order at least half of all coefficients are generic, and the mean exceeds 8. -/
noncomputable def orderBound (p a H t D : ℕ) [Fact p.Prime] : ℕ :=
  max 9 (2 * testDegree p (CoIdx a H t) D)

/-- Finite-field host theorem with an explicit sufficient order. For this
pairwise estimate `b+b ≤ H` suffices. -/
theorem exists_of_card_ge {p a b H t : ℕ} [Fact p.Prime] (K : Type) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (D : ℕ) (ha : a < 2*b) (hH : 0 < H) (ht : 2 ≤ t)
    (hp : H ≤ p) (hd : b+b ≤ H) (hq : orderBound p a H t D ≤ Fintype.card K) :
    ∃ C : CoIdx a H t → K, IndepTo (p := p) C D ∧
      Fintype.card K ^ (2*b-a) ≤ Nat.card (HostEdges b C) * 2 := by
  classical
  let I := CoIdx a H t
  have hbad := card_not_indepTo_mul_le p I K D
  have hdeg : 2 * testDegree p I D ≤ Fintype.card K := (le_max_right ..).trans hq
  have hgood : Nat.card {C : I → K // ¬ IndepTo (p := p) C D} * 2 ≤ Fintype.card (I → K) := by
    apply Nat.le_of_mul_le_mul_right (c := Fintype.card K) _ Fintype.card_pos
    calc
      _ = 2 * (Nat.card {C : I → K // ¬ IndepTo (p := p) C D} * Fintype.card K) := by ring
      _ ≤ 2 * (testDegree p I D * Fintype.card (I → K)) := Nat.mul_le_mul_left 2 hbad
      _ = Fintype.card (I → K) * (2 * testDegree p I D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdeg
  have hm : 8 < Fintype.card K ^ (2*b-a) := calc
    8 < 9 := by decide
    _ ≤ Fintype.card K := (le_max_left ..).trans hq
    _ ≤ _ := Nat.le_pow (by omega)
  obtain ⟨C, hC, he⟩ := exists_large_on (fun C : I → K => (Nat.card (HostEdges b C) : ℚ))
    ((Fintype.card K : ℚ)^(2*b-a)) (by exact_mod_cast hm)
    (edge_variance K ha.le hH ht hp hd) (fun C => IndepTo (p := p) C D) hgood
  exact ⟨C, hC, by exact_mod_cast he⟩

end AlgHost

/-- Generic dense host over any specified positive extension of sufficient order. -/
theorem alg_host_of_order (p a b H t D z : ℕ) [Fact p.Prime] (ha : 0 < a) (hab : a ≤ b)
    (hH : 0 < H) (ht : 2 ≤ t) (hp : H ≤ p) (hd : (b+b)*t*t < H) (hz : 0 < z)
    (hq : AlgHost.orderBound p a H t D ≤ p^z) :
    ∃ C : CoIdx a H t → GaloisField p z, IndepTo (p := p) C D ∧
      (p^z)^(2*b-a) ≤ Nat.card (HostEdges b C) * 2 := by
  let : Fintype (GaloisField p z) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p z) = p^z :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p z hz.ne')
  have hdir : b+b ≤ H := calc
    _ ≤ (b+b)*t := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (b+b)*t*t := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ H := hd.le
  simpa only [hc] using AlgHost.exists_of_card_ge (GaloisField p z) D
    (a := a) (b := b) (by omega) hH ht hp hdir (hq.trans_eq hc.symm)

/-- For fixed parameters, *every* sufficiently large extension degree gives
coefficients generic up to `D` and at least half the expected number of edges. -/
theorem alg_host (p a b H t D : ℕ) [Fact p.Prime] (ha : 0 < a) (hab : a ≤ b)
    (hH : 0 < H) (ht : 2 ≤ t) (hp : H ≤ p) (hd : (b+b)*t*t < H) :
    ∃ z₀ > 0, ∀ z ≥ z₀, ∃ C : CoIdx a H t → GaloisField p z, IndepTo (p := p) C D ∧
      (p^z)^(2*b-a) ≤ Nat.card (HostEdges b C) * 2 := by
  have hpos : 0 < AlgHost.orderBound p a H t D :=
    lt_of_lt_of_le (by decide : 0 < 9) (le_max_left ..)
  refine ⟨_, hpos, fun z hz => ?_⟩
  exact alg_host_of_order p a b H t D z ha hab hH ht hp hd (hpos.trans_le hz)
    (hz.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)

end Erdos571
