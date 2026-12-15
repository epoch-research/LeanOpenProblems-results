import Submission.Spec

/-!
# Erdős 41: independent partial results

This file proves finite B₃ counting bounds, exact liminf and counterexample
reformulations, and an explicit infinite B₃ example. The target is used only
through `type_of%` to state the logical negation; no target proof is used.
The finite, limit, and example arguments are adapted from the independently
verified `Investigation41.lean` and `Erdos41_SignedBound.lean`.
-/

open Filter Set
open scoped Topology

namespace Erdos41.Partial

/- ## Finite counting bounds -/

/-- The unordered triples inject into the integer interval of possible triple sums. -/
theorem choose_bound_exact (A : Set ℕ) (hA : NtupleCondition A 3) (N : ℕ) :
    Nat.choose ((A ∩ Icc 1 N).ncard + 2) 3 ≤ 3 * N + 1 - 3 := by
  let S : Set ℕ := A ∩ Icc 1 N
  let X := {x : ℕ // x ∈ S}
  have hS : S.Finite := (Set.finite_Icc 1 N).subset inter_subset_right
  let : Finite X := hS.to_subtype
  let Y : Type := {x : ℕ // x ∈ Icc 3 (3*N)}
  let : Finite Y := (Set.finite_Icc 3 (3*N)).to_subtype
  let g : Sym X 3 → Multiset ℕ := fun s => (s.map Subtype.val : Sym ℕ 3)
  have hc (s : Sym X 3) : (g s).card = 3 := by
    change ((s.map Subtype.val : Sym ℕ 3) : Multiset ℕ).card = 3
    exact Sym.card_coe
  have hmem (s : Sym X 3) (z : ℕ) (hz : z ∈ g s) : z ∈ A ∩ Icc 1 N := by
    change z ∈ ((s.map Subtype.val : Sym ℕ 3) : Multiset ℕ) at hz
    rw [Sym.coe_map, Multiset.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact x.property
  have hsum (s : Sym X 3) : (g s).sum ≤ 3 * N := by
    have := Multiset.sum_le_card_nsmul (g s) N (fun z hz => (hmem s z hz).2.2)
    simpa [hc s, nsmul_eq_mul] using this
  have hsumlo (s : Sym X 3) : 3 ≤ (g s).sum := by
    have hh := Multiset.card_nsmul_le_sum (s := g s) (a := (1:ℕ))
      (fun z hz => (hmem s z hz).2.1)
    simpa [hc s] using hh
  let f : Sym X 3 → Y := fun s => ⟨(g s).sum, hsumlo s, hsum s⟩
  have finj : Function.Injective f := by
    intro s t he
    have hs : (g s).sum = (g t).sum := congrArg Subtype.val he
    have heq : g s = g t := hA (g s) (g t)
      (fun z hz => (hmem s z hz).1) (fun z hz => (hmem t z hz).1)
      (hc s) (hc t) hs
    apply Sym.map_injective Subtype.val_injective 3
    apply Sym.coe_injective
    exact heq
  have hn := Nat.card_le_card_of_injective f finj
  rw [Sym.natCard_sym_eq_choose] at hn
  change Nat.choose (Nat.card S + 3 - 1) 3 ≤ Nat.card (Icc 3 (3*N)) at hn
  simp only [Nat.card_coe_set_eq, Set.ncard_Icc_nat] at hn
  simpa [S] using hn


/-- The elementary finite cubic bound, valid also for `N = 0`. -/
theorem cube_bound_18 (A : Set ℕ) (hA : NtupleCondition A 3) (N : ℕ) :
    (A ∩ Icc 1 N).ncard ^ 3 ≤ 18 * N := by
  let m := (A ∩ Icc 1 N).ncard
  have h1 := Nat.pow_succ_le_ascFactorial m 3
  rw [Nat.ascFactorial_eq_factorial_mul_choose'] at h1
  norm_num at h1
  have h2 := choose_bound_exact A hA N
  change Nat.choose (m+2) 3 ≤ 3*N+1-3 at h2
  change m^3 ≤ 18*N
  omega

/-- Noncancelling signed sums in a B₃ set determine the negative term and
unordered positive pair. -/
theorem signed_unique_B3 (A : Set ℕ) (hA : NtupleCondition A 3)
    (a b c d e f : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hca : c ≠ a) (hcb : c ≠ b)
    (hs : (a : ℤ) + b - c = (d : ℤ) + e - f) :
    c = f ∧ ((a = d ∧ b = e) ∨ (a = e ∧ b = d)) := by
  have hsum : a + b + f = d + e + c := by omega
  have hms : ({a,b,f} : Multiset ℕ) = {d,e,c} := by
    apply hA ({a,b,f} : Multiset ℕ) ({d,e,c} : Multiset ℕ)
    · simpa [Multiset.insert_eq_cons, Multiset.mem_cons] using And.intro ha (And.intro hb hf)
    · simpa [Multiset.insert_eq_cons, Multiset.mem_cons] using And.intro hd (And.intro he hc)
    · simp
    · simp
    · simpa only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, add_assoc] using hsum
  have hcmem : c ∈ ({a,b,f} : Multiset ℕ) := by rw [hms]; simp
  have hcdisj : c = a ∨ c = b ∨ c = f := by
    simpa [Multiset.insert_eq_cons, Multiset.mem_cons] using hcmem
  have hamem : a ∈ ({d,e,c} : Multiset ℕ) := by rw [← hms]; simp
  have had : a = d ∨ a = e ∨ a = c := by
    simpa [Multiset.insert_eq_cons, Multiset.mem_cons] using hamem
  omega


/-- The B₃ condition implies the ordinary B₂ (Sidon) condition by padding. -/
theorem B3_implies_B2 (A : Set ℕ) (hA : NtupleCondition A 3) : NtupleCondition A 2 := by
  intro I J hI hJ hi hj hs
  have hpos : 0 < I.card := by omega
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  have haA : a ∈ A := hI a ha
  have hmemI : ∀ z ∈ I + {a}, z ∈ A := by
    intro z hz
    rcases Multiset.mem_add.mp hz with h | h
    · exact hI z h
    · simp only [Multiset.mem_singleton] at h
      simpa [h] using haA
  have hmemJ : ∀ z ∈ J + {a}, z ∈ A := by
    intro z hz
    rcases Multiset.mem_add.mp hz with h | h
    · exact hJ z h
    · simp only [Multiset.mem_singleton] at h
      simpa [h] using haA
  have heq : I + {a} = J + {a} := hA (I + {a}) (J + {a}) hmemI hmemJ
    (by simp [hi]) (by simp [hj]) (by simp [hs])
  exact add_right_cancel heq

/-- The signed count includes the diagonal values as well as noncancelling sums. -/
theorem signed_choose_bound_with_diagonal (A : Set ℕ) (hA : NtupleCondition A 3)
    (N : ℕ) (hN : 1 ≤ N) :
    let m := (A ∩ Icc 1 N).ncard
    m * Nat.choose m 2 + m ≤ 3*N - 2 := by
  classical
  let S : Set ℕ := A ∩ Icc 1 N
  let X := {x : ℕ // x ∈ S}
  have hS : S.Finite := (Set.finite_Icc 1 N).subset inter_subset_right
  let : Finite X := hS.to_subtype
  let : Fintype X := Fintype.ofFinite X
  let Y (c : X) := {x : X // x ≠ c}
  let D := Σ c : X, Sym (Y c) 2
  let T := {z : ℤ // z ∈ Finset.Icc ((2:ℤ) - N) (2*(N:ℤ)-1)}
  let : Fintype T := by
    dsimp [T]
    infer_instance
  let val (c : X) (x : Y c) : ℕ := x.1.1
  have valinj (c : X) : Function.Injective (val c) := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact h
  let pair (c : X) (s : Sym (Y c) 2) : Multiset ℕ := (s.map (val c) : Sym ℕ 2)
  have hp_card (c : X) (s : Sym (Y c) 2) : (pair c s).card = 2 := by
    change ((s.map (val c) : Sym ℕ 2) : Multiset ℕ).card = 2
    exact Sym.card_coe
  have hp_mem (c : X) (s : Sym (Y c) 2) (z : ℕ) (hz : z ∈ pair c s) :
      z ∈ S ∧ z ≠ c.1 := by
    change z ∈ ((s.map (val c) : Sym ℕ 2) : Multiset ℕ) at hz
    rw [Sym.coe_map, Multiset.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨x.1.property, ?_⟩
    intro he
    apply x.property
    apply Subtype.ext
    exact he
  have hp_lo (c : X) (s : Sym (Y c) 2) : 2 ≤ (pair c s).sum := by
    have hh := Multiset.card_nsmul_le_sum (s := pair c s) (a := (1:ℕ))
      (fun z hz => (hp_mem c s z hz).1.2.1)
    simpa [hp_card c s, nsmul_eq_mul] using hh
  have hp_hi (c : X) (s : Sym (Y c) 2) : (pair c s).sum ≤ 2*N := by
    have hh := Multiset.sum_le_card_nsmul (pair c s) N
      (fun z hz => (hp_mem c s z hz).1.2.2)
    simpa [hp_card c s, nsmul_eq_mul] using hh
  let g : D → T := fun ⟨c,s⟩ => ⟨((pair c s).sum : ℤ) - c.1, by
    simp only [Finset.mem_Icc]
    have hc1 : (1:ℤ) ≤ c.1 := by exact_mod_cast c.property.2.1
    have hcN : (c.1:ℤ) ≤ N := by exact_mod_cast c.property.2.2
    have hs1 : (2:ℤ) ≤ (pair c s).sum := by exact_mod_cast hp_lo c s
    have hsN : ((pair c s).sum : ℤ) ≤ 2*(N:ℤ) := by exact_mod_cast hp_hi c s
    omega⟩
  have g_inj : Function.Injective g := by
    rintro ⟨c,s⟩ ⟨d,t⟩ heq
    have he : ((pair c s).sum : ℤ) - c.1 = ((pair d t).sum : ℤ) - d.1 := congrArg Subtype.val heq
    obtain ⟨a,b,hab⟩ := Multiset.card_eq_two.mp (hp_card c s)
    obtain ⟨u,v,huv⟩ := Multiset.card_eq_two.mp (hp_card d t)
    have ha : a ∈ pair c s := by rw [hab]; simp
    have hb : b ∈ pair c s := by rw [hab]; simp
    have hu : u ∈ pair d t := by rw [huv]; simp
    have hv : v ∈ pair d t := by rw [huv]; simp
    have he2 : (a : ℤ) + b - c.1 = (u : ℤ) + v - d.1 := by
      rw [hab, huv] at he
      simpa [Multiset.insert_eq_cons] using he
    have ht := signed_unique_B3 A hA a b c.1 u v d.1
      (hp_mem c s a ha).1.1 (hp_mem c s b hb).1.1 c.property.1
      (hp_mem d t u hu).1.1 (hp_mem d t v hv).1.1 d.property.1
      (Ne.symm (hp_mem c s a ha).2) (Ne.symm (hp_mem c s b hb).2) he2
    have hcd : c = d := Subtype.ext ht.1
    have hpair : pair c s = pair d t := by
      rw [hab, huv]
      rcases ht.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact Multiset.pair_comm _ _
    cases hcd
    have hst : s = t := by
      apply Sym.map_injective (valinj c) 2
      apply Sym.coe_injective
      exact hpair
    cases hst
    rfl
  let g0 : X → T := fun x => ⟨(x.1 : ℤ), by
    simp only [Finset.mem_Icc]
    have hx1 : (1 : ℤ) ≤ x.1 := by exact_mod_cast x.property.2.1
    have hxN : (x.1 : ℤ) ≤ N := by exact_mod_cast x.property.2.2
    have hn : (1 : ℤ) ≤ N := by exact_mod_cast hN
    omega⟩
  have g0_inj : Function.Injective g0 := by
    intro x y he
    apply Subtype.ext
    have hh : (x.1 : ℤ) = (y.1 : ℤ) := congrArg Subtype.val he
    exact_mod_cast hh
  have g_disjoint (d : D) (x : X) : g d ≠ g0 x := by
    intro he
    obtain ⟨c, s⟩ := d
    have he : ((pair c s).sum : ℤ) - c.1 = (x.1 : ℤ) := congrArg Subtype.val he
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp (hp_card c s)
    have ha : a ∈ pair c s := by rw [hab]; simp
    have hb : b ∈ pair c s := by rw [hab]; simp
    have he2 : (a : ℤ) + b - c.1 = (x.1 : ℤ) + c.1 - c.1 := by
      rw [hab] at he
      simpa [Multiset.insert_eq_cons] using he
    have ht := signed_unique_B3 A hA a b c.1 x.1 c.1 c.1
      (hp_mem c s a ha).1.1 (hp_mem c s b hb).1.1 c.property.1
      x.property.1 c.property.1 c.property.1
      (Ne.symm (hp_mem c s a ha).2) (Ne.symm (hp_mem c s b hb).2) he2
    rcases ht.2 with ⟨_, hbc⟩ | ⟨hac, _⟩
    · exact (hp_mem c s b hb).2 hbc
    · exact (hp_mem c s a ha).2 hac
  let both : D ⊕ X → T := Sum.elim g g0
  have both_inj : Function.Injective both := by
    intro p q he
    cases p with
    | inl d =>
      cases q with
      | inl e => exact congrArg Sum.inl (g_inj he)
      | inr x => exact False.elim (g_disjoint d x he)
    | inr x =>
      cases q with
      | inl d => exact False.elim (g_disjoint d x he.symm)
      | inr y => exact congrArg Sum.inr (g0_inj he)
  have hY (c : X) : Nat.card (Y c) = Nat.card X - 1 := by
    simp only [Nat.card_eq_fintype_card]
    simp [Y, Fintype.card_subtype_compl]
  have hcnt (c : X) : Nat.card (Sym (Y c) 2) = Nat.choose (Nat.card X) 2 := by
    rw [Sym.natCard_sym_eq_choose, hY]
    have hpos : 1 ≤ Nat.card X := by
      let : Nonempty X := ⟨c⟩
      exact Nat.card_pos
    congr 1
    omega
  have hdom : Nat.card D = Nat.card X * Nat.choose (Nat.card X) 2 := by
    rw [Nat.card_sigma]
    simp [hcnt, ← Nat.card_eq_fintype_card]
  have hcod : Nat.card T = 3*N - 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    have he : ((2*(N:ℤ)-1)+1 - ((2:ℤ)-N)) = (3*(N:ℤ)-2) := by ring
    rw [he]
    have hnat : (3*(N:ℤ)-2) = ((3*N-2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 3*N)]
      push_cast
      ring
    rw [hnat, Int.toNat_natCast]
  have hh := Nat.card_le_card_of_injective both both_inj
  rw [Nat.card_sum, hdom, hcod] at hh
  have hcX : Nat.card X = (A ∩ Icc 1 N).ncard := by
    change Nat.card S = _
    rw [Nat.card_coe_set_eq]
  rw [hcX] at hh
  exact hh

/-- Elementary finite bound from noncancelling signed sums. -/
theorem signed_choose_bound (A : Set ℕ) (hA : NtupleCondition A 3)
    (N : ℕ) (hN : 1 ≤ N) :
    let m := (A ∩ Icc 1 N).ncard
    m * Nat.choose m 2 ≤ 3*N - 2 := by
  let m := (A ∩ Icc 1 N).ncard
  change m * m.choose 2 ≤ 3*N - 2
  have hb : m * m.choose 2 + m ≤ 3*N - 2 :=
    signed_choose_bound_with_diagonal A hA N hN
  omega

/-- The strengthened signed-sum count in polynomial form. -/
theorem signed_cubic_bound_with_diagonal (A : Set ℕ) (hA : NtupleCondition A 3)
    (N : ℕ) (hN : 1 ≤ N) :
    let m := (A ∩ Icc 1 N).ncard
    m ^ 2 * (m - 1) + 2*m ≤ 6*N - 4 := by
  let m := (A ∩ Icc 1 N).ncard
  change m^2 * (m-1) + 2*m ≤ 6*N-4
  have h : m * m.choose 2 + m ≤ 3*N-2 :=
    signed_choose_bound_with_diagonal A hA N hN
  have hchoose : m.choose 2 * 2 = m * (m-1) := by
    simpa using Nat.choose_succ_right_eq m 1
  have hdouble := Nat.mul_le_mul_left 2 h
  have heq : 2*(m*m.choose 2+m) = m^2*(m-1) + 2*m := by
    calc
      2*(m*m.choose 2+m) = m*(m.choose 2*2) + 2*m := by ring
      _ = m*(m*(m-1)) + 2*m := by rw [hchoose]
      _ = m^2*(m-1) + 2*m := by ring
  rw [heq] at hdouble
  omega

/-- The simpler polynomial consequence of the signed-sum bound. -/
theorem signed_cubic_bound (A : Set ℕ) (hA : NtupleCondition A 3)
    (N : ℕ) (hN : 1 ≤ N) :
    (A ∩ Icc 1 N).ncard ^ 2 * ((A ∩ Icc 1 N).ncard - 1) ≤ 6*N - 4 := by
  have h := signed_cubic_bound_with_diagonal A hA N hN
  dsimp only at h
  omega

/-- The signed count also bounds the actual cube, with a lower-order correction. -/
theorem signed_cube_bound (A : Set ℕ) (hA : NtupleCondition A 3)
    (N : ℕ) (hN : 1 ≤ N) :
    let m := (A ∩ Icc 1 N).ncard
    m ^ 3 + 2*m + 4 ≤ 6*N + m^2 := by
  let m := (A ∩ Icc 1 N).ncard
  change m ^ 3 + 2*m + 4 ≤ 6*N + m^2
  have h : m^2 * (m-1) + 2*m ≤ 6*N-4 :=
    signed_cubic_bound_with_diagonal A hA N hN
  have hsum : m^2 * (m-1) + m^2 = m^3 := by
    by_cases hm : m = 0
    · simp [hm]
    · have hsub : m - 1 + 1 = m := by omega
      calc
        m^2 * (m-1) + m^2 = m^2 * ((m-1)+1) := by ring
        _ = m^3 := by rw [hsub]; ring
  omega

/- ## Density and logical reformulations -/

/-- The normalized counting function appearing in the specification. -/
noncomputable def density (A : Set ℕ) (N : ℕ) : ℝ :=
  (A ∩ Icc 1 N).ncard / (N : ℝ) ^ (1/3 : ℝ)

theorem density_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ density A N := by
  unfold density
  positivity

theorem density_bounded (A : Set ℕ) (hA : NtupleCondition A 3) (N : ℕ) (hN : 1 ≤ N) :
    density A N ≤ 3 := by
  unfold density
  have hcube : (A ∩ Icc 1 N).ncard ^ 3 ≤ 27 * N := by
    have hb := cube_bound_18 A hA N
    omega
  have hreal : ((A ∩ Icc 1 N).ncard : ℝ) ^ (3 : ℕ) ≤ 27 * (N : ℝ) := by
    exact_mod_cast hcube
  have hp : 0 < (N : ℝ) ^ (1/3 : ℝ) := by positivity
  have hpow : ((N : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ) = N := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 3) (by positivity) (by norm_num)
  apply (div_le_iff₀ hp).2
  by_contra hh
  have hlt : 3 * ((N : ℝ) ^ (1/3 : ℝ)) < ((A ∩ Icc 1 N).ncard : ℝ) := by linarith
  have hx := pow_lt_pow_left₀ hlt (show 0 ≤ 3 * ((N : ℝ) ^ (1/3 : ℝ)) by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  rw [mul_pow, hpow] at hx
  norm_num at hx
  linarith

/-- The signed bound gives the asymptotic cubic-density constant `6`:
for every `ε > 0`, eventually `density A N ^ 3 ≤ 6 + ε`. -/
theorem density_cube_eventually_le_six_add (A : Set ℕ) (hA : NtupleCondition A 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ N ≥ k, density A N ^ (3 : ℕ) ≤ 6 + ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (9 / ε)
  refine ⟨max 1 (k ^ 3), ?_⟩
  intro N hN
  have hNpos : 1 ≤ N := (le_max_left 1 (k ^ 3)).trans hN
  have hkN : k ^ 3 ≤ N := (le_max_right 1 (k ^ 3)).trans hN
  let r : ℝ := (N : ℝ) ^ (1/3 : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr3 : r ^ (3 : ℕ) = (N : ℝ) := by
    dsimp [r]
    simpa [one_div] using Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 3)
      (by positivity) (by norm_num)
  have hkr : (k : ℝ) ≤ r := by
    apply (pow_le_pow_iff_left₀ (by positivity) (le_of_lt hr)
      (by norm_num : (3 : ℕ) ≠ 0)).mp
    rw [hr3]
    exact_mod_cast hkN
  have h9 : (9 : ℝ) < ε * r := by
    have hh : (9 : ℝ) / ε < r := lt_of_lt_of_le hk hkr
    have hh' := (div_lt_iff₀ hε).mp hh
    nlinarith
  have hm : ((A ∩ Icc 1 N).ncard : ℝ) ≤ 3 * r := by
    have hd := density_bounded A hA N hNpos
    change ((A ∩ Icc 1 N).ncard : ℝ) / r ≤ 3 at hd
    exact (div_le_iff₀ hr).mp hd
  have hm2 : ((A ∩ Icc 1 N).ncard : ℝ) ^ (2 : ℕ) ≤ 9 * r ^ (2 : ℕ) := by
    have hp := pow_le_pow_left₀ (show 0 ≤ ((A ∩ Icc 1 N).ncard : ℝ) by positivity) hm 2
    nlinarith [hp]
  have hc : ((A ∩ Icc 1 N).ncard : ℝ) ^ (3 : ℕ) +
      2 * ((A ∩ Icc 1 N).ncard : ℝ) + 4 ≤
      6 * (N : ℝ) + ((A ∩ Icc 1 N).ncard : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast (signed_cube_bound A hA N hNpos)
  have hm3 : ((A ∩ Icc 1 N).ncard : ℝ) ^ (3 : ℕ) ≤
      6 * r ^ (3 : ℕ) + 9 * r ^ (2 : ℕ) := by
    rw [hr3]
    have hn : 0 ≤ ((A ∩ Icc 1 N).ncard : ℝ) := by positivity
    linarith
  have hs : 9 * r ^ (2 : ℕ) ≤ ε * r ^ (3 : ℕ) := by
    have hh := mul_le_mul_of_nonneg_right (le_of_lt h9) (sq_nonneg r)
    nlinarith [hh]
  change (((A ∩ Icc 1 N).ncard : ℝ) / r) ^ (3 : ℕ) ≤ 6 + ε
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos hr 3)).2
  nlinarith [hm3, hs]

/-- Liminf zero is equivalent to the density being arbitrarily small arbitrarily far out. -/
theorem density_liminf_characterization (A : Set ℕ) (hA : NtupleCondition A 3) :
    Filter.atTop.liminf (density A) = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∃ N ≥ k, density A N < ε := by
  have hb : Filter.atTop.IsBoundedUnder (· ≤ ·) (density A) := by
    refine ⟨3, Filter.eventually_atTop.2 ⟨1, ?_⟩⟩
    intro N hN
    exact density_bounded A hA N hN
  have hcb := hb.isCoboundedUnder_ge
  have hl : Filter.atTop.IsBoundedUnder (· ≥ ·) (density A) := by
    exact Filter.isBoundedUnder_of ⟨0, density_nonneg A⟩
  have hzero : 0 ≤ Filter.atTop.liminf (density A) :=
    Filter.le_liminf_of_le hcb (Filter.Eventually.of_forall (density_nonneg A))
  constructor
  · intro he ε hε
    exact Filter.frequently_atTop.mp ((Filter.liminf_le_iff hcb hl).mp he.le ε hε)
  · intro h
    apply le_antisymm _ hzero
    apply (Filter.liminf_le_iff hcb hl).2
    intro ε hε
    exact Filter.frequently_atTop.mpr (h ε hε)

/-- The density has nonzero liminf exactly when it is eventually bounded below. -/
theorem density_liminf_ne_zero_iff (A : Set ℕ) (hA : NtupleCondition A 3) :
    Filter.atTop.liminf (density A) ≠ 0 ↔
      ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ N ≥ k, c ≤ density A N := by
  constructor
  · intro hn
    have hh : ¬ (∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∃ N ≥ k, density A N < ε) := by
      intro hf
      exact hn ((density_liminf_characterization A hA).2 hf)
    push Not at hh
    exact hh
  · rintro ⟨c,hc,k,hbound⟩ he
    obtain ⟨N,hN,hlt⟩ := (density_liminf_characterization A hA).1 he c hc k
    exact (not_lt_of_ge (hbound N hN)) hlt

/-- This merely reformulates the negation of the target; no target theorem is used. -/
theorem refutation_iff_dense_counterexample :
    (¬ (type_of% @Erdos41.erdos_41)) ↔
      ∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite ∧
        ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ N ≥ k, c ≤ density A N := by
  change (¬ ∀ A : Set ℕ, NtupleCondition A 3 → A.Infinite →
      Filter.atTop.liminf (density A) = 0) ↔ _
  constructor
  · intro hn
    push Not at hn
    obtain ⟨A, h3, hi, he⟩ := hn
    exact ⟨A, h3, hi, (density_liminf_ne_zero_iff A h3).1 he⟩
  · rintro ⟨A, h3, hi, hd⟩ h
    exact ((density_liminf_ne_zero_iff A h3).2 hd) (h A h3 hi)

/-- An equivalent counterexample condition written without division. -/
theorem refutation_iff_cubic_density :
    (¬ (type_of% @Erdos41.erdos_41)) ↔
      ∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite ∧
        ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ N ≥ k,
          c * (N : ℝ) ^ (1/3 : ℝ) ≤ ((A ∩ Icc 1 N).ncard : ℝ) := by
  rw [refutation_iff_dense_counterexample]
  constructor
  · rintro ⟨A,hA,hi,c,hc,k,hk⟩
    refine ⟨A,hA,hi,c,hc,max k 1,?_⟩
    intro N hN
    have hkN : k ≤ N := (le_max_left k 1).trans hN
    have hNpos : 1 ≤ N := (le_max_right k 1).trans hN
    have hp : 0 < (N : ℝ) ^ (1/3 : ℝ) := by positivity
    have hb := hk N hkN
    unfold density at hb
    exact (le_div_iff₀ hp).mp hb
  · rintro ⟨A,hA,hi,c,hc,k,hk⟩
    refine ⟨A,hA,hi,c,hc,max k 1,?_⟩
    intro N hN
    have hkN : k ≤ N := (le_max_left k 1).trans hN
    have hNpos : 1 ≤ N := (le_max_right k 1).trans hN
    have hp : 0 < (N : ℝ) ^ (1/3 : ℝ) := by positivity
    unfold density
    exact (le_div_iff₀ hp).2 (hk N hkN)

/-- The negation also says that the cubic counting density is eventually positive:
there is a fixed `c > 0` with `c * N ≤ |A ∩ [1,N]|^3` for all large `N`. -/
theorem refutation_iff_positive_cubic_count :
    (¬ (type_of% @Erdos41.erdos_41)) ↔
      ∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite ∧
        ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ N ≥ k,
          c * (N : ℝ) ≤ ((A ∩ Icc 1 N).ncard : ℝ) ^ (3 : ℕ) := by
  have hroot (x : ℝ) (hx : 0 ≤ x) : (x ^ (1/3 : ℝ)) ^ (3 : ℕ) = x := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (x := x) (n := 3) hx (by norm_num)
  rw [refutation_iff_cubic_density]
  constructor
  · rintro ⟨A, hA, hi, c, hc, k, hk⟩
    refine ⟨A, hA, hi, c ^ (3 : ℕ), by positivity, k, ?_⟩
    intro N hN
    have hl : 0 ≤ c * (N : ℝ) ^ (1/3 : ℝ) := by positivity
    have hh := pow_le_pow_left₀ hl (hk N hN) 3
    rw [mul_pow, hroot (N : ℝ) (by positivity)] at hh
    exact hh
  · rintro ⟨A, hA, hi, c, hc, k, hk⟩
    let d : ℝ := c ^ (1/3 : ℝ)
    have hd : 0 < d := by dsimp [d]; positivity
    refine ⟨A, hA, hi, d, hd, k, ?_⟩
    intro N hN
    have hl : 0 ≤ d * (N : ℝ) ^ (1/3 : ℝ) := by positivity
    have hr : 0 ≤ ((A ∩ Icc 1 N).ncard : ℝ) := by positivity
    apply (pow_le_pow_iff_left₀ hl hr (by norm_num : (3 : ℕ) ≠ 0)).mp
    rw [mul_pow, hroot (N : ℝ) (by positivity)]
    have hd3 : d ^ (3 : ℕ) = c := hroot c (le_of_lt hc)
    rw [hd3]
    exact hk N hN

/-- No eventual lower bound for `|A ∩ [1,N]|^3 / N` can exceed `6`. -/
theorem uniform_cubic_count_le_six (A : Set ℕ) (hA : NtupleCondition A 3)
    (c : ℝ) (k : ℕ)
    (hc : ∀ N ≥ k, c * (N : ℝ) ≤ ((A ∩ Icc 1 N).ncard : ℝ) ^ (3 : ℕ)) :
    c ≤ 6 := by
  by_contra hh
  have hc6 : 0 < c - 6 := by linarith
  obtain ⟨K, hK⟩ := density_cube_eventually_le_six_add A hA ((c - 6) / 2) (by linarith)
  let N := max 1 (max K k)
  have hN : 1 ≤ N := le_max_left 1 (max K k)
  have hKN : K ≤ N := (le_max_left K k).trans (le_max_right 1 (max K k))
  have hkN : k ≤ N := (le_max_right K k).trans (le_max_right 1 (max K k))
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr3 : ((N : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ) = (N : ℝ) := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 3)
      (by positivity) (by norm_num)
  have hu := hK N hKN
  unfold density at hu
  rw [div_pow, hr3] at hu
  have hl : c ≤ ((A ∩ Icc 1 N).ncard : ℝ) ^ (3 : ℕ) / (N : ℝ) :=
    (le_div_iff₀ hNpos).2 (hc N hkN)
  linarith

theorem subset_preserves_ntuple (A B : Set ℕ) (hBA : B ⊆ A)
    (hA : NtupleCondition A 3) : NtupleCondition B 3 := by
  intro I J hI hJ hci hcj hs
  exact hA I J (fun i hi => hBA (hI i hi)) (fun j hj => hBA (hJ j hj)) hci hcj hs

theorem remove_zero_interval (A : Set ℕ) (N : ℕ) :
    ((A \ {0}) ∩ Icc 1 N) = (A ∩ Icc 1 N) := by
  ext x
  simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨⟨ha, _hz⟩, hx⟩
    exact ⟨ha, hx⟩
  · rintro ⟨ha, hx⟩
    refine ⟨⟨ha, ?_⟩, hx⟩
    omega

theorem density_remove_zero (A : Set ℕ) : density (A \ {0}) = density A := by
  funext N
  simp only [density, remove_zero_interval]

/-- Removing zero preserves infinitude, B₃, and the entire counting-density sequence. -/
theorem counterexample_can_be_positive (A : Set ℕ) (hA : NtupleCondition A 3)
    (hi : A.Infinite) :
    ∃ B : Set ℕ, B ⊆ Ioi 0 ∧ NtupleCondition B 3 ∧ B.Infinite ∧ density B = density A := by
  refine ⟨A \ {0}, ?_, subset_preserves_ntuple A (A \ {0}) sdiff_subset hA,
    hi.sdiff (Set.finite_singleton 0), density_remove_zero A⟩
  intro x hx
  simp only [Set.mem_sdiff, mem_singleton_iff] at hx
  simp only [mem_Ioi]
  omega

/-- A counterexample, if one exists, can be chosen to contain only positive integers. -/
theorem refutation_iff_positive_dense_counterexample :
    (¬ (type_of% @Erdos41.erdos_41)) ↔
      ∃ A : Set ℕ, A ⊆ Ioi 0 ∧ NtupleCondition A 3 ∧ A.Infinite ∧
        ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ N ≥ k, c ≤ density A N := by
  rw [refutation_iff_dense_counterexample]
  constructor
  · rintro ⟨A, hA, hi, c, hc, k, hk⟩
    obtain ⟨B, hpos, hB, hBi, hden⟩ := counterexample_can_be_positive A hA hi
    refine ⟨B, hpos, hB, hBi, c, hc, k, ?_⟩
    simpa only [hden] using hk
  · rintro ⟨A, _, hA, hi, c, hc, k, hk⟩
    exact ⟨A, hA, hi, c, hc, k, hk⟩

/- ## An explicit infinite example -/

/-- An explicit six-variable formulation of the multiset B₃ condition. -/
theorem n_tuple_three_iff (A : Set ℕ) : NtupleCondition A 3 ↔
    (∀ a b c d e f : ℕ, a ∈ A → b ∈ A → c ∈ A →
      d ∈ A → e ∈ A → f ∈ A → a+b+c = d+e+f →
      ({a,b,c} : Multiset ℕ) = {d,e,f}) := by
  constructor
  · intro h a b c d e f ha hb hc hd he hf hsum
    apply h ({a,b,c} : Multiset ℕ) ({d,e,f} : Multiset ℕ)
    · simpa [Multiset.insert_eq_cons, Multiset.mem_cons] using And.intro ha (And.intro hb hc)
    · simpa [Multiset.insert_eq_cons, Multiset.mem_cons] using And.intro hd (And.intro he hf)
    · simp
    · simp
    · simpa only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, add_assoc] using hsum
  · intro h I J hI hJ hci hcj hsum
    rcases Multiset.card_eq_three.mp hci with ⟨a,b,c,rfl⟩
    rcases Multiset.card_eq_three.mp hcj with ⟨d,e,f,rfl⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      forall_eq_or_imp, forall_eq] at hI hJ
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    exact h a b c d e f hI.1 hI.2.1 hI.2.2 hJ.1 hJ.2.1 hJ.2.2 (by omega)

/-- Any positive set with consecutive values separated by a factor of 4 has B_3. -/
theorem separated_B3 (A : Set ℕ)
    (hp : ∀ x ∈ A, 0 < x)
    (hg : ∀ x ∈ A, ∀ y ∈ A, x < y → 4*x ≤ y) :
    NtupleCondition A 3 := by
  have haux : ∀ n : ℕ, ∀ I J : Multiset ℕ, I.card = n → I.card ≤ 3 → J.card ≤ 3 →
      (∀ x ∈ I, x ∈ A) → (∀ x ∈ J, x ∈ A) → I.sum = J.sum → I = J := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro I J hn hIcard hJcard hI hJ hsum
      by_cases hi0 : I = 0
      · have hj0 : J = 0 := by
          by_contra hj
          obtain ⟨x, hx⟩ : ∃ x, x ∈ J := by
            exact Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hj)
          have hzero : J.sum = 0 := by simpa [hi0] using hsum.symm
          have hx0 := (Multiset.sum_eq_zero_iff.mp hzero) x hx
          have hxp := hp x (hJ x hx)
          omega
        rw [hi0, hj0]
      · have hne : I + J ≠ 0 := by
          intro h0
          obtain ⟨x,hx⟩ : ∃ x, x ∈ I :=
            Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hi0)
          have hmem : x ∈ I + J := Multiset.mem_add.mpr (Or.inl hx)
          simp [h0] at hmem
        obtain ⟨m, hm, hmax⟩ := Multiset.exists_max_image id hne
        have hmm : m ∈ I ∨ m ∈ J := Multiset.mem_add.mp hm
        have hmA : m ∈ A := hmm.elim (fun h => hI m h) (fun h => hJ m h)
        have hmpos : 0 < m := hp m hmA
        have imp (T : Multiset ℕ) (hTcard : T.card ≤ 3) (hT : ∀ x ∈ T, x ∈ A)
            (hTmax : ∀ x ∈ T, x ≤ m) (hTm : m ∉ T) (hmTsum : m ≤ T.sum) : False := by
          have hgT : ∀ x ∈ T, 4*x ≤ m := by
            intro x hx
            have hne : x ≠ m := by
              intro he
              apply hTm
              simpa [he] using hx
            exact hg x (hT x hx) m hmA (lt_of_le_of_ne (hTmax x hx) hne)
          have hsumT := Multiset.sum_le_card_nsmul (T.map (fun x => 4*x)) m (by
            intro y hy
            obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
            exact hgT x hx)
          have hmapsum : (T.map (fun x => 4*x)).sum = 4 * T.sum := by
            simpa only [Multiset.map_id'] using
              (Multiset.sum_map_mul_left (a := (4 : ℕ)) (s := T) (f := fun x => x))
          have hbound : 4*T.sum ≤ T.card*m := by
            simpa only [hmapsum, Multiset.card_map, Nat.nsmul_eq_mul] using hsumT
          have hbound2 : T.card*m ≤ 3*m := Nat.mul_le_mul_right m hTcard
          omega
        have hmaxI : ∀ x ∈ I, x ≤ m := by
          intro x hx
          exact hmax x (Multiset.mem_add.mpr (Or.inl hx))
        have hmaxJ : ∀ x ∈ J, x ≤ m := by
          intro x hx
          exact hmax x (Multiset.mem_add.mpr (Or.inr hx))
        have hmIJ : m ∈ I ∧ m ∈ J := by
          rcases hmm with hmi | hmj
          · refine ⟨hmi, ?_⟩
            by_contra hnot
            apply imp J hJcard hJ hmaxJ hnot
            rw [← hsum]
            exact Multiset.le_sum_of_mem hmi
          · refine ⟨?_, hmj⟩
            by_contra hnot
            apply imp I hIcard hI hmaxI hnot
            rw [hsum]
            exact Multiset.le_sum_of_mem hmj
        have hs : (I.erase m).sum = (J.erase m).sum := by
          have hIs := Multiset.cons_erase hmIJ.1
          have hJs := Multiset.cons_erase hmIJ.2
          rw [← hIs, ← hJs, Multiset.sum_cons, Multiset.sum_cons] at hsum
          omega
        have hlt : (I.erase m).card < n := by
          rw [← hn]
          exact Multiset.card_erase_lt_of_mem hmIJ.1
        have heq := ih (I.erase m).card hlt (I.erase m) (J.erase m) rfl
          ((Multiset.card_erase_le : (I.erase m).card ≤ I.card).trans hIcard)
          ((Multiset.card_erase_le : (J.erase m).card ≤ J.card).trans hJcard)
          (fun x hx => hI x (Multiset.erase_subset _ _ hx))
          (fun x hx => hJ x (Multiset.erase_subset _ _ hx)) hs
        calc
          I = m ::ₘ I.erase m := (Multiset.cons_erase hmIJ.1).symm
          _ = m ::ₘ J.erase m := congrArg (Multiset.cons m) heq
          _ = J := Multiset.cons_erase hmIJ.2
  intro I J hI hJ hcI hcJ hs
  exact haux 3 I J hcI (le_of_eq hcI) (le_of_eq hcJ) hI hJ hs

/-- The set of natural powers of four. -/
def powers4 : Set ℕ := Set.range (fun n : ℕ => 4 ^ n)

theorem powers4_infinite : powers4.Infinite := by
  exact Set.infinite_range_of_injective (Nat.pow_right_injective (by decide : 2 ≤ 4))

theorem powers4_B3 : NtupleCondition powers4 3 := by
  apply separated_B3 powers4
  · intro x hx
    obtain ⟨n, rfl⟩ := hx
    positivity
  · intro x hx y hy hxy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    change (4 : ℕ)^a < 4^b at hxy
    have hab : a < b := by
      by_contra hh
      have hba : b ≤ a := by omega
      have hz := Nat.pow_le_pow_right (n := 4) (by decide) hba
      omega
    have hh := Nat.pow_le_pow_right (n := 4) (by decide) (Nat.succ_le_iff.mpr hab)
    simpa [pow_succ, Nat.mul_comm] using hh

/-- Exact count along the geometric subsequence used below. -/
theorem powers4_count_at_power (k : ℕ) :
    (powers4 ∩ Icc 1 (4^(3*k))).ncard = 3*k+1 := by
  have heq : powers4 ∩ Icc 1 (4^(3*k)) = (fun n : ℕ => 4^n) '' Iic (3*k) := by
    ext x
    constructor
    · rintro ⟨⟨n,rfl⟩, hnlo, hnhi⟩
      refine ⟨n, ?_, rfl⟩
      change n ≤ 3*k
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).1
      exact hnhi
    · rintro ⟨n, hn, rfl⟩
      refine ⟨⟨n,rfl⟩, ?_, ?_⟩
      · change 1 ≤ (4 : ℕ)^n
        have : 0 < (4 : ℕ)^n := by positivity
        omega
      · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).2
        exact hn
  rw [heq, Set.ncard_image_of_injective _ (Nat.pow_right_injective (by decide : 2 ≤ 4))]
  exact Set.ncard_Iic_nat (3*k)

theorem powers4_root_at_power (k : ℕ) :
    ((4^(3*k) : ℕ) : ℝ)^(1/3 : ℝ) = (4 : ℝ)^k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 3 k, pow_mul]
  simpa [one_div] using Real.pow_rpow_inv_natCast (x := (4:ℝ)^k) (n := 3) (by positivity) (by norm_num)

theorem powers4_subsequence_limit :
    Tendsto (fun k : ℕ =>
      ((powers4 ∩ Icc 1 (4^(3*k))).ncard : ℝ) / ((4^(3*k) : ℕ) : ℝ)^(1/3 : ℝ))
      atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 4) (by norm_num)
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := 4) (by norm_num)
  have hlim := (h1.const_mul 3).add h0
  have ht : Tendsto (fun k : ℕ => (3*(k:ℝ)+1) / (4:ℝ)^k) atTop (𝓝 0) := by
    simpa [pow_one, pow_zero, add_div, mul_div_assoc] using hlim
  convert ht using 1
  ext k
  rw [powers4_count_at_power, powers4_root_at_power]
  norm_num

/-- This example satisfies the conclusion of the target, independently of the target. -/
theorem powers4_liminf_zero :
    Filter.atTop.liminf (density powers4) = 0 := by
  let v : ℕ → ℕ := fun k => 4^(3*k)
  have hvlin : Tendsto (fun k : ℕ => 3*k) atTop atTop := by
    apply Filter.tendsto_atTop_mono (f := id) _ tendsto_id
    intro k
    change k ≤ 3*k
    omega
  have hv : Tendsto v atTop atTop := by
    exact (tendsto_pow_atTop_atTop_of_one_lt (r := (4:ℕ)) (by decide)).comp hvlin
  have hsub : Tendsto ((density powers4) ∘ v) atTop (𝓝 0) := by
    exact powers4_subsequence_limit
  have hnonneg (N : ℕ) : 0 ≤ density powers4 N := by
    unfold density
    positivity
  have hb : atTop.IsBoundedUnder (· ≥ ·) (density powers4) :=
    Filter.isBoundedUnder_of ⟨0, hnonneg⟩
  have hleone : ∀ᶠ k in atTop, density powers4 (v k) ≤ 1 := by
    have ht : ∀ᶠ k in atTop, density powers4 (v k) < 1 :=
      (tendsto_order.mp hsub).2 1 (by norm_num)
    exact ht.mono (fun _ h => le_of_lt h)
  have hbsub : (map v atTop).IsBoundedUnder (· ≤ ·) (density powers4) :=
    ⟨1, Filter.eventually_map.mpr hleone⟩
  have hcbsub := hbsub.isCoboundedUnder_ge
  have hcborig : atTop.IsCoboundedUnder (· ≥ ·) (density powers4) :=
    Filter.IsCoboundedUnder.of_frequently_le (hv.frequently hleone.frequently)
  apply le_antisymm
  · have hh := hv.liminf_le_liminf_comp hcbsub hb
    simpa only [hsub.liminf_eq] using hh
  · exact Filter.le_liminf_of_le hcborig (Filter.Eventually.of_forall hnonneg)


/-- An explicit witness that the hypotheses are consistent; it is not a counterexample. -/
theorem explicit_example :
    ∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite ∧ Filter.atTop.liminf (density A) = 0 :=
  ⟨powers4, powers4_B3, powers4_infinite, powers4_liminf_zero⟩

theorem explicit_example_as_in_spec :
    ∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite ∧
      Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0 :=
  explicit_example

/- The following checks audit the main independent results. -/
#print axioms choose_bound_exact
#print axioms cube_bound_18
#print axioms B3_implies_B2
#print axioms signed_unique_B3
#print axioms signed_choose_bound_with_diagonal
#print axioms signed_choose_bound
#print axioms signed_cubic_bound_with_diagonal
#print axioms signed_cubic_bound
#print axioms signed_cube_bound
#print axioms density_cube_eventually_le_six_add
#print axioms density_liminf_characterization
#print axioms density_liminf_ne_zero_iff
#print axioms refutation_iff_dense_counterexample
#print axioms refutation_iff_cubic_density
#print axioms refutation_iff_positive_cubic_count
#print axioms uniform_cubic_count_le_six
#print axioms counterexample_can_be_positive
#print axioms refutation_iff_positive_dense_counterexample
#print axioms separated_B3
#print axioms explicit_example_as_in_spec

end Erdos41.Partial
