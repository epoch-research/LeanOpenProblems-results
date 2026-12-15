import FormalConjecturesUtil

/-!
# Partial results towards Ostmann's problem

These theorems are independent of `Submission.Spec`: they do not import the
specification or its conjectural declarations.  They prove CRT/Dirichlet deep-tail
coverage, congruence restrictions, impossibility of a finite nontrivial factor,
and the weaker finite-threshold obstruction `mismatch_ge_five`.
They do **not** prove asymptotic additive irreducibility of the primes.
-/
open scoped Pointwise
open Filter

namespace Erdos431CRT

lemma coprime_congruent {m x y : ℕ} (h : x ≡ y [MOD m]) : x.Coprime m ↔ y.Coprime m := by
  change x.gcd m = 1 ↔ y.gcd m = 1
  have hmodg (n : ℕ) : n.gcd m = (n % m).gcd m :=
    (Nat.gcd_comm n m).trans (Nat.gcd_rec m n)
  have hg : x.gcd m = y.gcd m := by
    calc
      x.gcd m = (x % m).gcd m := hmodg x
      _ = (y % m).gcd m := by rw [show x % m = y % m from h]
      _ = y.gcd m := (hmodg y).symm
  rw [hg]

/-- Build a reduced residue class in which every given positive shift has a fixed
    prime divisor. -/
theorem crt_avoid_offsets (m r : ℕ) (hm : 0 < m) (hr : r.Coprime m) :
    ∀ D : Finset ℕ, (∀ d ∈ D, 0 < d) →
      ∃ M R, 0 < M ∧ m ∣ M ∧ R.Coprime M ∧ R ≡ r [MOD m] ∧
        ∀ d ∈ D, ∃ q, q.Prime ∧ q ∣ M ∧ q ∣ (R + d) := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨m, r, hm, dvd_refl m, hr, Nat.ModEq.refl _, ?_⟩
      simp
  | @insert d D hd ih =>
      intro hD
      have hdpos : 0 < d := hD d (by simp)
      have hDpos : ∀ e ∈ D, 0 < e := by
        intro e he
        exact hD e (by simp [he])
      obtain ⟨M, R, hM, hmM, hRM, hRr, hDs⟩ := ih hDpos
      obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (max M d + 1)
      have hMq : M < q := by omega
      have hdq : d < q := by omega
      have hMqc : M.Coprime q := by
        have hnd : ¬q ∣ M := Nat.not_dvd_of_pos_of_lt hM hMq
        exact ((hq.coprime_iff_not_dvd).2 hnd).symm
      let x : ℕ := Nat.chineseRemainder hMqc R (q - d)
      have hxM : x ≡ R [MOD M] := (Nat.chineseRemainder hMqc R (q-d)).property.1
      have hxq : x ≡ q - d [MOD q] := (Nat.chineseRemainder hMqc R (q-d)).property.2
      have hxMcp : x.Coprime M := (coprime_congruent hxM).2 hRM
      have hsubcp : (q-d).Coprime q := by
        have hnd : ¬q ∣ q-d := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        exact ((hq.coprime_iff_not_dvd).2 hnd).symm
      have hxqcp : x.Coprime q := (coprime_congruent hxq).2 hsubcp
      have hxd : q ∣ x+d := by
        have hmdeq : x+d ≡ (q-d)+d [MOD q] := hxq.add_right d
        have hdsum : (q-d)+d = q := Nat.sub_add_cancel (by omega)
        rw [hdsum] at hmdeq
        exact (hmdeq.dvd_iff (dvd_refl q)).2 (dvd_refl q)
      refine ⟨M*q, x, Nat.mul_pos hM hq.pos, dvd_mul_of_dvd_left hmM q,
        hxMcp.mul_right hxqcp, (hxM.of_dvd hmM).trans hRr, ?_⟩
      intro e he
      rcases Finset.mem_insert.mp he with rfl | heD
      · exact ⟨q, hq, dvd_mul_of_dvd_right (dvd_refl q) M, hxd⟩
      · obtain ⟨p, hp, hpM, hpR⟩ := hDs e heD
        have hme : x+e ≡ R+e [MOD p] := (hxM.of_dvd hpM).add_right e
        exact ⟨p, hp, dvd_mul_of_dvd_left hpM q,
          (hme.dvd_iff (dvd_refl p)).2 hpR⟩


/-- A Dirichlet prime can be chosen in any prescribed reduced residue class
    so that a given finite collection of positive shifts are all composite. -/
theorem prime_avoids_finite_offsets (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d)
    (m r N : ℕ) (hm : 0 < m) (hr : r.Coprime m) :
    ∃ P, N < P ∧ P.Prime ∧ P ≡ r [MOD m] ∧
      ∀ d ∈ D, ¬(P + d).Prime := by
  obtain ⟨M, R, hM, hmM, hRM, hRr, hDs⟩ := crt_avoid_offsets m r hm hr D hD
  obtain ⟨P, hPM, hP, hPR⟩ := Nat.forall_exists_prime_gt_and_modEq (max N M) (by omega) hRM
  refine ⟨P, by omega, hP, (hPR.of_dvd hmM).trans hRr, ?_⟩
  intro d hd hpplus
  obtain ⟨q, hq, hqM, hqR⟩ := hDs d hd
  have hpd : q ∣ P+d :=
    (((hPR.of_dvd hqM).add_right d).dvd_iff (dvd_refl q)).2 hqR
  have heq : q = P+d := (Nat.prime_dvd_prime_iff_eq hq hpplus).mp hpd
  have hqle : q ≤ M := Nat.le_of_dvd hM hqM
  omega



/-- A putative asymptotic decomposition represents infinitely many primes in
    every reduced residue class using arbitrarily deep elements of both sets. -/
theorem every_unit_in_deep_tails (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ n ≥ N, n ∈ (A+B : Set ℕ) ↔ n.Prime)
    (m r T : ℕ) (hm : 0 < m) (hr : r.Coprime m) :
    ∃ P, N < P ∧ P.Prime ∧ P ≡ r [MOD m] ∧
      ∃ a ∈ A, ∃ b ∈ B, T ≤ a ∧ T ≤ b ∧ a+b = P := by
  classical
  let nextA : ℕ → ℕ := fun a => Classical.choose (hA.exists_gt a)
  let nextB : ℕ → ℕ := fun b => Classical.choose (hB.exists_gt b)
  have nextAspec (a : ℕ) : nextA a ∈ A ∧ a < nextA a :=
    Classical.choose_spec (hA.exists_gt a)
  have nextBspec (b : ℕ) : nextB b ∈ B ∧ b < nextB b :=
    Classical.choose_spec (hB.exists_gt b)
  let badA : Finset ℕ := (Finset.range T).filter (fun a => a ∈ A)
  let badB : Finset ℕ := (Finset.range T).filter (fun b => b ∈ B)
  let offsets : Finset ℕ := (badA.image (fun a => nextA a-a)) ∪
    (badB.image (fun b => nextB b-b))
  have offsets_pos : ∀ d ∈ offsets, 0 < d := by
    intro d hd
    simp only [offsets, Finset.mem_union, Finset.mem_image] at hd
    rcases hd with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · have hn := (nextAspec a).2
      omega
    · have hn := (nextBspec b).2
      omega
  obtain ⟨P, hPN, hP, hPr, havoid⟩ :=
    prime_avoids_finite_offsets offsets offsets_pos m r N hm hr
  have hmem : P ∈ (A+B : Set ℕ) := (hN P (by omega)).2 hP
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hmem
  have haT : T ≤ a := by
    by_contra! halt
    have ha_bad : a ∈ badA := by
      simp [badA, halt, ha]
    have hoff : nextA a-a ∈ offsets := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨a, ha_bad, rfl⟩
    have ha_next := nextAspec a
    have heq : P + (nextA a-a) = nextA a+b := by omega
    have hp' : (P + (nextA a-a)).Prime := by
      apply (hN _ (by omega)).1
      rw [heq]
      exact Set.add_mem_add ha_next.1 hb
    exact havoid _ hoff hp'
  have hbT : T ≤ b := by
    by_contra! hblt
    have hb_bad : b ∈ badB := by
      simp [badB, hblt, hb]
    have hoff : nextB b-b ∈ offsets := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨b, hb_bad, rfl⟩
    have hb_next := nextBspec b
    have heq : P + (nextB b-b) = a+nextB b := by omega
    have hp' : (P + (nextB b-b)).Prime := by
      apply (hN _ (by omega)).1
      rw [heq]
      exact Set.add_mem_add ha hb_next.1
    exact havoid _ hoff hp'
  exact ⟨P, hPN, hP, hPr, a, ha, b, hb, haT, hbT, hab⟩



theorem eventualEq_threshold (A B : Set ℕ)
    (h : (A + B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    ∃ N, ∀ n ≥ N, n ∈ (A + B : Set ℕ) ↔ n.Prime := by
  have h' : (A + B : Set ℕ) =ᶠ[Filter.atTop] {n | n.Prime} := by
    simpa only [Nat.cofinite_eq_atTop] using h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h'
  refine ⟨N, ?_⟩
  intro n hn
  exact Iff.of_eq (hN n hn)


theorem every_sum_odd (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A + B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    ∀ a ∈ A, ∀ b ∈ B, (a + b) % 2 = 1 := by
  obtain ⟨N, hN⟩ := eventualEq_threshold A B h
  intro a ha b hb
  obtain ⟨a', ha'A, ha'⟩ := hA.exists_gt (max N 2)
  obtain ⟨b', hb'B, hb'⟩ := hB.exists_gt (max N 2)
  have hp₁ : (a + b').Prime := (hN (a + b') (by omega)).mp (Set.add_mem_add ha hb'B)
  have hp₂ : (a' + b).Prime := (hN (a' + b) (by omega)).mp (Set.add_mem_add ha'A hb)
  have hp₃ : (a' + b').Prime := (hN (a' + b') (by omega)).mp (Set.add_mem_add ha'A hb'B)
  have h₁ : (a + b') % 2 = 1 := hp₁.eq_two_or_odd.resolve_left (by omega)
  have h₂ : (a' + b) % 2 = 1 := hp₂.eq_two_or_odd.resolve_left (by omega)
  have h₃ : (a' + b') % 2 = 1 := hp₃.eq_two_or_odd.resolve_left (by omega)
  omega


/-- Congruence shadow of a three-by-three rectangle of prime sums. -/
theorem mod_three_obstruction (a b a₁ b₁ a₂ b₂ : ℕ)
    (h₀ : (a + b) % 3 = 0)
    (h₁ : (a₁ + b₁) % 3 = 1) (h₂ : (a₂ + b₂) % 3 = 2)
    (h₀₁ : (a + b₁) % 3 ≠ 0) (h₁₀ : (a₁ + b) % 3 ≠ 0)
    (h₀₂ : (a + b₂) % 3 ≠ 0) (h₂₀ : (a₂ + b) % 3 ≠ 0)
    (h₁₂ : (a₁ + b₂) % 3 ≠ 0) (h₂₁ : (a₂ + b₁) % 3 ≠ 0) : False := by
  omega

/-- Tail coverage is separately proved by CRT and Dirichlet in the written argument. -/
def CoversBothUnitsInTails (A B : Set ℕ) : Prop :=
  ∀ T, (∃ a ∈ A, ∃ b ∈ B, T ≤ a ∧ T ≤ b ∧ (a + b) % 3 = 1) ∧
       (∃ a ∈ A, ∃ b ∈ B, T ≤ a ∧ T ≤ b ∧ (a + b) % 3 = 2)

theorem prime_gt_three_mod_three_ne_zero {n : ℕ} (hp : n.Prime) (hn : 3 < n) :
    n % 3 ≠ 0 := by
  intro hmod
  have hdiv : 3 ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have heq : 3 = n := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdiv
  omega

theorem every_sum_coprime_three_of_coverage (A B : Set ℕ)
    (h : (A + B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime})
    (hcover : CoversBothUnitsInTails A B) :
    ∀ a ∈ A, ∀ b ∈ B, (a + b) % 3 ≠ 0 := by
  obtain ⟨N, hN⟩ := eventualEq_threshold A B h
  intro a ha b hb hzero
  obtain ⟨⟨a₁, ha₁, b₁, hb₁, ha₁L, hb₁L, h₁⟩,
          ⟨a₂, ha₂, b₂, hb₂, ha₂L, hb₂L, h₂⟩⟩ := hcover (max N 4)
  have nonzero (a' : ℕ) (ha' : a' ∈ A) (b' : ℕ) (hb' : b' ∈ B)
      (hlarge : max N 4 ≤ a' ∨ max N 4 ≤ b') : (a' + b') % 3 ≠ 0 := by
    have hp : (a' + b').Prime := (hN (a' + b') (by omega)).mp (Set.add_mem_add ha' hb')
    exact prime_gt_three_mod_three_ne_zero hp (by omega)
  exact mod_three_obstruction a b a₁ b₁ a₂ b₂ hzero h₁ h₂
    (nonzero a ha b₁ hb₁ (Or.inr hb₁L))
    (nonzero a₁ ha₁ b hb (Or.inl ha₁L))
    (nonzero a ha b₂ hb₂ (Or.inr hb₂L))
    (nonzero a₂ ha₂ b hb (Or.inl ha₂L))
    (nonzero a₁ ha₁ b₂ hb₂ (Or.inl ha₁L))
    (nonzero a₂ ha₂ b₁ hb₁ (Or.inl ha₂L))




/-- The abstract tail-cover hypothesis follows from CRT and Dirichlet. -/
theorem covers_both_units_in_tails (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A + B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    CoversBothUnitsInTails A B := by
  obtain ⟨N, hN⟩ := eventualEq_threshold A B h
  intro T
  constructor
  · obtain ⟨P, hPN, hP, hPr, a, ha, b, hb, haT, hbT, hab⟩ :=
      every_unit_in_deep_tails A B hA hB N hN 3 1 T (by norm_num) (by norm_num)
    refine ⟨a, ha, b, hb, haT, hbT, ?_⟩
    rw [hab]
    simpa [Nat.ModEq] using hPr
  · obtain ⟨P, hPN, hP, hPr, a, ha, b, hb, haT, hbT, hab⟩ :=
      every_unit_in_deep_tails A B hA hB N hN 3 2 T (by norm_num) (by norm_num)
    refine ⟨a, ha, b, hb, haT, hbT, ?_⟩
    rw [hab]
    simpa [Nat.ModEq] using hPr

/-- Under the exact Lean hypotheses, no sum is divisible by 3. -/
theorem no_sum_divisible_by_three (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A + B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    ∀ a ∈ A, ∀ b ∈ B, (a+b)%3 ≠ 0 :=
  every_sum_coprime_three_of_coverage A B h (covers_both_units_in_tails A B hA hB h)

theorem three_not_in_sumset (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A + B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    3 ∉ (A + B : Set ℕ) := by
  intro hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hmem
  have h3 := no_sum_divisible_by_three A B hA hB h a ha b hb
  omega



/-- Consequently every sum is congruent to 1 or 5 modulo 6. -/
theorem every_sum_coprime_six (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A + B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    ∀ a ∈ A, ∀ b ∈ B, (a+b)%6 = 1 ∨ (a+b)%6 = 5 := by
  intro a ha b hb
  have h2 := every_sum_odd A B hA hB h a ha b hb
  have h3 := no_sum_divisible_by_three A B hA hB h a ha b hb
  omega

theorem missing_two_and_three (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A + B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    2 ∉ (A+B : Set ℕ) ∧ 3 ∉ (A+B : Set ℕ) := by
  constructor
  · intro hmem
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hmem
    have h2 := every_sum_odd A B hA hB h a ha b hb
    omega
  · exact three_not_in_sumset A B hA hB h



/-- In particular, one summand has a single residue class modulo 3. -/
theorem mod_three_one_summand_homogeneous (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    (∃ r < 3, ∀ a ∈ A, a % 3 = r) ∨ (∃ r < 3, ∀ b ∈ B, b % 3 = r) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  by_cases hsingle : ∀ a ∈ A, a%3 = a₀%3
  · left
    exact ⟨a₀%3, Nat.mod_lt _ (by norm_num), hsingle⟩
  · push Not at hsingle
    obtain ⟨a₁, ha₁, hdiff⟩ := hsingle
    right
    refine ⟨b₀%3, Nat.mod_lt _ (by norm_num), ?_⟩
    intro b hb
    have h00 := no_sum_divisible_by_three A B hA hB h a₀ ha₀ b₀ hb₀
    have h10 := no_sum_divisible_by_three A B hA hB h a₁ ha₁ b₀ hb₀
    have h01 := no_sum_divisible_by_three A B hA hB h a₀ ha₀ b hb
    have h11 := no_sum_divisible_by_three A B hA hB h a₁ ha₁ b hb
    omega

/-- The two summands are globally of opposite and fixed parity. -/
theorem summands_opposite_parity (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    ((∀ a ∈ A, a % 2 = 0) ∧ (∀ b ∈ B, b % 2 = 1)) ∨
    ((∀ a ∈ A, a % 2 = 1) ∧ (∀ b ∈ B, b % 2 = 0)) := by
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  have hodd := every_sum_odd A B hA hB h
  by_cases hparity : a₀ % 2 = 0
  · left
    constructor
    · intro a ha
      have h0 := hodd a₀ ha₀ b₀ hb₀
      have h1 := hodd a ha b₀ hb₀
      omega
    · intro b hb
      have h1 := hodd a₀ ha₀ b hb
      omega
  · right
    constructor
    · intro a ha
      have h0 := hodd a₀ ha₀ b₀ hb₀
      have h1 := hodd a ha b₀ hb₀
      omega
    · intro b hb
      have h1 := hodd a₀ ha₀ b hb
      omega



/-- The only residue pattern which covers all nonzero classes mod 5 while
    excluding 0, 3 from the first set and 0 from the second. -/
def Good5 (X Y : Finset (Fin 5)) : Prop :=
  0 ∉ X ∧ 3 ∉ X ∧ 0 ∉ Y ∧ 0 ∉ (X+Y) ∧
    ({1,2,3,4} : Finset (Fin 5)) ⊆ X+Y

instance (X Y : Finset (Fin 5)) : Decidable (Good5 X Y) := by
  unfold Good5
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem classify_good5 : ∀ X Y : Finset (Fin 5), Good5 X Y →
    X = {1,4} ∧ Y = {2,3} := by
  decide

lemma fin_ofNat_add (a b : ℕ) : Fin.ofNat 5 a + Fin.ofNat 5 b = Fin.ofNat 5 (a+b) := by
  apply Fin.ext
  change (a % 5 + b % 5) % 5 = (a + b) % 5
  exact (Nat.add_mod a b 5).symm

lemma fin_ofNat_eq_zero (a : ℕ) : Fin.ofNat 5 a = 0 ↔ a % 5 = 0 := by
  simp [Fin.ext_iff]

lemma fin_ofNat_eq_three (a : ℕ) : Fin.ofNat 5 a = 3 ↔ a % 5 = 3 := by
  simp [Fin.ext_iff]

theorem prime_gt_five_mod_five_ne_zero {n : ℕ} (hp : n.Prime) (hn : 5 < n) :
    n % 5 ≠ 0 := by
  intro hmod
  have hdiv : 5 ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have heq : 5 = n := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp).mp hdiv
  omega

/-- If normalized representatives 0, 5 and 7 are present, their tails force
    both factors into very specific residue classes modulo 5. -/
theorem mod_five_rigidity (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime})
    (ha0 : 0 ∈ A) (hb5 : 5 ∈ B) (hb7 : 7 ∈ B) :
    (∀ a ∈ A, a%5=0 ∨ a%5=1 ∨ a%5=4) ∧
    (∀ b ∈ B, b%5=0 ∨ b%5=2 ∨ b%5=3) := by
  classical
  obtain ⟨N, hN⟩ := eventualEq_threshold A B h
  let T := max N 6
  let X : Finset (Fin 5) := Finset.univ.filter (fun x =>
    ∃ a ∈ A, T ≤ a ∧ Fin.ofNat 5 a = x)
  let Y : Finset (Fin 5) := Finset.univ.filter (fun y =>
    ∃ b ∈ B, T ≤ b ∧ Fin.ofNat 5 b = y)
  have memX (a : ℕ) (ha : a∈A) (haT : T≤a) : Fin.ofNat 5 a ∈ X := by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, ha, haT, rfl⟩
  have memY (b : ℕ) (hb : b∈B) (hbT : T≤b) : Fin.ofNat 5 b ∈ Y := by
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b, hb, hbT, rfl⟩
  have sum_nonzero (a : ℕ) (ha : a∈A) (b : ℕ) (hb : b∈B)
      (hbig : T≤a ∨ T≤b) : (a+b)%5 ≠ 0 := by
    have hNsum : N ≤ a+b := by dsimp [T] at *; omega
    have h5sum : 5 < a+b := by dsimp [T] at *; omega
    exact prime_gt_five_mod_five_ne_zero ((hN _ hNsum).1 (Set.add_mem_add ha hb)) h5sum
  have hX0 : 0∉X := by
    intro hx
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨a, ha, haT, hres⟩ := hx
    have hn := sum_nonzero a ha 5 hb5 (Or.inl haT)
    have hz : a%5=0 := (fin_ofNat_eq_zero a).1 hres
    omega
  have hX3 : 3∉X := by
    intro hx
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨a, ha, haT, hres⟩ := hx
    have hn := sum_nonzero a ha 7 hb7 (Or.inl haT)
    have hz : a%5=3 := (fin_ofNat_eq_three a).1 hres
    omega
  have hY0 : 0∉Y := by
    intro hy
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨b, hb, hbT, hres⟩ := hy
    have hn := sum_nonzero 0 ha0 b hb (Or.inr hbT)
    have hz : b%5=0 := (fin_ofNat_eq_zero b).1 hres
    omega
  have hsum0 : 0∉(X+Y) := by
    intro hxy
    obtain ⟨x, hx, y, hy, hres⟩ := Finset.mem_add.mp hxy
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨a, ha, haT, rfl⟩ := hx
    obtain ⟨b, hb, hbT, rfl⟩ := hy
    rw [fin_ofNat_add] at hres
    have hz : (a+b)%5=0 := (fin_ofNat_eq_zero (a+b)).1 hres
    exact sum_nonzero a ha b hb (Or.inl haT) hz
  have hcover : ({1,2,3,4} : Finset (Fin 5)) ⊆ X+Y := by
    intro r hr
    have hrcp : r.val.Coprime 5 := by
      fin_cases r <;> norm_num at * <;> simp_all
    obtain ⟨P, hPN, hp, hPr, a, ha, b, hb, haT, hbT, hab⟩ :=
      every_unit_in_deep_tails A B hA hB N hN 5 r.val T (by norm_num) hrcp
    have hsum : Fin.ofNat 5 a + Fin.ofNat 5 b = r := by
      rw [fin_ofNat_add]
      apply Fin.ext
      change (a+b)%5 = r.val
      rw [hab]
      have hrlt : r.val < 5 := r.isLt
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hrlt] using hPr
    exact Finset.mem_add.mpr ⟨_, memX a ha haT, _, memY b hb hbT, hsum⟩
  have hgood : Good5 X Y := ⟨hX0, hX3, hY0, hsum0, hcover⟩
  obtain ⟨hX, hY⟩ := classify_good5 X Y hgood
  have h1 : (1 : Fin 5)∈X := by rw [hX]; simp
  have h4 : (4 : Fin 5)∈X := by rw [hX]; simp
  have h2 : (2 : Fin 5)∈Y := by rw [hY]; simp
  have h3 : (3 : Fin 5)∈Y := by rw [hY]; simp
  simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h4
  simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3
  obtain ⟨a1, ha1, ha1T, ha1res⟩ := h1
  obtain ⟨a4, ha4, ha4T, ha4res⟩ := h4
  obtain ⟨b2, hb2, hb2T, hb2res⟩ := h2
  obtain ⟨b3, hb3, hb3T, hb3res⟩ := h3
  have ha1m : a1%5=1 := by simpa [Fin.ext_iff] using ha1res
  have ha4m : a4%5=4 := by simpa [Fin.ext_iff] using ha4res
  have hb2m : b2%5=2 := by simpa [Fin.ext_iff] using hb2res
  have hb3m : b3%5=3 := by simpa [Fin.ext_iff] using hb3res
  constructor
  · intro a ha
    have hsum2 := sum_nonzero a ha b2 hb2 (Or.inr hb2T)
    have hsum3 := sum_nonzero a ha b3 hb3 (Or.inr hb3T)
    omega
  · intro b hb
    have hsum1 := sum_nonzero a1 ha1 b hb (Or.inl ha1T)
    have hsum4 := sum_nonzero a4 ha4 b hb (Or.inl ha4T)
    omega



/-- Once the mod-5 residue restrictions are established, a finite obstruction
    rules out the exact sumset of primes at least 5. -/
theorem no_exact_primes_ge_five_normalized (A B : Set ℕ)
    (ha0 : 0 ∈ A) (hb5 : 5 ∈ B) (_hb7 : 7 ∈ B)
    (hbmin : ∀ b ∈ B, 5 ≤ b)
    (ha6mod : ∀ a ∈ A, a % 6 = 0)
    (ha5mod : ∀ a ∈ A, a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 4)
    (hb5mod : ∀ b ∈ B, b % 5 = 0 ∨ b % 5 = 2 ∨ b % 5 = 3)
    (hprime : ∀ a ∈ A, ∀ b ∈ B, (a + b).Prime)
    (hcover : ∀ p, 5 ≤ p → p.Prime → p ∈ (A + B : Set ℕ)) : False := by
  have ha6 : 6 ∈ A := by
    have hm := hcover 11 (by omega) (by norm_num)
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hm
    have ha6m := ha6mod a ha
    have hb5m := hb5mod b hb
    have hbm := hbmin b hb
    have ae : a = 6 := by omega
    simpa [ae] using ha
  have hb13 : 13 ∈ B := by
    have hm := hcover 19 (by omega) (by norm_num)
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hm
    have ha6m := ha6mod a ha
    have ha5m := ha5mod a ha
    have hb5m := hb5mod b hb
    have hbm := hbmin b hb
    have be : b = 13 := by omega
    simpa [be] using hb
  have hb25 : 25 ∉ B := by
    intro hb
    have hp := hprime 0 ha0 25 hb
    norm_num at hp
  have ha24 : 24 ∈ A := by
    have hm := hcover 31 (by omega) (by norm_num)
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hm
    have ha6m := ha6mod a ha
    have ha5m := ha5mod a ha
    have hb5m := hb5mod b hb
    have hbm := hbmin b hb
    have bne : b ≠ 25 := by intro he; subst b; exact hb25 hb
    have ae : a = 24 := by omega
    simpa [ae] using ha
  have ha30 : 30 ∉ A := by
    intro ha
    have hp := hprime 30 ha 5 hb5
    norm_num at hp
  have ha36 : 36 ∉ A := by
    intro ha
    have hp := hprime 36 ha 13 hb13
    norm_num at hp
  have hb43 : 43 ∉ B := by
    intro hb
    have hp := hprime 6 ha6 43 hb
    norm_num at hp
  have hb37 : 37 ∈ B := by
    have hm := hcover 43 (by omega) (by norm_num)
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hm
    have ha6m := ha6mod a ha
    have ha5m := ha5mod a ha
    have hb5m := hb5mod b hb
    have hbm := hbmin b hb
    have ane30 : a ≠ 30 := by intro he; subst a; exact ha30 ha
    have ane36 : a ≠ 36 := by intro he; subst a; exact ha36 ha
    have bne43 : b ≠ 43 := by intro he; subst b; exact hb43 hb
    have be : b = 37 := by omega
    simpa [be] using hb
  have hb53 : 53 ∉ B := by
    intro hb
    have hp := hprime 24 ha24 53 hb
    norm_num at hp
  have hb35 : 35 ∉ B := by
    intro hb
    have hp := hprime 0 ha0 35 hb
    norm_num at hp
  have ha54 : 54 ∈ A := by
    have hm := hcover 59 (by omega) (by norm_num)
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hm
    have ha6m := ha6mod a ha
    have ha5m := ha5mod a ha
    have hb5m := hb5mod b hb
    have hbm := hbmin b hb
    have ane30 : a ≠ 30 := by intro he; subst a; exact ha30 ha
    have ane36 : a ≠ 36 := by intro he; subst a; exact ha36 ha
    have bne53 : b ≠ 53 := by intro he; subst b; exact hb53 hb
    have bne35 : b ≠ 35 := by intro he; subst b; exact hb35 hb
    have ae : a = 54 := by omega
    simpa [ae] using ha
  have hp := hprime 54 ha54 37 hb37
  norm_num at hp


/-- Deleting just 2 and 3 from the target still cannot yield a normalized
    exact decomposition with both factors infinite. -/
theorem no_normalized_exact_primes_ge_five (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite)
    (ha0 : 0 ∈ A) (hb5 : 5 ∈ B) (hb7 : 7 ∈ B)
    (heq : ∀ n, n ∈ (A+B : Set ℕ) ↔ n.Prime ∧ 5 ≤ n) : False := by
  have hco : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime} := by
    rw [Nat.cofinite_eq_atTop]
    apply Filter.eventually_atTop.mpr
    refine ⟨5, ?_⟩
    intro n hn
    apply propext
    change (n ∈ (A+B : Set ℕ)) ↔ n.Prime
    simpa [hn] using heq n
  obtain ⟨ha5mod, hb5mod⟩ := mod_five_rigidity A B hA hB hco ha0 hb5 hb7
  have ha6mod : ∀ a ∈ A, a%6=0 := by
    intro a ha
    have ho := every_sum_odd A B hA hB hco a ha 5 hb5
    have h35 := no_sum_divisible_by_three A B hA hB hco a ha 5 hb5
    have h37 := no_sum_divisible_by_three A B hA hB hco a ha 7 hb7
    have ha3 : a%3=0 := by
      clear ho
      omega
    have ha2 : a%2=0 := by omega
    omega
  have hbmin : ∀ b ∈ B, 5 ≤ b := by
    intro b hb
    have hm : b ∈ (A+B : Set ℕ) := by
      simpa using (Set.add_mem_add ha0 hb)
    exact ((heq b).1 hm).2
  have hprime : ∀ a ∈ A, ∀ b ∈ B, (a+b).Prime := by
    intro a ha b hb
    exact ((heq _).1 (Set.add_mem_add ha hb)).1
  have hcover : ∀ p, 5 ≤ p → p.Prime → p ∈ (A+B : Set ℕ) := by
    intro p hp5 hpp
    exact (heq p).2 ⟨hpp, hp5⟩
  exact no_exact_primes_ge_five_normalized A B ha0 hb5 hb7 hbmin
    ha6mod ha5mod hb5mod hprime hcover



/-- Move a fixed amount from the first factor to the second; the lower bound
    ensures that subtraction is exact. -/
def transferLeft (S : Set ℕ) (k : ℕ) : Set ℕ := (fun n => n-k) '' S
def transferRight (S : Set ℕ) (k : ℕ) : Set ℕ := (fun n => n+k) '' S

theorem transfer_left_infinite (S : Set ℕ) (k : ℕ) (hS : S.Infinite)
    (hk : ∀ a ∈ S, k ≤ a) : (transferLeft S k).Infinite := by
  apply Set.Infinite.image (s := S) (f := fun n => n-k) ?_ hS
  intro a ha b hb heq
  change a-k = b-k at heq
  have hka := hk a ha
  have hkb := hk b hb
  omega

theorem transfer_right_infinite (S : Set ℕ) (k : ℕ) (hS : S.Infinite) :
    (transferRight S k).Infinite := by
  apply Set.Infinite.image (s := S) (f := fun n => n+k) ?_ hS
  intro a ha b hb heq
  change a+k = b+k at heq
  omega

theorem transfer_sum (S T : Set ℕ) (k : ℕ) (hk : ∀ a ∈ S, k ≤ a) :
    (transferLeft S k + transferRight T k : Set ℕ) = S+T := by
  ext n
  constructor
  · intro hn
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp hn
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    change (a-k)+(b+k) = n at hxy
    have hka := hk a ha
    exact Set.mem_add.mpr ⟨a, ha, b, hb, by omega⟩
  · intro hn
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hn
    have hka := hk a ha
    refine Set.mem_add.mpr ⟨a-k, ⟨a, ha, rfl⟩, b+k, ⟨b, hb, rfl⟩, ?_⟩
    omega

/-- Removing exactly the primes 2 and 3 does not suffice for an exact sumset
    representation by two infinite sets of natural numbers. -/
theorem no_exact_primes_ge_five (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) :
    (A+B : Set ℕ) ≠ {n | n.Prime ∧ 5 ≤ n} := by
  classical
  intro heq
  let a0 := Nat.find hA.nonempty
  let b0 := Nat.find hB.nonempty
  have ha0 : a0∈A := Nat.find_spec hA.nonempty
  have hb0 : b0∈B := Nat.find_spec hB.nonempty
  have hamin : ∀ a∈A, a0≤a := by
    intro a ha
    exact Nat.find_min' hA.nonempty ha
  have hbmin : ∀ b∈B, b0≤b := by
    intro b hb
    exact Nat.find_min' hB.nonempty hb
  have hsummin : 5≤a0+b0 := by
    have hm : a0+b0 ∈ (A+B : Set ℕ) := Set.add_mem_add ha0 hb0
    rw [heq] at hm
    exact hm.2
  have hminsum : a0+b0=5 := by
    have hm : 5 ∈ (A+B : Set ℕ) := by rw [heq]; norm_num
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hm
    have hma := hamin a ha
    have hmb := hbmin b hb
    omega
  let C := transferLeft A a0
  let D := transferRight B a0
  have hC : C.Infinite := transfer_left_infinite A a0 hA hamin
  have hD : D.Infinite := transfer_right_infinite B a0 hB
  have hCD : (C+D : Set ℕ) = A+B := transfer_sum A B a0 hamin
  have hc0 : 0∈C := ⟨a0, ha0, by simp [transferLeft]⟩
  have hd5 : 5∈D := ⟨b0, hb0, by dsimp [transferRight]; omega⟩
  have hdmin : ∀ d∈D, 5≤d := by
    intro d hd
    obtain ⟨b, hb, rfl⟩ := hd
    change 5 ≤ b+a0
    have hbmin' := hbmin b hb
    omega
  have hcd : ∀ n, n∈(C+D : Set ℕ) ↔ n.Prime ∧ 5≤n := by
    intro n
    rw [hCD, heq]
    rfl
  have hco : (C+D : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime} := by
    rw [Nat.cofinite_eq_atTop]
    apply Filter.eventually_atTop.mpr
    refine ⟨5, ?_⟩
    intro n hn
    apply propext
    change (n∈(C+D : Set ℕ)) ↔ n.Prime
    simpa [hn] using hcd n
  have h7 : 7∈(C+D : Set ℕ) := (hcd 7).2 ⟨by norm_num, by omega⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.mp h7
  have hodd := every_sum_odd C D hC hD hco u hu 5 hd5
  have hvm := hdmin v hv
  have hu02 : u=0 ∨ u=2 := by omega
  rcases hu02 with hu0 | hu2
  · have hv7 : v=7 := by omega
    have hd7 : 7∈D := by simpa [hv7] using hv
    exact no_normalized_exact_primes_ge_five C D hC hD hc0 hd5 hd7 hcd
  · have hc2 : 2∈C := by simpa [hu2] using hu
    let C2 := transferLeft D 5
    let D2 := transferRight C 5
    have hC2 : C2.Infinite := transfer_left_infinite D 5 hD hdmin
    have hD2 : D2.Infinite := transfer_right_infinite C 5 hC
    have hC2D2 : (C2+D2 : Set ℕ) = C+D := by
      simpa [add_comm] using transfer_sum D C 5 hdmin
    have hc20 : 0∈C2 := ⟨5, hd5, by simp [transferLeft]⟩
    have hd25 : 5∈D2 := ⟨0, hc0, by simp [transferRight]⟩
    have hd27 : 7∈D2 := ⟨2, hc2, by simp [transferRight]⟩
    have hc2d2 : ∀ n, n∈(C2+D2 : Set ℕ) ↔ n.Prime ∧ 5≤n := by
      intro n
      rw [hC2D2]
      exact hcd n
    exact no_normalized_exact_primes_ge_five C2 D2 hC2 hD2 hc20 hd25 hd27 hc2d2




/-- A variant of the small finite mod-5 classification. -/
def Good5alt (X Y : Finset (Fin 5)) : Prop :=
  0 ∉ X ∧ 4 ∉ X ∧ 0 ∉ Y ∧ 0 ∉ (X+Y) ∧
    ({1,2,3,4} : Finset (Fin 5)) ⊆ X+Y

instance (X Y : Finset (Fin 5)) : Decidable (Good5alt X Y) := by
  unfold Good5alt
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem classify_good5alt : ∀ X Y : Finset (Fin 5), Good5alt X Y →
    X = {2,3} ∧ Y = {1,4} := by
  decide

lemma fin_ofNat_eq_four (a : ℕ) : Fin.ofNat 5 a = 4 ↔ a % 5 = 4 := by
  simp [Fin.ext_iff]

theorem mod_five_rigidity_015 (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime})
    (ha0 : 0 ∈ A) (hb1 : 1 ∈ B) (hb5 : 5 ∈ B) :
    (∀ a ∈ A, a%5=0 ∨ a%5=2 ∨ a%5=3) ∧
    (∀ b ∈ B, b%5=0 ∨ b%5=1 ∨ b%5=4) := by
  classical
  obtain ⟨N, hN⟩ := eventualEq_threshold A B h
  let T := max N 6
  let X : Finset (Fin 5) := Finset.univ.filter (fun x =>
    ∃ a ∈ A, T ≤ a ∧ Fin.ofNat 5 a = x)
  let Y : Finset (Fin 5) := Finset.univ.filter (fun y =>
    ∃ b ∈ B, T ≤ b ∧ Fin.ofNat 5 b = y)
  have memX (a : ℕ) (ha : a∈A) (haT : T≤a) : Fin.ofNat 5 a ∈ X := by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, ha, haT, rfl⟩
  have memY (b : ℕ) (hb : b∈B) (hbT : T≤b) : Fin.ofNat 5 b ∈ Y := by
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b, hb, hbT, rfl⟩
  have sum_nonzero (a : ℕ) (ha : a∈A) (b : ℕ) (hb : b∈B)
      (hbig : T≤a ∨ T≤b) : (a+b)%5 ≠ 0 := by
    have hNsum : N ≤ a+b := by dsimp [T] at *; omega
    have h5sum : 5 < a+b := by dsimp [T] at *; omega
    exact prime_gt_five_mod_five_ne_zero ((hN _ hNsum).1 (Set.add_mem_add ha hb)) h5sum
  have hX0 : 0∉X := by
    intro hx
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨a, ha, haT, hres⟩ := hx
    have hn := sum_nonzero a ha 5 hb5 (Or.inl haT)
    have hz : a%5=0 := (fin_ofNat_eq_zero a).1 hres
    omega
  have hX4 : 4∉X := by
    intro hx
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨a, ha, haT, hres⟩ := hx
    have hn := sum_nonzero a ha 1 hb1 (Or.inl haT)
    have hz : a%5=4 := (fin_ofNat_eq_four a).1 hres
    omega
  have hY0 : 0∉Y := by
    intro hy
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨b, hb, hbT, hres⟩ := hy
    have hn := sum_nonzero 0 ha0 b hb (Or.inr hbT)
    have hz : b%5=0 := (fin_ofNat_eq_zero b).1 hres
    omega
  have hsum0 : 0∉(X+Y) := by
    intro hxy
    obtain ⟨x, hx, y, hy, hres⟩ := Finset.mem_add.mp hxy
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨a, ha, haT, rfl⟩ := hx
    obtain ⟨b, hb, hbT, rfl⟩ := hy
    rw [fin_ofNat_add] at hres
    have hz : (a+b)%5=0 := (fin_ofNat_eq_zero (a+b)).1 hres
    exact sum_nonzero a ha b hb (Or.inl haT) hz
  have hcover : ({1,2,3,4} : Finset (Fin 5)) ⊆ X+Y := by
    intro r hr
    have hrcp : r.val.Coprime 5 := by
      fin_cases r <;> norm_num at * <;> simp_all
    obtain ⟨P, hPN, hp, hPr, a, ha, b, hb, haT, hbT, hab⟩ :=
      every_unit_in_deep_tails A B hA hB N hN 5 r.val T (by norm_num) hrcp
    have hsum : Fin.ofNat 5 a + Fin.ofNat 5 b = r := by
      rw [fin_ofNat_add]
      apply Fin.ext
      change (a+b)%5 = r.val
      rw [hab]
      have hrlt : r.val < 5 := r.isLt
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hrlt] using hPr
    exact Finset.mem_add.mpr ⟨_, memX a ha haT, _, memY b hb hbT, hsum⟩
  have hgood : Good5alt X Y := ⟨hX0, hX4, hY0, hsum0, hcover⟩
  obtain ⟨hX, hY⟩ := classify_good5alt X Y hgood
  have h2 : (2 : Fin 5)∈X := by rw [hX]; simp
  have h3 : (3 : Fin 5)∈X := by rw [hX]; simp
  have h1 : (1 : Fin 5)∈Y := by rw [hY]; simp
  have h4 : (4 : Fin 5)∈Y := by rw [hY]; simp
  simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3
  simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h4
  obtain ⟨a2, ha2, ha2T, ha2res⟩ := h2
  obtain ⟨a3, ha3, ha3T, ha3res⟩ := h3
  obtain ⟨b1, hb1, hb1T, hb1res⟩ := h1
  obtain ⟨b4, hb4, hb4T, hb4res⟩ := h4
  have ha2m : a2%5=2 := by simpa [Fin.ext_iff] using ha2res
  have ha3m : a3%5=3 := by simpa [Fin.ext_iff] using ha3res
  have hb1m : b1%5=1 := by simpa [Fin.ext_iff] using hb1res
  have hb4m : b4%5=4 := by simpa [Fin.ext_iff] using hb4res
  constructor
  · intro a ha
    have hsum1 := sum_nonzero a ha b1 hb1 (Or.inr hb1T)
    have hsum4 := sum_nonzero a ha b4 hb4 (Or.inr hb4T)
    omega
  · intro b hb
    have hsum2 := sum_nonzero a2 ha2 b hb (Or.inl ha2T)
    have hsum3 := sum_nonzero a3 ha3 b hb (Or.inl ha3T)
    omega


/-- If 0 is in the first set and 1,5 are in the second, then 7 is absent. -/
theorem seven_missing_anchors_015 (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime})
    (ha0 : 0 ∈ A) (hb1 : 1 ∈ B) (hb5 : 5 ∈ B) :
    7 ∉ (A+B : Set ℕ) := by
  obtain ⟨ha5mod, hb5mod⟩ := mod_five_rigidity_015 A B hA hB h ha0 hb1 hb5
  have ha2 : 2 ∉ A := by
    intro ha
    have h3 := no_sum_divisible_by_three A B hA hB h 2 ha 1 hb1
    norm_num at h3
  have hb3 : 3 ∉ B := by
    intro hb
    have h3 := no_sum_divisible_by_three A B hA hB h 0 ha0 3 hb
    norm_num at h3
  intro h7
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp h7
  have hodd := every_sum_odd A B hA hB h a ha 1 hb1
  have ham := ha5mod a ha
  have hbm := hb5mod b hb
  have hne2 : a ≠ 2 := by intro he; subst a; exact ha2 ha
  have hne3 : b ≠ 3 := by intro he; subst b; exact hb3 hb
  omega

/-- Under a cofinite decomposition, 0 in A and 1 in B prevent both 5 and 7. -/
theorem one_anchors_missing_five_or_seven (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime})
    (ha0 : 0 ∈ A) (hb1 : 1 ∈ B) (h5 : 5 ∈ (A+B : Set ℕ)) :
    7 ∉ (A+B : Set ℕ) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp h5
  have hodd := every_sum_odd A B hA hB h a ha 1 hb1
  have ha2 : 2 ∉ A := by
    intro ha2
    have h3 := no_sum_divisible_by_three A B hA hB h 2 ha2 1 hb1
    norm_num at h3
  have hne2 : a ≠ 2 := by intro he; subst a; exact ha2 ha
  have ha04 : a=0 ∨ a=4 := by omega
  rcases ha04 with haeq | haeq
  · have hb5 : 5∈B := by
      have hb_eq : b=5 := by omega
      simpa [hb_eq] using hb
    exact seven_missing_anchors_015 A B hA hB h ha0 hb1 hb5
  · have ha4 : 4∈A := by simpa [haeq] using ha
    have hbmin : ∀ b∈B, 1≤b := by
      intro b hb
      have hodd := every_sum_odd A B hA hB h 0 ha0 b hb
      omega
    let C := transferLeft B 1
    let D := transferRight A 1
    have hC : C.Infinite := transfer_left_infinite B 1 hB hbmin
    have hD : D.Infinite := transfer_right_infinite A 1 hA
    have hCD : (C+D : Set ℕ) = A+B := by
      simpa [add_comm] using transfer_sum B A 1 hbmin
    have hco : (C+D : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime} := by
      rw [hCD]
      exact h
    have hc0 : 0∈C := ⟨1, hb1, by simp [transferLeft]⟩
    have hd1 : 1∈D := ⟨0, ha0, by simp [transferRight]⟩
    have hd5 : 5∈D := ⟨4, ha4, by simp [transferRight]⟩
    have hnot7 := seven_missing_anchors_015 C D hC hD hco hc0 hd1 hd5
    simpa [hCD] using hnot7

/-- If 1 is an exceptional sum, at least one of 5 and 7 is a missing prime. -/
theorem one_forces_missing_five_or_seven (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime})
    (h1 : 1 ∈ (A+B : Set ℕ)) :
    5 ∉ (A+B : Set ℕ) ∨ 7 ∉ (A+B : Set ℕ) := by
  by_cases h5 : 5 ∈ (A+B : Set ℕ)
  · right
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp h1
    have hor : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases hor with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · have ha0' : 0∈A := by simpa [ha0] using ha
      have hb1' : 1∈B := by simpa [hb1] using hb
      exact one_anchors_missing_five_or_seven A B hA hB h ha0' hb1' h5
    · have hb0' : 0∈B := by simpa [hb0] using hb
      have ha1' : 1∈A := by simpa [ha1] using ha
      have h' : (B+A : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime} := by
        simpa [add_comm] using h
      have h5' : 5∈(B+A : Set ℕ) := by simpa [add_comm] using h5
      have h7' := one_anchors_missing_five_or_seven B A hB hA h' hb0' ha1' h5'
      simpa [add_comm] using h7'
  · left
    exact h5

/-- Agreement from n=5 onward is impossible; the unknown threshold, if any,
    must be at least 6. This is strictly weaker than the open cofinite assertion. -/
theorem no_agreement_from_five (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) :
    ¬ (∀ n ≥ 5, n ∈ (A+B : Set ℕ) ↔ n.Prime) := by
  intro h5
  have hco : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime} := by
    rw [Nat.cofinite_eq_atTop]
    apply Filter.eventually_atTop.mpr
    refine ⟨5, ?_⟩
    intro n hn
    exact propext (h5 n hn)
  by_cases h1 : 1∈(A+B : Set ℕ)
  · have hmiss := one_forces_missing_five_or_seven A B hA hB hco h1
    have h5m : 5∈(A+B : Set ℕ) := (h5 5 (by omega)).2 (by norm_num)
    have h7m : 7∈(A+B : Set ℕ) := (h5 7 (by omega)).2 (by norm_num)
    tauto
  · have hexact : (A+B : Set ℕ) = {n | n.Prime ∧ 5≤n} := by
      ext n
      change n∈(A+B : Set ℕ) ↔ n.Prime ∧ 5≤n
      by_cases hn : 5≤n
      · simp only [hn, and_true]
        exact h5 n hn
      · have h3 := three_not_in_sumset A B hA hB hco
        constructor
        · intro hm
          obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hm
          have hodd := every_sum_odd A B hA hB hco a ha b hb
          have hne1 : n≠1 := by
            intro he
            exact h1 (by simpa only [he] using hm)
          have hne3 : n≠3 := by
            intro he
            exact h3 (by simpa only [he] using hm)
          omega
        · intro hp
          exact False.elim (hn hp.2)
    exact no_exact_primes_ge_five A B hA hB hexact

/-- There is necessarily a discrepancy at some index at least 5. -/
theorem mismatch_ge_five (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) :
    ∃ n ≥ 5, ¬ (n ∈ (A+B : Set ℕ) ↔ n.Prime) := by
  classical
  by_contra! h
  exact no_agreement_from_five A B hA hB h

/-- A finite factor with two distinct points cannot give an eventual decomposition,
    even if the other factor is completely arbitrary. -/
theorem finite_factor_impossible (A B : Set ℕ) (hfin : A.Finite)
    (a0 a1 : ℕ) (ha0 : a0∈A) (ha1 : a1∈A) (hne : a0≠a1)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) : False := by
  classical
  obtain ⟨N, hN⟩ := eventualEq_threshold A B h
  let As := hfin.toFinset
  have hasnon : As.Nonempty := ⟨a0, by simpa [As] using ha0⟩
  let M := As.max' hasnon
  have hM : M∈A := by
    have hm : M∈As := As.max'_mem hasnon
    simpa [As] using hm
  have hmax : ∀ a∈A, a≤M := by
    intro a ha
    have ham : a∈As := by simpa [As] using ha
    exact As.le_max' a ham
  have ha0le := hmax a0 ha0
  have ha1le := hmax a1 ha1
  obtain ⟨v, hv, hvlt⟩ : ∃ v∈A, v<M := by
    by_cases ha : a0=M
    · refine ⟨a1, ha1, ?_⟩
      omega
    · exact ⟨a0, ha0, by omega⟩
  let d := M-v
  have hdpos : 0<d := by dsimp [d]; omega
  have hdeq : v+d=M := by dsimp [d]; omega
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (d+1)
  have hdq : d<q := by omega
  have hdcp : d.Coprime q := by
    have hnd : ¬q ∣ d := Nat.not_dvd_of_pos_of_lt hdpos hdq
    exact ((hq.coprime_iff_not_dvd).2 hnd).symm
  let D : Finset ℕ := (As.erase M).image (fun a => M-a)
  have hD : ∀ z∈D, 0<z := by
    intro z hz
    simp only [D, Finset.mem_image, Finset.mem_erase] at hz
    obtain ⟨a, ⟨hneM, ha⟩, rfl⟩ := hz
    have ha' : a∈A := by simpa [As] using ha
    have hale := hmax a ha'
    omega
  obtain ⟨P, hPgt, hP, hPq, havoid⟩ :=
    prime_avoids_finite_offsets D hD q d (N+d+q) hq.pos hdcp
  have hmem : P∈(A+B : Set ℕ) := (hN P (by omega)).2 hP
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hmem
  have hale := hmax a ha
  by_cases he : a=M
  · have hvbN : N≤v+b := by omega
    have hpvb : (v+b).Prime := (hN (v+b) hvbN).1 (Set.add_mem_add hv hb)
    have hvbgt : q<v+b := by omega
    have hqeq : v+b+d ≡ 0+d [MOD q] := by
      have hpde : v+b+d=P := by omega
      simpa [hpde] using hPq
    have hq0 : v+b ≡ 0 [MOD q] := hqeq.add_right_cancel' d
    have hqdvd : q ∣ v+b := Nat.modEq_zero_iff_dvd.mp hq0
    have heq : q=v+b := (Nat.prime_dvd_prime_iff_eq hq hpvb).mp hqdvd
    omega
  · have hDmem : M-a∈D := by
      apply Finset.mem_image.mpr
      refine ⟨a, Finset.mem_erase.mpr ⟨he, ?_⟩, rfl⟩
      simpa [As] using ha
    have hsum : P+(M-a)=M+b := by omega
    have hprime : (P+(M-a)).Prime := by
      apply (hN _ (by omega)).1
      rw [hsum]
      exact Set.add_mem_add hM hb
    exact havoid _ hDmem hprime

/-- For cofinite equality, the older convention of at least two elements per
    factor already forces both factors to be infinite, also when zero is allowed. -/
theorem two_elements_force_infinite (A B : Set ℕ)
    (a0 a1 b0 b1 : ℕ) (ha0 : a0∈A) (ha1 : a1∈A) (hneA : a0≠a1)
    (hb0 : b0∈B) (hb1 : b1∈B) (hneB : b0≠b1)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    A.Infinite ∧ B.Infinite := by
  constructor
  · intro hfinite
    exact finite_factor_impossible A B hfinite a0 a1 ha0 ha1 hneA h
  · intro hfinite
    have hswap : (B+A : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime} := by
      simpa [add_comm] using h
    exact finite_factor_impossible B A hfinite b0 b1 hb0 hb1 hneB hswap

/-- Apart from the case where 1 itself is an exceptional sum, factors can be
    shifted to be strictly positive without changing their sumset. -/
theorem positive_factors_or_one (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime}) :
    1 ∈ (A+B : Set ℕ) ∨
    ∃ C D : Set ℕ, C.Infinite ∧ D.Infinite ∧
      (∀ c∈C, 0<c) ∧ (∀ d∈D, 0<d) ∧ (C+D : Set ℕ)=A+B := by
  by_cases h1 : 1∈(A+B : Set ℕ)
  · exact Or.inl h1
  · right
    by_cases ha0 : 0∈A
    · have hb0 : 0∉B := by
        intro hb0
        have hodd := every_sum_odd A B hA hB h 0 ha0 0 hb0
        norm_num at hodd
      have hb1 : 1∉B := by
        intro hb1
        apply h1
        simpa using (Set.add_mem_add ha0 hb1)
      have hbmin : ∀ b∈B, 2≤b := by
        intro b hb
        have hbne0 : b≠0 := by intro he; exact hb0 (he ▸ hb)
        have hbne1 : b≠1 := by intro he; exact hb1 (he ▸ hb)
        omega
      let C := transferRight A 1
      let D := transferLeft B 1
      have hC : C.Infinite := transfer_right_infinite A 1 hA
      have hD : D.Infinite := transfer_left_infinite B 1 hB (by
        intro b hb; have := hbmin b hb; omega)
      refine ⟨C, D, hC, hD, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨a, ha, rfl⟩ := hc
        change 0<a+1
        omega
      · intro d hd
        obtain ⟨b, hb, rfl⟩ := hd
        change 0<b-1
        have := hbmin b hb
        omega
      · simpa [add_comm] using transfer_sum B A 1 (by
          intro b hb; have := hbmin b hb; omega)
    · by_cases hb0 : 0∈B
      · have ha1 : 1∉A := by
          intro ha1
          apply h1
          simpa using (Set.add_mem_add ha1 hb0)
        have hamin : ∀ a∈A, 2≤a := by
          intro a ha
          have hane0 : a≠0 := by intro he; exact ha0 (he ▸ ha)
          have hane1 : a≠1 := by intro he; exact ha1 (he ▸ ha)
          omega
        let C := transferLeft A 1
        let D := transferRight B 1
        have hC : C.Infinite := transfer_left_infinite A 1 hA (by
          intro a ha; have := hamin a ha; omega)
        have hD : D.Infinite := transfer_right_infinite B 1 hB
        refine ⟨C, D, hC, hD, ?_, ?_, ?_⟩
        · intro c hc
          obtain ⟨a, ha, rfl⟩ := hc
          change 0<a-1
          have := hamin a ha
          omega
        · intro d hd
          obtain ⟨b, hb, rfl⟩ := hd
          change 0<b+1
          omega
        · exact transfer_sum A B 1 (by
            intro a ha; have := hamin a ha; omega)
      · refine ⟨A, B, hA, hB, ?_, ?_, rfl⟩
        · intro a ha
          have hane0 : a≠0 := by intro he; exact ha0 (he ▸ ha)
          omega
        · intro b hb
          have hbne0 : b≠0 := by intro he; exact hb0 (he ▸ hb)
          omega

/-- A balanced local model: every nonzero class modulo 7 has exactly two
representations, and zero has none. -/
def paley7A : Finset (Fin 7) := {1, 2, 4}
def paley7B : Finset (Fin 7) := {0, 1, 2, 4}

theorem paley7_counts :
    ∀ r : Fin 7,
      ((paley7A.product paley7B).filter (fun ab => ab.1 + ab.2 = r)).card =
        (if r = 0 then 0 else 2) := by
  decide

/-- A one-hole local model: both factors have three residues, they omit zero,
    and every nonzero sum occurs. -/
theorem paley7_one_hole :
    ∀ r : Fin 7,
      ((paley7A.product paley7A).filter (fun ab => ab.1 + ab.2 = r)).card =
        (if r = 0 then 0 else if r ∈ paley7A then 1 else 2) := by
  decide

/-- At 13 the one-hole model even has uniform multiplicity on all units. -/
def paley13A : Finset (Fin 13) := {1, 3, 4, 9, 10, 12}
def paley13B : Finset (Fin 13) := {2, 5, 6, 7, 8, 11}

theorem paley13_counts :
    ∀ r : Fin 13,
      ((paley13A.product paley13B).filter (fun ab => ab.1 + ab.2 = r)).card =
        (if r = 0 then 0 else 3) := by
  decide

/-- An unbalanced exact factorization of the uniform unit distribution modulo 7. -/
def tiling7A : Finset (Fin 7) := {1, 2, 3}
def tiling7B : Finset (Fin 7) := {0, 3}

theorem tiling7_counts :
    ∀ r : Fin 7,
      ((tiling7A.product tiling7B).filter (fun ab => ab.1 + ab.2 = r)).card =
        (if r = 0 then 0 else 1) := by
  decide

/-- Two distinct representations create the sides of a symmetric rectangle. -/
theorem representation_rectangle {a a' b b' n : ℕ}
    (h1 : a+b=n) (h2 : a'+b'=n) (hlt : a<a') :
    a'+b=n+(a'-a) ∧ a+b'=n-(a'-a) := by
  omega

/-- Every sufficiently deep cross-sum is coprime to any fixed positive modulus. -/
theorem deep_sum_coprime (A B : Set ℕ) (N m a b : ℕ)
    (hN : ∀ n ≥ N, n ∈ (A+B : Set ℕ) ↔ n.Prime)
    (ha : a ∈ A) (hb : b ∈ B) (haN : N ≤ a) (ham : m < a) (hm : 0 < m) :
    (a+b).Coprime m := by
  have hp : (a+b).Prime := (hN (a+b) (by omega)).mp (Set.add_mem_add ha hb)
  have hnd : ¬ (a+b) ∣ m := Nat.not_dvd_of_pos_of_lt hm (by omega)
  exact hp.coprime_iff_not_dvd.mpr hnd

end Erdos431CRT
