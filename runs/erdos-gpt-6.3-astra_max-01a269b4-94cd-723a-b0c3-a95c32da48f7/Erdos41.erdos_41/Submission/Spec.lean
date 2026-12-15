import FormalConjecturesUtil

/-!
# Erdős Problem 41

*Reference:* [erdosproblems.com/41](https://www.erdosproblems.com/41)
-/

open Filter Set

namespace Erdos41
variable {α : Type} [AddCommMonoid α]

/--
`NtupleCondition A n` says that the sum of `n` elements of `A` determines the summands,
counted with multiplicity and up to permutation.

Multisets allow a summand to occur more than once, while multiset equality identifies precisely the
trivial coincidences obtained by reordering the summands.
-/
def NtupleCondition (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

section
variable {A : Set ℕ}

/-- The positive part of the initial segment of `A`. -/
noncomputable def initial (A : Set ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 r).filter (· ∈ A)

@[simp] lemma mem_initial {x r : ℕ} : x ∈ initial A r ↔ x ∈ A ∧ 1 ≤ x ∧ x ≤ r := by
  classical
  simp [initial, and_comm, and_left_comm]

lemma ncard_initial (A : Set ℕ) (r : ℕ) : (A ∩ Icc 1 r).ncard = (initial A r).card := by
  rw [← ncard_coe_finset]
  congr 1
  ext
  simp

/-- It suffices to rule out a fixed positive lower bound along the perfect cubes. -/
lemma liminf_of_no_lower_bound
    (h : ∀ k : ℕ, 0 < k → ∀ n₀ : ℕ, (∀ n ≥ n₀, n ≤ k * (initial A (n ^ 3)).card) → False) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0 := by
  rw [liminf_eq]
  apply IsGreatest.csSup_eq
  refine ⟨Eventually.of_forall fun N => by positivity, ?_⟩
  intro a ha
  by_contra! hap
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hap
  obtain ⟨b, hb⟩ := eventually_atTop.mp ha
  apply h (k + 1) (by omega) (b + 1)
  intro n hn
  have hu := hb (n ^ 3) (le_trans (by omega : b ≤ n) (Nat.le_self_pow (by decide) n))
  have hc : ((n ^ 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = n := by
    rw [Nat.cast_pow, one_div]
    exact_mod_cast Real.pow_rpow_inv_natCast (Nat.cast_nonneg n) (by decide : (3 : ℕ) ≠ 0)
  change a ≤ ((A ∩ Icc 1 (n ^ 3)).ncard : ℝ) / _ at hu
  rw [hc, ncard_initial] at hu
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < k + 1) hn').mp (hk.trans_le hu)
  rw [one_mul, mul_comm] at hlt
  exact_mod_cast hlt.le

/-- The two positive summands of a noncancelling mixed sum are unique up to exchange,
while the negative summand is uniquely determined. -/
lemma mixed_unique (hA : NtupleCondition A 3) {a b c x y z : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hca : c ≠ a) (hcb : c ≠ b)
    (he : (a : ℤ) + b - c = (x : ℤ) + y - z) :
    c = z ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
  have hm : z ::ₘ a ::ₘ b ::ₘ 0 = c ::ₘ x ::ₘ y ::ₘ 0 := by
    apply hA
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]
      rintro t (rfl | rfl | rfl) <;> assumption
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]
      rintro t (rfl | rfl | rfl) <;> assumption
    · simp
    · simp
    · simp only [Multiset.sum_cons, Multiset.sum_zero]; omega
  have hcz : c = z := by
    have hh : c ∈ z ::ₘ a ::ₘ b ::ₘ (0 : Multiset ℕ) := by rw [hm]; simp
    simpa [hca, hcb] using hh
  refine ⟨hcz, ?_⟩
  subst z
  replace hm := (Multiset.cons_inj_right _).mp hm
  have hax : a = x ∨ a = y := by
    have hh : a ∈ x ::ₘ y ::ₘ (0 : Multiset ℕ) := by rw [← hm]; simp
    simpa using hh
  omega

/-- Packing noncancelling mixed sums in a short interval. -/
lemma pack_mixed (hA : NtupleCondition A 3) (S : Finset (ℕ × ℕ × ℕ)) (l r : ℤ)
    (hS : ∀ a b c : ℕ, (a,b,c) ∈ S → a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ c ≠ a ∧ c ≠ b ∧
      l ≤ (a : ℤ) + b - c ∧ (a : ℤ) + b - c ≤ r) :
    S.card ≤ 2 * (r + 1 - l).toNat := by
  let F (t : ℕ × ℕ × ℕ) : Bool × ℤ :=
    (decide (t.1 ≤ t.2.1), (t.1 : ℤ) + t.2.1 - t.2.2)
  have hi : InjOn F (S : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨a,b,c⟩ hs ⟨x,y,z⟩ hs' he
    obtain ⟨ha, hb, hc, hca, hcb, _⟩ := hS a b c hs
    obtain ⟨hx, hy, hz, _⟩ := hS x y z hs'
    simp only [F, Prod.mk.injEq, decide_eq_decide] at he
    have hu := mixed_unique hA ha hb hc hx hy hz hca hcb he.2
    simp only [Prod.mk.injEq]
    omega
  have ht : MapsTo F (S : Set (ℕ × ℕ × ℕ))
      (↑((Finset.univ : Finset Bool) ×ˢ Finset.Icc l r)) := by
    rintro ⟨a,b,c⟩ hs
    have hu := (hS a b c hs).2.2.2.2.2
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr hu⟩
  simpa [Finset.card_product, Int.card_Icc] using Finset.card_le_card_of_injOn F ht hi


/-- Pairs of large elements which are close together can be counted globally,
by adjoining *any* small element and using the mixed-sum packing bound. -/
lemma pack_close (hA : NtupleCondition A 3) (D : Finset (ℕ × ℕ)) (R : ℕ)
    (hD : ∀ a b : ℕ, (a,b) ∈ D → a ∈ A ∧ b ∈ A ∧ R < b ∧ b < a ∧ a ≤ b + R) :
    (initial A R).card * D.card ≤ 4 * R := by
  have hS := pack_mixed hA (initial A R ×ˢ D) 1 (2 * (R : ℤ))
  rw [Finset.card_product] at hS
  have h : 2 * (2 * (R : ℤ) + 1 - 1).toNat = 4 * R := by omega
  rw [h] at hS
  apply hS
  intro c a b hs
  obtain ⟨hc, hab⟩ := Finset.mem_product.mp hs
  obtain ⟨hc, hc₁, hc₂⟩ := mem_initial.mp hc
  obtain ⟨ha,hb,hb₁,hba,hd⟩ := hD a b hab
  exact ⟨hc, ha, hb, by omega, by omega, by omega, by omega⟩

lemma initial_card_bound (hA : NtupleCondition A 3) (m : ℕ) :
    (initial A (m ^ 3)).card ≤ 4 * m := by
  let X := initial A (m ^ 3)
  let S := (X ×ˢ X ×ˢ X).filter (fun t => t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1)
  have hp := pack_mixed hA S (-(m ^ 3 : ℕ) : ℤ) (2 * (m ^ 3 : ℕ))
  have hs : S.card ≤ 6 * m ^ 3 + 2 := by
    specialize hp (by
      intro a b c habc
      simp only [S, X, Finset.mem_filter, Finset.mem_product, mem_initial] at habc
      rcases habc with ⟨⟨⟨ha, _, ha'⟩, ⟨hb, _, hb'⟩, hc, _, hc'⟩, hca, hcb⟩
      exact ⟨ha, hb, hc, hca, hcb, by omega, by omega⟩)
    omega
  let T := (X ×ˢ X).image (fun t => (t.1, t.2, t.1))
  let U := (X ×ˢ X).image (fun t => (t.1, t.2, t.2))
  have hsub : X ×ˢ X ×ˢ X ⊆ S ∪ T ∪ U := by
    rintro ⟨a,b,c⟩ habc
    obtain ⟨ha, hb, hc⟩ := (by simpa only [Finset.mem_product] using habc :
      a ∈ X ∧ b ∈ X ∧ c ∈ X)
    simp only [Finset.mem_union]
    by_cases hca : c = a
    · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(a,b),
        Finset.mem_product.mpr ⟨ha,hb⟩, by simp [hca]⟩))
    by_cases hcb : c = b
    · exact Or.inr (Finset.mem_image.mpr ⟨(a,b),
        Finset.mem_product.mpr ⟨ha,hb⟩, by simp [hcb]⟩)
    exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨habc,hca,hcb⟩))
  have hb : X.card ^ 3 ≤ 6 * m ^ 3 + 2 + 2 * X.card ^ 2 := by
    have hu : (X ×ˢ X ×ˢ X).card ≤ S.card + (X ×ˢ X).card + (X ×ˢ X).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ U).trans
        (Nat.add_le_add ((Finset.card_union_le S T).trans
          (Nat.add_le_add_left Finset.card_image_le _)) Finset.card_image_le))
    rw [Finset.card_product, Finset.card_product] at hu
    nlinarith
  change X.card ≤ 4 * m
  by_cases hm : m = 0
  · simp [X, initial, hm]
  by_contra! h
  have hx : 4 ≤ X.card := by omega
  have hh := Nat.pow_lt_pow_left h (by decide : (3 : ℕ) ≠ 0)
  nlinarith [Nat.mul_le_mul_right (X.card ^ 2) hx, Nat.one_le_pow 3 m (Nat.pos_of_ne_zero hm)]

end

section

variable {A : Set ℕ} {B : ℕ}

/-- The shell at index `j`, cutting the integers into geometric intervals. -/
def InShell (A : Set ℕ) (B j a : ℕ) : Prop :=
  a ∈ A ∧ B ^ (3 * (j-1)) < a ∧ a ≤ B ^ (3 * j)

/-- In an interval of relative width `B^(-3*l)`, at least 7/8 of a grid of `B^(3*K)`
subintervals have counts bounded below at the indicated scale. -/
def Rich (A : Set ℕ) (B j l K : ℕ) : Prop :=
  let T := B ^ (3*K)
  let D := B ^ (3*(j-l-K))
  ∃ (p : ℕ) (I : Finset ℕ) (F : ℕ → Finset ℕ), I ⊆ Finset.range T ∧
    7*T ≤ 8*I.card ∧ ∀ i ∈ I, B ^ (j-4*l-3*K) ≤ (F i).card ∧
      ∀ x ∈ F i, InShell A B j x ∧ p+i*D ≤ x ∧ x < p+(i+1)*D

/-- Mixed triples on the `j`-th shell with residual `O(B^(3*m))`. -/
noncomputable def hits (A : Set ℕ) (B j m : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  let X := initial A (B ^ (3*j))
  let R := B ^ (3*m)
  exact (X ×ˢ X ×ˢ X).filter (fun t => B ^ (3*(j-1)) < t.2.2 ∧
    t.1 < t.2.2 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ t.1 + t.2.1 + 2*R ∧
    t.1 + t.2.1 ≤ t.2.2 + 2*R)

lemma hits_bound (hA : NtupleCondition A 3) (hB : 2 ≤ B) (m : ℕ) (J : Finset ℕ) :
    ∑ j ∈ J, (hits A B j m).card ≤ 10 * B ^ (3*m) := by
  classical
  have hB' : 0 < B := by omega
  let R := B ^ (3*m)
  have hp := pack_mixed hA (J.biUnion (fun j => hits A B j m)) (-(2*(R:ℤ))) (2*(R:ℤ))
  specialize hp (by
    intro a b c h
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
    simp only [hits, Finset.mem_filter, Finset.mem_product, mem_initial] at hj
    unfold R
    exact ⟨hj.1.1.1, hj.1.2.1.1, hj.1.2.2.1, by omega, by omega, by omega, by omega⟩)
  have hd : (J : Set ℕ).PairwiseDisjoint (fun j => hits A B j m) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t h1 h2
    simp only [hits, Finset.mem_filter, Finset.mem_product, mem_initial] at h1 h2
    rcases lt_or_gt_of_ne hij with h | h
    · have := Nat.pow_le_pow_right hB' (show 3*i ≤ 3*(j-1) by omega)
      omega
    · have := Nat.pow_le_pow_right hB' (show 3*j ≤ 3*(i-1) by omega)
      omega
  rw [Finset.card_biUnion hd] at hp
  have hr : 0 < R := by unfold R; positivity
  change _ ≤ 10 * R
  omega

private lemma count_fibers {ι γ : Type} [DecidableEq γ] (s : Finset ι) (t : Finset γ)
    (f : ι → γ) (d : ℕ) (h : ∀ a ∈ t, d ≤ 2 * (s.filter fun b => f b = a).card) :
    t.card * d ≤ 2 * s.card := by
  calc
    _ = ∑ _ ∈ t, d := by simp
    _ ≤ ∑ a ∈ t, 2 * (s.filter fun b => f b = a).card := Finset.sum_le_sum h
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)

private lemma overlap {T : ℕ} (I : Finset ℕ) (hi : I ⊆ Finset.range T)
    (hd : 7*T ≤ 8*I.card) {t : ℕ} (ht : 4*t ≤ T) :
    T ≤ 2 * (I.filter fun i => i+t ∈ I).card := by
  let U := I.image (fun i => i+t)
  have hu : U.card = I.card := Finset.card_image_of_injective I (fun _ _ h => by omega)
  have hs : I ∪ U ⊆ Finset.range (T+t) := by
    intro i h
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp h with h | h
    · have := Finset.mem_range.mp (hi h)
      omega
    · obtain ⟨i',h',rfl⟩ := Finset.mem_image.mp h
      have := Finset.mem_range.mp (hi h')
      omega
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  have he : I ∩ U ⊆ (I.filter fun i => i+t ∈ I).image (fun i => i+t) := by
    intro i h
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h2
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h1⟩,rfl⟩
  have hb := (Finset.card_le_card he).trans Finset.card_image_le
  have := Finset.card_union_add_card_inter I U
  omega

/-- A pair of occupied grid boxes with index difference `z/D + u`, `1 ≤ u ≤ U`,
produces only small residuals. -/
private lemma residual_box {p z i u D U x y : ℕ} (hD : 0 < D)
    (hu₁ : 1 ≤ u) (hu₂ : u ≤ U)
    (hy₁ : p+i*D ≤ y) (hy₂ : y < p+(i+1)*D)
    (hx₁ : p+(i+(z/D+u))*D ≤ x) (hx₂ : x < p+(i+(z/D+u)+1)*D) :
    y < x ∧ x ≤ y+z+2*(U*D) ∧ y+z ≤ x+2*(U*D) ∧
    (y-p)/D = i ∧ (x-p)/D - (y-p)/D - z/D = u := by
  have hy : (y-p)/D = i := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hx : (x-p)/D = i+(z/D+u) := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h₁ : D ≤ u*D := by simpa using Nat.mul_le_mul_right D hu₁
  have h₂ := Nat.mul_le_mul_right D hu₂
  have h₃ := Nat.mul_div_le z D
  have h₄ := Nat.div_add_mod z D
  have h₅ := Nat.mod_lt z hD
  rw [mul_comm D] at h₃ h₄
  simp only [add_mul, one_mul] at hx₁ hx₂ hy₂
  exact ⟨by omega, by omega, by omega, hy, by omega⟩

private lemma rich_count {j m p T U D M : ℕ} (I H : Finset ℕ) (F : ℕ → Finset ℕ)
    (hi : I ⊆ Finset.range T) (hd : 7*T ≤ 8*I.card)
    (hF : ∀ i ∈ I, M ≤ (F i).card ∧
      ∀ x ∈ F i, InShell A B j x ∧ p+i*D ≤ x ∧ x < p+(i+1)*D)
    (hU : 8*U ≤ T) (hD : 0 < D) (hR : B ^ (3*m) = U*D)
    (hH : ∀ z ∈ H, z ∈ A ∧ 1 ≤ z ∧ z ≤ B ^ (3*(j-1)) ∧ 8*z ≤ T*D) :
    H.card * (U * (T * (M*M))) ≤ 2 * (hits A B j m).card := by
  let S := hits A B j m
  apply count_fibers S H (fun a => a.2.1)
  intro z hz
  obtain ⟨hzA,hz₁,hz₂,hz₃⟩ := hH z hz
  let Z := S.filter fun a => a.2.1 = z
  let offset := fun a : ℕ × ℕ × ℕ => (a.2.2-p)/D - (a.1-p)/D - z/D
  have hc := count_fibers Z (Finset.Icc 1 U) offset (T*(M*M))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  apply hc
  intro u hu
  obtain ⟨hu₁,hu₂⟩ := Finset.mem_Icc.mp hu
  have ht : 4*(z/D+u) ≤ T := by
    have hh : 8*(z/D) ≤ T := by
      apply Nat.le_of_mul_le_mul_right _ hD
      rw [mul_assoc, mul_comm (z/D)]
      exact (Nat.mul_le_mul_left 8 (Nat.mul_div_le z D)).trans hz₃
    omega
  let J := I.filter fun i => i + (z/D+u) ∈ I
  let P := Z.filter fun a => offset a = u
  have hcount := count_fibers P J (fun a => (a.1-p)/D) (2*(M*M))
  have hh : T ≤ 2 * J.card := overlap I hi hd ht
  refine le_trans (b := J.card * (2*(M*M))) ?_ (hcount ?_)
  · nlinarith [Nat.mul_le_mul_right (M*M) hh]
  intro i hij
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_filter.mp hij
  set i' := i + (z/D+u)
  have hi' : i' ∈ I := hi₂
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul (hF i hi₁).1 (hF i' hi').1).trans
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a : ℕ × ℕ => (a.1,z,a.2))
  · rintro ⟨y,x⟩ h
    obtain ⟨hy,hx⟩ := Finset.mem_product.mp h
    obtain ⟨⟨hyA,hy₀,hy₃⟩,hy₁,hy₂⟩ := (hF i hi₁).2 y hy
    obtain ⟨⟨hxA,hx₀,hx₃⟩,hx₁,hx₂⟩ := (hF i' hi').2 x hx
    obtain ⟨hyx,ha,hb,hc,he⟩ := residual_box hD hu₁ hu₂ hy₁ hy₂ hx₁ hx₂
    simp only [Finset.mem_coe, P, Z, S, offset, hits, Finset.mem_filter, Finset.mem_product,
      mem_initial, hR]
    exact ⟨⟨⟨⟨⟨⟨hyA,by omega,hy₃⟩,⟨hzA,hz₁,by omega⟩,hxA,by omega,hx₃⟩,
      hx₀,hyx,by omega,ha,hb⟩,trivial⟩,he⟩,hc⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ h
    simpa using h

private lemma pow8 (hB : 2 ≤ B) (i j : ℕ) (h : i+3 ≤ j) : 8*B^i ≤ B^j := by
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < B) (show 3+i ≤ j by omega))
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB 3)

lemma rich_hits (hB : 2 ≤ B) {c n₀ : ℕ}
    (hLower : ∀ n ≥ n₀, n ≤ c * (initial A (n ^ 3)).card)
    {j l K k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) (hk' : k ≤ K)
    (hj : 4*l+3*K ≤ j) (hn : n₀ ≤ B^(j-l-1)) (hg : Rich A B j l K) :
    B ^ (3*(j-l-k)) ≤ 2*c*B^(6*l+1) * (hits A B j (j-l-k)).card := by
  let D := B ^ (3*(j-l-K))
  let T := B ^ (3*K)
  let U := B ^ (3*(K-k))
  let M := B ^ (j-4*l-3*K)
  let H := initial A ((B^(j-l-1))^3)
  have he : T*D = B ^ (3*(j-l)) := by
    unfold T D
    rw [← pow_add]
    congr 1
    omega
  have hu : 8*U ≤ T := pow8 hB _ _ (by omega)
  have hR : B ^ (3*(j-l-k)) = U*D := by
    unfold U D
    rw [← pow_add]
    congr 1
    omega
  have hB' : 0 < B := by omega
  have hd : 0 < D := by unfold D; positivity
  have hH : ∀ z ∈ H, z ∈ A ∧ 1 ≤ z ∧ z ≤ B ^ (3*(j-1)) ∧ 8*z ≤ T*D := by
    intro z hz
    obtain ⟨ha,hb,hz⟩ := mem_initial.mp hz
    rw [← pow_mul, mul_comm] at hz
    rw [he]
    exact ⟨ha,hb,hz.trans (Nat.pow_le_pow_right hB' (by omega)),
      (Nat.mul_le_mul_left _ hz).trans (pow8 hB _ _ (by omega))⟩
  obtain ⟨p,I,F,hi,hD,hF⟩ := hg
  have hcount := rich_count I H F hi hD hF hu hd hR hH
  have hh : B^(j-l-1) ≤ c*H.card := hLower _ hn
  calc
    _ = B^(6*l+1) * (B^(j-l-1) * (U*(T*(M*M)))) := by
      unfold U T M
      simp only [← pow_add]
      congr 1
      omega
    _ ≤ B^(6*l+1) * ((c*H.card) * (U*(T*(M*M)))) := by gcongr
    _ = B^(6*l+1) * c * (H.card * (U*(T*(M*M)))) := by ring
    _ ≤ B^(6*l+1) * c * (2 * (hits A B j (j-l-k)).card) := by gcongr
    _ = _ := by ring

/-- A rich interval at even one resolution `l` can be tested against many distinct
residual scales. Weighting each by the reciprocal of its length makes their lower
bounds comparable. The parameter `r` controls the required number of scales. -/
def ManyBoxes (A : Set ℕ) (B c n₀ r j : ℕ) : Prop :=
  ∃ l K : ℕ, 1 ≤ l ∧ 2*c*B^(6*l+1)*r ≤ K ∧ 4*l+3*K ≤ j ∧ n₀ ≤ B^(j-l-1) ∧
    Rich A B j l K

lemma rich_weight (hB : 2 ≤ B) {c n₀ : ℕ} (hc : 0 < c)
    (hLower : ∀ n ≥ n₀, n ≤ c * (initial A (n ^ 3)).card)
    {J j r : ℕ} (hjJ : j ≤ J) (hg : ManyBoxes A B c n₀ r j) :
    r * B^(3*J) ≤
      ∑ m ∈ Finset.range (J+1), (hits A B j m).card * B^(3*(J-m)) := by
  obtain ⟨l,K,hl,hK,hj,hn,hg⟩ := hg
  let C := 2*c*B^(6*l+1)
  let P := Finset.Icc (j-l-K) (j-l-1)
  have hs : P ⊆ Finset.range (J+1) := by
    intro m hm
    have := Finset.mem_Icc.mp hm
    exact Finset.mem_range.mpr (by omega)
  have hp : P.card = K := by
    unfold P
    rw [Nat.card_Icc]
    omega
  have hB' : 0 < B := by omega
  have hC : 0 < C := by unfold C; positivity
  apply Nat.le_of_mul_le_mul_left _ hC
  rw [← mul_assoc, Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ P, B^(3*J) := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), hp]
      exact Nat.mul_le_mul_right _ hK
    _ ≤ ∑ m ∈ P, C*((hits A B j m).card * B^(3*(J-m))) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      have ha := rich_hits hB hLower hl (show 1 ≤ j-l-m by omega)
        (show j-l-m ≤ K by omega) hj hn hg
      rw [show j-l-(j-l-m) = m by omega] at ha
      rw [← mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_right (B^(3*(J-m))) ha)
      rw [← pow_add, show 3*m+3*(J-m) = 3*J by omega]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; exact Nat.zero_le _)

/-- Quantitative obstruction to well-distributed shells under an eventual lower bound. -/
lemma few_rich_shells (hA : NtupleCondition A 3) (hB : 2 ≤ B)
    {c n₀ : ℕ} (hc : 0 < c) (hLower : ∀ n ≥ n₀, n ≤ c * (initial A (n ^ 3)).card)
    (J r : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ J ∧ ManyBoxes A B c n₀ r j) :
    S.card * r ≤ (J+1) * 10 := by
  have hB' : 0 < B := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B^(3*J) by positivity)
  rw [mul_assoc, mul_assoc (J+1)]
  calc
    _ = ∑ _ ∈ S, r * B^(3*J) := by simp
    _ ≤ ∑ j ∈ S, ∑ m ∈ Finset.range (J+1),
        (hits A B j m).card * B^(3*(J-m)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact rich_weight hB hc hLower (hS j hj).1 (hS j hj).2
    _ = ∑ m ∈ Finset.range (J+1), ∑ j ∈ S,
        (hits A B j m).card * B^(3*(J-m)) := Finset.sum_comm
    _ ≤ ∑ _ ∈ Finset.range (J+1), 10 * B^(3*J) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm' := Finset.mem_range.mp hm
      rw [← Finset.sum_mul]
      apply (Nat.mul_le_mul_right _ (hits_bound hA hB m S)).trans
      rw [mul_assoc, ← pow_add, show 3*m+3*(J-m) = 3*J by omega]
    _ = _ := by simp

lemma not_eventually_rich (hA : NtupleCondition A 3) (hB : 2 ≤ B)
    {c n₀ : ℕ} (hc : 0 < c) (hLower : ∀ n ≥ n₀, n ≤ c * (initial A (n ^ 3)).card) :
    ¬ ∀ᶠ j in atTop, ManyBoxes A B c n₀ 32 j := by
  intro he
  obtain ⟨a,ha⟩ := eventually_atTop.mp he
  have h := few_rich_shells hA hB hc hLower (2*a) 32 (Finset.Icc a (2*a)) (by
    intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
    exact ⟨h₂, ha j h₁⟩)
  rw [Nat.card_Icc] at h
  omega

end

section
variable {A : Set ℕ}

private lemma root_cube {x : ℝ} (hx : 0 ≤ x) : (x^(1/3 : ℝ))^3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma grid_growth {x y u v P T M L a ε : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ P) (hP : 0 < P) (hT : 0 < T)
    (hM : 0 ≤ M) (ha : 0 < a) (hL : 6 ≤ a * L)
    (he : P = L * T * M) (hc : P^3 = T * (y^3 - x^3))
    (hε : ε = a / (12*T)) (hu : u ≤ (a+ε)*x) (hv : (a-ε)*y ≤ v) : M ≤ v-u := by
  have hxy' : P ≤ 3*T*(y-x) := by
    have hq : y^2 + y*x + x^2 ≤ 3*P^2 := by
      have hxP := hxy.trans hy
      have hy' := hx.trans hxy
      nlinarith [mul_le_mul hy hxP hx hP.le]
    apply le_of_mul_le_mul_right _ (pow_pos hP 2)
    calc
      P * P^2 = T * (y-x) * (y^2+y*x+x^2) := by linarith
      _ ≤ T * (y-x) * (3 * P^2) := by gcongr
      _ = _ := by ring
  have hε' : 0 < ε := hε.symm ▸ (by positivity : 0 < a / (12*T))
  have hmp : 6*T*M ≤ a*P := by
    calc
      _ ≤ a*L*T*M := by gcongr
      _ = a*P := by rw [he]; ring
  have hεa : 12*T*ε = a := by
    rw [hε]
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 6*T by positivity)
  have hs : 6*T*(ε*(x+y)) ≤ a*P := by
    calc
      _ ≤ 6*T*(ε*(P+P)) := by gcongr; exact hxy.trans hy
      _ = (12*T*ε)*P := by ring
      _ = a*P := by rw [hεa]
  have hg : a*(y-x)-ε*(x+y) ≤ v-u := by linarith
  linarith [mul_le_mul_of_nonneg_left hxy' ha.le,
    mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 6*T)]

private lemma regular_grid_count {P D T L M b : ℕ} {a ε : ℝ}
    (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hL : 6 ≤ a * L)
    (he : P = L * T * M) (hc : P^3 = T * D)
    (hε : ε = a / (12*T)) (hb : 0 < b) (hub : b+D ≤ P^3)
    (h : ∀ n ≥ b, a-ε < ((initial A n).card : ℝ) / (n : ℝ)^(1/3 : ℝ) ∧
      ((initial A n).card : ℝ) / (n : ℝ)^(1/3 : ℝ) < a+ε) :
    M ≤ (initial A (b+D) \ initial A b).card := by
  have hin : initial A b ⊆ initial A (b+D) := by
    intro x hx
    exact mem_initial.mpr ⟨(mem_initial.mp hx).1, (mem_initial.mp hx).2.1,
      (mem_initial.mp hx).2.2.trans (Nat.le_add_right ..)⟩
  rw [Finset.card_sdiff_of_subset hin, le_tsub_iff_left (Finset.card_le_card hin)]
  let x := (b : ℝ)^(1/3 : ℝ)
  let y := ((b+D : ℕ) : ℝ)^(1/3 : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hx' : x^3 = b := root_cube (by positivity)
  have hy' : y^3 = (b+D : ℕ) := root_cube (by positivity)
  have hxy : x ≤ y := by
    apply (pow_le_pow_iff_left₀ hx.le hy.le (by decide : 3 ≠ (0:ℕ))).mp
    rw [hx', hy']
    exact_mod_cast Nat.le_add_right b D
  have hyP : y ≤ (P : ℝ) := by
    apply (pow_le_pow_iff_left₀ hy.le (Nat.cast_nonneg P) (by decide : 3 ≠ (0:ℕ))).mp
    rw [hy']
    exact_mod_cast hub
  have hcd : (P : ℝ)^3 = (T : ℝ) * (y^3-x^3) := by
    rw [hx', hy', Nat.cast_add, add_sub_cancel_left]
    exact_mod_cast hc
  have h' := grid_growth hx.le hxy hyP (by positivity) (by positivity)
    (Nat.cast_nonneg M) ha hL (by exact_mod_cast he) hcd hε
    (le_of_lt ((div_lt_iff₀ hx).mp (h b le_rfl).2))
    (le_of_lt ((lt_div_iff₀ hy).mp (h (b+D) (Nat.le_add_right ..)).1))
  exact_mod_cast le_sub_iff_add_le'.mp h'

private lemma regular_rich {a : ℝ} (ha : 0 < a)
    (hA : Tendsto (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) atTop (nhds a))
    (l : ℕ) (hl : 1 ≤ l) (hL : 6 ≤ a * ((2^l : ℕ) : ℝ)) (K : ℕ) :
    ∀ᶠ j in atTop, Rich A 2 j l K := by
  let T := 2^(3*(l+K))
  let ε : ℝ := a/(12*T)
  have hε : 0 < ε := by unfold ε T; positivity
  have hh : ∀ᶠ n in atTop, a-ε < ((initial A n).card : ℝ) / (n : ℝ)^(1/3 : ℝ) ∧
      ((initial A n).card : ℝ) / (n : ℝ)^(1/3 : ℝ) < a+ε := by
    simp_rw [← ncard_initial]
    exact ((tendsto_order.mp hA).1 _ (by linarith : a-ε < a)).and
      ((tendsto_order.mp hA).2 _ (by linarith : a < a+ε))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop (b₀+4*l+3*K+1)] with j hj
  let p := 2^(3*(j-1))
  let D := 2^(3*(j-l-K))
  let M := 2^(j-4*l-3*K)
  let t := 2^(3*K)
  let P := 2^j
  have hp : b₀ < p := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := 3*(j-1)))
  have hpow : P^3 = 2^(3*j) := by
    unfold P
    rw [← Nat.pow_mul, mul_comm]
  have htD : t * D ≤ p := by
    unfold t D p
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpp : p+p ≤ P^3 := by
    rw [hpow, ← two_mul, mul_comm, show p*2 = 2^(3*(j-1)+1) by rfl]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : P = 2^l*T*M := by
    unfold P T M
    simp only [← pow_add]
    congr 1
    omega
  have hc : P^3 = T*D := by
    rw [hpow]
    unfold T D
    rw [← pow_add]
    congr 1
    omega
  let F (i : ℕ) := initial A (p+i*D+D) \ initial A (p+i*D)
  refine ⟨p+1, Finset.range t, F, Finset.Subset.refl _, ?_, ?_⟩
  · rw [Finset.card_range]
    exact Nat.mul_le_mul_right _ (by decide)
  · intro i hi
    have hi' := Nat.mul_le_mul_right D (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    rw [Nat.succ_mul] at hi'
    have hub : p+i*D+D ≤ P^3 := by omega
    refine ⟨regular_grid_count (by unfold P; positivity) (by unfold T; positivity)
      ha hL he hc (show ε = _ from rfl) (by omega) hub (fun n hn => hb₀ n (by omega)), ?_⟩
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    obtain ⟨hxA,hx₁,hx₂⟩ := mem_initial.mp hx'.1
    have hlo : p+i*D < x := lt_of_not_ge fun h => hx'.2 (mem_initial.mpr ⟨hxA,hx₁,h⟩)
    have hs : p < x := by omega
    have he' : x ≤ 2^(3*j) := hx₂.trans (hub.trans hpow.le)
    change InShell A 2 j x ∧ p+1+i*D ≤ x ∧ x < p+1+(i+1)*D
    rw [Nat.succ_mul i D]
    exact ⟨⟨hxA,hs,he'⟩,by omega,by omega⟩

/-- The regular-growth case: if the normalized counting function has a limit,
that limit can only be zero. -/
lemma limit_eq_zero (hA : NtupleCondition A 3) {a : ℝ}
    (ht : Tendsto (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) atTop (nhds a)) :
    a = 0 := by
  have hnn : 0 ≤ a := ge_of_tendsto ht (Eventually.of_forall fun _ => by positivity)
  by_contra h
  have ha := hnn.lt_of_ne (Ne.symm h)
  obtain ⟨l,hl⟩ := exists_nat_gt (6/a)
  have hl' : 0 < l := by
    have : 0 < (l : ℝ) := lt_trans (by positivity) hl
    exact_mod_cast this
  have hL : 6 ≤ a * ((2^l : ℕ) : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ ha]
    exact hl.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le)
  suffices Filter.atTop.liminf
      (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0 from h (ht.liminf_eq.symm.trans this)
  apply liminf_of_no_lower_bound
  intro c hc n₀ hLo
  let K := 2*c*2^(6*l+1)*32
  apply not_eventually_rich hA (by decide : 2 ≤ 2) hc hLo
  filter_upwards [regular_rich ha ht l hl' hL K, eventually_ge_atTop (n₀+4*l+3*K+1)]
    with j hr hj
  exact ⟨l,K,hl',le_rfl,by omega,
    le_trans (by omega) (Nat.lt_two_pow_self (n := j-l-1)).le,hr⟩

end

section
variable {A : Set ℕ} {B : ℕ}

/-- The portion of a shell in the interval `[p,p+D)`. -/
noncomputable def slice (A : Set ℕ) (B j D p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico p (p+D)).filter (InShell A B j)

@[simp] lemma mem_slice {j D p x : ℕ} :
    x ∈ slice A B j D p ↔ InShell A B j x ∧ p ≤ x ∧ x < p+D := by
  classical
  simp only [slice, Finset.mem_filter, Finset.mem_Ico]
  exact and_comm

/-- The whole shell. -/
noncomputable def shell (A : Set ℕ) (B j : ℕ) : Finset ℕ :=
  initial A (B^(3*j)) \ initial A (B^(3*(j-1)))

@[simp] lemma mem_shell {j x : ℕ} : x ∈ shell A B j ↔ InShell A B j x := by
  simp only [shell, Finset.mem_sdiff, mem_initial, InShell]
  grind

/-- The part of the shell covered by boxes of length `D` with left endpoints in `P`. -/
noncomputable def cover (A : Set ℕ) (B j D : ℕ) (P : Finset ℕ) : Finset ℕ :=
  P.biUnion (slice A B j D)

private lemma subbox {p D T x : ℕ} (hD : 0 < D) (hx : p ≤ x) (hx' : x < p+T*D) :
    ∃ i ∈ Finset.range T, p+i*D ≤ x ∧ x < p+i*D+D := by
  have h : x-p < T*D := by omega
  have hd := Nat.div_mul_le_self (x-p) D
  have ht := Nat.lt_mul_div_succ (x-p) hD
  rw [mul_comm, Nat.succ_mul] at ht
  exact ⟨(x-p)/D, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).mpr h), by omega, by omega⟩

private lemma prune_boxes {j l K : ℕ} (hB : 2 ≤ B) (hj : 4*l+3*K ≤ j)
    (hn : ¬Rich A B j l K) (P : Finset ℕ) (hp : P.card ≤ B^(3*l)) :
    ∃ Q : Finset ℕ, 8*Q.card ≤ 7*(P.card * B^(3*K)) ∧
      (cover A B j (B^(3*(j-l))) P).card ≤
        (cover A B j (B^(3*(j-(l+K)))) Q).card + B^(j-l) := by
  let T := B^(3*K)
  let D := B^(3*(j-l-K))
  let M := B^(j-4*l-3*K)
  have hb : 0 < B := by omega
  have hd : 0 < D := by unfold D; positivity
  have ht : B^(3*(j-l)) = T*D := by
    unfold T D
    rw [← pow_add]
    congr 1
    omega
  let I (p : ℕ) := (Finset.range T).filter (fun i => M ≤ (slice A B j D (p+i*D)).card)
  have hi (p : ℕ) : 8*(I p).card ≤ 7*T := by
    by_contra! h
    apply hn
    refine ⟨p,I p,(fun i => slice A B j D (p+i*D)), Finset.filter_subset _ _, h.le, ?_⟩
    intro i hi
    refine ⟨(Finset.mem_filter.mp hi).2, ?_⟩
    intro x hx
    rw [Nat.succ_mul i D, ← add_assoc]
    exact mem_slice.mp hx
  let Q := P.biUnion fun p => (I p).image (fun i => p+i*D)
  let small (p : ℕ) := ((Finset.range T) \ I p).biUnion (fun i => slice A B j D (p+i*D))
  have hq : 8*Q.card ≤ 7*(P.card*T) := by
    calc
      _ ≤ 8 * ∑ p ∈ P, ((I p).image (fun i => p+i*D)).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ P, 7*T := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ =>
          (Nat.mul_le_mul_left 8 Finset.card_image_le).trans (hi p)
      _ = _ := by simp; ring
  have he : (P.biUnion small).card ≤ B^(j-l) := by
    calc
      _ ≤ ∑ p ∈ P, (small p).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ P, T*M := by
        apply Finset.sum_le_sum
        intro p _
        let S := Finset.range T \ I p
        calc
          _ ≤ ∑ i ∈ S, (slice A B j D (p+i*D)).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ S, M := by
            apply Finset.sum_le_sum
            intro i hi
            obtain ⟨hit, hin⟩ := Finset.mem_sdiff.mp hi
            exact le_of_not_ge fun h => hin (Finset.mem_filter.mpr ⟨hit,h⟩)
          _ ≤ T*M := by
            have hs : S.card ≤ T := by
              simpa using Finset.card_le_card (Finset.sdiff_subset (s := Finset.range T) (t := I p))
            rw [Finset.sum_const_nat (fun _ _ => rfl)]
            exact Nat.mul_le_mul_right M hs
      _ ≤ B^(3*l)*(T*M) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl)]
        exact Nat.mul_le_mul_right _ hp
      _ = B^(j-l) := by
        unfold T M
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  rw [show j-(l+K) = j-l-K by omega]
  refine ⟨Q,hq,?_⟩
  have hsub : cover A B j (B^(3*(j-l))) P ⊆ cover A B j D Q ∪ P.biUnion small := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hx
    rw [mem_slice, ht] at hx
    obtain ⟨i,hit,hx₁,hx₂⟩ := subbox hd hx.2.1 hx.2.2
    have hxi : x ∈ slice A B j D (p+i*D) := mem_slice.mpr ⟨hx.1,hx₁,hx₂⟩
    rw [Finset.mem_union]
    by_cases hpi : i ∈ I p
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨p+i*D, Finset.mem_biUnion.mpr
        ⟨p,hp,Finset.mem_image.mpr ⟨i,hpi,rfl⟩⟩,hxi⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨p,hp,
        Finset.mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hit,hpi⟩,hxi⟩⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left he _))

private lemma thin_cover (hB : 2 ≤ B) (c n₀ r : ℕ) {l₀ : ℕ} (hl₀ : 1 ≤ l₀) (m : ℕ) :
    ∃ l ≥ l₀, ∀ᶠ j in atTop, ¬ManyBoxes A B c n₀ r j →
      ∃ P : Finset ℕ, 8^m * P.card ≤ 7^m * B^(3*l) ∧
        (shell A B j).card ≤ (cover A B j (B^(3*(j-l))) P).card + m*B^(j-l₀) := by
  have hb : 0 < B := by omega
  induction m with
  | zero =>
    refine ⟨l₀,le_rfl,?_⟩
    filter_upwards [eventually_ge_atTop l₀] with j hj
    intro _
    let D := B^(3*(j-l₀))
    let T := B^(3*l₀)
    have hD : 0 < D := by unfold D; positivity
    have he : B^(3*j) = T*D := by
      unfold T D
      rw [← pow_add]
      congr 1
      omega
    let P := (Finset.range T).image (fun i => 1+i*D)
    have hp : P.card ≤ T := Finset.card_image_le.trans (Finset.card_range T).le
    simp only [pow_zero, one_mul, zero_mul, add_zero]
    refine ⟨P,hp,Finset.card_le_card ?_⟩
    intro x hx
    have hs := mem_shell.mp hx
    have hu := hs.2.1
    have hv := hs.2.2
    rw [he] at hv
    obtain ⟨i,hi,hx₁,hx₂⟩ := subbox (p:=1) (x:=x) (T:=T) hD (by omega) (by omega)
    exact Finset.mem_biUnion.mpr ⟨1+i*D,Finset.mem_image.mpr ⟨i,hi,rfl⟩,
      mem_slice.mpr ⟨hs,hx₁,hx₂⟩⟩
  | succ m ih =>
    obtain ⟨l,hl,ih⟩ := ih
    let K := 2*c*B^(6*l+1)*r
    refine ⟨l+K,by omega,?_⟩
    filter_upwards [ih, eventually_ge_atTop (n₀+4*l+3*K+1)] with j hj hj'
    intro hn
    obtain ⟨P,hp,hc⟩ := hj hn
    have hp' : P.card ≤ B^(3*l) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^m by positivity)
      exact hp.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    have hr : ¬Rich A B j l K := by
      intro hh
      have hu : n₀ ≤ B^(j-l-1) := by
        calc
          _ ≤ j-l-1 := by omega
          _ ≤ 2^(j-l-1) := Nat.lt_two_pow_self.le
          _ ≤ _ := Nat.pow_le_pow_left hB _
      exact hn ⟨l,K,by omega,le_rfl,by omega,hu,hh⟩
    obtain ⟨Q,hQ,hq⟩ := prune_boxes hB (by omega) hr P hp'
    refine ⟨Q,?_,?_⟩
    · calc
        8^(m+1)*Q.card = 8^m * (8*Q.card) := by rw [pow_succ, mul_assoc]
        _ ≤ 8^m * (7*(P.card * B^(3*K))) := Nat.mul_le_mul_left _ hQ
        _ = (8^m * P.card) * (7 * B^(3*K)) := by ring
        _ ≤ (7^m * B^(3*l)) * (7 * B^(3*K)) := Nat.mul_le_mul_right _ hp
        _ = 7^(m+1) * B^(3*(l+K)) := by rw [pow_succ, mul_add, pow_add B]; ring
    · have huw := Nat.pow_le_pow_right hb (show j-l ≤ j-l₀ by omega)
      rw [Nat.succ_mul m]
      omega

private lemma ratio_pow (m : ℕ) : (m+7)*7^m ≤ 7*8^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ ((m+7)*7^m)*8 := by linarith [Nat.zero_le (m * 7^m)]
      _ ≤ (7*8^m)*8 := Nat.mul_le_mul_right 8 ih
      _ = _ := by ring

/-- At resolution `l`, the shell outside a collection of `1/k` of the available
boxes has size at most `B^j/k`. The two `k`-inequalities avoid division and rounding. -/
def Concentrated (A : Set ℕ) (B j l k : ℕ) : Prop :=
  ∃ P : Finset ℕ, k * P.card ≤ B^(3*l) ∧
    k * (shell A B j).card ≤ k * (cover A B j (B^(3*(j-l))) P).card + B^j

/-- The depth of the final grid may be large, but is fixed independently of `j`.
Each successive pruning step deletes an eighth of the boxes in each parent while
losing at most `B^(j-l)` points across all parents. -/
lemma concentration_or_many (hB : 2 ≤ B) (c n₀ r k : ℕ) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ᶠ j in atTop,
      ¬ManyBoxes A B c n₀ r j → Concentrated A B j l k := by
  let m := 7*k
  let l₀ := k*m+1
  have hl₀ : 1 ≤ l₀ := by unfold l₀; omega
  have hm : k * 7^m ≤ 8^m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 7 by decide)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 7*k ≤ m+7 by unfold m; omega)).trans (ratio_pow m)
  have he : k*m ≤ B^l₀ := by
    exact le_trans (by unfold l₀; omega : k*m ≤ l₀)
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hB _))
  obtain ⟨l,hl,ht⟩ := thin_cover (A:=A) hB c n₀ r hl₀ m
  refine ⟨l,hl₀.trans hl,?_⟩
  filter_upwards [ht, eventually_ge_atTop l₀] with j hj hj₀
  intro hn
  obtain ⟨P,hp,hc⟩ := hj hn
  refine ⟨P,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 7^m by positivity)
    rw [← mul_assoc, mul_comm (7^m)]
    exact (Nat.mul_le_mul_right _ hm).trans hp
  · refine (Nat.mul_le_mul_left k hc).trans ?_
    rw [mul_add, ← mul_assoc k m]
    apply Nat.add_le_add_left
    apply le_trans (Nat.mul_le_mul_right _ he)
    rw [← pow_add, Nat.add_sub_of_le hj₀]

lemma shell_lower_bound (hA : NtupleCondition A 3) {c n₀ j : ℕ}
    (hB : 8*c ≤ B)
    (hLower : ∀ n ≥ n₀, n ≤ c * (initial A (n ^ 3)).card)
    (hj : 1 ≤ j) (hn : n₀ ≤ B^j) :
    B^j ≤ 2*c*(shell A B j).card := by
  have h := hLower _ hn
  have hl := initial_card_bound hA (B^(j-1))
  rw [← pow_mul, mul_comm j 3] at h
  rw [← pow_mul, mul_comm (j-1) 3] at hl
  have hsub : initial A (B^(3*j)) ⊆ shell A B j ∪ initial A (B^(3*(j-1))) := by
    intro x hx
    simp only [shell, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hc' := Nat.mul_le_mul_left c
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  have he : 2*c*(initial A (B^(3*(j-1)))).card ≤ B^j := by
    calc
      _ ≤ 2*c*(4*B^(j-1)) := Nat.mul_le_mul_left _ hl
      _ = 8*c*B^(j-1) := by ring
      _ ≤ B * B^(j-1) := Nat.mul_le_mul_right _ hB
      _ = B^j := by rw [← pow_succ', Nat.sub_add_cancel hj]
  nlinarith

/-- A consequence that does not involve any distribution assumption: if the cubic
lower bound holds then arbitrarily large shells with at least the expected order
of magnitude of points are concentrated on an arbitrarily small fraction of a
*fixed* grid (with the depth depending on the desired fraction). -/
lemma frequent_concentration (hA : NtupleCondition A 3) {c n₀ : ℕ}
    (hB : 8*c ≤ B) (hc : 0 < c)
    (hLower : ∀ n ≥ n₀, n ≤ c * (initial A (n ^ 3)).card) (k : ℕ) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ᶠ j in atTop,
      B^j ≤ 2*c*(shell A B j).card ∧ Concentrated A B j l k := by
  have hb : 2 ≤ B := by omega
  obtain ⟨l,hl,ht⟩ := concentration_or_many (A:=A) hb c n₀ 32 k
  refine ⟨l,hl,?_⟩
  have hh := Filter.not_eventually.mp (not_eventually_rich hA hb hc hLower)
  refine ((hh.and_eventually ht).and_eventually (eventually_ge_atTop (n₀+1))).mono ?_
  rintro j ⟨⟨hn,hj⟩,hj₀⟩
  refine ⟨shell_lower_bound hA hB hLower (by omega) ?_, hj hn⟩
  exact le_trans (by omega : n₀ ≤ j) (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _))

end

section

/-- Points with labels in `P`, where `F i` lists the offsets at label `i`.
In a sum, the first coordinates record the *multiset* of labels. -/
def labelled (P : Finset ℕ) (F : ℕ → Finset ℕ) : Set (Multiset ℕ × ℕ) :=
  {z | ∃ i ∈ P, ∃ x ∈ F i, z = ({i}, x)}

/-- A purely finite estimate that would suffice. The constant is absolute, but
the threshold on the common size may depend on the number of labels. -/
def LabelEstimate (C : ℕ) : Prop :=
  ∀ t : ℕ, ∃ m₀ : ℕ, ∀ (P : Finset ℕ) (F : ℕ → Finset ℕ) (D m : ℕ),
    P.card ≤ t → m₀ ≤ m → (∀ i ∈ P, m ≤ (F i).card ∧ ∀ x ∈ F i, x < D) →
    NtupleCondition (labelled P F) 3 → P.card ^ 2 * m ^ 3 ≤ C * D

private def readLabel : Multiset ℕ × ℕ →+ ℕ where
  toFun z := z.1.sum + z.2
  map_zero' := by simp
  map_add' a b := by simp [Multiset.sum_add]; omega

private lemma lift_label {A : Set ℕ} (hA : NtupleCondition A 3)
    (S : Set (Multiset ℕ × ℕ)) (f : ℕ → Multiset ℕ × ℕ)
    (hf : ∀ z ∈ S, readLabel z ∈ A ∧ f (readLabel z) = z) : NtupleCondition S 3 := by
  have hp (I : Multiset (Multiset ℕ × ℕ)) (hi : ∀ z ∈ I, z ∈ S) :
      (∀ x ∈ I.map readLabel, x ∈ A) ∧ (I.map readLabel).map f = I := by
    constructor
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
      exact (hf z (hi z hz)).1
    · rw [Multiset.map_map]
      refine Eq.trans (Multiset.map_congr (f := f ∘ readLabel) (g := id) rfl ?_)
        (Multiset.map_id I)
      exact fun z hz => (hf z (hi z hz)).2
  intro I J hI hJ h₁ h₂ he
  obtain ⟨hI', hi⟩ := hp I hI
  obtain ⟨hJ', hj⟩ := hp J hJ
  have hu := hA _ _ hI' hJ' (by simpa) (by simpa) (by
    rw [← map_multiset_sum, ← map_multiset_sum, he])
  rw [hu, hj] at hi
  exact hi.symm

/-- Summation of the equal-size bound by removing a smallest part.
No factor depending on the number of parts is lost. -/
private lemma sum_weak {P : Finset ℕ} (g : ℕ → ℕ) (K : ℕ)
    (h : ∀ Q ⊆ P, ∀ u : ℕ, (∀ i ∈ Q, u ≤ g i) → Q.card ^ 2 * u ^ 3 ≤ K) :
    (∑ i ∈ P, g i) ^ 3 ≤ 27 * K * P.card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    obtain hem | hne := P.eq_empty_or_nonempty
    · simp [hem]
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image P g hne
    let S := ∑ a ∈ P, g a
    let T := ∑ a ∈ P.erase i, g a
    have hT : g i + T = S := Finset.add_sum_erase _ _ hi
    have hc : (P.erase i).card + 1 = P.card := by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr hne
      omega
    have hb := h P (Finset.Subset.refl _) (g i) hmin
    have hrec : T ^ 3 ≤ 27 * K * (P.erase i).card := ih _ (Finset.erase_ssubset hi)
      (fun Q hQ => h Q (hQ.trans (Finset.erase_subset _ _)))
    have hpc : 1 ≤ P.card := Finset.card_pos.mpr hne
    by_cases hsmall : P.card = 1
    · rw [hsmall] at hb hc
      have hzero : P.erase i = ∅ := Finset.card_eq_zero.mp (by omega)
      have ht : T = 0 := by simp [T,hzero]
      change S ^ 3 ≤ _
      rw [hsmall, ← hT, ht]
      simp at hb ⊢
      omega
    change S ^ 3 ≤ _
    by_contra! hn
    have haux : 3 * g i * P.card < S := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
      calc
        _ = 27 * (P.card ^ 2 * g i ^ 3) * P.card := by ring
        _ ≤ 27 * K * P.card := by gcongr
        _ < _ := hn
    have hS : S ^ 3 ≤ T ^ 3 + 3 * g i * S ^ 2 := by
      rw [← hT]
      nlinarith [Nat.zero_le (g i ^ 3), Nat.zero_le (g i ^ 2 * T)]
    have hp : 0 < (P.erase i).card := by omega
    have hleft := Nat.mul_le_mul_right P.card hS
    have hright := Nat.mul_le_mul_right P.card hrec
    have hlast := Nat.mul_le_mul_right (S ^ 2) haux.le
    have hlt := Nat.mul_lt_mul_of_pos_right hn hp
    rw [← hc] at hleft hright hlast hlt
    linarith

private lemma from_label_bound {C t m₀ : ℕ}
    (h : ∀ (P : Finset ℕ) (F : ℕ → Finset ℕ) (D m : ℕ),
      P.card ≤ t → m₀ ≤ m → (∀ i ∈ P, m ≤ (F i).card ∧ ∀ x ∈ F i, x < D) →
      NtupleCondition (labelled P F) 3 → P.card ^ 2 * m ^ 3 ≤ C * D)
    {P : Finset ℕ} {F : ℕ → Finset ℕ} {D : ℕ} (hp : P.card ≤ t)
    (hf : ∀ i ∈ P, ∀ x ∈ F i, x < D) (ht : NtupleCondition (labelled P F) 3) :
    ∃ S : ℕ, (∑ i ∈ P, (F i).card) ≤ S + P.card * m₀ ∧
      S ^ 3 ≤ 27 * (C * D) * P.card := by
  let g (i : ℕ) := (F i).card - m₀
  refine ⟨∑ i ∈ P, g i, ?_, sum_weak g (C * D) ?_⟩
  · calc
      _ ≤ ∑ i ∈ P, (g i + m₀) := Finset.sum_le_sum fun i _ => by unfold g; omega
      _ = _ := by simp [Finset.sum_add_distrib]
  · intro Q hq u hu
    by_cases hzero : u = 0
    · simp [hzero]
    apply le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_add_right u m₀) 3))
    apply h Q F D _ ((Finset.card_le_card hq).trans hp) (Nat.le_add_left _ _)
    · refine fun i hi => ⟨?_, hf i (hq hi)⟩
      have := hu i hi
      unfold g at this
      omega
    · have hs : labelled Q F ⊆ labelled P F := by
        rintro z ⟨i,hi,w⟩
        exact ⟨i,hq hi,w⟩
      intro I J hI hJ
      exact ht I J (fun z hz => hs (hI z hz)) (fun z hz => hs (hJ z hz))

private lemma assign_labels {A : Set ℕ} (hA : NtupleCondition A 3)
    (B j D : ℕ) (P : Finset ℕ) :
    ∃ F : ℕ → Finset ℕ, (cover A B j D P).card ≤ ∑ p ∈ P, (F p).card ∧
      (∀ p ∈ P, ∀ x ∈ F p, x < D) ∧ NtupleCondition (labelled P F) 3 := by
  classical
  let V := cover A B j D P
  have hc (x : ℕ) (hx : x ∈ V) : ∃ p ∈ P, x ∈ slice A B j D p :=
    Finset.mem_biUnion.mp hx
  choose! a ha using hc
  let U (p : ℕ) := V.filter (fun x => a x = p)
  let F (p : ℕ) := (U p).image (fun x => x-p)
  have hm (p x : ℕ) (hx : x ∈ U p) : x ∈ A ∧ p ≤ x ∧ x < p+D ∧ a x = p := by
    obtain ⟨hx,hxp⟩ := Finset.mem_filter.mp hx
    have hs := (ha x hx).2
    rw [hxp] at hs
    obtain ⟨hs,h₁,h₂⟩ := mem_slice.mp hs
    exact ⟨hs.1,h₁,h₂,hxp⟩
  refine ⟨F,?_,?_,?_⟩
  · have hv : V.filter (fun i => a i ∈ P) = V :=
      Finset.filter_true_of_mem fun i hi => (ha i hi).1
    calc
      V.card = ∑ p ∈ P, (U p).card := by
        simp only [U, Finset.sum_card_fiberwise_eq_card_filter, hv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p _
        apply Finset.card_le_card_of_injOn (fun x => x-p)
        · exact fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩
        · intro x hx y hy he
          have := (hm p x hx).2.1
          have := (hm p y hy).2.1
          dsimp at he
          omega
  · intro p _ y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_,_,_,_⟩ := hm p x hx
    omega
  · apply lift_label hA _ (fun x => ({a x},x - a x))
    rintro z ⟨p,_,y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxA,hp,_,he⟩ := hm p x hx
    change p + (x-p) ∈ A ∧ ({a (p+(x-p))},p+(x-p) - a (p+(x-p))) = _
    simp [Nat.add_sub_of_le hp,he,hxA]

private lemma large_core {s c k u v m : ℕ} (hc : 8*c ≤ k) (hk : 0 < k)
    (hs : s ≤ 2*c*u) (hu : k*u ≤ k*v + s) (hv : v ≤ m + s/(8*c)) : s ≤ 4*c*m := by
  by_cases hc0 : c = 0
  · simp [hc0] at hs ⊢
    exact hs
  have hu' : 8*c*u ≤ 8*c*v + s := by
    apply Nat.le_of_mul_le_mul_left _ hk
    linarith [Nat.mul_le_mul_left (8*c) hu, Nat.mul_le_mul_right s hc]
  linarith [Nat.mul_le_mul_left (8*c) hv,Nat.mul_div_le s (8*c)]

/-- The labelled finite estimate rules out concentration of the shells allowed
by the triple-packing bound. No uniformity of its threshold in `t` is needed. -/
lemma liminf_of_label_estimate {C : ℕ} (h : LabelEstimate C) {A : Set ℕ}
    (hA : NtupleCondition A 3) : Filter.atTop.liminf
      (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0 := by
  apply liminf_of_no_lower_bound
  intro c hc n₀ hLower
  let B := 8*c
  let k := (4*c)^3 * 27 * C + B
  have hB : 8*c ≤ B := le_rfl
  have hB' : 2 ≤ B := by omega
  have hk : 0 < k := by unfold k; omega
  have hk' : 8*c ≤ k := by unfold k; omega
  obtain ⟨l,_,hfreq⟩ := frequent_concentration hA hB hc hLower k
  obtain ⟨m₀,hm⟩ := h (B^(3*l))
  obtain ⟨j,⟨hj,P,hP,hcov⟩,hj'⟩ :=
    (hfreq.and_eventually (eventually_ge_atTop (8*c*(B^(3*l)*m₀)+l))).exists
  have hP' : P.card ≤ B^(3*l) := by
    exact le_trans (by simpa using Nat.mul_le_mul_right P.card hk) hP
  let D := B^(3*(j-l))
  obtain ⟨F,hF,hFD,hFt⟩ := assign_labels hA B j D P
  obtain ⟨S,hS,hS'⟩ := from_label_bound hm hP' hFD hFt
  have hsize : P.card * m₀ ≤ B^j / (8*c) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 8*c), mul_comm]
    calc
      _ ≤ 8*c*(B^(3*l)*m₀) := by gcongr
      _ ≤ j := by omega
      _ ≤ B^j := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hB' _)
  have hr := large_core hk' hk hj hcov
    (hF.trans (hS.trans (Nat.add_le_add_left hsize S)))
  have hpos : 0 < (B^j)^3 := by positivity
  have hd : B^(3*l) * D = (B^j)^3 := by
    unfold D
    rw [← pow_add, ← mul_add, Nat.add_sub_of_le (by omega : l ≤ j), ← pow_mul, mul_comm]
  have hb : k * (B^j)^3 ≤ (4*c)^3 * 27 * C * (B^j)^3 := by
    calc
      _ ≤ k * (4*c*S)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 3)
      _ = k * ((4*c)^3 * S^3) := by rw [mul_pow]
      _ ≤ k * ((4*c)^3 * (27 * (C * D) * P.card)) := by gcongr
      _ = (4*c)^3 * 27 * C * (k * P.card * D) := by ring
      _ ≤ (4*c)^3 * 27 * C * (B^(3*l) * D) := by gcongr
      _ = _ := by rw [hd]
  have := Nat.le_of_mul_le_mul_right hb hpos
  unfold k at this
  omega

end


section

variable {A : Set ℕ}

/-- The positive gap starting at `x`. -/
def GapAt (A : Set ℕ) (x d : ℕ) : Prop :=
  0 < d ∧ x ∈ A ∧ x+d ∈ A ∧ ∀ y ∈ A, x < y → x+d ≤ y

/-- Positive gaps between successive elements, retaining only gaps with
both endpoints in `[L,U]` and length at most `R`. -/
noncomputable def gaps (A : Set ℕ) (L U R : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 R).filter (fun d => ∃ x, L ≤ x ∧ x+d ≤ U ∧ GapAt A x d)

@[simp] lemma mem_gaps {L U R d : ℕ} : d ∈ gaps A L U R ↔
    1 ≤ d ∧ d ≤ R ∧ ∃ x, L ≤ x ∧ x+d ≤ U ∧ GapAt A x d := by
  classical
  simp only [gaps, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma gap_of_close {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
    ∃ d, x+d ≤ y ∧ GapAt A x d := by
  classical
  have he : ∃ z, z ∈ A ∧ x < z := ⟨y,hy,hxy⟩
  have hm := Nat.find_spec he
  refine ⟨Nat.find he - x, ?_, ?_, hx, ?_, ?_⟩
  · have := Nat.find_min' he (show y ∈ A ∧ x < y from ⟨hy,hxy⟩)
    omega
  · omega
  · rw [Nat.add_sub_of_le hm.2.le]
    exact hm.1
  · intro z hz hxz
    rw [Nat.add_sub_of_le hm.2.le]
    exact Nat.find_min' he (show z ∈ A ∧ x < z from ⟨hz,hxz⟩)

private lemma gap_at_unique (hA : NtupleCondition A 3) {x y d : ℕ}
    (hx : GapAt A x d) (hy : GapAt A y d) : x = y := by
  exact (mixed_unique hA hx.2.2.1 hx.2.2.1 hx.2.1 hy.2.2.1 hx.2.2.1 hy.2.1
    (by have := hx.1; omega) (by have := hx.1; omega) (by omega)).1

/-- Inside the boxes, split the points according to whether or not the
next point is close. Short gaps cannot be repeated; the remaining points
are spaced at least `R+1` apart within each box. -/
private lemma gaps_in_cover (hA : NtupleCondition A 3) (B j D L R : ℕ)
    (hL : L ≤ B^(3*(j-1))) (P : Finset ℕ) :
    (cover A B j D P).card ≤ (gaps A L (B^(3*j)) R).card + P.card * (D/(R+1)+1) := by
  classical
  let X := cover A B j D P
  let close := fun x => ∃ d, d ≤ R ∧ x+d ≤ B^(3*j) ∧ GapAt A x d
  have box (x : ℕ) (hx : x ∈ X) : ∃ p, p ∈ P ∧ x ∈ slice A B j D p :=
    Finset.mem_biUnion.mp hx
  choose! f hf using box
  have point (x : ℕ) (hx : x ∈ X) : InShell A B j x :=
    (mem_slice.mp (hf x hx).2).1
  have s : (X.filter close).card ≤ (gaps A L (B^(3*j)) R).card := by
    have hg (x : ℕ) (hx : x ∈ X.filter close) :
        ∃ d, d ≤ R ∧ x+d ≤ B^(3*j) ∧ GapAt A x d := (Finset.mem_filter.mp hx).2
    choose! g hg using hg
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      obtain ⟨hd,hu,ha⟩ := hg x hx
      have hp := (point x (Finset.mem_filter.mp hx).1).2.1
      exact mem_gaps.mpr ⟨ha.1,hd,x,by omega,hu,ha⟩
    intro x hx y hy he
    apply gap_at_unique hA (hg x hx).2.2
    rw [he]
    exact (hg y hy).2.2
  have l : (X.filter fun x => ¬close x).card ≤ P.card * (D/(R+1)+1) := by
    let Y := X.filter (fun x => ¬close x)
    let u := fun x => (x - f x)/(R+1)
    let v := fun x => (f x,u x)
    have hv (x : ℕ) (hx : x ∈ Y) :
        v x ∈ P ×ˢ Finset.range (D/(R+1)+1) ∧
        f x + u x * (R+1) ≤ x ∧ x ≤ f x + u x * (R+1) + R := by
      obtain ⟨hp,hx'⟩ := hf x (Finset.mem_filter.mp hx).1
      obtain ⟨_,ha,hb⟩ := mem_slice.mp hx'
      have hu := Nat.div_mul_le_self (x-f x) (R+1)
      have hl := Nat.lt_mul_div_succ (x-f x) (by omega : 0 < R+1)
      rw [mul_comm, Nat.succ_mul] at hl
      refine ⟨Finset.mem_product.mpr ⟨hp,Finset.mem_range.mpr ?_⟩, ?_, ?_⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x - f x ≤ D))
      · unfold u; omega
      · unfold u; omega
    have le (x : ℕ) (hx : x ∈ Y) (y : ℕ) (hy : y ∈ Y) (he : v x = v y) : y ≤ x := by
      by_contra! hxy
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      have hb := (hv x hx).2.1
      have hc := (hv y hy).2.2
      rw [h₁,h₂] at hb
      have hpx := point x (Finset.mem_filter.mp hx).1
      have hpy := point y (Finset.mem_filter.mp hy).1
      obtain ⟨d,hd,hg⟩ := gap_of_close hpx.1 hpy.1 hxy
      apply (Finset.mem_filter.mp hx).2
      exact ⟨d,by omega,hd.trans hpy.2.2,hg⟩
    have hi : InjOn v (Y : Set ℕ) := fun x hx y hy he =>
      Nat.le_antisymm (le y hy x hx he.symm) (le x hx y hy he)
    simpa [Finset.card_product] using Finset.card_le_card_of_injOn v
      (t := P ×ˢ Finset.range (D/(R+1)+1)) (fun x hx => (hv x hx).1) hi
  exact (Finset.card_filter_add_card_filter_not (s:=X) close).symm.le.trans (Nat.add_le_add s l)

private lemma sparse_count {t D K m c z : ℕ} (hc : 0 < c) (hK : 0 < K)
    (hm : 0 < m) (hmt : t ≤ m) (hd : t*D = m^3) (hcvr : 8*c*(K+1)*z ≤ t) :
    z * (D/(m^2/K+1)+1) ≤ m/(8*c) := by
  let b := m^2/K+1
  let k := 8*c*(K+1)
  have hb : m^2 ≤ K*b := (Nat.lt_mul_div_succ (m^2) hK).le
  have hd' : k*z*(D/b) ≤ m*K := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2 by positivity)
    calc
      _ ≤ k*z*(D/b)*(K*b) := by gcongr
      _ = (k*z)*((D/b)*b)*K := by ring
      _ ≤ t*D*K := Nat.mul_le_mul_right _ (Nat.mul_le_mul hcvr (Nat.div_mul_le_self D b))
      _ = _ := by rw [hd]; ring
  have h : k*z*(D/b+1) ≤ m*(K+1) := by
    rw [Nat.mul_succ, Nat.mul_succ]
    exact Nat.add_le_add hd' (hcvr.trans hmt)
  rw [Nat.le_div_iff_mul_le (by positivity : 0 < 8*c)]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < K+1)
  convert h using 1
  unfold k b
  ring

/-- In a hypothetical counterexample, arbitrarily far out, one finds order `m`
*different consecutive gaps* as short as `m²/K`, for any fixed `K`. -/
lemma many_short_gaps (hA : NtupleCondition A 3) {c n₀ : ℕ} (hc : 0 < c)
    (hLower : ∀ n ≥ n₀, n ≤ c * (initial A (n ^ 3)).card) (K L : ℕ) (hK : 0 < K) :
    ∃ᶠ m in atTop, m ≤ 4*c*(gaps A L (m^3) (m^2/K)).card := by
  let B := 8*c
  let k := 8*c*(K+1)
  have hB : 8*c ≤ B := le_rfl
  have hB' : 2 ≤ B := by omega
  have hk : 8*c ≤ k := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
  obtain ⟨l,_,hf⟩ := frequent_concentration hA hB hc hLower k
  have hpow (i : ℕ) : i < B^i := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hB' _)
  refine frequently_atTop.mpr ?_
  intro M
  obtain ⟨j,⟨hs,P,hP,hv⟩,hj⟩ := (hf.and_eventually
    (eventually_ge_atTop (L+M+B^(3*l)+l+1))).exists
  have hL : L ≤ B^(3*(j-1)) := by have := hpow (3*(j-1)); omega
  have ht : B^(3*l) ≤ B^j := by have := hpow j; omega
  have hd : B^(3*l) * B^(3*(j-l)) = (B^j)^3 := by
    rw [← pow_add, ← mul_add, Nat.add_sub_of_le (by omega : l ≤ j), ← pow_mul, mul_comm]
  have hb := sparse_count hc hK (by have := hpow j; omega : 0 < B^j) ht hd hP
  have he := gaps_in_cover hA B j (B^(3*(j-l))) L ((B^j)^2/K) hL P
  refine ⟨B^j,by have := hpow j; omega,?_⟩
  rw [← pow_mul, mul_comm j 3]
  exact large_core hk (by omega) hs hv (he.trans (Nat.add_le_add_left hb _))

/-- The conjecture holds if the number of different short gaps anywhere
in a tail of `A` is `O(√R)` for gaps of length at most `R`.
The bound is only needed for sufficiently large `R`, uniformly in `U`. -/
lemma liminf_of_gap_bound (hA : NtupleCondition A 3) {C L : ℕ}
    (hb : ∀ᶠ R in atTop, ∀ U : ℕ, (gaps A L U R).card ^ 2 ≤ C * R) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0 := by
  apply liminf_of_no_lower_bound
  intro c hc n₀ hLower
  let K := (4*c)^2 * C + 1
  have hK : 0 < K := Nat.succ_pos _
  obtain ⟨R,hR⟩ := eventually_atTop.mp hb
  obtain ⟨m,hm,hm'⟩ := ((many_short_gaps hA hc hLower K L hK).and_eventually
    (eventually_ge_atTop (R*K+1))).exists
  have hp : 0 < m^2 := pow_pos (by omega) _
  have ht : R ≤ m^2/K := (Nat.le_div_iff_mul_le hK).mpr
    ((show R*K ≤ m by omega).trans (Nat.le_self_pow (by decide) m))
  have hx : m^2 * K ≤ (4*c)^2 * C * m^2 := by
    calc
      _ ≤ (4*c*(gaps A L (m^3) (m^2/K)).card)^2 * K := by gcongr
      _ = (4*c)^2 * (gaps A L (m^3) (m^2/K)).card^2 * K := by rw [mul_pow]
      _ ≤ (4*c)^2 * (C * (m^2/K)) * K := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (hR _ ht _))
      _ = (4*c)^2 * C * (m^2/K*K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  rw [mul_comm (m^2)] at hx
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right hx hp)

/-- Bounded multiplicity of pair sums of gaps (not pair sums of elements)
is another sufficient condition. -/
lemma liminf_of_gap_sum_bound (hA : NtupleCondition A 3) {C L : ℕ}
    (hb : ∀ U R v : ℕ, let G := gaps A L U R
      ((G ×ˢ G).filter fun p => p.1 + p.2 = v).card ≤ C) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0 := by
  apply liminf_of_gap_bound hA (C:=2*C) (L:=L)
  apply Eventually.of_forall
  intro R U
  let G := gaps A L U R
  let S := G ×ˢ G
  let I := Finset.Icc 1 (2*R)
  let f := fun p : ℕ × ℕ => p.1 + p.2
  have ha : S.filter (fun p => f p ∈ I) = S := by
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    obtain ⟨_,_,_⟩ := mem_gaps.mp ha
    obtain ⟨_,_,_⟩ := mem_gaps.mp hb
    apply Finset.mem_Icc.mpr
    unfold f
    omega
  have h : ∑ v ∈ I, (S.filter fun p => f p = v).card ≤ ∑ _v ∈ I, C :=
    Finset.sum_le_sum (fun v _ => hb U R v)
  rw [Finset.sum_card_fiberwise_eq_card_filter, ha] at h
  simpa only [S, G, I, Finset.card_product, sq, Finset.sum_const, smul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel, mul_assoc, mul_comm R C] using h

end

/--
Let $A \subset \mathbb{N}$ be an infinite set such that the triple sums $a+b+c$ are all distinct
for $a,b,c \in A$ (aside from the trivial coincidences). Is it true that
$$\liminf_{N \to \infty} \frac{\lvert A \cap \{1,\ldots,N\}\rvert}{N^{1/3}}=0?$$
-/
theorem erdos_41 (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0 := by
  sorry

end Erdos41

theorem Erdos41.erdos_41.disproof : ¬ (type_of% @Erdos41.erdos_41) := sorry
