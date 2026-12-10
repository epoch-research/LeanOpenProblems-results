import Submission.E773.Ensemble

/-! # Multiplicity of integer time labels for the prime-band ensemble

At nonzero time `h`, `k` is determined by the angle. The norm `D` determines
an unordered pair of prime representatives. For the other two slots, encoding
the angle by the *two* factors of `U` or `V` injects directly into two copies
of the positive divisors of `h.natAbs`. No sign choice for `k` is counted.
-/

namespace E773.TimeMultiplicity14

/-- Restrict a set of distinct labels to a single time in slot `c`. -/
abbrev timeFiber (R : Finset (Ang × ℤ)) (c : Ang → ℤ) (h : ℤ) : Finset (Ang × ℤ) :=
  R.filter fun z => c z.1 * z.2 = h

private lemma repr {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles) :
    ∃ p ∈ B.reps, ∃ q ∈ B.reps, p ≠ q ∧ spin p q = a := by
  obtain ⟨⟨p,q⟩, hpq, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hpq,hne⟩ := Finset.mem_filter.mp hpq
  exact ⟨p, (Finset.mem_product.mp hpq).1, q, (Finset.mem_product.mp hpq).2, hne, rfl⟩

private lemma D_nonneg (a : Ang) : 0 ≤ D a := by unfold D; positivity

private lemma D_spin (p q : Ang) : D (spin p q) = D p * D q := by
  simp only [D, spin, sq_abs]; ring

private lemma spin_comm (p q : Ang) : spin p q = spin q p := by
  apply Prod.ext
  · dsimp [spin]; ring
  · change |p.2*q.1 - p.1*q.2| = |q.2*p.1 - q.1*p.2|
    rw [abs_sub_comm, mul_comm p.1, mul_comm p.2]

private lemma primePair {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (hab : a*b = c*d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hdvd : a ∣ c*d := hab ▸ dvd_mul_right a b
  rcases ha.dvd_mul.mp hdvd with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hc).mp h
    exact .inl ⟨rfl, Nat.mul_left_cancel ha.pos hab⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hd).mp h
    exact .inr ⟨rfl, Nat.mul_left_cancel ha.pos (hab.trans (mul_comm ..))⟩

/-- Equal `D` on the spin ensemble determines the angle itself, not just its
multiplicity up to swapping the prime representatives. -/
theorem norm_injOn_angles {l : ℕ} (B : PrimeBand l) : Set.InjOn D (↑B.angles : Set Ang) := by
  intro a ha b hb heq
  obtain ⟨p,hp,q,hq,-,rfl⟩ := repr B ha
  obtain ⟨r,hr,s,hs,-,rfl⟩ := repr B hb
  have h := congrArg Int.toNat heq
  rw [D_spin, D_spin, Int.toNat_mul (D_nonneg p) (D_nonneg q),
    Int.toNat_mul (D_nonneg r) (D_nonneg s)] at h
  have inj {x y : Ang} (hx : x ∈ B.reps) (hy : y ∈ B.reps)
      (he : (D x).toNat = (D y).toNat) : x = y := by
    apply B.norm_inj _ hx _ hy
    simpa only [Int.toNat_of_nonneg (D_nonneg x), Int.toNat_of_nonneg (D_nonneg y)] using
      congrArg (fun n : ℕ => (n : ℤ)) he
  rcases primePair (B.prime p hp) (B.prime r hr) (B.prime s hs) h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [inj hp hr h₁, inj hq hs h₂]
  · rw [inj hp hs h₁, inj hq hr h₂, spin_comm]

private lemma wedge {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles) :
    0 ≤ a.2 ∧ a.2 < a.1 := by
  obtain ⟨p,hp,q,hq,-,rfl⟩ := repr B ha
  obtain ⟨hp₂,hp₂₁⟩ := B.octant p hp
  obtain ⟨hq₂,hq₂₁⟩ := B.octant q hq
  have hp₁ := hp₂.trans hp₂₁
  have hq₁ := hq₂.trans hq₂₁
  refine ⟨abs_nonneg _, abs_lt.mpr ⟨?_,?_⟩⟩
  · dsimp [spin]
    linarith [mul_lt_mul_of_pos_left hq₂₁ hp₁, mul_pos hp₂ hq₁, mul_pos hp₂ hq₂]
  · dsimp [spin]
    linarith [mul_lt_mul_of_pos_right hp₂₁ hq₁, mul_pos hp₁ hq₂, mul_pos hp₂ hq₂]

private lemma abs_mem {u h : ℤ} (hh : h ≠ 0) (hd : u ∣ h) : u.natAbs ∈ h.natAbs.divisors :=
  Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, Int.natAbs_ne_zero.mpr hh⟩

private lemma eq_of_abs {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u.natAbs = v.natAbs) :
    u = v := by
  simpa only [Int.natAbs_of_nonneg hu, Int.natAbs_of_nonneg hv] using
    congrArg (fun n : ℕ => (n : ℤ)) e

/-- An injective encoding of angles suffices to count labels at a fixed nonzero time. -/
private lemma fiber_le {β : Type*} {A : Finset Ang} {R : Finset (Ang × ℤ)}
    {c : Ang → ℤ} {h : ℤ} (hh : h ≠ 0) (hR : ∀ z ∈ R, z.1 ∈ A)
    (S : Finset β) (f : Ang → β) (hf : Set.InjOn f (↑A : Set Ang))
    (hS : ∀ a ∈ A, c a ∣ h → f a ∈ S) : (timeFiber R c h).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn (fun z => f z.1) ?_ ?_
  · intro z hz
    obtain ⟨hzR,heq⟩ := Finset.mem_filter.mp hz
    exact hS _ (hR z hzR) ⟨z.2, heq.symm⟩
  · intro x hx y hy hxy
    obtain ⟨hxR,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyR,hy'⟩ := Finset.mem_filter.mp hy
    have ha := hf (hR x hxR) (hR y hyR) hxy
    have hn : c x.1 ≠ 0 := left_ne_zero_of_mul (hx' ▸ hh : c x.1 * x.2 ≠ 0)
    refine Prod.ext ha (mul_left_cancel₀ hn ?_)
    calc c x.1*x.2 = h := hx'
         _ = c y.1*y.2 := hy'.symm
         _ = c x.1*y.2 := by rw [ha]

/-- One divisor for the `D` slot. There is no restriction on the search window for `k`. -/
theorem card_D {l : ℕ} (B : PrimeBand l) (R : Finset (Ang × ℤ))
    (hR : ∀ z ∈ R, z.1 ∈ B.angles) {h : ℤ} (hh : h ≠ 0) :
    (timeFiber R D h).card ≤ h.natAbs.divisors.card := by
  refine fiber_le hh hR _ (fun a => (D a).natAbs) ?_ (fun _ _ hd => abs_mem hh hd)
  intro x hx y hy hxy
  exact norm_injOn_angles B hx hy (eq_of_abs (D_nonneg x) (D_nonneg y) hxy)

private lemma fiber_le_sq {A : Finset Ang} {R : Finset (Ang × ℤ)} {c : Ang → ℤ} {h : ℤ}
    (hh : h ≠ 0) (hR : ∀ z ∈ R, z.1 ∈ A) (f g : Ang → ℤ) (hfg : ∀ a, c a = f a * g a)
    (hpos : ∀ a ∈ A, 0 ≤ f a ∧ 0 ≤ g a) (hinj : Function.Injective fun a => (f a, g a)) :
    (timeFiber R c h).card ≤ h.natAbs.divisors.card ^ 2 := by
  rw [sq, ← Finset.card_product]
  refine fiber_le hh hR _ (fun a => ((f a).natAbs, (g a).natAbs)) ?_ ?_
  · intro a ha b hb he
    apply hinj
    exact Prod.ext
      (eq_of_abs (hpos _ ha).1 (hpos _ hb).1 (congrArg Prod.fst he))
      (eq_of_abs (hpos _ ha).2 (hpos _ hb).2 (congrArg Prod.snd he))
  · intro a _ hd
    rw [hfg] at hd
    exact Finset.mem_product.mpr
      ⟨abs_mem hh ((dvd_mul_right ..).trans hd), abs_mem hh ((dvd_mul_left ..).trans hd)⟩

/-- Two divisors for the `U` slot, using `(d-e,d+e)` as its angle code. -/
theorem card_U {l : ℕ} (B : PrimeBand l) (R : Finset (Ang × ℤ))
    (hR : ∀ z ∈ R, z.1 ∈ B.angles) {h : ℤ} (hh : h ≠ 0) :
    (timeFiber R U h).card ≤ h.natAbs.divisors.card ^ 2 := by
  apply fiber_le_sq hh hR (fun a => a.1 - a.2) (fun a => a.1 + a.2)
  · intro a; unfold U; ring
  · intro a ha
    obtain ⟨h₁,h₂⟩ := wedge B ha
    constructor <;> omega
  · rintro ⟨d,e⟩ ⟨d',e'⟩ he
    obtain ⟨hm,hp⟩ := Prod.mk.inj he
    exact Prod.ext (by dsimp at *; omega) (by dsimp at *; omega)

/-- Two divisors for the `V` slot, using `(2d,e)` as its angle code. -/
theorem card_V {l : ℕ} (B : PrimeBand l) (R : Finset (Ang × ℤ))
    (hR : ∀ z ∈ R, z.1 ∈ B.angles) {h : ℤ} (hh : h ≠ 0) :
    (timeFiber R V h).card ≤ h.natAbs.divisors.card ^ 2 := by
  apply fiber_le_sq hh hR (fun a => 2*a.1) Prod.snd (fun _ => rfl)
  · intro a ha
    obtain ⟨h₁,h₂⟩ := wedge B ha
    exact ⟨by omega, h₁⟩
  · rintro ⟨d,e⟩ ⟨d',e'⟩ he
    obtain ⟨hd,he'⟩ := Prod.mk.inj he
    exact Prod.ext (by dsimp at *; omega) he'

/-- Uniform over the three slots and arbitrary (already filtered) distinct labels. -/
theorem card_le_sq {l : ℕ} (B : PrimeBand l) (R : Finset (Ang × ℤ))
    (hR : ∀ z ∈ R, z.1 ∈ B.angles) {c : Ang → ℤ} (hc : c = D ∨ c = U ∨ c = V)
    {h : ℤ} (hh : h ≠ 0) : (timeFiber R c h).card ≤ h.natAbs.divisors.card ^ 2 := by
  rcases hc with rfl | rfl | rfl
  · exact (card_D B R hR hh).trans (Nat.le_self_pow (by decide) _)
  · exact card_U B R hR hh
  · exact card_V B R hR hh

private lemma prime_eq_of_product_square {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p*q = t*t) : p = q := by
  have hd : p ∣ t ^ 2 := by rw [sq, ← h]; exact dvd_mul_right ..
  obtain ⟨r,hr⟩ := hp.dvd_of_dvd_pow hd
  apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
  refine ⟨r*r, Nat.mul_left_cancel hp.pos ?_⟩
  rw [h,hr]; ring

private lemma snd_pos {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles) :
    0 < a.2 := by
  obtain ⟨p,hp,q,hq,hpq,hspin⟩ := repr B ha
  obtain ⟨hn,hlt⟩ := wedge B ha
  apply lt_of_le_of_ne hn
  intro hz
  have he : D p * D q = a.1 * a.1 := by
    rw [← D_spin, hspin, D, ← hz]; ring
  have h₁ : 0 ≤ a.1 := (hn.trans hlt.le)
  have hnat := congrArg Int.toNat he
  rw [Int.toNat_mul (D_nonneg p) (D_nonneg q), Int.toNat_mul h₁ h₁] at hnat
  apply hpq (B.norm_inj p hp q hq ?_)
  have heq := prime_eq_of_product_square (B.prime p hp) (B.prime q hq) hnat
  simpa only [Int.toNat_of_nonneg (D_nonneg p), Int.toNat_of_nonneg (D_nonneg q)] using
    congrArg (fun n : ℕ => (n : ℤ)) heq

/-- For nonzero `k`, none of the three time projections is zero. -/
theorem slot_pos {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles)
    {c : Ang → ℤ} (hc : c = D ∨ c = U ∨ c = V) : 0 < c a := by
  have hs := snd_pos B ha
  have hlt := (wedge B ha).2
  have hf := hs.trans hlt
  rcases hc with rfl | rfl | rfl
  · unfold D; positivity
  · unfold U; nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hf hs)]
  · unfold V; positivity

private lemma slot_le_height {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles)
    {c : Ang → ℤ} (hc : c = D ∨ c = U ∨ c = V) : c a ≤ (height l : ℤ) := by
  suffices D a ≤ (height l : ℤ) by
    apply le_trans ?_ this
    rcases hc with rfl | rfl | rfl
    · rfl
    · unfold U D; linarith [sq_nonneg a.2]
    · unfold V D; nlinarith [sq_nonneg (a.1 - a.2)]
  obtain ⟨p,hp,q,hq,-,rfl⟩ := repr B ha
  calc
    D (spin p q) = D p * D q := D_spin p q
    _ ≤ (short l : ℤ) * (short l : ℤ) :=
      mul_le_mul (B.band p hp).2 (B.band q hq).2 (D_nonneg q) (Int.natCast_nonneg _)
    _ = (height l : ℤ) := by simp [short,height]; ring

/-- Exact scale bound needed to apply a finite divisor budget to the whole label set. -/
theorem time_natAbs_le {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles)
    {c : Ang → ℤ} (hc : c = D ∨ c = U ∨ c = V) {k : ℤ} (hk : k ∈ kBox l) :
    (c a * k).natAbs ≤ 32 * bigN l := by
  have hca : (c a).natAbs ≤ height l := by
    apply Int.ofNat_le.mp
    rw [Int.natAbs_of_nonneg (slot_pos B ha hc).le]
    exact slot_le_height B ha hc
  have hka : k.natAbs ≤ 32 * (bigN l / height l) := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact abs_le.mpr (Finset.mem_Icc.mp hk)
  calc
    (c a * k).natAbs = (c a).natAbs * k.natAbs := Int.natAbs_mul ..
    _ ≤ height l * (32 * (bigN l / height l)) := Nat.mul_le_mul hca hka
    _ = 32 * (bigN l / height l * height l) := by ac_rfl
    _ ≤ 32 * bigN l := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

/-- Plug in `hBudget.2.2` from `E773.Budget l K`. This works at **every** integer `h`:
nonzero labels avoid time zero; every occupied time is small enough for the budget. -/
theorem card_le_budget_sq {l K : ℕ} (B : PrimeBand l) (R : Finset (Ang × ℤ))
    (hR : R ⊆ B.angles ×ˢ kBox l) (hk : ∀ z ∈ R, z.2 ≠ 0)
    (hB : ∀ n : ℕ, n ≤ 100 * (bigN l) ^ 10 → n.divisors.card ≤ K)
    {c : Ang → ℤ} (hc : c = D ∨ c = U ∨ c = V) (h : ℤ) :
    (timeFiber R c h).card ≤ K ^ 2 := by
  by_cases hne : (timeFiber R c h).Nonempty
  · obtain ⟨z,hz⟩ := hne
    obtain ⟨hzR,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hkB⟩ := Finset.mem_product.mp (hR hzR)
    have hh : h ≠ 0 := he ▸ mul_ne_zero (slot_pos B ha hc).ne' (hk z hzR)
    have hle : h.natAbs ≤ 32 * bigN l := he ▸ time_natAbs_le B ha hc hkB
    exact (card_le_sq B R (fun w hw => (Finset.mem_product.mp (hR hw)).1) hc hh).trans
      (Nat.pow_le_pow_left (hB _ (hle.trans (Nat.mul_le_mul (by decide : 32 ≤ 100)
        (Nat.le_self_pow (by decide) _)))) _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

end E773.TimeMultiplicity14
