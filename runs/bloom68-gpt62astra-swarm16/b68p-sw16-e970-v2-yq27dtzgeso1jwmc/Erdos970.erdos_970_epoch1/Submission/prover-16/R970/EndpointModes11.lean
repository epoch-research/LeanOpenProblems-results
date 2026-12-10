import Mathlib

/-! # Joint endpoint modes on each mesoscopic box

The core `h`, signed nonzero Fourier frequency, and either physical endpoint are
chosen jointly.  The geometric budget applies once per actual triple; no selection
of a bad mode is made separately for the area and pair tests. -/

namespace Erdos970.EndpointModes11
open Finset Filter Real

noncomputable def core (F : Finset ℕ) (D : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 D).filter (fun h => Squarefree h ∧ h.primeFactors ⊆ F)

noncomputable def freqs (N : ℕ) : Finset ℤ := (Icc (-(N:ℤ)) (N:ℤ)).erase 0

/-- The literal index for `h≤(floor Q)^J`, `k≠0`, `|k|≤L^K`, `t=0 or H`.
We parameterize by integer caps, so the producer and consumer can use the same type. -/
abbrev Index (F : Finset ℕ) (D N : ℕ) := ↥(core F D) × ↥(freqs N) × Bool

namespace Index
variable {F : Finset ℕ} {D N : ℕ}
abbrev h (i : Index F D N) : ℕ := i.1.1
abbrev k (i : Index F D N) : ℤ := i.2.1.1
abbrev t {α : Type*} [Zero α] (H : α) (i : Index F D N) : α := if i.2.2 then H else 0

@[simp] theorem mem_core {F : Finset ℕ} {D d : ℕ} : d ∈ core F D ↔
    d ≤ D ∧ Squarefree d ∧ d.primeFactors ⊆ F := by
  simp only [core, mem_filter, mem_Icc]; constructor
  · rintro ⟨⟨_,hb⟩,hs,hf⟩; exact ⟨hb,hs,hf⟩
  · rintro ⟨hb,hs,hf⟩; exact ⟨⟨Nat.pos_of_ne_zero hs.ne_zero,hb⟩,hs,hf⟩

@[simp] theorem mem_freqs {n : ℕ} {a : ℤ} : a ∈ freqs n ↔ a ≠ 0 ∧ a.natAbs ≤ n := by
  simp only [freqs, mem_erase, mem_Icc]
  have hb : a.natAbs ≤ n ↔ |a| ≤ (n:ℤ) := by rw [← Int.natCast_natAbs, Int.ofNat_le]
  rw [hb, abs_le]

theorem spec (i : Index F D N) :
    i.h ≤ D ∧ Squarefree i.h ∧ i.h.primeFactors ⊆ F ∧ i.k ≠ 0 ∧ i.k.natAbs ≤ N := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_core.mp i.1.2
  exact ⟨h₁,h₂,h₃,mem_freqs.mp i.2.1.2⟩

theorem hpos (i : Index F D N) : 0 < i.h := Nat.pos_of_ne_zero i.spec.2.1.ne_zero

theorem t_cases {α : Type*} [Zero α] (H : α) (i : Index F D N) : i.t H=0 ∨ i.t H=H := by
  simp only [t]; split <;> simp

/-- Encode ANY endpoints and modulus test used by the sawtooth criterion. -/
theorem exists_of_test {α : Type*} [Zero α] {H b : α} {d : ℕ} {j : ℤ}
    (hd : d ≤ D) (hs : Squarefree d) (hf : d.primeFactors ⊆ F)
    (hj : j ≠ 0) (hjN : j.natAbs ≤ N) (hpt : b=0 ∨ b=H) :
    ∃ i : Index F D N, i.h=d ∧ i.k=j ∧ i.t H=b := by
  let c : ↥(core F D) := ⟨d, mem_core.mpr ⟨hd,hs,hf⟩⟩
  let f : ↥(freqs N) := ⟨j, mem_freqs.mpr ⟨hj,hjN⟩⟩
  rcases hpt with rfl | rfl
  · exact ⟨⟨c,f,false⟩,rfl,rfl,rfl⟩
  · exact ⟨⟨c,f,true⟩,rfl,rfl,rfl⟩

/-- Solves either direction of the tuple-to-mode transport. -/
theorem forall_iff {α : Type*} [Zero α] (H : α) (p : ℕ → ℤ → α → Prop) :
    (∀ i : Index F D N, p i.h i.k (i.t H)) ↔
    (∀ h, Squarefree h → h.primeFactors ⊆ F → h ≤ D →
      ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ∀ b, b=0 ∨ b=H → p h k b) := by
  constructor
  · intro h d hs hf hd j hj hjN b hpt
    obtain ⟨i,rfl,rfl,rfl⟩ := exists_of_test hd hs hf hj hjN hpt
    exact h i
  · intro h i; obtain ⟨hd,hs,hf,hj,hjN⟩ := i.spec
    exact h i.h hs hf hd i.k hj hjN (i.t H) (i.t_cases H)

private theorem card_freqs (n : ℕ) : (freqs n).card = 2*n := by
  rw [freqs, card_erase_of_mem (mem_Icc.mpr (by constructor <;> omega)), Int.card_Icc]
  omega

theorem card_le (F : Finset ℕ) (D N : ℕ) : Fintype.card (Index F D N) ≤ 4*D*N := by
  simp only [Index, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, card_freqs]
  have hh : (core F D).card ≤ D := by
    calc
      _ ≤ (Icc 1 D).card := card_le_card (fun h hh => (mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mem_core.mp hh).2.1.ne_zero,(mem_core.mp hh).1⟩))
      _ = D := by rw [Nat.card_Icc]; omega
  nlinarith

end Index

/-- Specialization with the exact f409 caps and polynomial mode budget in `L=log H`. -/
noncomputable abbrev Modes (F : Finset ℕ) (J K : ℕ) (Q L : ℝ) := Index F (⌊Q⌋₊^J) ⌊L^K⌋₊

theorem h_bound {F : Finset ℕ} {J K : ℕ} {Q L A : ℝ} (i : Modes F J K Q L) (hQ : 0 ≤ Q) (hL : 0 < L)
    (hq : Q ≤ L^(2*A)) : (i.h : ℝ) ≤ L^(2*A*J) := calc
  _ ≤ ((⌊Q⌋₊^J:ℕ):ℝ) := Nat.cast_le.mpr i.spec.1
  _ = (⌊Q⌋₊:ℝ)^J := by norm_cast
  _ ≤ (L^(2*A))^J := pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.floor_le hQ).trans hq) J
  _ = _ := by rw [← rpow_mul_natCast hL.le]

theorem mode_budget (F : Finset ℕ) (J K : ℕ) {Q L A : ℝ} (hQ : 0 ≤ Q) (hL : 0 < L)
    (hq : Q ≤ L^(2*A)) : Fintype.card (Modes F J K Q L) ≤ ⌊4*L^(2*A*J + K)⌋₊ := by
  apply Nat.le_floor; calc
    _ ≤ ((4*⌊Q⌋₊^J*⌊L^K⌋₊:ℕ):ℝ) := Nat.cast_le.mpr (Index.card_le ..)
    _ ≤ 4*(L^(2*A))^J*L^K := by
      push_cast; gcongr
      · exact (Nat.floor_le hQ).trans hq
      · exact Nat.floor_le (pow_nonneg hL.le _)
    _ = _ := by rw [mul_assoc, ← rpow_natCast L K, ← rpow_mul_natCast hL.le, ← rpow_add hL]

theorem mode_budget_nat (F : Finset ℕ) (J K : ℕ) {Q L A : ℝ} (hQ : 0 ≤ Q) (hL : 1 ≤ L)
    (hq : Q ≤ L^(2*A)) : Fintype.card (Modes F J K Q L) ≤ ⌊4*L^(⌈2*A*J+K⌉₊)⌋₊ := by
  apply (mode_budget F J K hQ (zero_lt_one.trans_le hL) hq).trans
  apply Nat.floor_mono
  gcongr
  rw [← rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil _)

theorem mode_freq_le {F J K Q L} (i : Modes F J K Q L) (hL : 0 ≤ L) : |(i.k:ℝ)| ≤ L^K := by
  have h' := ((Nat.cast_le.mpr i.spec.2.2.2.2 : (i.k.natAbs:ℝ) ≤ (⌊L^K⌋₊:ℕ))).trans
    (Nat.floor_le (pow_nonneg hL K))
  simpa only [Nat.cast_natAbs, Int.cast_abs] using h'

/-- Transfer a uniform geometric mode result to all literal f409 endpoint tests.
`p` may depend on a fixed terminal or be the full off-terminal quantifier. -/
theorem modes_iff {F J K Q L} {α : Type*} [Zero α] (hL : 0 ≤ L)
    (H : α) (p : ℕ → ℤ → α → Prop) :
    (∀ i : Modes F J K Q L, p i.h i.k (i.t H)) ↔
    (∀ h, Squarefree h → h.primeFactors ⊆ F → h ≤ ⌊Q⌋₊^J →
      ∀ k : ℤ, k ≠ 0 → (k.natAbs:ℝ) ≤ L^K → ∀ t, t=0 ∨ t=H → p h k t) := by
  rw [Index.forall_iff (D:=⌊Q⌋₊^J) (N:=⌊L^K⌋₊) H p]
  constructor
  · intro h d hs hf hd k hk hkn t ht; exact h d hs hf hd k hk (Nat.le_floor hkn) t ht
  · intro h d hs hf hd k hk hkn t ht
    exact h d hs hf hd k hk ((Nat.cast_le.mpr hkn).trans (Nat.floor_le (pow_nonneg hL _))) t ht

/-- Real-valued choice for the exponent used simultaneously in all geometry budget tests. -/
noncomputable def geomExp (A : ℝ) (J K : ℕ) : ℝ := max (2*A*J+K) (3*(K:ℝ)) + 1

/-- The mode count and the inverse match density can use one exponent, chosen before
`H` or its family of tags. -/
theorem scalar_budget (F : Finset ℕ) (J K : ℕ) {Q L A : ℝ} (hQ : 0 ≤ Q) (hL : 1000 ≤ L)
    (hq : Q ≤ L^(2*A)) :
    (Fintype.card (Modes F J K Q L):ℝ) ≤ L^(geomExp A J K) ∧
      L^(-geomExp A J K) ≤ ((L^K)⁻¹)^3/1000 ∧ ((L^K)⁻¹)^3/1000 ≤ 1 := by
  have hL' : 1 ≤ L := by linarith
  have hL0 := zero_lt_one.trans_le hL'
  let M := max (2*A*J+K) (3*(K:ℝ))
  have hLM : 0 < L^M := rpow_pos_of_pos hL0 _
  have hv := Real.rpow_le_rpow_of_exponent_le hL' (le_max_left (2*A*J+K) (3*(K:ℝ)))
  have hw := Real.rpow_le_rpow_of_exponent_le hL' (le_max_right (2*A*J+K) (3*(K:ℝ)))
  have hk3 : L^((3:ℝ)*K) = (L^K)^3 := by rw [mul_comm, rpow_mul hL0.le, rpow_natCast, rpow_ofNat]
  have hvk : 1 ≤ L^K := one_le_pow₀ hL'
  change _ ≤ L^(M+1) ∧ L^(-(M+1)) ≤ _ ∧ _
  rw [rpow_neg hL0.le, rpow_add_one hL0.ne']
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ ((⌊4*L^(2*A*J+K)⌋₊:ℕ):ℝ) := Nat.cast_le.mpr (mode_budget F J K hQ hL0 hq)
      _ ≤ 4*L^(2*A*J+K) := Nat.floor_le (by positivity)
      _ ≤ L*(L^M) := mul_le_mul (by linarith) hv (by positivity) hL0.le
      _ = _ := mul_comm ..
  · rw [inv_pow, div_eq_mul_inv]
    rw [← mul_inv]; apply inv_anti₀ (by positivity)
    apply mul_le_mul _ _ (by positivity) hLM.le
    · rwa [← hk3]
    · exact hL
  · have ht : (L^K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hvk
    have hh : ((L^K)⁻¹)^3 ≤ 1 := pow_le_one₀ (by positivity) ht
    linarith

/-- An actual leaf implies the geometric input `m * R ≤ H`. -/
theorem prefix_radius_le {H R : ℝ} {m g P : ℕ}
    (hP : R ≤ (P:ℝ)) (hg : 0 < g) (hLeaf : ((m*P*g:ℕ):ℝ) ≤ H) : (m:ℝ)*R ≤ H := by
  rw [Nat.cast_mul, Nat.cast_mul] at hLeaf
  calc
    _ ≤ (m:ℝ)*P := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)
    _ ≤ (m:ℝ)*P*g := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hg)
    _ ≤ _ := hLeaf

/-- Economy is evaluated at `v=m*h`, but charged to the immutable original `m`. -/
theorem prefix_budget {F : Finset ℕ} {J K : ℕ} {Q L A H R : ℝ} (i : Modes F J K Q L) {m : ℕ}
    (hmR : (m:ℝ)*R ≤ H) (hH : 0 < H) (hQ : 0 ≤ Q) (hL : 1 ≤ L) (hq : Q ≤ L^(2*A)) :
    ((m*i.h:ℕ):ℝ)*R/H ≤ (i.h:ℝ) ∧ (i.h:ℝ) ≤ L^(geomExp A J K) := by
  constructor
  · apply (div_le_iff₀ hH).mpr; push_cast
    calc
      _ = (i.h:ℝ)*((m:ℝ)*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmR (Nat.cast_nonneg _)
  · apply (h_bound i hQ (zero_lt_one.trans_le hL) hq).trans
    apply Real.rpow_le_rpow_of_exponent_le hL
    dsimp [geomExp]; linarith [le_max_left (2*A*J+K) (3*(K:ℝ)), (Nat.cast_nonneg K : (0:ℝ) ≤ K)]

/-- Strict domination of a power of `L` by a mesoscopic cell's prime size. -/
theorem eventually_pow_lt_prime (d c a : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, L^a ≤ Y → L^d < Real.exp (c*Y) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ((tendsto_exp_mul_div_rpow_atTop (d/a) c hc).comp (tendsto_rpow_atTop ha)).eventually_gt_atTop 1]
    with L hL hh Y hY
  have hp := rpow_pos_of_pos hL a
  have h1 := (lt_div_iff₀ (rpow_pos_of_pos hp (d/a))).mp hh
  simp only [one_mul, ← rpow_mul hL.le, mul_div_cancel₀ d ha.ne'] at h1
  exact h1.trans_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hY hc.le))

/-- The two independent integers `i.k` and `i.h` are sufficiently small at every
row prime. No distribution/ordering of primes is used beyond this lower endpoint. -/
theorem eventually_regular (J K : ℕ) (A a c : ℝ) (ha : 0<a) (hc : 0<c) :
    ∀ᶠ L : ℝ in atTop, ∀ (F : Finset ℕ) (Q Y : ℝ), 0 ≤ Q → Q ≤ L^(2*A) → L^a ≤ Y →
      ∀ r : ℕ, r.Prime → Real.exp (c*Y) ≤ r → ∀ i : Modes F J K Q L,
      i.h < r ∧ i.k.natAbs < r ∧ i.h.Coprime r ∧ (i.k : ZMod r) ≠ 0 := by
  filter_upwards [eventually_pow_lt_prime (2*A*J) c a hc ha, eventually_pow_lt_prime K c a hc ha,
    eventually_ge_atTop (1:ℝ)] with L h h' hL F Q Y hQ hQL hY r hr hR i
  have hd : i.h < r := Nat.cast_lt.mp ((h_bound i hQ (zero_lt_one.trans_le hL) hQL).trans_lt
    ((h Y hY).trans_le hR))
  have hk : i.k.natAbs < r := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine (mode_freq_le i (zero_le_one.trans hL)).trans_lt ?_
    simpa only [rpow_natCast] using (h' Y hY).trans_le hR
  refine ⟨hd, hk, (hr.coprime_iff_not_dvd.mpr (fun H => hd.not_ge (Nat.le_of_dvd i.hpos H))).symm, ?_⟩
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  exact fun dvd => hk.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr i.spec.2.2.2.1) dvd)

end Erdos970.EndpointModes11
