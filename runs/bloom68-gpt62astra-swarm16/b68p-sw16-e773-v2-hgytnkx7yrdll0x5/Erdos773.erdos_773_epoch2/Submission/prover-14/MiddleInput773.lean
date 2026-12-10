import Submission.MiddleChart773
import Submission.FrameLag
import Submission.BiasTube

/-! # Original triple set for finite two-lag selection
All fibers and weights below are on the original `(m,n,a)`, not on a set of
lag values or a multiplicity-free set of frequencies. -/
namespace Erdos773.MiddleInput
open Finset
noncomputable section

/-- Finite original natural-label law with row-dependent shift supports. `map`
uses an embedding, so the coordinate conversion changes no multiplicities. -/
def ofPairs (U : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Finset ℤ) : Finset Triple :=
  (U.sigma A).map (((Equiv.sigmaEquivProd (ℕ × ℕ) ℤ).trans
    (Equiv.prodAssoc ℕ ℕ ℤ)).toEmbedding.trans natLabel)

theorem mem_ofPairs {U : Finset (ℕ × ℕ)} {A : ℕ × ℕ → Finset ℤ} {x : Triple} :
    x ∈ ofPairs U A ↔ ∃ b ∈ U, ∃ z ∈ A b, natLabel (b.1,b.2,z) = x := by
  constructor
  · intro hx
    obtain ⟨⟨b,z⟩,hb,he⟩ := mem_map.mp hx
    obtain ⟨hb,hz⟩ := mem_sigma.mp hb
    exact ⟨b,hb,z,hz,he⟩
  · rintro ⟨b,hb,z,hz,rfl⟩
    exact mem_map.mpr ⟨⟨b,z⟩,mem_sigma.mpr ⟨hb,hz⟩,rfl⟩

theorem sum_ofPairs (U : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Finset ℤ) (w : Triple → ℝ) :
    ∑ x ∈ ofPairs U A, w x = ∑ b ∈ U, ∑ z ∈ A b, w (natLabel (b.1,b.2,z)) := by
  rw [ofPairs,sum_map,sum_sigma]; rfl

/-- Optional literal dyadic support constructor. Erasing zero is explicit; no
claim about the mass lost to this erasure or to the diagonal is made. -/
def dyadicPairs (M : ℕ) (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  P.offDiag.filter fun b => b.1 ∈ Icc M (2*M) ∧ b.2 ∈ Icc M (2*M)

def dyadicRows (M : ℕ) (P : Finset ℕ) (A : ℕ × ℕ → Finset ℤ) : Finset Triple :=
  ofPairs (dyadicPairs M P) (fun b => (A b).erase 0)

theorem dyadicRows_spec {M : ℕ} {P : Finset ℕ} {A : ℕ × ℕ → Finset ℤ}
    (hP : ∀ i ∈ P, i.Prime ∧ i ≠ 2) {x : Triple} (hx : x ∈ dyadicRows M P A) :
    (Good x ∧ a x ≠ 0) ∧ m x ∈ Icc (M:ℤ) (2*M) ∧ n x ∈ Icc (M:ℤ) (2*M) := by
  obtain ⟨⟨i,j⟩,hb,z,hz,rfl⟩ := mem_ofPairs.mp hx
  obtain ⟨hb,hi,hj⟩ := mem_filter.mp hb
  obtain ⟨hiP,hjP,hne⟩ := mem_offDiag.mp hb
  refine ⟨⟨good_of_oddPrimes z (hP i hiP).1 (hP j hjP).1 (hP i hiP).2 (hP j hjP).2 hne,
    (mem_erase.mp hz).1⟩,?_,?_⟩
  · apply mem_Icc.mpr; change (M:ℤ) ≤ i ∧ (i:ℤ) ≤ 2*M; exact_mod_cast mem_Icc.mp hi
  · apply mem_Icc.mpr; change (M:ℤ) ≤ j ∧ (j:ℤ) ≤ 2*M; exact_mod_cast mem_Icc.mp hj

def FiberCap (R : Finset Triple) (l : Triple → ℤ) (C : ℕ) : Prop :=
  ∀ k : ℤ, (R.filter (fun x => l x = k)).card ≤ C

theorem FiberCap.mono {S R : Finset Triple} {l : Triple → ℤ} {C : ℕ}
    (hc : FiberCap R l C) (hS : S ⊆ R) : FiberCap S l C :=
  fun k => (card_le_card (filter_subset_filter _ hS)).trans (hc k)

private theorem cap_of_chart (R : Finset Triple) (H : ℕ) (l : Triple → ℤ) (i : Fin 3)
    (hp : ∀ x ∈ R, m x % 2 = n x % 2) (he : ∀ x ∈ R, FrameLag.lag i (chart x) = l x)
    (hb : ∀ x ∈ R, l x ≠ 0 ∧ (l x).natAbs ≤ H) : FiberCap R l (4*(FrameLag.maxTau H)^2) := by
  intro k
  let S := R.filter (fun x => l x = k)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hempty | ⟨x,hx⟩
  · simp [hempty]
  obtain ⟨hxR,rfl⟩ := mem_filter.mp hx
  refine (card_le_card_of_injOn (t := FrameLag.fiber i (l x) (R.image chart)) chart ?_ ?_).trans
    (FrameLag.card_fiber_le_maxTau i _ (hb x hxR).1 (hb x hxR).2)
  · intro y hy
    obtain ⟨hyR,hey⟩ := mem_filter.mp hy
    exact FrameLag.mem_fiber.mpr ⟨mem_image_of_mem _ hyR,(he y hyR).trans hey⟩
  · exact (chart_injOn R hp).mono (by exact_mod_cast filter_subset (fun y => l y = l x) R)

/-- Uniform in *every* integer output, including zero and those outside the box.
Injecting the entire original triple (shift included) into half-chart slots 1,2
of `FrameLag.lag` avoids both an extra multiplicity and `maxTau (4*N)`. -/
theorem fiber_caps (R : Finset Triple) (N : ℕ) (hp : ∀ x ∈ R, m x % 2 = n x % 2)
    (hm : ∀ x ∈ R, lagMinus x ≠ 0 ∧ (lagMinus x).natAbs ≤ 2*N)
    (hh : ∀ x ∈ R, lagPlus x ≠ 0 ∧ (lagPlus x).natAbs ≤ 2*N) :
    FiberCap R lagMinus (4*(FrameLag.maxTau (2*N))^2) ∧
    FiberCap R lagPlus (4*(FrameLag.maxTau (2*N))^2) := by
  constructor
  · apply cap_of_chart R _ _ 1 hp _ hm
    exact fun x hx => congrArg (· * a x) (chart_minors (hp x hx)).2.1
  · apply cap_of_chart R _ _ 2 hp _ hh
    exact fun x hx => congrArg (· * a x) (chart_minors (hp x hx)).2.2.1

/-- Only the original atom cap on the retained set is paid. -/
theorem mass_le_card_mul (R : Finset Triple) (p : Triple → ℝ) {μ C : ℝ}
    (hm : μ ≤ ∑ x ∈ R, p x) (hc : ∀ x ∈ R, p x ≤ C) : μ ≤ (R.card:ℝ)*C :=
  hm.trans (by simpa only [nsmul_eq_mul] using sum_le_card_nsmul R p C hc)

theorem mass_div_le_card (R : Finset Triple) (p : Triple → ℝ) {μ C : ℝ} (hC : 0 < C)
    (hm : μ ≤ ∑ x ∈ R, p x) (hc : ∀ x ∈ R, p x ≤ C) : μ/C ≤ (R.card:ℝ) :=
  (div_le_iff₀ hC).mpr (mass_le_card_mul R p hm hc)

/-- Row and conditional shift weights may be dependent. This form pays the
product cap `K²/N` just once, with `D*H=N` and no normalization on `R`. -/
theorem card_of_joint_mass (R : Finset Triple) (p : ℤ × ℤ → ℝ) (q : ℤ × ℤ → ℤ → ℝ)
    {μ K D H N : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hH : 0 < H) (hN : D*H=N)
    (hp : ∀ x ∈ R, p (m x,n x) ≤ K/D)
    (hq : ∀ x ∈ R, 0 ≤ q (m x,n x) (a x) ∧ q (m x,n x) (a x) ≤ K/H)
    (hm : μ ≤ ∑ x ∈ R, p (m x,n x)*q (m x,n x) (a x)) : μ*N ≤ (R.card:ℝ)*K^2 := by
  have hn : 0 < N := hN ▸ mul_pos hD hH
  apply (le_div_iff₀ hn).mp
  rw [mul_div_assoc]
  apply mass_le_card_mul R _ hm
  intro x hx
  calc
    _ ≤ (K/D)*(K/H) := mul_le_mul (hp x hx) (hq x hx).2 (hq x hx).1 (div_nonneg hK hD.le)
    _ = K^2/N := by rw [div_mul_div_comm,hN,sq]

/-- Frequencies are signed turns on the original lags; the actual word sums
in `Bias.derivPeak` have positive-exponential *radian* arguments. -/
def Matched (R : Finset Triple) (N : ℕ) (g h : ℤ → ℂ) (τ : ℝ) (t : Triple → ℝ) : Prop :=
  ∀ x ∈ R,
    τ ≤ Bias.derivPeak N g (lagMinus x) (2*Real.pi*((eMinus (m x) (n x) : ℝ)*t x)) ∧
    τ ≤ Bias.derivPeak N h (lagPlus x) (2*Real.pi*(-((ePlus (m x) (n x) : ℝ)*t x)))

theorem Matched.mono {S R : Finset Triple} {N : ℕ} {g h : ℤ → ℂ} {τ : ℝ} {t : Triple → ℝ}
    (hm : Matched R N g h τ t) (hS : S ⊆ R) : Matched S N g h τ t := fun x hx => hm x (hS hx)

/-- `t = -freq`, once per triple, NOT two separately chosen signs or lifts.
In particular the third lag is not negated, only its frequency. -/
theorem raw_to_matched {R : Finset Triple} {N : ℕ} {g h : ℤ → ℂ} {τ : ℝ} {freq : Triple → ℝ}
    (hn : 0 < N) (hraw : Raw R N N g h τ freq) : Matched R N g h τ (fun x => -freq x) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  intro x hx
  obtain ⟨hm,hh⟩ := hraw x hx
  constructor <;> apply (le_div_iff₀ hp).mpr <;> rw [mul_comm τ]
  · have he (d : ℝ) : 2*Real.pi*(d * -freq x) = d*(-2*Real.pi*freq x) := by ring
    rw [he]; exact hm
  · have he (d : ℝ) : 2*Real.pi*(-(d * -freq x)) = -d*(-2*Real.pi*freq x) := by ring
    rw [he]; exact hh

/-- If the original word is supported in `box N`, a larger physical window in
f253 does not change its ordinary derivative sum. This uses the factor at `x`,
not an assertion that translation by the lag preserves the window. -/
theorem derivSum_restrict {N W : ℕ} (hNW : N ≤ W) {f : ℤ → ℂ}
    (hf : ∀ x ∉ Bias.box N, f x = 0) (k : ℤ) (ω : ℝ) :
    Bias.derivSum W f k ω = Bias.derivSum N f k ω := by
  symm
  apply sum_subset
  · intro x hx; rw [Bias.mem_box] at hx ⊢; omega
  · intro x _ hx; simp [hf x hx]

theorem Raw.restrict {R : Finset Triple} {W N : ℕ} {g h : ℤ → ℂ} {τ : ℝ} {freq : Triple → ℝ}
    (hr : Raw R W N g h τ freq) (hNW : N ≤ W) (hg : ∀ x ∉ Bias.box N, g x = 0)
    (hh : ∀ x ∉ Bias.box N, h x = 0) : Raw R N N g h τ freq := by
  intro x hx
  simpa only [derivSum_restrict hNW hg, derivSum_restrict hNW hh] using hr x hx

/-- Positive height on a supported word recovers the `2*N` range for free. -/
theorem lag_bound_of_peak {N : ℕ} {f : ℤ → ℂ} (hf : ∀ x ∉ Bias.box N, f x = 0)
    {k : ℤ} {ω : ℝ} (hp : 0 < Bias.derivPeak N f k ω) : k.natAbs ≤ 2*N := by
  have hk : k ∈ Bias.box (2*N) := by
    by_contra hn
    simp [Bias.derivPeak, Bias.derivSum_off hf hn] at hp
  have hb : (k.natAbs:ℤ) ≤ ((2*N:ℕ):ℤ) := by
    rw [Int.natCast_natAbs]; exact abs_le.mpr (Bias.mem_box.mp hk)
  exact_mod_cast hb

/-- Both cap hypotheses for graph selection, derived from positive simultaneous
ordinary peaks and an unchanged nonzero shift on each good original row. -/
theorem Matched.caps {R : Finset Triple} {N : ℕ} {g h : ℤ → ℂ} {τ : ℝ} {t : Triple → ℝ}
    (hits : Matched R N g h τ t) (hτ : 0 < τ)
    (hg : ∀ x ∉ Bias.box N, g x = 0) (hh : ∀ x ∉ Bias.box N, h x = 0)
    (hrow : ∀ x ∈ R, Good x ∧ a x ≠ 0) :
    FiberCap R lagMinus (4*(FrameLag.maxTau (2*N))^2) ∧
    FiberCap R lagPlus (4*(FrameLag.maxTau (2*N))^2) := by
  apply fiber_caps R N (fun x hx => (hrow x hx).1.parity)
  · intro x hx
    obtain ⟨hr,ha⟩ := hrow x hx
    exact ⟨(hr.lags_ne ha).1, lag_bound_of_peak hg (hτ.trans_le (hits x hx).1)⟩
  · intro x hx
    obtain ⟨hr,ha⟩ := hrow x hx
    exact ⟨(hr.lags_ne ha).2, lag_bound_of_peak hh (hτ.trans_le (hits x hx).2)⟩

/-- On the SAME retained `R`, signed matched peaks, original-row cardinality
and the two required projection caps. No first-moment, tail or ray claim. -/
theorem prepare {R : Finset Triple} {N : ℕ} {g h : ℤ → ℂ} {τ μ C : ℝ} {freq : Triple → ℝ}
    (p : Triple → ℝ) (hn : 0 < N) (hτ : 0 < τ) (hC : 0 < C)
    (hrow : ∀ x ∈ R, Good x ∧ a x ≠ 0) (hg : ∀ x ∉ Bias.box N, g x = 0)
    (hh : ∀ x ∉ Bias.box N, h x = 0) (hm : μ ≤ ∑ x ∈ R, p x) (hc : ∀ x ∈ R, p x ≤ C)
    (hraw : Raw R N N g h τ freq) :
    μ/C ≤ (R.card:ℝ) ∧ FiberCap R lagMinus (4*(FrameLag.maxTau (2*N))^2) ∧
    FiberCap R lagPlus (4*(FrameLag.maxTau (2*N))^2) ∧ Matched R N g h τ (fun x => -freq x) := by
  have hits := raw_to_matched hn hraw
  obtain ⟨h₁,h₂⟩ := hits.caps hτ hg hh hrow
  exact ⟨mass_div_le_card R p hC hm hc,h₁,h₂,hits⟩

end
end Erdos773.MiddleInput
