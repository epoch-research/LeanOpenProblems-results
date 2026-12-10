import Submission.Proof.Work13.ProbeChoice
import Submission.Proof.W9.OffEnd
import Submission.Proof.TopJoin3

/-!
# From the physical prime-probe supply to a signed interval hole

`allTiny` contains *all* small off-center unramified primes, not just those in the
putative cover. The lower supplier can thus be independent of the cover's prime set.
The local chart on `[1,H]` uses the single label `a0=-A`, where `A` is the arbitrary
absolute signed origin. No estimate on `A` is assumed.
-/

set_option autoImplicit false

namespace Probe13

open Finset Filter

/-- Every off-center nonramified prime up to the inclusive cutoff. -/
def allTiny (z v : ℕ) (u a0 : ℤ) : Finset ℕ :=
  (Nat.primesLE z).filter fun p => ¬(p:ℤ) ∣ (v:ℤ)*a0-u ∧ ¬p ∣ multiplier v u a0

@[simp] theorem mem_allTiny {p z v : ℕ} {u a0 : ℤ} :
    p ∈ allTiny z v u a0 ↔ p ≤ z ∧ p.Prime ∧ ¬(p:ℤ) ∣ (v:ℤ)*a0-u ∧ ¬p ∣ multiplier v u a0 := by
  simp [allTiny, Nat.mem_primesLE, and_assoc]

theorem screened_sub_allTiny {P : Finset ℕ} {z v : ℕ} {u a0 : ℤ}
    (hp : ∀ p ∈ P, p.Prime) : screened P v (multiplier v u a0) z u a0 ⊆ allTiny z v u a0 := by
  intro p h
  obtain ⟨hP,hz,h,hb⟩ := mem_screened.mp h
  exact mem_allTiny.mpr ⟨hz,hp p hP,h,hb⟩

/-- With a common row label, the Euler density in the signed CRT theorem is the
same one as in the physical endgame (not `1/p` at all primes). -/
theorem density_eq (v p : ℕ) : Erdos970.RationalProbe.g v p = W9.g v p := by
  simp only [Erdos970.RationalProbe.g, W9.g, one_div]

/-- Finite lower data in the relative `[1,H]` integer coordinates. -/
structure SiteSupply (H z v m : ℕ) (u a0 : ℤ) (T : Finset ℕ) (c : ℝ) (sig : ℤ) (Y : Finset ℤ) : Prop where
  sign : sig = 1 ∨ sig = -1
  interval : Y ⊆ Icc 1 (H : ℤ)
  witness : ∀ n ∈ Y, ∃ t : ℕ, t.Prime ∧ z < t ∧ (v:ℤ)*n-u=sig*(m:ℤ)*t ∧
    ∀ p ∈ T, ¬ n ≡ a0 [ZMOD (p:ℤ)]
  count : c * W9.probeScale H v T ≤ (Y.card : ℝ)

theorem inputs_of_sites {P T : Finset ℕ} {H v z : ℕ} {u a0 sig : ℤ} {Y : Finset ℤ} {c : ℝ}
    (hv : 0 < v) (hlo : screened P v (multiplier v u a0) z u a0 ⊆ T)
    (hhi : T ⊆ allTiny z v u a0)
    (h : SiteSupply H z v (multiplier v u a0) u a0 T c sig Y) :
    W9.ProbeInputs 0 H v (multiplier v u a0) z u sig P T (fun _ => a0) Y c := by
  refine ⟨hv, multiplier_cases ..,multiplier_coprime ..,fun hm => (multiplier_eq_two.mp hm).2,
    h.sign,fun p hp => (mem_filter.mp (hhi hp)).1,?_,fun p hp => (mem_allTiny.mp (hhi hp)).2.2.1,
    fun p hp => (mem_allTiny.mp (hhi hp)).2.2.2,?_,?_,h.witness,h.count⟩
  · intro hv2 ht
    obtain ⟨_,_,hn,hb⟩ := mem_allTiny.mp (hhi ht)
    have he := multiplier_eq_two.mpr ⟨hv2, by simpa using hn⟩
    exact hb (by rw [he])
  · intro p hp hpz hoff hpm
    apply hlo
    exact mem_screened.mpr ⟨hp,hpz,hoff,hpm⟩
  · intro n hn
    obtain ⟨h1,hH⟩ := mem_Icc.mp (h.interval hn)
    exact mem_Ioc.mpr ⟨by omega,by simpa using hH⟩

theorem selectedOff_eq_mass (a : ℝ) (X : ℕ) (A u : ℤ) (v : ℕ) (P : Finset ℕ) :
    JacobJoin3.selectedOff a X A u v P =
      W9.recipMass ((W9.probeOff P v u (fun _ => -A)).filter fun p : ℕ =>
        (X:ℝ)^a ≤ (p:ℝ) ∧ (p:ℝ) < Real.sqrt X) := by
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp [W9.probeOff, and_comm, and_assoc, and_left_comm]

/-- Alternative sector-level adapter: the sieved set may be any `T` lying between
the tiny selected off primes and *all* tiny off primes. Both cutoff inequalities are literal. -/
theorem eventually_hole_of_sites {a c C : ℝ} (ha : 0 < a) (ha' : a ≤ 1/20000)
    (hc : 0 < c) (hC : 0 < C) : ∃ ν > (0:ℝ), ∀ᶠ H : ℕ in atTop,
    ∀ (A u : ℤ) (v : ℕ) (P T : Finset ℕ) (sig : ℤ) (Y : Finset ℤ),
      (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ C * Real.sqrt H → 0 < v →
      screened P v (multiplier v u (-A)) (W9.smallCut a H) u (-A) ⊆ T →
      T ⊆ allTiny (W9.smallCut a H) v u (-A) →
      SiteSupply H (W9.smallCut a H) v (multiplier v u (-A)) u (-A) T c sig Y →
      JacobJoin3.selectedOff a H A u v P ≤ ν →
      ∃ n ∈ Y, n ∈ Ioc 0 (H:ℤ) ∧ ∀ p ∈ P, ¬ n ≡ -A [ZMOD (p:ℤ)] := by
  obtain ⟨ν,hν,he⟩ := W9.escape_of_probe_supply ha ha' hc hC
  refine ⟨ν,hν,?_⟩
  filter_upwards [he] with H hH
  intro A u v P T sig Y hP hk hv hlo hhi h hmass
  rw [selectedOff_eq_mass] at hmass
  simpa only [zero_add] using
    hH (0:ℤ) P (fun _ => -A) v (multiplier v u (-A)) u sig T Y hP hk
      (inputs_of_sites hv hlo hhi h) hmass

/-- This statement only involves the probe parameters, not the cover or its size. -/
abbrev UniformSupply (a c : ℝ) (K : ℕ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ (v : ℕ) (u a0 : ℤ), 0 < v → IsCoprime u (v:ℤ) →
    (v:ℝ) ≤ (Real.log H)^K → |(u:ℝ)| ≤ (H:ℝ)*(Real.log H)^K →
    ∃ (sig : ℤ) (Y : Finset ℤ), SiteSupply H (W9.smallCut a H) v (multiplier v u a0)
      u a0 (allTiny (W9.smallCut a H) v u a0) c sig Y

/-- Physical lower supply in the all-tiny sieve implies the literal selected-band hole
needed by the near-center/height join, for every bounded-size prime family. -/
theorem probeLaw_of_supply {a c C : ℝ} (ha : 0 < a) (ha' : a ≤ 1/20000) (hc : 0 < c)
    (hC : 0 < C) (K : ℕ) (hs : UniformSupply a c K) :
    ∃ ν > (0:ℝ), ∀ᶠ H : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ) (u : ℤ) (v : ℕ),
      (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ C * Real.sqrt H → 0 < v → IsCoprime u (v:ℤ) →
      (v:ℝ) ≤ (Real.log H)^K → |(u:ℝ)| ≤ (H:ℝ)*(Real.log H)^K →
      JacobJoin3.selectedOff a H A u v P ≤ ν →
      ∃ n ∈ Ioc 0 (H:ℤ), ∀ p ∈ P, ¬ n ≡ -A [ZMOD (p:ℤ)] := by
  obtain ⟨ν,hν,he⟩ := eventually_hole_of_sites ha ha' hc hC
  refine ⟨ν,hν,?_⟩
  filter_upwards [he, hs] with H hH hS
  intro A P u v hP hcard hv hred hden hnum hmass
  obtain ⟨sig,Y,hw⟩ := hS v u (-A) hv hred hden hnum
  obtain ⟨n,_,hn,hf⟩ := hH A u v P _ sig Y hP hcard hv (screened_sub_allTiny hP)
    Subset.rfl hw hmass
  exact ⟨n,hn,hf⟩

end Probe13
