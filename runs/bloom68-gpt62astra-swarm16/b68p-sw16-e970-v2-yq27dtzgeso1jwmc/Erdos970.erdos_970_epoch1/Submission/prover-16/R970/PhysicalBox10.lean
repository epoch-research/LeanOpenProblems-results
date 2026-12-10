import Submission.R970.GraphConsumer10

/-! # Coherent phase representatives and the physical rows of a rough dyadic box

The arithmetic for `RowData`, for the *physical* cap, and for the short-modulus
CRT fields of `ColumnEndpointData` is derived from squarefreeness and roughness
of the actual parent. There is no assumption on the phases of any short prime.
-/
namespace Erdos970.PhysicalBox10
open GraphBridge GraphConsumer Annulus F185 Finset Filter Real
noncomputable section

/-- A common labeling on primes, represented at each nonzero squarefree product.
There are no conditions on representatives at nonsquarefree moduli. -/
structure Phase (r label : ℕ → ℕ) : Prop where
  digit : ∀ d, Squarefree d → r d < d
  test : ∀ d, Squarefree d → ∀ p, p.Prime → p ∣ d → r d ≡ label p [MOD p]

/-- The composite residue inherits every squarefree lower row's residue. -/
theorem Phase.of_dvd {r label : ℕ → ℕ} (ph : Phase r label) {u d : ℕ} (hd : Squarefree d)
    (hu : u ∣ d) : r d ≡ r u [MOD u] := by
  have sq := hd.squarefree_of_dvd hu
  refine (modEq_squarefree sq).mpr (fun p hp => ?_)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpu := Nat.dvd_of_mem_primeFactors hp
  exact (ph.test d hd p hprime (hpu.trans hu)).trans (ph.test u sq p hprime hpu).symm

/-- Signed shifts, including negative residues, represented without any period
sum or dependence on a fixed ambient primorial. -/
def shift (z : ℤ) (d : ℕ) : ℕ := (z : ZMod d).val

theorem shift_modEq {d : ℕ} (hd : 0 < d) (z : ℤ) : (shift z d : ℤ) ≡ z [ZMOD (d : ℤ)] := by
  let : NeZero d := ⟨hd.ne'⟩
  exact (ZMod.intCast_eq_intCast_iff ..).mp (by simp [shift])

theorem shift_phase (z : ℤ) : Phase (shift z) (shift z) := by
  refine ⟨fun d hd => ?_, fun d hd p hp hv => ?_⟩
  · let : NeZero d := ⟨hd.ne_zero⟩
    exact ZMod.val_lt _
  · have hdp : (p : ℤ) ∣ d := by exact_mod_cast hv
    exact Int.natCast_modEq_iff.mp (((shift_modEq (Nat.pos_of_ne_zero hd.ne_zero) z).of_dvd hdp).trans
      (shift_modEq hp.pos z).symm)

/-- For arbitrary labels one may choose canonical simultaneous representatives.
This uses only CRT and does not assume the phase law. -/
theorem exists_phase (label : ℕ → ℕ) : ∃ r, Phase r label := by
  classical
  have ex (d : ℕ) (hd : Squarefree d) : ∃ v < d, ∀ p, p.Prime → p ∣ d → v ≡ label p [MOD p] := by
    obtain ⟨v,hv,_,he⟩ := exists_joint_rep 0 label (d:=1) Nat.zero_lt_one hd (Nat.coprime_one_left d)
    exact ⟨v, by simpa using hv, fun p hp hpd => he p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne_zero⟩)⟩
  let r (d : ℕ) := if hd : Squarefree d then (ex d hd).choose else 0
  exact ⟨r, fun d hd => by simpa [r,hd] using (ex d hd).choose_spec.1,
    fun d hd => by simpa [r,hd] using (ex d hd).choose_spec.2⟩

/-- At this coarse cut both the full cube and the annular mark tests lie below
all factors of the rough dyadic parents. Works already at `Q=2`. -/
theorem small_prime {Q : ℝ} (hQ : 2 ≤ Q) {p : ℕ} (hp : p ∈ inner Q ∪ marks Q) :
    p.Prime ∧ (p : ℝ) ≤ Q^(0.8 : ℝ) := by
  have hQ₀ : 0 < Q := by linarith
  have hQ₁ : 1 ≤ Q := by linarith
  rcases mem_union.mp hp with hf | he
  · obtain ⟨hle, hpr⟩ := (mem_primes (rpow_nonneg (by positivity) _)).mp hf
    refine ⟨hpr, hle.trans ?_⟩
    calc
      (2*Q)^(1/3 : ℝ) ≤ (Q^2)^(1/3 : ℝ) := Real.rpow_le_rpow (by positivity)
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hQ hQ₀.le) (by norm_num)
      _ = Q^((2:ℕ)*(1/3:ℝ)) := (Real.rpow_natCast_mul hQ₀.le ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ₁ (by norm_num)
  · obtain ⟨hle, hpr⟩ := (mem_primes (rpow_nonneg hQ₀.le _)).mp (mem_sdiff.mp he).1
    exact ⟨hpr, hle.trans (Real.rpow_le_rpow_of_exponent_le hQ₁ (by norm_num))⟩

/-- The genuine geometric properties of every leaf of the producer. Both bounds
include their endpoints. No sorting or disjointness of the family is assumed. -/
structure Leaf {γ : Type*} (b : Box ℕ γ) (H : ℕ) (Q : ℝ) (P : ℕ) (g : γ) : Prop where
  low : (H : ℝ)/(2*Q) ≤ b.parent P g
  high : (b.parent P g : ℝ) ≤ H/Q
  sq : Squarefree (b.parent P g)
  rough : ∀ p, p.Prime → p ∣ b.parent P g → Q^(0.8 : ℝ) < (p : ℝ)

namespace Leaf
variable {γ : Type*} {b : Box ℕ γ} {H P : ℕ} {Q : ℝ} {g : γ}

theorem pos (leaf : Leaf b H Q P g) : 0 < b.parent P g := Nat.pos_of_ne_zero leaf.sq.ne_zero

theorem coprime (leaf : Leaf b H Q P g) (hQ : 2 ≤ Q) {p : ℕ} (hp : p ∈ inner Q ∪ marks Q) :
    (b.parent P g).Coprime p := by
  obtain ⟨hpr,hle⟩ := small_prime hQ hp
  exact (hpr.coprime_iff_not_dvd.mpr fun hh => (leaf.rough _ hpr hh).not_ge hle).symm

theorem width (leaf : Leaf b H Q P g) (hQ : 0 < Q) : Q ≤ (H : ℝ)/b.parent P g ∧
    (H : ℝ)/b.parent P g ≤ 2*Q := by
  have hd : 0 < (b.parent P g : ℝ) := Nat.cast_pos.mpr leaf.pos
  exact ⟨(le_div_iff₀ hd).mpr ((mul_comm ..).trans_le ((le_div_iff₀ hQ).mp leaf.high)),
    (div_le_iff₀ hd).mpr (((div_le_iff₀ (by positivity)).mp leaf.low).trans_eq (mul_comm ..))⟩

/-- All actual lane CRT fields, using just `r (d*h)` and the *same* common phase.
No assumption of endpoint mixing is hidden in the residue choice. -/
theorem crt (leaf : Leaf b H Q P g) {r label : ℕ → ℕ} (ph : Phase r label) (hQ : 2 ≤ Q)
    {h : ℕ} (sq : Squarefree h) (sup : h.primeFactors ⊆ inner Q ∪ marks Q) :
    let d := b.parent P g
    d.Coprime h ∧ r (d*h) ≡ r d [MOD d] ∧ ∀ p ∈ h.primeFactors, r (d*h) ≡ label p [MOD p] := by
  let d := b.parent P g
  have hc : d.Coprime h := by
    rw [← Nat.prod_primeFactors_of_squarefree sq]
    exact Nat.coprime_prod_right_iff.mpr (fun p hp => leaf.coprime hQ (sup hp))
  have hh : Squarefree (d*h) := (Nat.squarefree_mul hc).mpr ⟨leaf.sq,sq⟩
  exact ⟨hc,ph.of_dvd hh (dvd_mul_right ..), fun p hp => ph.test _ hh p
    (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left ..))⟩

end Leaf

variable {γ : Type*} {b : Box ℕ γ} {H : ℕ} {R Q L : ℝ} {J K : ℕ} {r label : ℕ → ℕ}

/-- Construct `OffData` from JUST the signed two-endpoint tests on `r (d*h)`.
The lower bound on the width, the residue law, CRT coprimality and positivity
come from the original leaf certificate, not from the inverse theorem. -/
theorem offData_of_tests (ph : Phase r label) (hQ : 2 ≤ Q) (O exc : Finset ℕ)
    (sub : O ⊆ b.ps) (leaf : ∀ P ∈ b.ps, ∀ g ∈ b.gs, Leaf b H Q P g)
    (tested : ∀ P ∈ O, P ∉ exc → ∀ h, Squarefree h → h.primeFactors ⊆ inner Q ∪ marks Q →
      h ≤ ⌊Q⌋₊^J → EndpointTests b.gs H (fun g => b.parent P g*h) (fun g => r (b.parent P g*h)) L K) :
    OffData J K L Q b H r label O exc := by
  refine fun P hP hn => ⟨fun g h => r (b.parent P g * h), ?_⟩
  exact ⟨fun g hg => (leaf P (sub hP) g hg).pos,
    fun g hg => ((leaf P (sub hP) g hg).width (by linarith)).1,
    fun _ sq sup _ g hg => (leaf P (sub hP) g hg).crt ph hQ sq sup,
    tested P hP hn⟩

/-- No physical cap assumption on retained boxes. -/
theorem capped (rates : Rates) (D : EndpointColumnBounds J K L Q rates.c₁ rates.C)
    (leaf : ∀ P ∈ b.ps, ∀ g ∈ b.gs, Leaf b H Q P g) (hQ : 2 ≤ Q) (start : ℕ) :
    b.Capped rates (Q / log Q) (siteCount (sites start H Q r label)) := by
  intro P hP g hg
  have ll := leaf P hP g hg
  exact D.cap start H _ _ _ ll.pos (ll.width (by linarith)).2
    (fun p hp => ll.coprime hQ (mem_union_left _ hp))

end
end Erdos970.PhysicalBox10
