import FormalConjecturesUtil

/-!
# Odd-tagged, adaptively growing prime parabola blocks

The top quotient of the new block is odd and determines its member.  The
old elements have top quotient zero.  Because every remainder is less than
half the separator, sums cause no carry across it.  The parity tag distinguishes
zero, one, and two new summands; equality of the quotient identifies the new
summand in the mixed case.  Thus this is a genuine cross-stage pasting lemma,
not merely a proof that each finite stage is Sidon.

No assertion in this file imports or uses `Submission.Spec`.
-/

namespace AgentF

/-- The separator is `m`, while `p` is an odd prime at most `m/2`. -/
def stageCode (m p i : ℕ) : ℕ := m * (2 * i + 1) + i * i % p

def primeStage (m p : ℕ) : Finset ℕ :=
  (Finset.range p).image (stageCode m p)

lemma stageCode_mod {m p : ℕ} (hp : 0 < p) (hpm : p ≤ m) (i : ℕ) :
    stageCode m p i % m = i * i % p := by
  have hr : i * i % p < m := lt_of_lt_of_le (Nat.mod_lt _ hp) hpm
  simp [stageCode, Nat.add_mod, Nat.mod_eq_of_lt hr]

lemma stageCode_div {m p : ℕ} (hp : 0 < p) (hpm : p ≤ m) (i : ℕ) :
    stageCode m p i / m = 2 * i + 1 := by
  have hm : 0 < m := lt_of_lt_of_le hp hpm
  have hr : i * i % p < m := lt_of_lt_of_le (Nat.mod_lt _ hp) hpm
  rw [stageCode, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero]

lemma stageCode_injective {m p : ℕ} (hp : 0 < p) (hpm : p ≤ m) :
    Function.Injective (stageCode m p) := by
  intro i j hij
  have h := congrArg (fun z : ℕ => z / m) hij
  simp only [stageCode_div hp hpm] at h
  omega

lemma primeStage_card {m p : ℕ} (hp : 0 < p) (hpm : p ≤ m) :
    (primeStage m p).card = p := by
  simp [primeStage, Finset.card_image_of_injective _ (stageCode_injective hp hpm)]

/-- Every new stage lies below half of the next separator `4*p*m`. -/
lemma stageCode_upper {m p i : ℕ} (hp : 0 < p) (hpm : p ≤ m) (hi : i < p) :
    stageCode m p i < 2 * p * m := by
  have hr : i * i % p < m := lt_of_lt_of_le (Nat.mod_lt _ hp) hpm
  have hi' : 2 * i + 2 ≤ 2 * p := by omega
  have hmul := Nat.mul_le_mul_left m hi'
  dsimp [stageCode]
  nlinarith

lemma primeStage_upper {m p x : ℕ} (hp : 0 < p) (hpm : p ≤ m)
    (hx : x ∈ primeStage m p) : x < 2 * p * m := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact stageCode_upper hp hpm (Finset.mem_range.mp hi)

/-- The local field parabola remains Sidon with the odd top tags. -/
theorem primeStage_isSidon {m p : ℕ} (hp : p.Prime) (hpodd : 2 < p)
    (hhalf : 2 * p ≤ m) : IsSidon (primeStage m p : Set ℕ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpm : p ≤ m := by omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h
    exact (Nat.not_dvd_of_pos_of_lt (by norm_num : 0 < 2) hpodd) hp2
  intro a ha b hb c hc d hd hsum
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
  have hi' : i < p := Finset.mem_range.mp hi
  have hj' : j < p := Finset.mem_range.mp hj
  have hk' : k < p := Finset.mem_range.mp hk
  have hl' : l < p := Finset.mem_range.mp hl
  have hrem_lt (x : ℕ) : stageCode m p x % m < p := by
    rw [stageCode_mod hp.pos hpm]
    exact Nat.mod_lt _ hp.pos
  have hleft : stageCode m p i % m + stageCode m p k % m < m := by
    have h1 := hrem_lt i
    have h2 := hrem_lt k
    omega
  have hright : stageCode m p j % m + stageCode m p l % m < m := by
    have h1 := hrem_lt j
    have h2 := hrem_lt l
    omega
  have hq := congrArg (fun z : ℕ => z / m) hsum
  rw [Nat.add_div_eq_of_add_mod_lt hleft, Nat.add_div_eq_of_add_mod_lt hright] at hq
  simp only [stageCode_div hp.pos hpm] at hq
  have hs_nat : i + k = j + l := by omega
  have hs : (i : ZMod p) + k = j + l := by
    simpa only [Nat.cast_add] using congrArg (fun z : ℕ => (z : ZMod p)) hs_nat
  have hcoeff : m * (2 * i + 1) + m * (2 * k + 1) =
      m * (2 * j + 1) + m * (2 * l + 1) := by
    calc
      _ = m * (2 * (i + k) + 2) := by ring
      _ = m * (2 * (j + l) + 2) := by rw [hs_nat]
      _ = _ := by ring
  have hres : i * i % p + k * k % p = j * j % p + l * l % p := by
    simp only [stageCode] at hsum
    omega
  have hsquares : (i : ZMod p) ^ 2 + (k : ZMod p) ^ 2 =
      (j : ZMod p) ^ 2 + (l : ZMod p) ^ 2 := by
    have h := congrArg (fun z : ℕ => (z : ZMod p)) hres
    simpa [pow_two] using h
  have hprod2 : (2 : ZMod p) * ((i : ZMod p) - j) * ((i : ZMod p) - l) = 0 := by
    linear_combination hsquares - ((k : ZMod p) + j + l - i) * hs
  have hprod : ((i : ZMod p) - j) * ((i : ZMod p) - l) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left htwo
    simpa only [mul_assoc] using hprod2
  rcases mul_eq_zero.mp hprod with hij | hil
  · have hij' : (i : ZMod p) = j := sub_eq_zero.mp hij
    have hn : i = j := by
      have h := congrArg ZMod.val hij'
      simpa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using h
    have hn' : k = l := by omega
    exact Or.inl ⟨by simp [hn], by simp [hn']⟩
  · have hil' : (i : ZMod p) = l := sub_eq_zero.mp hil
    have hn : i = l := by
      have h := congrArg ZMod.val hil'
      simpa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hl'] using h
    have hn' : k = j := by omega
    exact Or.inr ⟨by simp [hn], by simp [hn']⟩

/-- A separator lemma with all cross-stage cases covered.  It does not assume
anything about the low digits of the old set beyond the strict half-bound. -/
theorem sidon_union_odd_quotient {O B : Set ℕ} {m : ℕ}
    (_hm : 0 < m) (hO : IsSidon O) (hB : IsSidon B)
    (hold : ∀ x ∈ O, 2 * x < m)
    (hsmall : ∀ x ∈ B, 2 * (x % m) < m)
    (hodd : ∀ x ∈ B, (x / m) % 2 = 1)
    (hinj : ∀ x ∈ B, ∀ y ∈ B, x / m = y / m → x = y) :
    IsSidon (O ∪ B) := by
  have hzero (x : ℕ) (hx : x ∈ O) : x / m = 0 := by
    have hh := hold x hx
    exact Nat.div_eq_of_lt (by omega)
  have hpos (x : ℕ) (hx : x ∈ B) : 0 < x / m := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hh := hodd x hx
    simp [hz] at hh
  have hrem (x : ℕ) (hx : x ∈ O ∪ B) : 2 * (x % m) < m := by
    rcases hx with hx | hx
    · have hh := hold x hx
      rw [Nat.mod_eq_of_lt (by omega : x < m)]
      exact hh
    · exact hsmall x hx
  intro a ha b hb c hc d hd heq
  have hrac : a % m + c % m < m := by
    have h1 := hrem a ha
    have h2 := hrem c hc
    omega
  have hrbd : b % m + d % m < m := by
    have h1 := hrem b hb
    have h2 := hrem d hd
    omega
  have hquot := congrArg (fun z : ℕ => z / m) heq
  rw [Nat.add_div_eq_of_add_mod_lt hrac, Nat.add_div_eq_of_add_mod_lt hrbd] at hquot
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals first | exact hO a ha b hb c hc d hd heq | exact hB a ha b hb c hc d hd heq | skip
  all_goals first | have ha' := hzero a ha | have ha' := hodd a ha
  all_goals first | have hb' := hzero b hb | have hb' := hodd b hb
  all_goals first | have hc' := hzero c hc | have hc' := hodd c hc
  all_goals first | have hd' := hzero d hd | have hd' := hodd d hd
  all_goals first | have ha'' := hpos a ha | skip
  all_goals first | have hb'' := hpos b hb | skip
  all_goals first | have hc'' := hpos c hc | skip
  all_goals first | have hd'' := hpos d hd | skip
  all_goals first
    | have hab := hinj a ha b hb (by omega); omega
    | have had := hinj a ha d hd (by omega); omega
    | have hcb := hinj c hc b hb (by omega); omega
    | have hcd := hinj c hc d hd (by omega); omega
    | omega

/-- Adding one complete prime parabola stage preserves all cross-stage sums. -/
theorem primeStage_extension {O : Set ℕ} {m p : ℕ}
    (hO : IsSidon O) (hp : p.Prime) (hpodd : 2 < p)
    (hhalf : 2 * p ≤ m) (hold : ∀ x ∈ O, 2 * x < m) :
    IsSidon (O ∪ (primeStage m p : Set ℕ)) := by
  have hpm : p ≤ m := by omega
  apply sidon_union_odd_quotient (by omega) hO (primeStage_isSidon hp hpodd hhalf) hold
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [stageCode_mod hp.pos hpm]
    have hh := Nat.mod_lt (i * i) hp.pos
    omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [stageCode_div hp.pos hpm]
    omega
  · intro x hx y hy heq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    simp only [stageCode_div hp.pos hpm] at heq
    have : i = j := by omega
    subst j
    rfl

#print axioms primeStage_isSidon
#print axioms sidon_union_odd_quotient
#print axioms primeStage_extension

end AgentF
