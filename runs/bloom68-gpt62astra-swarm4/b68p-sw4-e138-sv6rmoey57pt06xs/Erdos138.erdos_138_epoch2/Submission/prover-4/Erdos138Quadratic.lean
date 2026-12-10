import FormalConjecturesUtil

/-!
# Fibers and encodings of quadratic signature paths

`Equation` allows independent constant and linear coefficients on each primary label. Its
nonzero quadratic coefficient bounds exact fiber sizes, and the same argument works in a
prime field when reduction preserves that coefficient and the distinct time indices.
-/

namespace Erdos138.Quadratic

variable {k H U V K P : ℕ} {f g : Fin k → ℕ} {B D : ℕ → ℤ}

/-- The quadratic identity, with the common denominator cleared. -/
def Equation (f g : Fin k → ℕ) (H U : ℕ) (B D : ℕ → ℤ) : Prop :=
  ∀ t : Fin k, (H : ℤ)^2 * (g t : ℤ) =
    (U : ℤ) * (t.val : ℤ)^2 + B (f t) * (t.val : ℤ) + D (f t)

/-- The distinct exact keys on the selected primary labels. -/
def keys (f g : Fin k → ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun t => f t ∈ S).image fun t => (f t, g t)

/-- The selected keys after reducing the second component modulo the label's modulus. -/
def modKeys (f g : Fin k → ℕ) (p : ℕ → ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  keys f (fun t => g t % p (f t)) S

/-- In any domain, three different inputs cannot give the same value of a genuine quadratic:
subtract at the first input and cancel the two nonzero differences. -/
private theorem quadratic_card_le {ι R : Type*} [CommRing R] [IsDomain R]
    (A : Finset ι) (x : ι → R) (hx : Function.Injective x) {a b c d : R}
    (ha : a ≠ 0) (h : ∀ i ∈ A, a * (x i)^2 + b * x i + c = d) : A.card ≤ 2 := by
  by_contra! hc
  obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := Finset.two_lt_card_iff.mp hc
  have slope (v : ι) (hv : v ∈ A) (hiv : i ≠ v) : a * (x i + x v) + b = 0 := by
    have hprod : (x i - x v) * (a * (x i + x v) + b) = 0 := by
      linear_combination h i hi - h v hv
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (fun e => hiv (hx e)))
  have hprod : a * (x j - x l) = 0 := by
    linear_combination slope j hj hij - slope l hl hil
  exact hjl (hx (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left ha)))

/-- No exact key has more than two occurrences. -/
theorem exact_fiber_le_two (hU : 0 < U) (he : Equation f g H U B D) (s z : ℕ) :
    (Finset.univ.filter (fun t : Fin k => (f t, g t) = (s, z))).card ≤ 2 := by
  apply quadratic_card_le _ (fun t : Fin k => (t.val : ℤ))
      (fun _ _ e => Fin.ext (Int.ofNat.inj e)) (a := (U : ℤ)) (b := B s) (c := D s)
      (d := (H : ℤ)^2 * (z : ℤ)) (by exact_mod_cast hU.ne')
  intro t ht
  obtain ⟨hs, hz⟩ := Prod.mk.inj (Finset.mem_filter.mp ht).2
  simpa only [hs, hz] using (he t).symm

private theorem equation_zmod (q : ℕ) (he : Equation f g H U B D) (t : Fin k) :
    (H : ZMod q)^2 * (g t : ZMod q) =
      (U : ZMod q) * (t.val : ZMod q)^2 + (B (f t) : ZMod q) * (t.val : ZMod q) +
        (D (f t) : ZMod q) := by
  simpa using congrArg (Int.castRingHom (ZMod q)) (he t)

/-- If `q > k` is prime and does not annihilate `U`, reduction of the second coordinate
modulo `q` also gives at most two occurrences per key. -/
theorem mod_fiber_le_two {q : ℕ} (hq : q.Prime) (hkq : k < q) (hn : ¬ q ∣ U)
    (he : Equation f g H U B D) (s z : ℕ) :
    (Finset.univ.filter (fun t : Fin k => (f t, g t % q) = (s, z))).card ≤ 2 := by
  let : Fact q.Prime := ⟨hq⟩
  have hx : Function.Injective (fun t : Fin k => (t.val : ZMod q)) := by
    intro i j e
    exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt (i.isLt.trans hkq),
      ZMod.val_natCast_of_lt (j.isLt.trans hkq)] using congrArg ZMod.val e)
  apply quadratic_card_le _ _ hx (a := (U : ZMod q)) (b := (B s : ZMod q))
      (c := (D s : ZMod q)) (d := (H : ZMod q)^2 * (z : ZMod q))
      (fun e => hn ((ZMod.natCast_eq_zero_iff ..).mp e))
  intro t ht
  obtain ⟨hs, hz⟩ := Prod.mk.inj (Finset.mem_filter.mp ht).2
  have hz' : (g t : ZMod q) = (z : ZMod q) := by
    rw [← ZMod.natCast_mod (g t) q, hz]
  simpa only [hs, hz'] using (equation_zmod q he t).symm

/-- The fiber lemma with a modulus that varies by label. Only the modulus of the specified
label needs to satisfy the assumptions. -/
theorem modKeys_fiber_le_two (p : ℕ → ℕ) (s z : ℕ) (hp : (p s).Prime)
    (hkp : k < p s) (hn : ¬ p s ∣ U) (he : Equation f g H U B D) :
    (Finset.univ.filter (fun t : Fin k => (f t, g t % p (f t)) = (s, z))).card ≤ 2 := by
  refine (Finset.card_le_card ?_).trans (mod_fiber_le_two hp hkp hn he s z)
  intro t ht
  obtain ⟨hs, hz⟩ := Prod.mk.inj (Finset.mem_filter.mp ht).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hs (hs ▸ hz)⟩

/-- Only the values of the secondary path at selected positions affect the key set. -/
theorem keys_congr {S : Finset ℕ} {g' : Fin k → ℕ}
    (h : ∀ t : Fin k, f t ∈ S → g t = g' t) : keys f g S = keys f g' S := by
  apply Finset.image_congr
  intro t ht
  exact Prod.ext rfl (h t (Finset.mem_filter.mp ht).2)

/-- Enumerate all possible readings of a finite code for each primary path. -/
private noncomputable def encodedFamily {α : Type*} (T : Finset α) {C : α → Type*}
    [∀ f, Fintype (C f)] (read : ∀ f, C f → Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  T.biUnion fun f => Finset.univ.image (read f)

private theorem card_encodedFamily_le {α : Type*} (T : Finset α) {C : α → Type*}
    [∀ f, Fintype (C f)] (read : ∀ f, C f → Finset (ℕ × ℕ)) (n : ℕ)
    (h : ∀ f ∈ T, Fintype.card (C f) ≤ n) : (encodedFamily T read).card ≤ T.card * n := by
  apply Finset.card_biUnion_le_card_mul
  intro f hf
  exact Finset.card_image_le.trans (by simpa only [Finset.card_univ] using h f hf)

/-- Two signed coefficients per selected label, plus two global natural parameters. -/
private abbrev ExactCode (k V K : ℕ) (S : Finset ℕ) :=
  Fin (k + 1) × Fin (V + 1) × (↥S → Fin (2*K+1) × Fin (2*K+1))

private def signedCode (K : ℕ) (z : ℤ) (hz : |z| ≤ (K : ℤ)) : Fin (2*K+1) :=
  ⟨(z + (K : ℤ)).toNat, by obtain ⟨_, _⟩ := abs_le.mp hz; omega⟩

private theorem signedCode_decode (K : ℕ) (z : ℤ) (hz : |z| ≤ (K : ℤ)) :
    ((signedCode K z hz).val : ℤ) - K = z := by
  obtain ⟨_, _⟩ := abs_le.mp hz
  dsimp [signedCode]
  omega

private def exactRead (f : Fin k → ℕ) (S : Finset ℕ) (code : ExactCode k V K S) :
    Finset (ℕ × ℕ) :=
  keys f (fun t => if h : f t ∈ S then
    let coeff := code.2.2 ⟨f t, h⟩
    let num := (code.2.1.val : ℤ) * (t.val : ℤ)^2 +
      ((coeff.1.val : ℤ) - K) * (t.val : ℤ) + ((coeff.2.val : ℤ) - K)
    (num / (code.1.val : ℤ)^2).toNat
    else 0) S

/-- A finite family containing every selected exact key set admitted by the parameter bounds.
The code includes only coefficients for `sel f`, not all possible labels. -/
noncomputable def exactFamily (T : Finset (Fin k → ℕ)) (sel : (Fin k → ℕ) → Finset ℕ)
    (V K : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  encodedFamily T (C := fun f => ExactCode k V K (sel f)) (fun f => exactRead f (sel f))

/-- Counting exact encodings. -/
theorem card_exactFamily_le (T : Finset (Fin k → ℕ)) (sel : (Fin k → ℕ) → Finset ℕ)
    (V K r : ℕ) (hr : ∀ f ∈ T, (sel f).card ≤ r) :
    (exactFamily T sel V K).card ≤ T.card * (k+1) * (V+1) * ((2*K+1)^2)^r := by
  simp only [Nat.mul_assoc]
  apply card_encodedFamily_le
  intro f hf
  simp only [ExactCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, ← sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (pow_le_pow_right₀ (Nat.succ_le_of_lt (by positivity)) (hr f hf)))

/-- Membership of a genuine quadratic path in the exact encoding family. -/
theorem mem_exactFamily (T : Finset (Fin k → ℕ)) (sel : (Fin k → ℕ) → Finset ℕ)
    (hf : f ∈ T) (hH : 0 < H) (hHk : H ≤ k) (hUV : U ≤ V)
    (hB : ∀ s, |B s| ≤ (K : ℤ)) (hD : ∀ s, |D s| ≤ (K : ℤ))
    (he : Equation f g H U B D) : keys f g (sel f) ∈ exactFamily T sel V K := by
  let code : ExactCode k V K (sel f) :=
    (⟨H, by omega⟩, ⟨U, by omega⟩,
      fun s => (signedCode K (B s.val) (hB _), signedCode K (D s.val) (hD _)))
  refine Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image.mpr ⟨code, Finset.mem_univ _, ?_⟩⟩
  apply keys_congr
  intro t ht
  simp only [ht, dif_pos, code, signedCode_decode, ← he t]
  rw [Int.mul_ediv_cancel_left _ (by positivity)]
  simp

/-- A modular code consists of three natural representatives below `P` per selected label. -/
private abbrev ModCode (P : ℕ) (S : Finset ℕ) := ↥S → Fin P × Fin P × Fin P

private def modRead (f : Fin k → ℕ) (S : Finset ℕ) (p : ℕ → ℕ) (code : ModCode P S) :
    Finset (ℕ × ℕ) :=
  keys f (fun t => if h : f t ∈ S then
    let c := code ⟨f t, h⟩
    (c.1.val * t.val^2 + c.2.1.val * t.val + c.2.2.val) % p (f t)
    else 0) S

/-- A finite family covering the reductions of all selected quadratic key sets, without any
bounds on the integer coefficients. -/
noncomputable def modFamily (T : Finset (Fin k → ℕ)) (sel : (Fin k → ℕ) → Finset ℕ)
    (p : ℕ → ℕ) (P : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  encodedFamily T (C := fun f => ModCode P (sel f)) (fun f => modRead f (sel f) p)

/-- Counting modular encodings. The number of possibilities does not depend on `H,U,B,D`. -/
theorem card_modFamily_le (T : Finset (Fin k → ℕ)) (sel : (Fin k → ℕ) → Finset ℕ)
    (p : ℕ → ℕ) (P r : ℕ) (hr : ∀ f ∈ T, (sel f).card ≤ r) (hP : 0 < P) :
    (modFamily T sel p P).card ≤ T.card * (P^3)^r := by
  apply card_encodedFamily_le
  intro f hf
  simp only [ModCode, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  rw [show P * (P * P) = P^3 by ring]
  exact pow_le_pow_right₀ (Nat.succ_le_of_lt (by positivity)) (hr f hf)

/-- Solving the equation modulo one prime produces three representatives below `P`.
The residue of `U` may vanish; that does not obstruct the encoding. -/
private theorem mod_coefficients (s q : ℕ) (hq : q.Prime) (hkq : k < q) (hqP : q ≤ P)
    (hH : 0 < H) (hHk : H ≤ k) (he : Equation f g H U B D) :
    ∃ c : Fin P × Fin P × Fin P, ∀ t : Fin k, f t = s →
      (c.1.val * t.val^2 + c.2.1.val * t.val + c.2.2.val) % q = g t % q := by
  let : Fact q.Prime := ⟨hq⟩
  let den := (H : ZMod q)^2
  have hn : den ≠ 0 := by
    apply pow_ne_zero
    intro e
    have hdiv := (ZMod.natCast_eq_zero_iff ..).mp e
    exact (hHk.trans_lt hkq).not_ge (Nat.le_of_dvd hH hdiv)
  let pack (x : ZMod q) : Fin P := ⟨x.val, (ZMod.val_lt x).trans_le hqP⟩
  have unpack (x : ZMod q) : ((pack x).val : ZMod q) = x := ZMod.natCast_zmod_val _
  refine ⟨(pack (den⁻¹ * (U : ZMod q)), pack (den⁻¹ * (B s : ZMod q)),
    pack (den⁻¹ * (D s : ZMod q))), ?_⟩
  intro t ht
  apply (ZMod.natCast_eq_natCast_iff' ..).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, unpack]
  have eqn := equation_zmod q he t
  rw [ht] at eqn
  calc
    _ = den⁻¹ * ((U : ZMod q) * (t.val : ZMod q)^2 +
      (B s : ZMod q) * (t.val : ZMod q) + (D s : ZMod q)) := by ring
    _ = _ := by rw [← eqn]; exact inv_mul_cancel_left₀ hn _

/-- The modular family contains the selected keys for every admissible path. The primes
need satisfy the hypotheses only on the selected labels. -/
theorem mem_modFamily (T : Finset (Fin k → ℕ)) (sel : (Fin k → ℕ) → Finset ℕ)
    (p : ℕ → ℕ) (hf : f ∈ T) (hH : 0 < H) (hHk : H ≤ k)
    (hp : ∀ s ∈ sel f, (p s).Prime) (hkp : ∀ s ∈ sel f, k < p s)
    (hpP : ∀ s ∈ sel f, p s ≤ P) (he : Equation f g H U B D) :
    modKeys f g p (sel f) ∈ modFamily T sel p P := by
  have h (s : ↥(sel f)) :=
    mod_coefficients s.val (p s.val) (hp _ s.property) (hkp _ s.property) (hpP _ s.property)
      hH hHk he
  choose code hc using h
  refine Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image.mpr ⟨code, Finset.mem_univ _, ?_⟩⟩
  apply keys_congr
  intro t ht
  simp only [ht, dif_pos]
  exact hc ⟨f t, ht⟩ t rfl

-- Do not enumerate concrete families during elaboration of a membership proof.
-- The counting and membership lemmas above work without unfolding either family.
attribute [irreducible] exactFamily modFamily

end Erdos138.Quadratic
