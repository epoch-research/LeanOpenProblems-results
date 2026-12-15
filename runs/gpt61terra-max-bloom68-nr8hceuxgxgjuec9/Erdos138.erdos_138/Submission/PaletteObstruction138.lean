import FormalConjecturesUtil

/-!
# A palette-deletion obstruction for hierarchical words

These lemmas concern a restricted multicolour-to-binary merger, not the
van der Waerden conjecture itself.
-/

open Finset

namespace Palette138

/-- At level `r+1`, each colour can be omitted by fixing one base-`p` digit,
    and every other colour occurs as the image of a unique old palette entry. -/
structure OneOmitSystem (p R : ℕ) where
  word : (r : ℕ) → ℕ → Fin (r + 1)
  omission : ∀ r, r < R → ∀ z : Fin (r + 2),
    ∃ d : ℕ, d < p ∧ ∃ φ : Fin (r + 1) ↪ Fin (r + 2),
      (∀ x, φ x ≠ z) ∧
      (∀ y, y ≠ z → ∃ x, φ x = y) ∧
      (∀ t, word (r + 1) (p * t + d) = φ (word r t))

/-- Palette entries not sent to the preferred output bit. -/
def wrong {n : ℕ} (f : Fin n → Bool) (b : Bool) : Finset (Fin n) :=
  univ.filter (fun x => f x ≠ b)

lemma wrong_card_embed {n : ℕ} (f : Fin (n + 1) → Bool) (b : Bool)
    (z : Fin (n + 1)) (hz : f z ≠ b) (φ : Fin n ↪ Fin (n + 1))
    (hmiss : ∀ x, φ x ≠ z) (hcover : ∀ y, y ≠ z → ∃ x, φ x = y) :
    (wrong (f ∘ φ) b).card + 1 = (wrong f b).card := by
  have himage : (wrong (f ∘ φ) b).image φ = (wrong f b).erase z := by
    ext y
    simp only [wrong, mem_image, mem_filter, mem_univ, true_and, mem_erase, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hmiss x, hx⟩
    · rintro ⟨hyz, hy⟩
      obtain ⟨x, rfl⟩ := hcover y hyz
      exact ⟨x, hy, rfl⟩
  have hz' : z ∈ wrong f b := by simp [wrong, hz]
  have hc := Finset.card_image_of_injective (wrong (f ∘ φ) b) φ.injective
  rw [himage, Finset.card_erase_of_mem hz'] at hc
  have hpos : 0 < (wrong f b).card := Finset.card_pos.mpr ⟨z, hz'⟩
  omega

lemma majority {n : ℕ} (f : Fin (n + 1) → Bool) :
    ∃ b : Bool, (wrong f b).card ≤ (n + 1) / 2 ∧ ∃ x, f x = b := by
  have hcounts : (wrong f false).card + (wrong f true).card = n + 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1))))
      (fun x => f x = false)
    simpa [wrong, Bool.not_eq_true, Bool.not_eq_false, add_comm] using h
  have hgood (b : Bool) (h : (wrong f b).card < n + 1) : ∃ x, f x = b := by
    by_contra hh
    push_neg at hh
    have heq : wrong f b = univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro x
      simp [wrong, hh x]
    rw [heq] at h
    simp only [card_univ, Fintype.card_fin] at h
    omega
  by_cases h : (wrong f false).card ≤ (n + 1) / 2
  · refine ⟨false, h, hgood false ?_⟩
    omega
  · have h' : (wrong f true).card ≤ (n + 1) / 2 := by omega
    refine ⟨true, h', hgood true ?_⟩
    omega

/-- A word whose block palettes can omit any colour can be restricted to a
    single decoder colour after fixing no more digits than the number of
    initially unwanted palette entries. -/
theorem eliminate (p R r : ℕ) (hp : 0 < p) (sys : OneOmitSystem p R)
    (hr : r ≤ R) (f : Fin (r + 1) → Bool) (b : Bool)
    (hgood : ∃ x, f x = b) :
    ∃ m, m ≤ (wrong f b).card ∧ ∃ a, a < p ^ m ∧
      ∀ t, f (sys.word r (a + p ^ m * t)) = b := by
  induction r with
  | zero =>
    refine ⟨0, by omega, 0, by simp, ?_⟩
    intro t
    obtain ⟨x, hx⟩ := hgood
    have heq : sys.word 0 (0 + p ^ 0 * t) = x := by
      apply Fin.ext
      have hx' := x.isLt
      have hw := (sys.word 0 (0 + p ^ 0 * t)).isLt
      omega
    rw [heq]
    exact hx
  | succ r ih =>
    by_cases hempty : wrong f b = ∅
    · refine ⟨0, by omega, 0, by simp, ?_⟩
      intro t
      have hnot : sys.word (r + 1) (0 + p ^ 0 * t) ∉ wrong f b := by rw [hempty]; simp
      simpa [wrong] using hnot
    · obtain ⟨z, hz⟩ := Finset.nonempty_of_ne_empty hempty
      have hzb : f z ≠ b := (Finset.mem_filter.mp hz).2
      obtain ⟨d, hd, φ, hmiss, hcover, hblock⟩ := sys.omission r (by omega) z
      let g : Fin (r + 1) → Bool := f ∘ φ
      have hg : ∃ x, g x = b := by
        obtain ⟨y, hy⟩ := hgood
        have hyz : y ≠ z := by
          intro heq
          subst y
          exact hzb hy
        obtain ⟨x, hx⟩ := hcover y hyz
        refine ⟨x, ?_⟩
        simpa [g, hx] using hy
      have hcard : (wrong g b).card + 1 = (wrong f b).card :=
        wrong_card_embed f b z hzb φ hmiss hcover
      obtain ⟨m, hm, a, ha, hmono⟩ := ih (by omega) g hg
      refine ⟨m + 1, by omega, d + p * a, ?_, ?_⟩
      · have hmulp := Nat.mul_le_mul_left p (Nat.succ_le_of_lt ha)
        rw [pow_succ]
        nlinarith
      · intro t
        have heq : d + p * a + p ^ (m + 1) * t = p * (a + p ^ m * t) + d := by
          rw [pow_succ]
          ring
        rw [heq, hblock]
        exact hmono t

/-- Every binary palette merger becomes constant after fixing at most half
    of the digits. -/
theorem majority_branch (p R r : ℕ) (hp : 0 < p) (sys : OneOmitSystem p R)
    (hr : r ≤ R) (f : Fin (r + 1) → Bool) :
    ∃ b m, m ≤ (r + 1) / 2 ∧ ∃ a, a < p ^ m ∧
      ∀ t, f (sys.word r (a + p ^ m * t)) = b := by
  obtain ⟨b, hb, hgood⟩ := majority f
  obtain ⟨m, hm, a, ha, hmono⟩ := eliminate p R r hp sys hr f b hgood
  exact ⟨b, m, hm.trans hb, a, ha, hmono⟩

/-- On a source interval of length `p^r`, every merger has a monochromatic
    ordinary AP of at least `p^(r/2)` points. -/
theorem long_mono_ap (p R r : ℕ) (hp : 0 < p) (hrpos : 1 ≤ r)
    (sys : OneOmitSystem p R) (hr : r ≤ R) (f : Fin (r + 1) → Bool) :
    ∃ a d b, 0 < d ∧ ∀ t < p ^ (r / 2),
      a + t * d < p ^ r ∧ f (sys.word r (a + t * d)) = b := by
  obtain ⟨b, m, hm, a, ha, hmono⟩ := majority_branch p R r hp sys hr f
  refine ⟨a, p ^ m, b, by positivity, ?_⟩
  intro t ht
  have hexp : m + r / 2 ≤ r := by omega
  have hmul := Nat.mul_le_mul_left (p ^ m) (Nat.succ_le_of_lt ht)
  have hpow : p ^ m * p ^ (r / 2) ≤ p ^ r := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp hexp
  constructor
  · nlinarith only [ha, hmul, hpow]
  · simpa [Nat.mul_comm] using hmono t

/-- Rotate the nonzero residues; this omits exactly the pivot. -/
def rotateEmb {r : ℕ} (z : Fin (r + 2)) : Fin (r + 1) ↪ Fin (r + 2) where
  toFun x := z + x.succ
  inj' := by
    intro x y h
    apply Fin.succ_injective (r + 1)
    exact add_left_cancel h

lemma rotate_misses {r : ℕ} (z : Fin (r + 2)) (x : Fin (r + 1)) :
    rotateEmb z x ≠ z := by
  intro h
  change z + x.succ = z at h
  have hh : z + x.succ = z + 0 := by simpa using h
  exact Fin.succ_ne_zero x (add_left_cancel hh)

lemma rotate_covers {r : ℕ} (z y : Fin (r + 2)) (hy : y ≠ z) :
    ∃ x, rotateEmb z x = y := by
  have hy0 : y - z ≠ 0 := sub_ne_zero.mpr hy
  obtain ⟨x, hx⟩ := Fin.exists_succ_eq.mpr hy0
  refine ⟨x, ?_⟩
  change z + x.succ = y
  rw [hx]
  abel

/-- The cyclic block word underlying the multicolour recursion. The initial
    word has one colour; one more palette element is introduced per level. -/
def cyclicWord (p : ℕ) : (r : ℕ) → ℕ → Fin (r + 1)
  | 0, _ => 0
  | r + 1, n =>
      (⟨(n % p) % (r + 2), Nat.mod_lt _ (by omega)⟩ : Fin (r + 2)) +
        (cyclicWord p r (n / p)).succ

/-- The cyclic word satisfies the one-omission hypothesis up to level `R`. -/
def cyclicSystem (p R : ℕ) (hp : 0 < p) (hR : R + 1 ≤ p) : OneOmitSystem p R where
  word := cyclicWord p
  omission := by
    intro r hr z
    have hd : z.val < p := by have hh := z.isLt; omega
    refine ⟨z.val, hd, rotateEmb z, rotate_misses z, rotate_covers z, ?_⟩
    intro t
    have hmod : (p * t + z.val) % p = z.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
    have hdiv : (p * t + z.val) / p = t := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hd, Nat.add_zero]
    change cyclicWord p (r + 1) (p * t + z.val) = z + (cyclicWord p r t).succ
    simp [cyclicWord, hmod, hdiv, Nat.mod_eq_of_lt z.isLt]

/-- The recursively structured cyclic multicolour word cannot be merged into
    two colours without creating a very long monochromatic AP. -/
theorem cyclic_merger_obstruction (r : ℕ) (hr : 1 ≤ r) (f : Fin (r + 1) → Bool) :
    ∃ a d b, 0 < d ∧ ∀ t < (r + 1) ^ (r / 2),
      a + t * d < (r + 1) ^ r ∧ f (cyclicWord (r + 1) r (a + t * d)) = b := by
  exact long_mono_ap (r + 1) r r (by omega) hr
    (cyclicSystem (r + 1) r (by omega) (by omega)) le_rfl f

/-- A block never uses the colour indexed by its fixed digit. -/
lemma cyclicWord_digit_excludes (p r n : ℕ) (c : Fin (r + 2))
    (hmod : n % p = c.val) : cyclicWord p (r + 1) n ≠ c := by
  change (⟨(n % p) % (r + 2), Nat.mod_lt _ (by omega)⟩ : Fin (r + 2)) +
    (cyclicWord p r (n / p)).succ ≠ c
  have heq : (⟨(n % p) % (r + 2), Nat.mod_lt _ (by omega)⟩ : Fin (r + 2)) = c := by
    apply Fin.ext
    simp [hmod, Nat.mod_eq_of_lt c.isLt]
  rw [heq]
  change rotateEmb c (cyclicWord p r (n / p)) ≠ c
  exact rotate_misses _ _

/-- A nonzero step modulo a prime visits any prescribed residue. -/
lemma prime_residue_hit (p a d z : ℕ) (hp : p.Prime) (hd : ¬p ∣ d) (hz : z < p) :
    ∃ i < p, (a + i * d) % p = z := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h
    exact hd ((ZMod.natCast_eq_zero_iff d p).mp h)
  let x : ZMod p := ((z : ZMod p) - (a : ZMod p)) / (d : ZMod p)
  have hx : (a : ZMod p) + x * (d : ZMod p) = (z : ZMod p) := by
    dsimp [x]
    field_simp
    ring
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  have heq : ((a + x.val * d : ℕ) : ZMod p) = (z : ZMod p) := by
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hx
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hz] at hv
  exact hv

/-- Projecting an AP whose step is a multiple of the block size. -/
lemma cyclicWord_div_step (p r a e i : ℕ) (hp : 0 < p) :
    cyclicWord p (r + 1) (a + i * (p * e)) =
      (⟨(a % p) % (r + 2), Nat.mod_lt _ (by omega)⟩ : Fin (r + 2)) +
        (cyclicWord p r (a / p + i * e)).succ := by
  have heq : a + i * (p * e) = a + p * (i * e) := by ring
  rw [heq]
  simp only [cyclicWord, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp]

/-- For prime `p`, the full recursively structured `r+1`-colour word on
    `[0,p^r)` has no monochromatic `(p+1)`-term ordinary AP. -/
theorem cyclicWord_AP_free (p r : ℕ) (hp : p.Prime) (hr : r + 1 ≤ p) :
    ∀ a d, 0 < d → a + p * d < p ^ r →
      ∃ i ≤ p, cyclicWord p r (a + i * d) ≠ cyclicWord p r a := by
  induction r with
  | zero =>
    intro a d hd hb
    have hp2 := hp.two_le
    simp only [pow_zero] at hb
    nlinarith
  | succ r ih =>
    intro a d hd hb
    by_cases hdvd : p ∣ d
    · obtain ⟨e, rfl⟩ := hdvd
      have he : 0 < e := by
        have hp0 := hp.pos
        nlinarith
      have hb' : a / p + p * e < p ^ r := by
        have hbd : (a + p * (p * e)) / p < p ^ r := by
          apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
          simpa [pow_succ] using hb
        simpa only [Nat.add_mul_div_left _ _ hp.pos] using hbd
      obtain ⟨i, hi, hdiff⟩ := ih (by omega) (a / p) e he hb'
      refine ⟨i, hi, ?_⟩
      intro heq
      have hiEq := cyclicWord_div_step p r a e i hp.pos
      have h0Eq := cyclicWord_div_step p r a e 0 hp.pos
      simp only [zero_mul, add_zero] at h0Eq
      rw [hiEq, h0Eq] at heq
      have hs := add_left_cancel heq
      exact hdiff (Fin.succ_injective (r + 1) hs)
    · let c := cyclicWord p (r + 1) a
      have hc : c.val < p := by
        have hh := c.isLt
        omega
      obtain ⟨i, hi, hrem⟩ := prime_residue_hit p a d c.val hp hdvd hc
      refine ⟨i, by omega, ?_⟩
      exact cyclicWord_digit_excludes p r (a + i * d) c hrem

#print axioms cyclicWord_AP_free

#print axioms cyclic_merger_obstruction


#print axioms wrong_card_embed
#print axioms majority_branch
#print axioms long_mono_ap
end Palette138
