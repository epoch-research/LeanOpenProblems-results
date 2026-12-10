import Submission.CRTSigns
import Submission.BalancedSigns

/-! # Arithmetic progressions with uniform CRV sign-bin estimates -/

open Finset
open scoped BigOperators

namespace Erdos66.PrimePalette

def term (b m : ℕ) {t : ℕ} (i : Fin t) : ℕ := b + m * (i : ℕ)

/-- Denominators for the pencil of parabolas. -/
noncomputable def palette (t b m p : ℕ) : Finset (ZMod p) :=
  univ.image fun i : Fin t ↦ ((term b m i : ℕ) : ZMod p)

variable {p : ℕ} [Fact p.Prime] {t b m : ℕ}

omit [Fact p.Prime] in
private lemma term_lt (hm : 0 < m) (H : 2 * (b + m*t) < p) (i : Fin t) :
    term b m i < p := by
  unfold term
  have := Nat.mul_lt_mul_of_pos_left i.isLt hm
  omega

private lemma term_inj (hm : 0 < m) (H : 2 * (b + m*t) < p) :
    Function.Injective (fun i : Fin t ↦ (term b m i : ZMod p)) := by
  intro i j hij
  have h := ((ZMod.natCast_eq_natCast_iff ..).mp hij).eq_of_lt_of_lt
    (term_lt hm H i) (term_lt hm H j)
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h))

theorem card (hm : 0 < m) (H : 2 * (b + m*t) < p) : (palette t b m p).card = t := by
  simp [palette, Finset.card_image_of_injective _ (term_inj hm H)]

theorem mem_ne_zero (hb : 0 < b) (hm : 0 < m) (H : 2 * (b + m*t) < p)
    {u : ZMod p} (hu : u ∈ palette t b m p) : u ≠ 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  intro h
  have h0 : (term b m i : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using h
  have he := ((ZMod.natCast_eq_natCast_iff ..).mp h0).eq_of_lt_of_lt
    (term_lt hm H i) (show 0 < p by omega)
  have hp0 : b ≤ term b m i := by simp [term]
  omega

theorem add_ne_zero (hb : 0 < b) (hm : 0 < m) (H : 2 * (b + m*t) < p)
    {u v : ZMod p} (hu : u ∈ palette t b m p) (hv : v ∈ palette t b m p) : u+v ≠ 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  intro h
  rw [← Nat.cast_add] at h
  have h0 : ((term b m i + term b m j : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using h
  have hi := Nat.mul_lt_mul_of_pos_left i.isLt hm
  have hj := Nat.mul_lt_mul_of_pos_left j.isLt hm
  have he := ((ZMod.natCast_eq_natCast_iff ..).mp h0).eq_of_lt_of_lt
    (show term b m i + term b m j < p by unfold term; omega) (show 0 < p by omega)
  unfold term at he
  omega

/-- Coefficients of the parabola error polynomial indexed in the prime field. -/
noncomputable def bin (t b m p : ℕ) [Fact p.Prime] (h : ZMod p) : ℤ :=
  ∑ u ∈ palette t b m p, ∑ v ∈ palette t b m p,
    if u+v=h then quadraticChar (ZMod p) u * quadraticChar (ZMod p) v else 0

private theorem bin_expand (σ : Fin t → ℤ) (hm : 0 < m) (H : 2 * (b + m*t) < p)
    (hσ : ∀ i, @legendreSym p inferInstance (term b m i) = σ i) (h : ZMod p) :
    bin t b m p h = ∑ k ∈ range (2*t+1), if (2*b+m*k : ℕ) = (h : ZMod p)
      then BalancedSigns.diagonal σ k else 0 := by
  classical
  let U := fun i : Fin t ↦ (term b m i : ZMod p)
  have inj : Function.Injective U := term_inj hm H
  have ch (i) : quadraticChar (ZMod p) (U i) = σ i := by
    simpa only [U, legendreSym, Int.cast_natCast] using hσ i
  have hmap (i j : Fin t) : U i + U j = ((2*b+m*((i:ℕ)+(j:ℕ)) : ℕ):ZMod p) := by
    dsimp [U,term]
    push_cast
    ring
  change (∑ u ∈ univ.image U, ∑ v ∈ univ.image U, _) = _
  simp_rw [sum_image (fun i _ j _ hij ↦ inj hij), ch, hmap]
  simp only [BalancedSigns.diagonal, ite_sum_zero]
  rw [sum_comm (s := range (2*t+1)) (t := (univ : Finset (Fin t)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := range (2*t+1)) (t := (univ : Finset (Fin t)))]
  apply sum_congr rfl
  intro j _
  have hj : (i : ℕ)+(j : ℕ) ∈ range (2*t+1) := by
    simp only [mem_range]; have := i.isLt; have := j.isLt; omega
  rw [Finset.sum_eq_single_of_mem ((i:ℕ)+(j:ℕ)) hj]
  · simp
  · intro k _ hne
    split_ifs <;> simp_all

private theorem norm_le (σ : Fin t → ℤ) (hm : 0 < m) (H : 2 * (b + m*t) < p)
    (hs : ∀ i, legendreSym p (term b m i) = σ i) :
    (∑ h : ZMod p, |bin t b m p h|) ≤ ∑ k ∈ range (2*t+1), |BalancedSigns.diagonal σ k| := by
  simp_rw [bin_expand σ hm H hs]
  calc
    _ ≤ ∑ h : ZMod p, ∑ k ∈ range (2*t+1),
          |if (2*b+m*k : ℕ) = (h : ZMod p) then BalancedSigns.diagonal σ k else 0| :=
        Finset.sum_le_sum fun h _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        simp [apply_ite abs, eq_comm]

/-- Larger than a fixed cutoff, every prime in one invertible residue class has the
    palette hypotheses for CRV. Encode the denominator as `(b+m*i)`; the ratio of any
    two distinct denominators is unequal to 1 as a rational, as needed for ABBA. -/
theorem exists_class (t : ℕ) : ∃ (b m q a : ℕ), 0 < b ∧ 0 < m ∧ q ≠ 0 ∧ a.Coprime q ∧
    ∀ (p : ℕ) [Fact p.Prime], Nat.ModEq q p a → 2 * (b + m*t) < p →
      p % 4 = 1 ∧ ((palette t b m p).card = t ∧
      (∀ u ∈ palette t b m p, u ≠ 0) ∧
      (∀ u ∈ palette t b m p, ∀ v ∈ palette t b m p, u+v ≠ 0) ∧
      (∑ h : ZMod p, |bin t b m p h|) ^ 2 ≤ 4*(t:ℤ)^3) := by
  classical
  obtain ⟨b,m,hb,hm,hp⟩ := CRTSigns.exists_progression_class t
  obtain ⟨σ, hσ, hE⟩ := BalancedSigns.exists_signs t
  obtain ⟨q,a,hq,ha,h⟩ := hp σ hσ
  refine ⟨b,m,q,a,hb,hm,hq,ha,?_⟩
  intro p hp1 heq hbound
  obtain ⟨hp4, hs⟩ := h p hp1.out heq
  have hn := norm_le σ hm hbound hs
  refine ⟨hp4, card hm hbound, fun _ ↦ mem_ne_zero hb hm hbound,
    fun _ hu _ hv ↦ add_ne_zero hb hm hbound hu hv, ?_⟩
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hn 2).trans hE

/-- The arithmetic input to a local prime-parabola slot. -/
structure Good (t b m p : ℕ) [Fact p.Prime] : Prop where
  hp4 : p % 4 = 1
  hpbig : 2 * (b + m*t) < p
  size : (palette t b m p).card = t
  nz : ∀ u ∈ palette t b m p, u ≠ 0
  nonopp : ∀ u ∈ palette t b m p, ∀ v ∈ palette t b m p, u+v ≠ 0
  err2 : (∑ h : ZMod p, |bin t b m p h|)^2 ≤ 4*(t:ℤ)^3

lemma Good.err (h : Good t b m p) :
    ((∑ h : ZMod p, |bin t b m p h| : ℤ) : ℝ) ≤ 2 * t * Real.sqrt t := by
  have h2 : ((∑ h : ZMod p, |bin t b m p h| : ℤ) : ℝ)^2 ≤ 4*(t:ℝ)^3 := by
    exact_mod_cast h.err2
  refine (sq_le_sq₀ (by exact_mod_cast (Finset.sum_nonneg (s := (univ : Finset (ZMod p)))
    (fun h _ ↦ abs_nonneg (bin t b m p h)))) (by positivity)).mp ?_
  rwa [mul_pow, Real.sq_sqrt (by positivity), mul_pow, show (2 : ℝ)^2 = 4 by norm_num,
    mul_assoc, ← pow_succ]

private lemma eventual_nat_window
    (hWin : ∀ {q : ℕ} [NeZero q] {a : ZMod q}, IsUnit a →
      ∀ᶠ x : ℝ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ x < p ∧ (p : ℝ) < x^8)
    {q a : ℕ} (hq : q ≠ 0) (ha : a.Coprime q) :
    ∀ᶠ x : ℝ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ Nat.ModEq q p a ∧ x < p ∧ (p : ℝ) < x^8 := by
  let _ : NeZero q := ⟨hq⟩
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  filter_upwards [hWin hunit] with x hx
  rcases hx with ⟨p,hp,h,hx,hy⟩
  exact ⟨p,hp,(ZMod.natCast_eq_natCast_iff ..).mp h,hx,hy⟩

/-- Use with `hWin := @Erdos66.APWindow.eventually_prime_between_self_and_pow_eight`.
The natural denominators `b,m` do not depend on scale, so their slope ratios may be
fed to a single fixed-parameter ABBA theorem before selecting the prime. -/
theorem eventually_good
    (hWin : ∀ {q : ℕ} [NeZero q] {a : ZMod q}, IsUnit a →
      ∀ᶠ x : ℝ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ x < p ∧ (p : ℝ) < x^8)
    (t : ℕ) : ∃ (b m : ℕ), 0 < b ∧ 0 < m ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∃ (p : ℕ) (hp : Fact p.Prime), x < p ∧ (p : ℝ) < x^8 ∧ @Good t b m p hp := by
  obtain ⟨b,m,q,a,hb,hm,hq,ha,h⟩ := exists_class t
  refine ⟨b,m,hb,hm,?_⟩
  filter_upwards [eventual_nat_window hWin hq ha, Filter.eventually_ge_atTop
    ((2 * (b + m*t) : ℕ) : ℝ)] with x hx hX
  obtain ⟨p,hp,hc,hx',hy⟩ := hx
  have : Fact p.Prime := ⟨hp⟩
  have hc' : 2 * (b + m*t) < p := by exact_mod_cast hX.trans_lt hx'
  obtain ⟨h4,hs,hn,hno,he⟩ := h p hc hc'
  exact ⟨p, ‹Fact p.Prime›, hx', hy, ⟨h4,hc',hs,hn,hno,he⟩⟩

end Erdos66.PrimePalette
