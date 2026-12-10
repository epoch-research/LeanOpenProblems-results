import Mathlib

/-! # Fixed-four lag rectangles (FlatTailCRT773 §2)

For fixed signed coefficients `d₁, d₂, d₃, d₄`, count the tuples of integer lags in an
inclusive symmetric box satisfying `d₁*a₁ + d₄*a₄ = d₂*a₂ + d₃*a₃`. Only `d₄ ≠ 0` is
needed. The three-variable congruence is counted on the *full* residue cube; no
uniformity or independence of residues in the box is needed.
-/

noncomputable section

namespace Erdos773.LagCongruence

open Finset

/-- The common gcd of the three coefficient magnitudes and a natural modulus. -/
def gcd4 (d₁ d₂ d₃ : ℤ) (b : ℕ) : ℕ :=
  (((d₁.natAbs.gcd d₂.natAbs).gcd d₃.natAbs).gcd b)

/-- The homogeneous congruence, in the same sign order as the integer rectangle. -/
def residues (b : ℕ) [NeZero b] (d₁ d₂ d₃ : ℤ) : Finset (ZMod b × ZMod b × ZMod b) :=
  univ.filter fun p => (d₁ : ZMod b) * p.1 = d₂ * p.2.1 + d₃ * p.2.2

private def form (b : ℕ) (d₁ d₂ d₃ : ℤ) : (ZMod b × ZMod b × ZMod b) →+ ZMod b where
  toFun p := d₁ * p.1 - (d₂ * p.2.1 + d₃ * p.2.2)
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, mul_add]; abel

private def g3 (d e f : ℤ) := ((d.gcd e : ℕ) : ℤ).gcd f

private theorem cast_gcd_mem {b : ℕ} (S : AddSubgroup (ZMod b)) {d e : ℤ}
    (hd : (d : ZMod b) ∈ S) (he : (e : ZMod b) ∈ S) : (d.gcd e : ZMod b) ∈ S := by
  have h := congrArg (fun z : ℤ => (z : ZMod b)) (Int.gcd_eq_gcd_ab d e)
  push_cast at h
  rw [h, mul_comm (d : ZMod b), mul_comm (e : ZMod b), ← zsmul_eq_mul, ← zsmul_eq_mul]
  exact S.add_mem (S.zsmul_mem hd _) (S.zsmul_mem he _)

private theorem coeff_mul_mem {b g : ℕ} {d : ℤ} (h : (g : ℤ) ∣ d) (x : ZMod b) :
    (d : ZMod b) * x ∈ AddSubgroup.zmultiples (g : ZMod b) := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k*j, ?_⟩
  rw [zsmul_eq_mul]; push_cast; ring

private theorem range_form (b : ℕ) (d e f : ℤ) :
    (form b d e f).range = AddSubgroup.zmultiples (g3 d e f : ZMod b) := by
  apply le_antisymm
  · rintro _ ⟨⟨x,y,z⟩, rfl⟩
    have hg : (g3 d e f : ℤ) ∣ (d.gcd e : ℤ) := Int.gcd_dvd_left ..
    exact AddSubgroup.sub_mem _ (coeff_mul_mem (hg.trans (Int.gcd_dvd_left ..)) x)
      (AddSubgroup.add_mem _ (coeff_mul_mem (hg.trans (Int.gcd_dvd_right ..)) y)
        (coeff_mul_mem (Int.gcd_dvd_right ((d.gcd e : ℕ) : ℤ) f) z))
  · apply AddSubgroup.zmultiples_le.mpr
    have hd : (d : ZMod b) ∈ (form b d e f).range := ⟨(1,0,0), by simp [form]⟩
    have he : (e : ZMod b) ∈ (form b d e f).range := ⟨(0,-1,0), by simp [form]⟩
    have hf : (f : ZMod b) ∈ (form b d e f).range := ⟨(0,0,-1), by simp [form]⟩
    apply cast_gcd_mem _ _ hf
    simpa using cast_gcd_mem _ hd he

/-- Exact cardinal of the residue triple mask, for every positive (possibly composite)
modulus, including `b = 1`. The three signed coefficients need not be primitive. -/
theorem card_residues (b : ℕ) [NeZero b] (d e f : ℤ) :
    (residues b d e f).card = gcd4 d e f b * b^2 := by
  let L := form b d e f
  let g := gcd4 d e f b
  have hg : g = b.gcd (g3 d e f) := by simp [g, gcd4, g3, Int.gcd_eq_natAbs, Nat.gcd_comm b]
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hdiv : g ∣ b := hg ▸ Nat.gcd_dvd_left ..
  have hpos : 0 < b/g := Nat.div_pos (Nat.le_of_dvd hb hdiv) (hg ▸ Nat.gcd_pos_of_pos_left _ hb)
  have hprod := L.ker.card_mul_index
  rw [AddSubgroup.index_ker, show L.range = _ from range_form b d e f, Nat.card_zmultiples,
    ZMod.addOrderOf_coe _ hb.ne', ← hg] at hprod
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card] at hprod
  have hker : (residues b d e f).card = Fintype.card L.ker := by
    rw [← Fintype.card_coe (residues b d e f)]
    apply Fintype.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    simp [L, form, residues, AddMonoidHom.mem_ker, sub_eq_zero]
  rw [hker]
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    _ = b * (b * b) := hprod
    _ = g * b^2 * (b/g) := by
      rw [show g * b^2 * (b/g) = (b/g*g)*b^2 by ring, Nat.div_mul_cancel hdiv]; ring

/-- Inclusive interval of integer lags, including zero. To delete zero, set its mass to zero. -/
def box (H : ℕ) : Finset ℤ := Icc (-(H : ℤ)) H

theorem mem_box {H : ℕ} {a : ℤ} : a ∈ box H ↔ a.natAbs ≤ H := by
  rw [box, mem_Icc, ← abs_le, Int.abs_eq_natAbs, Nat.cast_le]

/-- The interval for a real radius `R ≥ 0` is exactly the box of radius `⌊R⌋₊`. -/
theorem mem_box_floor {R : ℝ} (hR : 0 ≤ R) {a : ℤ} :
    a ∈ box ⌊R⌋₊ ↔ |(a : ℝ)| ≤ R := by
  rw [mem_box, Nat.le_floor_iff hR, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- The actual integer event, not the (larger) congruence event. -/
def solutions (H : ℕ) (d₁ d₂ d₃ d₄ : ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (box H ×ˢ (box H ×ˢ (box H ×ˢ box H))).filter fun a =>
    d₁*a.1 + d₄*a.2.2.2 = d₂*a.2.1 + d₃*a.2.2.1

theorem mem_solutions {H : ℕ} {d₁ d₂ d₃ d₄ : ℤ} {a : ℤ × ℤ × ℤ × ℤ} :
    a ∈ solutions H d₁ d₂ d₃ d₄ ↔
      a.1 ∈ box H ∧ a.2.1 ∈ box H ∧ a.2.2.1 ∈ box H ∧ a.2.2.2 ∈ box H ∧
        d₁*a.1 + d₄*a.2.2.2 = d₂*a.2.1 + d₃*a.2.2.1 := by
  simp only [solutions, mem_filter, mem_product]; tauto

-- Shift the left endpoint to zero *before* taking the block index. This keeps
-- precisely floor(2H/b)+1 blocks, not one extra block for a partial endpoint.
private def block (H b : ℕ) (a : ℤ) := (a + H) / (b : ℤ)
private def blocks (H b : ℕ) := Icc (0 : ℤ) ((2*H/b : ℕ) : ℤ)

private theorem block_mem {H b : ℕ} (hb : 0 < b) {a : ℤ} (ha : a ∈ box H) :
    block H b a ∈ blocks H b := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  rw [blocks, mem_Icc, block, Int.natCast_ediv, Int.natCast_mul]
  exact ⟨Int.ediv_nonneg (by omega) (by positivity),
    Int.ediv_le_ediv (by exact_mod_cast hb) (by omega)⟩

private theorem card_blocks (H b : ℕ) : (blocks H b).card = 1+2*H/b := by
  unfold blocks
  generalize 2*H/b = n
  rw [Int.card_Icc]; omega

private theorem eq_of_code {H b : ℕ} {a c : ℤ}
    (hr : (a : ZMod b) = (c : ZMod b)) (hq : block H b a = block H b c) : a = c := by
  have h := (ZMod.intCast_eq_intCast_iff' (a+H) (c+H) b).mp (by push_cast; rw [hr])
  have ha := Int.emod_add_mul_ediv (a+H) b
  have hc := Int.emod_add_mul_ediv (c+H) b
  dsimp [block] at hq
  rw [h, hq] at ha
  omega

/-- Maximum number of representatives of a single residue in the inclusive box, with
integer division in the bound. In particular there is no rounding loss when `b ∣ 2*H`. -/
theorem card_box_residue_le (H b : ℕ) [NeZero b] (r : ZMod b) :
    ((box H).filter fun a : ℤ => (a : ZMod b) = r).card ≤ 1+2*H/b := by
  rw [← card_blocks]
  exact card_le_card_of_injOn (block H b) (fun _ ha => block_mem (NeZero.pos b) (mem_filter.mp ha).1)
    (fun _ ha _ hc => eq_of_code ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm))

private def code (H b : ℕ) (a : ℤ × ℤ × ℤ × ℤ) :
    (ZMod b × ZMod b × ZMod b) × (ℤ × ℤ × ℤ) :=
  ((a.1, a.2.1, a.2.2.1), (block H b a.1, block H b a.2.1, block H b a.2.2.1))

/-- The sharp floor-aware box estimate. Signs are unrestricted, and the fourth coefficient
is the only coefficient that must be nonzero. Both divisions and counts here are natural. -/
theorem card_solutions_le (H : ℕ) (d₁ d₂ d₃ d₄ : ℤ) (hd₄ : d₄ ≠ 0) :
    let b := d₄.natAbs
    (solutions H d₁ d₂ d₃ d₄).card ≤ gcd4 d₁ d₂ d₃ b * b^2 * (1+2*H/b)^3 := by
  let b := d₄.natAbs
  let : NeZero b := ⟨Int.natAbs_ne_zero.mpr hd₄⟩
  let A := solutions H d₁ d₂ d₃ d₄
  let B := blocks H b
  let T := residues b d₁ d₂ d₃ ×ˢ (B ×ˢ (B ×ˢ B))
  have hz : (d₄ : ZMod b) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    (Int.natAbs_dvd.mpr (dvd_refl d₄))
  have hm : Set.MapsTo (code H b) A T := by
    rintro ⟨x,y,z,t⟩ ha
    obtain ⟨hx,hy,hz',_,he⟩ := mem_solutions.mp ha
    have h := congrArg (fun w : ℤ => (w : ZMod b)) he
    push_cast at h
    rw [hz, zero_mul, add_zero] at h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩,
      mem_product.mpr ⟨block_mem (NeZero.pos b) hx,
        mem_product.mpr ⟨block_mem (NeZero.pos b) hy, block_mem (NeZero.pos b) hz'⟩⟩⟩
  have hi : Set.InjOn (code H b) A := by
    rintro ⟨x,y,z,t⟩ ha ⟨x',y',z',t'⟩ ha' h
    simp only [code, Prod.mk.injEq] at h
    obtain ⟨⟨h₁,h₂,h₃⟩,q₁,q₂,q₃⟩ := h
    obtain rfl := eq_of_code h₁ q₁
    obtain rfl := eq_of_code h₂ q₂
    obtain rfl := eq_of_code h₃ q₃
    have he := (mem_solutions.mp ha).2.2.2.2
    have he' := (mem_solutions.mp ha').2.2.2.2
    have ht : t = t' := mul_left_cancel₀ hd₄ (add_left_cancel (he.trans he'.symm))
    rw [ht]
  calc
    _ ≤ T.card := card_le_card_of_injOn _ hm hi
    _ = _ := by simp only [T, B, card_product, card_residues, card_blocks]; ring

/-- Same count with an arbitrary real radius, in the form used before scaling in f118. -/
theorem card_solutions_le_real {R : ℝ} (hR : 0 ≤ R) (d₁ d₂ d₃ d₄ : ℤ) (hd₄ : d₄ ≠ 0) :
    let b := d₄.natAbs
    ((solutions ⌊R⌋₊ d₁ d₂ d₃ d₄).card : ℝ) ≤
      (gcd4 d₁ d₂ d₃ b : ℝ) * (b : ℝ)^2 * (1+2*R/b)^3 := by
  let b := d₄.natAbs
  have hq : ((2*⌊R⌋₊/b : ℕ) : ℝ) ≤ 2*R/b := calc
    _ ≤ (2 : ℝ) * (⌊R⌋₊ : ℕ) / b := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := 2*⌊R⌋₊) (n := b))
    _ ≤ _ := by gcongr; exact Nat.floor_le hR
  calc
    _ ≤ ((gcd4 d₁ d₂ d₃ b * b^2 * (1+2*⌊R⌋₊/b)^3 : ℕ) : ℝ) := by
      exact_mod_cast card_solutions_le ⌊R⌋₊ d₁ d₂ d₃ d₄ hd₄
    _ ≤ _ := by push_cast; gcongr

/-- Unnormalized mass of the event for four independent finite lag laws on `box H`.
There is no lower bound on the total masses; in particular all four may be subprobabilities. -/
def eventMass (H : ℕ) (d₁ d₂ d₃ d₄ : ℤ) (p₁ p₂ p₃ p₄ : ℤ → ℝ) : ℝ :=
  ∑ a ∈ solutions H d₁ d₂ d₃ d₄, p₁ a.1 * p₂ a.2.1 * p₃ a.2.2.1 * p₄ a.2.2.2

/-- Expansion as four independent draws with the integer equality as an indicator. -/
theorem eventMass_eq_sum (H : ℕ) (d₁ d₂ d₃ d₄ : ℤ) (p₁ p₂ p₃ p₄ : ℤ → ℝ) :
    eventMass H d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ =
      ∑ x ∈ box H, ∑ y ∈ box H, ∑ z ∈ box H, ∑ t ∈ box H,
        if d₁*x+d₄*t = d₂*y+d₃*z then p₁ x * p₂ y * p₃ z * p₄ t else 0 := by
  simp only [eventMass, solutions, sum_filter, sum_product]

/-- Upper atom cap on the indicated box, without renormalizing a truncated law. -/
def AtomCap (H : ℕ) (p : ℤ → ℝ) (C : ℝ) : Prop := ∀ x ∈ box H, 0 ≤ p x ∧ p x ≤ C

theorem AtomCap.nonneg {H : ℕ} {p : ℤ → ℝ} {C : ℝ} (h : AtomCap H p C) : 0 ≤ C :=
  let h₀ := h 0 (mem_box.mpr (by simp)); h₀.1.trans h₀.2

variable {p₁ p₂ p₃ p₄ : ℤ → ℝ} {c₁ c₂ c₃ c₄ : ℝ}

/-- Independence enters only in the product of the four actual atom weights. -/
theorem eventMass_le_card {H : ℕ} (d₁ d₂ d₃ d₄ : ℤ) (h₁ : AtomCap H p₁ c₁)
    (h₂ : AtomCap H p₂ c₂) (h₃ : AtomCap H p₃ c₃) (h₄ : AtomCap H p₄ c₄) :
    eventMass H d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ ≤
      ((solutions H d₁ d₂ d₃ d₄).card : ℝ) * (c₁*c₂*c₃*c₄) := by
  rw [eventMass, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro a ha
  obtain ⟨hx,hy,hz,ht,_⟩ := mem_solutions.mp ha
  obtain ⟨hx₀,hx'⟩ := h₁ _ hx
  obtain ⟨hy₀,hy'⟩ := h₂ _ hy
  obtain ⟨hz₀,hz'⟩ := h₃ _ hz
  obtain ⟨ht₀,ht'⟩ := h₄ _ ht
  have hc₁ := h₁.nonneg
  have hc₂ := h₂.nonneg
  have hc₃ := h₃.nonneg
  gcongr

/-- Event mass is bounded by the gcd count times the product of the four atom caps. -/
theorem eventMass_le {R : ℝ} (hR : 0 ≤ R) (d₁ d₂ d₃ d₄ : ℤ) (hd₄ : d₄ ≠ 0)
    (h₁ : AtomCap ⌊R⌋₊ p₁ c₁) (h₂ : AtomCap ⌊R⌋₊ p₂ c₂)
    (h₃ : AtomCap ⌊R⌋₊ p₃ c₃) (h₄ : AtomCap ⌊R⌋₊ p₄ c₄) :
    let b := d₄.natAbs
    eventMass ⌊R⌋₊ d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ ≤
      (gcd4 d₁ d₂ d₃ b : ℝ) * (b : ℝ)^2 * (1+2*R/b)^3 * (c₁*c₂*c₃*c₄) := by
  apply (eventMass_le_card d₁ d₂ d₃ d₄ h₁ h₂ h₃ h₄).trans
  exact mul_le_mul_of_nonneg_right (card_solutions_le_real hR d₁ d₂ d₃ d₄ hd₄)
    (mul_nonneg (mul_nonneg (mul_nonneg h₁.nonneg h₂.nonneg) h₃.nonneg) h₄.nonneg)

/-- f118 §2 line 37 with absolute constant 27 and `N = D*H₀`.
The length hypotheses used are only `D ≤ K*b` and `b ≤ K*H₀` (rather than `b ≪ H₀`). -/
theorem eventMass_le_scaled {K H₀ D : ℝ} (hK : 0 < K) (hH : 0 < H₀) (hD : 0 < D)
    (d₁ d₂ d₃ d₄ : ℤ) (hd₄ : d₄ ≠ 0) (hlo : D ≤ K*d₄.natAbs) (hhi : (d₄.natAbs : ℝ) ≤ K*H₀)
    (h₁ : AtomCap ⌊K*H₀⌋₊ p₁ (K/H₀)) (h₂ : AtomCap ⌊K*H₀⌋₊ p₂ (K/H₀))
    (h₃ : AtomCap ⌊K*H₀⌋₊ p₃ (K/H₀)) (h₄ : AtomCap ⌊K*H₀⌋₊ p₄ (K/H₀)) :
    eventMass ⌊K*H₀⌋₊ d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ ≤
      27 * K^8 * gcd4 d₁ d₂ d₃ d₄.natAbs / (D*H₀) := by
  let b : ℝ := d₄.natAbs
  let g : ℝ := gcd4 d₁ d₂ d₃ d₄.natAbs
  have hb : 0 < b := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd₄)
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hside : 1+2*(K*H₀)/b ≤ 3*(K*H₀)/b := by
    apply (le_div_iff₀ hb).mpr
    field_simp; linarith
  have hrec : 1/b ≤ K/D := (div_le_div_iff₀ hb hD).mpr (by simpa only [one_mul] using hlo)
  calc
    _ ≤ g*b^2*(1+2*(K*H₀)/b)^3*(K/H₀*(K/H₀)*(K/H₀)*(K/H₀)) :=
      eventMass_le (mul_nonneg hK.le hH.le) d₁ d₂ d₃ d₄ hd₄ h₁ h₂ h₃ h₄
    _ ≤ g*b^2*(3*(K*H₀)/b)^3*(K/H₀*(K/H₀)*(K/H₀)*(K/H₀)) := by gcongr
    _ = (27*K^7*g/H₀) * (1/b) := by field_simp; ring
    _ ≤ (27*K^7*g/H₀) * (K/D) := by gcongr
    _ = _ := by dsimp [g]; ring

open MeasureTheory ProbabilityTheory

/-- Probability-space formulation for four jointly independent integer lags. The bounds on
the lags only need to hold almost surely. No atom cap off the box is required. For fixed-frame
*subprobability* weights use `eventMass_le` or `eventMass_le_scaled` instead. -/
theorem prob_fixed_four_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 4 → Ω → ℤ) (hInd : iIndepFun X P) {R : ℝ} (hR : 0 ≤ R)
    (hBox : ∀ᵐ ω ∂P, ∀ i, |(X i ω : ℝ)| ≤ R) (c : Fin 4 → ℝ)
    (hcap : ∀ i (z : ℤ), |(z : ℝ)| ≤ R → P.real {ω | X i ω = z} ≤ c i)
    (d₁ d₂ d₃ d₄ : ℤ) (hd₄ : d₄ ≠ 0) :
    let b := d₄.natAbs
    P.real {ω | d₁*X 0 ω + d₄*X 3 ω = d₂*X 1 ω + d₃*X 2 ω} ≤
      (gcd4 d₁ d₂ d₃ b : ℝ) * (b : ℝ)^2 * (1+2*R/b)^3 * ∏ i, c i := by
  let A := solutions ⌊R⌋₊ d₁ d₂ d₃ d₄
  let coord (a : ℤ × ℤ × ℤ × ℤ) : Fin 4 → ℤ := ![a.1, a.2.1, a.2.2.1, a.2.2.2]
  let atom (a : ℤ × ℤ × ℤ × ℤ) := ⋂ i ∈ (univ : Finset (Fin 4)), X i ⁻¹' {coord a i}
  let mass (i : Fin 4) (z : ℤ) := P.real {ω | X i ω = z}
  have hc (i) : AtomCap ⌊R⌋₊ (mass i) (c i) := fun z hz =>
    ⟨measureReal_nonneg, hcap i z ((mem_box_floor hR).mp hz)⟩
  have hatom (a : ℤ × ℤ × ℤ × ℤ) : P.real (atom a) =
      mass 0 a.1 * mass 1 a.2.1 * mass 2 a.2.2.1 * mass 3 a.2.2.2 := by
    have he := hInd.measure_inter_preimage_eq_mul univ
      (sets := fun i => ({coord a i} : Set ℤ)) (fun i _ => measurableSet_singleton _)
    rw [measureReal_def, show P (atom a) = _ from he, Fin.prod_univ_four]
    simp only [ENNReal.toReal_mul]; rfl
  calc
    _ ≤ P.real (⋃ a ∈ A, atom a) := by
      apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
      filter_upwards [hBox] with ω hω
      intro he
      refine Set.mem_iUnion₂.mpr ⟨(X 0 ω, X 1 ω, X 2 ω, X 3 ω), mem_solutions.mpr ?_, ?_⟩
      · exact ⟨(mem_box_floor hR).mpr (hω 0), (mem_box_floor hR).mpr (hω 1),
          (mem_box_floor hR).mpr (hω 2), (mem_box_floor hR).mpr (hω 3), he⟩
      · simp only [atom, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
        intro i _; fin_cases i <;> rfl
    _ ≤ ∑ a ∈ A, P.real (atom a) := measureReal_biUnion_finset_le A atom
    _ = eventMass ⌊R⌋₊ d₁ d₂ d₃ d₄ (mass 0) (mass 1) (mass 2) (mass 3) :=
      sum_congr rfl (fun a _ => hatom a)
    _ ≤ _ := by
      rw [Fin.prod_univ_four]
      exact eventMass_le hR d₁ d₂ d₃ d₄ hd₄ (hc 0) (hc 1) (hc 2) (hc 3)

end Erdos773.LagCongruence
