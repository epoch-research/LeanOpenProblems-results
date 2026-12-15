import Submission.FlagVerify

/-!
# Concrete 6-Sector Models on Blowups (`N8`, `N7`, `N5_4col`, `N5_6col`, `N4_mono`, `N4_bi`)

This module constructs the exact `SectorModel` instances for all 6 flag-algebra sectors on the
uniform `M`-blowup `(blowupGraph G M, blowupWeight w M)` of a triangle-free weighted graph `(G, w)`
equipped with a KKT cut distribution `μ`:

1. **`mkSymSectorModel` (Uniform `G_sym`-Symmetrization)**:
   Given any base family `(wt₀, col₀)` and an action `act : G_sym → C → C` compatible with an
   associative binary operation `mul` whose left translations are bijective, symmetrizing over
   `BaseIdx × G_sym` with weight `wt₀ α₀ / |G_sym|` automatically satisfies `sym_inv`, preserves
   total weight `∑ α, S.wt α = ∑ α₀, wt₀ α₀`, and preserves `forbid_sound` for any `G_sym`-invariant
   `forbidEdge`.
2. **Exact Actions & Forbidden-Edge Predicates Matching the C Generators**:
   - `model8` (`Unit`, `G_sym = Unit`): uncolored 8-flags (`∑ wt = 1`).
   - `model7` (`Fin 2`, `G_sym = Fin 2` XOR): global KKT cut `(V_+, V_-)` (`∑ wt = 1`).
   - `model5` (`Fin 4`, `G_sym = Fin 4` `V_4` XOR): global KKT cut `col >>> 1` paired with
     internal `subMono`-optimal cuts on `V_+` and `V_-` (`∑ wt = 1`).
   - `model6c` (`Fin 6`, `G_sym = Fin 8` `(Z_2)^3`): ordered base edges `(u, v)` (`H.Adj u v`)
     with neighborhood parts `0 = A = N(u)`, `1 = B = N(v)` (triangle-free => `A, B` independent!),
     `{2, 3} = (P_+, P_-)`, `{4, 5} = (R'_+, R'_-)` (`∑ wt = edgeDensity H bw`).
   - `modelMono` & `modelBi` (`Fin 8`, `G_sym = Fin 2`): ordered base edges `(u, v)` paired with
     global KKT cut `c`, split into monochromatic (`c u = c v`, normalized to `sign = 0`,
     `g_sw = 1` swapping `A ↔ B`) and bichromatic (`c u ≠ c v`, normalized to `v ∈ A_0, u ∈ B_1`,
     `g_sw = 3` swapping `A ↔ B` and flipping global sign `0 ↔ 1`).
-/

open SimpleGraph BigOperators

namespace Erdos23

section SymmetrizedSector

/-- General constructor building a `G_sym`-invariant `SectorModel` by averaging any base coloring
family `(wt₀, col₀)` uniformly over `G_sym`. -/
noncomputable def mkSymSectorModel {W : Type*} [Fintype W] (H : SimpleGraph W)
    {C G_sym BaseIdx : Type*} [Fintype BaseIdx] [Fintype G_sym] [Nonempty G_sym]
    (mul : G_sym → G_sym → G_sym)
    (hmul_bij : ∀ g : G_sym, Function.Bijective (mul g))
    (act : G_sym → C → C)
    (hact_mul : ∀ g h : G_sym, ∀ c : C, act (mul g h) c = act g (act h c))
    (forbidEdge : C → C → Bool)
    (hforbid_inv : ∀ g : G_sym, ∀ c₁ c₂ : C, forbidEdge (act g c₁) (act g c₂) = forbidEdge c₁ c₂)
    (wt₀ : BaseIdx → ℝ) (hwt₀ : ∀ α₀, 0 ≤ wt₀ α₀)
    (col₀ : BaseIdx → W → C)
    (hforbid₀ : ∀ α₀, 0 < wt₀ α₀ → ∀ x y : W, H.Adj x y →
      forbidEdge (col₀ α₀ x) (col₀ α₀ y) = false) :
    SectorModel W H C G_sym where
  Idx := BaseIdx × G_sym
  instFintypeIdx := inferInstance
  wt p := wt₀ p.1 / (Fintype.card G_sym : ℝ)
  wt_nonneg p := div_nonneg (hwt₀ p.1) (Nat.cast_nonneg _)
  col p x := act p.2 (col₀ p.1 x)
  act := act
  sym_inv g := by
    let e_g : G_sym ≃ G_sym := Equiv.ofBijective (mul g) (hmul_bij g)
    refine ⟨(Equiv.refl BaseIdx).prodCongr e_g, fun p => rfl, fun p x => ?_⟩
    exact hact_mul g p.2 (col₀ p.1 x)
  forbidEdge := forbidEdge
  forbid_sound p hp x y hadj := by
    have hcard_pos : (0 : ℝ) < (Fintype.card G_sym : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hwt0_pos : 0 < wt₀ p.1 := by
      by_contra hle
      have h0 : wt₀ p.1 ≤ 0 := le_of_not_gt hle
      have : wt₀ p.1 / (Fintype.card G_sym : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hcard_pos.le
      linarith
    rw [hforbid_inv p.2]
    exact hforbid₀ p.1 hwt0_pos x y hadj

lemma mkSymSectorModel_sum_wt {W : Type*} [Fintype W] (H : SimpleGraph W)
    {C G_sym BaseIdx : Type*} [Fintype BaseIdx] [Fintype G_sym] [Nonempty G_sym]
    (mul : G_sym → G_sym → G_sym) (hmul_bij : ∀ g, Function.Bijective (mul g))
    (act : G_sym → C → C) (hact_mul : ∀ g h c, act (mul g h) c = act g (act h c))
    (forbidEdge : C → C → Bool)
    (hforbid_inv : ∀ g c₁ c₂, forbidEdge (act g c₁) (act g c₂) = forbidEdge c₁ c₂)
    (wt₀ : BaseIdx → ℝ) (hwt₀ : ∀ α₀, 0 ≤ wt₀ α₀)
    (col₀ : BaseIdx → W → C)
    (hforbid₀ : ∀ α₀, 0 < wt₀ α₀ → ∀ x y : W, H.Adj x y →
      forbidEdge (col₀ α₀ x) (col₀ α₀ y) = false) :
    (∑ p : (mkSymSectorModel H mul hmul_bij act hact_mul forbidEdge hforbid_inv
              wt₀ hwt₀ col₀ hforbid₀).Idx,
      (mkSymSectorModel H mul hmul_bij act hact_mul forbidEdge hforbid_inv
        wt₀ hwt₀ col₀ hforbid₀).wt p) = ∑ α₀ : BaseIdx, wt₀ α₀ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card G_sym : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card G_sym : ℝ) ≠ 0 := hcard_pos.ne'
  change (∑ p : BaseIdx × G_sym, wt₀ p.1 / (Fintype.card G_sym : ℝ)) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α₀ _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end SymmetrizedSector

section ColorActions

/-- Bitwise XOR on `Fin (2^b)` (`b`-bit elementary abelian 2-group). -/
def finXor {b : ℕ} (g h : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨g.1 ^^^ h.1, Nat.xor_lt_two_pow g.2 h.2⟩

lemma finXor_self {b : ℕ} (g : Fin (2 ^ b)) : finXor g g = ⟨0, Nat.two_pow_pos b⟩ := by
  ext; simp [finXor]

lemma finXor_involutive {b : ℕ} (g : Fin (2 ^ b)) : Function.Involutive (finXor g) := by
  intro h
  ext
  simp [finXor, Nat.xor_comm g.1]

lemma finXor_bijective {b : ℕ} (g : Fin (2 ^ b)) : Function.Bijective (finXor g) :=
  (finXor_involutive g).bijective

/-- Action of `Fin 2` on `Fin 2` (`N7_2col`) via XOR. -/
def act2 : Fin 2 → Fin 2 → Fin 2 := @finXor 1

lemma act2_injective (g : Fin 2) : Function.Injective (act2 g) := by
  revert g; decide

lemma act2_mul (g h c : Fin 2) : act2 (finXor (b := 1) g h) c = act2 g (act2 h c) := by
  revert g h c; decide

/-- Action of `Fin 4` on `Fin 4` (`N5_4col`) via `V_4` XOR. -/
def act4 : Fin 4 → Fin 4 → Fin 4 := @finXor 2

lemma act4_injective (g : Fin 4) : Function.Injective (act4 g) := by
  revert g; decide

lemma act4_mul (g h c : Fin 4) : act4 (finXor (b := 2) g h) c = act4 g (act4 h c) := by
  revert g h c; decide

/-- Action `cmap6` of `Fin 8` on `Fin 6` (`N5_6col`):
bit 0 swaps `0 ↔ 1` (`A ↔ B`), bit 1 swaps `2 ↔ 3` (`P_+ ↔ P_-`), bit 2 swaps `4 ↔ 5` (`R'_+ ↔ R'_-`). -/
def act6 (g : Fin 8) (c : Fin 6) : Fin 6 :=
  let c1 := if (g.1 &&& 1) != 0 ∧ c.1 < 2 then c.1 ^^^ 1 else c.1
  let c2 := if (g.1 &&& 2) != 0 ∧ (2 ≤ c1 ∧ c1 < 4) then c1 ^^^ 1 else c1
  let c3 := if (g.1 &&& 4) != 0 ∧ (4 ≤ c2 ∧ c2 < 6) then c2 ^^^ 1 else c2
  if h : c3 < 6 then ⟨c3, h⟩ else c

lemma act6_injective (g : Fin 8) : Function.Injective (act6 g) := by
  revert g; decide

lemma act6_mul (g h : Fin 8) (c : Fin 6) : act6 (finXor (b := 3) g h) c = act6 g (act6 h c) := by
  revert g h c; decide

/-- Forbidden adjacent color predicate on `Fin 6` (`N5_6col`): `A = 0` and `B = 1` are independent sets
in any triangle-free graph (`u ~ x` and `u ~ y` implies `¬ (x ~ y)`). -/
def forbid6c (c₁ c₂ : Fin 6) : Bool :=
  (c₁.1 == 0 && c₂.1 == 0) || (c₁.1 == 1 && c₂.1 == 1)

lemma forbid6c_inv (g : Fin 8) (c₁ c₂ : Fin 6) :
    forbid6c (act6 g c₁) (act6 g c₂) = forbid6c c₁ c₂ := by
  revert g c₁ c₂; decide

/-- Action `cmap_v4` of `Fin 4` on `Fin 8` (`N4_8col`):
bit 0 swaps part `0 ↔ 1` (`A ↔ B`, i.e. colors `0 ↔ 2` and `1 ↔ 3`), bit 1 flips global sign `0 ↔ 1`. -/
def actV4On8 (g : Fin 4) (c : Fin 8) : Fin 8 :=
  let p := c.1 >>> 1
  let s := c.1 &&& 1
  let p' := if (g.1 &&& 1) != 0 ∧ p < 2 then p ^^^ 1 else p
  let s' := if (g.1 &&& 2) != 0 then s ^^^ 1 else s
  let res := (p' <<< 1) ||| s'
  if h : res < 8 then ⟨res, h⟩ else c

/-- `N4_8col_mono` symmetry action of `Fin 2` (`gs = {0, 1}`): swaps `A ↔ B` (`g_sw = 1`). -/
def actMono (g : Fin 2) (c : Fin 8) : Fin 8 :=
  actV4On8 (if g.1 = 0 then 0 else 1) c

lemma actMono_injective (g : Fin 2) : Function.Injective (actMono g) := by
  revert g; decide

lemma actMono_mul (g h : Fin 2) (c : Fin 8) :
    actMono (finXor (b := 1) g h) c = actMono g (actMono h c) := by
  revert g h c; decide

/-- `N4_8col_bi` symmetry action of `Fin 2` (`gs = {0, 3}`): swaps `A ↔ B` AND flips sign `0 ↔ 1`. -/
def actBi (g : Fin 2) (c : Fin 8) : Fin 8 :=
  actV4On8 (if g.1 = 0 then 0 else 3) c

lemma actBi_injective (g : Fin 2) : Function.Injective (actBi g) := by
  revert g; decide

lemma actBi_mul (g h : Fin 2) (c : Fin 8) :
    actBi (finXor (b := 1) g h) c = actBi g (actBi h c) := by
  revert g h c; decide

/-- Forbidden adjacent color predicate on `Fin 8` (`N4_8col`): `A = {0, 1}` and `B = {2, 3}` are
independent sets (`(c₁ >>> 1) == (c₂ >>> 1)` with `c₁ >>> 1 < 2`). -/
def forbidSplit8 (c₁ c₂ : Fin 8) : Bool :=
  ((c₁.1 >>> 1) == 0 && (c₂.1 >>> 1) == 0) || ((c₁.1 >>> 1) == 1 && (c₂.1 >>> 1) == 1)

lemma forbidSplit8_mono_inv (g : Fin 2) (c₁ c₂ : Fin 8) :
    forbidSplit8 (actMono g c₁) (actMono g c₂) = forbidSplit8 c₁ c₂ := by
  revert g c₁ c₂; decide

lemma forbidSplit8_bi_inv (g : Fin 2) (c₁ c₂ : Fin 8) :
    forbidSplit8 (actBi g c₁) (actBi g c₂) = forbidSplit8 c₁ c₂ := by
  revert g c₁ c₂; decide

end ColorActions

section ConcreteModels

open Classical in
/-- Given a triangle-free graph `H`, weights `bw`, and an ordered edge `(u, v)` (`H.Adj u v`),
partition `W` into `0 = A = N(u)`, `1 = B = N(v)`, `2 = P = R \ R'`, `3 = R' = peelCore H bw R`
where `R = W \ (A ∪ B)`. -/
noncomputable def edgeFramePart {W : Type*} [Fintype W] (H : SimpleGraph W) (bw : W → ℝ)
    (u v x : W) : Fin 4 :=
  if H.Adj u x then 0
  else if H.Adj v x then 1
  else
    let R : Finset W := Finset.univ.filter (fun z => ¬ H.Adj u z ∧ ¬ H.Adj v z)
    if x ∈ peelCore H bw R then 3 else 2

open Classical in
lemma edgeFramePart_forbid {W : Type*} [Fintype W] {H : SimpleGraph W} (hH : H.CliqueFree 3)
    (bw : W → ℝ) {u v : W} (_huv : H.Adj u v) {x y : W} (hxy : H.Adj x y) :
    ¬ (edgeFramePart H bw u v x = 0 ∧ edgeFramePart H bw u v y = 0) ∧
    ¬ (edgeFramePart H bw u v x = 1 ∧ edgeFramePart H bw u v y = 1) := by
  unfold edgeFramePart
  constructor
  · rintro ⟨hx, hy⟩
    by_cases hux : H.Adj u x
    · by_cases huy : H.Adj u y
      · exact no_triangle_of_cliqueFree_three hH hux huy hxy
      · simp [huy] at hy; split_ifs at hy <;> contradiction
    · simp [hux] at hx; split_ifs at hx <;> contradiction
  · rintro ⟨hx, hy⟩
    by_cases hux : H.Adj u x
    · simp [hux] at hx
    · by_cases hvx : H.Adj v x
      · by_cases huy : H.Adj u y
        · simp [huy] at hy
        · by_cases hvy : H.Adj v y
          · exact no_triangle_of_cliqueFree_three hH hvx hvy hxy
          · simp [huy, hvy] at hy; split_ifs at hy <;> contradiction
      · simp [hux, hvx] at hx; split_ifs at hx <;> contradiction

/-- Encode `(p : Fin 4, bP : Bool, bRp : Bool)` into `Fin 6` (`N5_6col`). -/
def mkCol6 (p : Fin 4) (bP bRp : Bool) : Fin 6 :=
  if p = 0 then 0
  else if p = 1 then 1
  else if p = 2 then (if bP then 3 else 2)
  else (if bRp then 5 else 4)

lemma forbid6c_mkCol6 {px py : Fin 4} (hn0 : ¬ (px = 0 ∧ py = 0)) (hn1 : ¬ (px = 1 ∧ py = 1))
    (bPx bRpx bPy bRpy : Bool) :
    forbid6c (mkCol6 px bPx bRpx) (mkCol6 py bPy bRpy) = false := by
  revert px py hn0 hn1 bPx bRpx bPy bRpy; decide

/-- Encode `(p : Fin 4, s : Bool)` into `Fin 8` (`N4_8col`: `2 * p + (if s then 0 else 1)`). -/
def mkCol8 (p : Fin 4) (sameSign : Bool) : Fin 8 :=
  if sameSign then ⟨2 * p.1, by omega⟩ else ⟨2 * p.1 + 1, by omega⟩

lemma forbidSplit8_mkCol8 {px py : Fin 4} (hn0 : ¬ (px = 0 ∧ py = 0)) (hn1 : ¬ (px = 1 ∧ py = 1))
    (sx sy : Bool) :
    forbidSplit8 (mkCol8 px sx) (mkCol8 py sy) = false := by
  revert px py hn0 hn1 sx sy; decide

/-- **Sector 8 (`N8_uncol`)**: Uncolored tuples (`C = Unit`, `G_sym = Unit`). -/
def model8 {W : Type*} [Fintype W] (H : SimpleGraph W) : SectorModel W H Unit Unit where
  Idx := Unit
  instFintypeIdx := inferInstance
  wt _ := 1
  wt_nonneg _ := zero_le_one
  col _ _ := ()
  act _ _ := ()
  sym_inv _ := ⟨Equiv.refl Unit, fun _ => rfl, fun _ _ => rfl⟩
  forbidEdge _ _ := false
  forbid_sound _ _ _ _ _ := rfl

/-- **Sector 7 (`N7_2col`)**: Global KKT cut distribution `μ`, symmetrized over `Fin 2`. -/
noncomputable def model7 {W : Type*} [Fintype W] (H : SimpleGraph W)
    {BaseIdx : Type*} [Fintype BaseIdx]
    (μ : BaseIdx → ℝ) (hμ : ∀ c, 0 ≤ μ c) (cut : BaseIdx → W → Bool) :
    SectorModel W H (Fin 2) (Fin 2) :=
  mkSymSectorModel H (@finXor 1) (@finXor_bijective 1) act2 act2_mul
    (fun _ _ => false) (fun _ _ _ => rfl)
    μ hμ (fun c x => if cut c x then 1 else 0) (fun _ _ _ _ _ => rfl)

open Classical in
/-- **Sector 5 (`N5_4col`)**: Global KKT cut `(V_+, V_-)` paired with `subMono`-minimal cuts
on `V_+` and `V_-`, symmetrized over `Fin 4` (`V_4`). -/
noncomputable def model5 {W : Type*} [Fintype W] (H : SimpleGraph W) (bw : W → ℝ)
    {BaseIdx : Type*} [Fintype BaseIdx]
    (μ : BaseIdx → ℝ) (hμ : ∀ c, 0 ≤ μ c) (cut : BaseIdx → W → Bool) :
    SectorModel W H (Fin 4) (Fin 4) :=
  let col₀ : BaseIdx → W → Fin 4 := fun α x =>
    let V0 : Finset W := Finset.univ.filter (fun z => cut α z = false)
    let V1 : Finset W := Finset.univ.filter (fun z => cut α z = true)
    let c0 := Classical.choose (exists_min_subMono H bw V0)
    let c1 := Classical.choose (exists_min_subMono H bw V1)
    if cut α x = false then
      (if c0 x then 1 else 0)
    else
      (if c1 x then 3 else 2)
  mkSymSectorModel H (@finXor 2) (@finXor_bijective 2) act4 act4_mul
    (fun _ _ => false) (fun _ _ _ => rfl)
    μ hμ col₀ (fun _ _ _ _ _ => rfl)

open Classical in
/-- **Sector 6c (`N5_6col`)**: Ordered edges `(u, v)` weighted by `bw u * bw v * 1_{u ~ v}`,
with `(P_+, P_-)` and `(R'_+, R'_-)` chosen `subMono`-optimally on `P` and `R'`, symmetrized
over `Fin 8` (`(Z_2)^3`). -/
noncomputable def model6c {W : Type*} [Fintype W] {H : SimpleGraph W} (hH : H.CliqueFree 3)
    (bw : W → ℝ) (hbw : ∀ x, 0 ≤ bw x) :
    SectorModel W H (Fin 6) (Fin 8) :=
  let wt₀ : W × W → ℝ := fun e => if H.Adj e.1 e.2 then bw e.1 * bw e.2 else 0
  have hwt₀ : ∀ e, 0 ≤ wt₀ e := fun e => by
    dsimp only [wt₀]
    split_ifs
    · exact mul_nonneg (hbw e.1) (hbw e.2)
    · exact le_rfl
  let col₀ : W × W → W → Fin 6 := fun e x =>
    let R : Finset W := Finset.univ.filter (fun z => ¬ H.Adj e.1 z ∧ ¬ H.Adj e.2 z)
    let Rp := peelCore H bw R
    let P := R \ Rp
    let cP := Classical.choose (exists_min_subMono H bw P)
    let cRp := Classical.choose (exists_min_subMono H bw Rp)
    mkCol6 (edgeFramePart H bw e.1 e.2 x) (cP x) (cRp x)
  have hforb : ∀ e, 0 < wt₀ e → ∀ x y : W, H.Adj x y →
      forbid6c (col₀ e x) (col₀ e y) = false := by
    intro e he x y hxy
    have huv : H.Adj e.1 e.2 := by
      by_contra hna; simp [wt₀, hna] at he
    obtain ⟨hn0, hn1⟩ := edgeFramePart_forbid hH bw huv hxy
    exact forbid6c_mkCol6 hn0 hn1 _ _ _ _
  mkSymSectorModel H (@finXor 3) (@finXor_bijective 3) act6 act6_mul
    forbid6c forbid6c_inv wt₀ hwt₀ col₀ hforb

open Classical in
/-- **Sector Mono (`N4_8col_mono`)**: Monochromatic ordered edges `(u, v)` (`cut α u = cut α v`),
normalized so `u` and `v` have sign `0` (`v ∈ A_0 = 0`, `u ∈ B_0 = 2`), symmetrized over `actMono`. -/
noncomputable def modelMono {W : Type*} [Fintype W] {H : SimpleGraph W} (hH : H.CliqueFree 3)
    (bw : W → ℝ) (hbw : ∀ x, 0 ≤ bw x)
    {BaseIdx : Type*} [Fintype BaseIdx]
    (μ : BaseIdx → ℝ) (hμ : ∀ α, 0 ≤ μ α) (cut : BaseIdx → W → Bool) :
    SectorModel W H (Fin 8) (Fin 2) :=
  let wt₀ : (W × W) × BaseIdx → ℝ := fun q =>
    if H.Adj q.1.1 q.1.2 ∧ cut q.2 q.1.1 = cut q.2 q.1.2 then
      bw q.1.1 * bw q.1.2 * μ q.2 else 0
  have hwt₀ : ∀ q, 0 ≤ wt₀ q := fun q => by
    dsimp only [wt₀]
    split_ifs
    · exact mul_nonneg (mul_nonneg (hbw q.1.1) (hbw q.1.2)) (hμ q.2)
    · exact le_rfl
  let col₀ : (W × W) × BaseIdx → W → Fin 8 := fun q x =>
    mkCol8 (edgeFramePart H bw q.1.1 q.1.2 x) (cut q.2 x == cut q.2 q.1.1)
  have hforb : ∀ q, 0 < wt₀ q → ∀ x y : W, H.Adj x y →
      forbidSplit8 (col₀ q x) (col₀ q y) = false := by
    intro q hq x y hxy
    have huv : H.Adj q.1.1 q.1.2 := by
      by_contra hna; simp [wt₀, hna] at hq
    obtain ⟨hn0, hn1⟩ := edgeFramePart_forbid hH bw huv hxy
    exact forbidSplit8_mkCol8 hn0 hn1 _ _
  mkSymSectorModel H (@finXor 1) (@finXor_bijective 1) actMono actMono_mul
    forbidSplit8 forbidSplit8_mono_inv wt₀ hwt₀ col₀ hforb

open Classical in
/-- **Sector Bi (`N4_8col_bi`)**: Bichromatic ordered edges `(u, v)` (`cut α u ≠ cut α v`),
normalized so `v ∈ N(u) = A` has sign `0` (`c = 0`) and `u ∈ N(v) = B` has sign `1` (`c = 3`),
symmetrized over `actBi`. -/
noncomputable def modelBi {W : Type*} [Fintype W] {H : SimpleGraph W} (hH : H.CliqueFree 3)
    (bw : W → ℝ) (hbw : ∀ x, 0 ≤ bw x)
    {BaseIdx : Type*} [Fintype BaseIdx]
    (μ : BaseIdx → ℝ) (hμ : ∀ α, 0 ≤ μ α) (cut : BaseIdx → W → Bool) :
    SectorModel W H (Fin 8) (Fin 2) :=
  let wt₀ : (W × W) × BaseIdx → ℝ := fun q =>
    if H.Adj q.1.1 q.1.2 ∧ cut q.2 q.1.1 ≠ cut q.2 q.1.2 then
      bw q.1.1 * bw q.1.2 * μ q.2 else 0
  have hwt₀ : ∀ q, 0 ≤ wt₀ q := fun q => by
    dsimp only [wt₀]
    split_ifs
    · exact mul_nonneg (mul_nonneg (hbw q.1.1) (hbw q.1.2)) (hμ q.2)
    · exact le_rfl
  let col₀ : (W × W) × BaseIdx → W → Fin 8 := fun q x =>
    mkCol8 (edgeFramePart H bw q.1.1 q.1.2 x) (cut q.2 x == cut q.2 q.1.2)
  have hforb : ∀ q, 0 < wt₀ q → ∀ x y : W, H.Adj x y →
      forbidSplit8 (col₀ q x) (col₀ q y) = false := by
    intro q hq x y hxy
    have huv : H.Adj q.1.1 q.1.2 := by
      by_contra hna; simp [wt₀, hna] at hq
    obtain ⟨hn0, hn1⟩ := edgeFramePart_forbid hH bw huv hxy
    exact forbidSplit8_mkCol8 hn0 hn1 _ _
  mkSymSectorModel H (@finXor 1) (@finXor_bijective 1) actBi actBi_mul
    forbidSplit8 forbidSplit8_bi_inv wt₀ hwt₀ col₀ hforb

end ConcreteModels

end Erdos23
