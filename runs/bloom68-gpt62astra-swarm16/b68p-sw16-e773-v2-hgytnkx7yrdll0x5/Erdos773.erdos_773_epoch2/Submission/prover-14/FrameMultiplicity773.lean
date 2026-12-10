import Mathlib

/-!
# Multiplicity of crossed pairs of frame coordinates

Fixing the signed outputs in slots `(1,4)` or `(3,2)` fixes two products. If the
outputs have distinct absolute values, both products are nonzero, and the signed
divisors `m + n` and `m - n` determine the entire frame. The bounds hold after
restriction to any finite support, with no input-side nondegeneracy assumptions.
-/

namespace Erdos773.FrameMultiplicity

/-- A frame `((m,n),(t,h))` of four signed integers. -/
abbrev Frame := (ℤ × ℤ) × (ℤ × ℤ)

/-- `mt + nh`. -/
def p1 (z : Frame) : ℤ := z.1.1 * z.2.1 + z.1.2 * z.2.2

/-- `nt - mh`. -/
def p2 (z : Frame) : ℤ := z.1.2 * z.2.1 - z.1.1 * z.2.2

/-- `mt - nh`. -/
def p3 (z : Frame) : ℤ := z.1.1 * z.2.1 - z.1.2 * z.2.2

/-- `nt + mh`. -/
def p4 (z : Frame) : ℤ := z.1.2 * z.2.1 + z.1.1 * z.2.2

theorem p1_add_p4 (z : Frame) :
    p1 z + p4 z = (z.1.1 + z.1.2) * (z.2.1 + z.2.2) := by unfold p1 p4; ring

theorem p1_sub_p4 (z : Frame) :
    p1 z - p4 z = (z.1.1 - z.1.2) * (z.2.1 - z.2.2) := by unfold p1 p4; ring

theorem p3_add_p2 (z : Frame) :
    p3 z + p2 z = (z.1.1 + z.1.2) * (z.2.1 - z.2.2) := by unfold p3 p2; ring

theorem p3_sub_p2 (z : Frame) :
    p3 z - p2 z = (z.1.1 - z.1.2) * (z.2.1 + z.2.2) := by unfold p3 p2; ring

/-- Each positive divisor supplies two signed divisors. The identity also holds
at zero, where both divisor finsets are empty by convention. -/
theorem card_int_divisors (a : ℤ) : a.divisors.card = 2 * a.natAbs.divisors.card := by
  simp only [Int.divisors, Finset.card_disjUnion, Finset.card_map, two_mul]

private def splitCoords (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + v.2, v.1 - v.2)

private theorem splitCoords_injective : Function.Injective splitCoords := by
  rintro ⟨a, b⟩ ⟨c, d⟩ he
  obtain ⟨hs, hd⟩ := Prod.mk.inj he
  apply Prod.ext <;> dsimp at * <;> omega

private theorem other_factor_eq {u v w a : ℤ} (ha : a ≠ 0) (hv : u * v = a)
    (hw : u * w = a) : v = w :=
  mul_left_cancel₀ (left_ne_zero_of_mul (hv.trans_ne ha)) (hv.trans hw.symm)

/-- In either crossing the first factors are the short sum and difference. The
long sum and difference are used in different orders, but both orders are injective. -/
private theorem card_factor_fiber_le (S : Finset Frame) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (long : ℤ × ℤ → ℤ × ℤ) (hinj : Function.Injective long)
    (hprod : ∀ z ∈ S, (splitCoords z.1).1 * (long z.2).1 = a ∧
      (splitCoords z.1).2 * (long z.2).2 = b) :
    S.card ≤ 4 * a.natAbs.divisors.card * b.natAbs.divisors.card := by
  calc
    S.card ≤ (a.divisors ×ˢ b.divisors).card := by
      apply Finset.card_le_card_of_injOn (fun z : Frame => splitCoords z.1)
      · intro z hz
        obtain ⟨hs, hd⟩ := hprod z hz
        exact Finset.mem_product.mpr
          ⟨Int.mem_divisors.mpr ⟨⟨_, hs.symm⟩, ha⟩, Int.mem_divisors.mpr ⟨⟨_, hd.symm⟩, hb⟩⟩
      · intro z hz w hw he
        change splitCoords z.1 = splitCoords w.1 at he
        obtain ⟨zs, zd⟩ := hprod z hz
        obtain ⟨ws, wd⟩ := hprod w hw
        rw [← he] at ws wd
        exact Prod.ext (splitCoords_injective he) (hinj (Prod.ext
          (other_factor_eq ha zs ws) (other_factor_eq hb zd wd)))
    _ = _ := by rw [Finset.card_product, card_int_divisors, card_int_divisors]; ring

private theorem add_sub_ne_zero {x y : ℤ} (hxy : x.natAbs ≠ y.natAbs) :
    x + y ≠ 0 ∧ x - y ≠ 0 := by
  constructor <;> intro h <;> apply hxy <;> apply Int.natAbs_eq_natAbs_iff.mpr
  · right; omega
  · left; omega

/-- Signed crossed-pair multiplicity for slots `(1,4)` on arbitrary finite support. -/
theorem card_p1_p4_le (W : Finset Frame) {x y : ℤ} (hxy : x.natAbs ≠ y.natAbs) :
    (W.filter (fun z => p1 z = x ∧ p4 z = y)).card ≤
      4 * (x + y).natAbs.divisors.card * (x - y).natAbs.divisors.card := by
  obtain ⟨hs, hd⟩ := add_sub_ne_zero hxy
  apply card_factor_fiber_le _ hs hd splitCoords splitCoords_injective
  intro z hz
  obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hz).2
  exact ⟨(p1_add_p4 z).symm.trans (congrArg₂ (· + ·) hx hy),
    (p1_sub_p4 z).symm.trans (congrArg₂ (· - ·) hx hy)⟩

/-- Signed crossed-pair multiplicity for slots `(3,2)` on arbitrary finite support. -/
theorem card_p3_p2_le (W : Finset Frame) {x y : ℤ} (hxy : x.natAbs ≠ y.natAbs) :
    (W.filter (fun z => p3 z = x ∧ p2 z = y)).card ≤
      4 * (x + y).natAbs.divisors.card * (x - y).natAbs.divisors.card := by
  obtain ⟨hs, hd⟩ := add_sub_ne_zero hxy
  apply card_factor_fiber_le _ hs hd (Prod.swap ∘ splitCoords)
    (Prod.swap_injective.comp splitCoords_injective)
  intro z hz
  obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hz).2
  exact ⟨(p3_add_p2 z).symm.trans (congrArg₂ (· + ·) hx hy),
    (p3_sub_p2 z).symm.trans (congrArg₂ (· - ·) hx hy)⟩

/-- Largest number of positive divisors of an integer in `[0,K]`, with `τ(0) = 0`. -/
def divisorMax (K : ℕ) : ℕ := (Finset.range (K + 1)).sup (fun k => k.divisors.card)

theorem card_divisors_le_divisorMax {k K : ℕ} (h : k ≤ K) : k.divisors.card ≤ divisorMax K :=
  Finset.le_sup (f := fun n : ℕ => n.divisors.card) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- Pass from a signed-fibre bound to an absolute-value bound, taking the union
over at most four pairs of signs. Positivity is not needed (zero has just one sign). -/
private theorem card_natAbs_pair_le (W : Finset Frame) (p q : Frame → ℤ)
    (hsigned : ∀ {x y : ℤ}, x.natAbs ≠ y.natAbs →
      (W.filter (fun z => p z = x ∧ q z = y)).card ≤
        4 * (x + y).natAbs.divisors.card * (x - y).natAbs.divisors.card)
    {X Y N : ℕ} (hX : X ≤ N) (hY : Y ≤ N) (hXY : X ≠ Y) :
    (W.filter (fun z => (p z).natAbs = X ∧ (q z).natAbs = Y)).card ≤
      16 * divisorMax (2 * N) ^ 2 := by
  let signs (K : ℕ) : Finset ℤ := {(K : ℤ), -(K : ℤ)}
  have hmem {a : ℤ} {K : ℕ} : a ∈ signs K ↔ a.natAbs = K := by
    simp only [signs, Finset.mem_insert, Finset.mem_singleton, Int.natAbs_eq_iff]
  have hcard (K : ℕ) : (signs K).card ≤ 2 := Finset.card_le_two
  let S := signs X ×ˢ signs Y
  let fiber (v : ℤ × ℤ) := W.filter (fun z => p z = v.1 ∧ q z = v.2)
  have hS : S.card ≤ 4 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hcard X) (hcard Y)
  have hcell (v : ℤ × ℤ) (hv : v ∈ S) : (fiber v).card ≤ 4 * divisorMax (2 * N) ^ 2 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hv
    have hx := hmem.mp h₁
    have hy := hmem.mp h₂
    have hN : v.1.natAbs + v.2.natAbs ≤ 2 * N := by rw [hx, hy]; omega
    calc
      (fiber v).card ≤ _ := hsigned (x := v.1) (y := v.2) (by rwa [hx, hy])
      _ ≤ 4 * divisorMax (2 * N) * divisorMax (2 * N) := Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (card_divisors_le_divisorMax ((Int.natAbs_add_le ..).trans hN)))
        (card_divisors_le_divisorMax ((Int.natAbs_sub_le ..).trans hN))
      _ = _ := by rw [pow_two, mul_assoc]
  calc
    _ ≤ (S.biUnion fiber).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hzW, h₁, h₂⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_biUnion.mpr ⟨(p z, q z), Finset.mem_product.mpr ⟨hmem.mpr h₁, hmem.mpr h₂⟩,
        Finset.mem_filter.mpr ⟨hzW, rfl, rfl⟩⟩
    _ ≤ S.card * (4 * divisorMax (2 * N) ^ 2) := S.card_biUnion_le_card_mul fiber _ hcell
    _ ≤ 4 * (4 * divisorMax (2 * N) ^ 2) := Nat.mul_le_mul_right _ hS
    _ = _ := by ring

/-- Absolute-value multiplicity for slots `(1,4)` and distinct outputs at most `N`. -/
theorem card_natAbs_p1_p4_le (W : Finset Frame) {X Y N : ℕ}
    (hX : X ≤ N) (hY : Y ≤ N) (hXY : X ≠ Y) :
    (W.filter (fun z => (p1 z).natAbs = X ∧ (p4 z).natAbs = Y)).card ≤
      16 * divisorMax (2 * N) ^ 2 :=
  card_natAbs_pair_le W p1 p4 (card_p1_p4_le W) hX hY hXY

/-- Absolute-value multiplicity for slots `(3,2)` and distinct outputs at most `N`. -/
theorem card_natAbs_p3_p2_le (W : Finset Frame) {X Y N : ℕ}
    (hX : X ≤ N) (hY : Y ≤ N) (hXY : X ≠ Y) :
    (W.filter (fun z => (p3 z).natAbs = X ∧ (p2 z).natAbs = Y)).card ≤
      16 * divisorMax (2 * N) ^ 2 :=
  card_natAbs_pair_le W p3 p2 (card_p3_p2_le W) hX hY hXY

end Erdos773.FrameMultiplicity
