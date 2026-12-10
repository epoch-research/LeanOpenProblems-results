import Submission.WireBounds
import Submission.WireCarry
import Submission.WireMix
import Submission.RowLift

/-!
# An averaging construction for distinct subset sums

Start with unit mass at wire zero. At each step, average the masses of two
adjacent wires and record the average. Successive pairs share exactly one
wire. After `b` steps let `B i` be the `i`-th recorded average times `2^b`,
and let `q` be the final total mass on the first `l` wires times `2^b`.
These are integers. (The list in `Wire` stores the steps in reverse of this
mass-computation order.)

The key property, `carry_identity`, concerns any ternary vector `e` such that
`∑ i, B i * e i = q * k`. Run the operations in the opposite order, starting
with `-k` on the first `l` wires and zero on the rest, and replacing each pair
`u,v` by two copies of `(u+v+e i)/2`. The alias equation says the final value
on wire zero is zero. Parity forces every update to be integral: the leading
coefficient is odd and the tail coefficients are doubled. For `k ≥ 0` the
values thus remain nondecreasing and nonpositive, so *all* final values are
zero. Comparing the initial and final totals gives `∑ i, e i = l*k`. The
negative case follows by negation, and for `k = 0` every digit must be zero.

Use positive weights `q - B i % q`. A ternary zero relation on these weights
would yield the above alias equation with `(l-1)*k = -∑ i, (B i / q)*e i`.
Thus `∑ i, B i / q < l-1` is sufficient for distinct subset sums (`lift_row`).

To satisfy this budget while making `q/2^b` small, first mix on `8*s` wires
until every mass is below `1/(2*s)`. Only now choose `l`, large enough to pay
for `2*s` wraps at every preparation step. Mix on `D = s*l` wires until
each mass is between `1/(2*D)` and `2/D`. Then `q/2^b` is between `1/(2*s)`
and `2/s`. No post-preparation average needs wrapping, so the budget holds and
all `b` distinct weights are at most `q ≤ (2/s)*2^b`.
-/
namespace ErdosWire

private theorem flatten {D : ℕ} (hD : 3 ≤ D) (T : List ℕ)
    (hp : Path (0::T)) (hf : Fits (0::T) D) :
    ∃ pre U : List ℕ, pre ++ (0::T) = 0::U ∧ Path (0::U) ∧ Fits (0::U) D ∧
      ∀ i < D, 1 / (2*(D : ℝ)) ≤ den (0::U) i ∧ den (0::U) i ≤ 2/(D : ℝ) := by
  have hpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨pre, U, h, hp', hf', hc⟩ := mix hD T hp hf (den_nonneg _) (den_antitone _)
    (den_sum (by omega) hf) ((1/(D:ℝ))/2) (by positivity)
  refine ⟨pre, U, h, hp', hf', fun i hi => ?_⟩
  have ha := abs_lt.mp (hc i hi)
  rw [show 1 / (2*(D:ℝ)) = (1 / (D:ℝ)) / 2 by ring,
    show 2 / (D:ℝ) = 2 * (1/(D:ℝ)) by ring]
  constructor <;> linarith [show (0 : ℝ) ≤ 1/(D:ℝ) by positivity]

private theorem charge_density (L : List ℕ) (l : ℕ) :
    (charge L l : ℝ) / (2:ℝ)^L.length = ∑ i ∈ Finset.range l, den L i := by
  simp only [charge, Int.cast_sum, den, Finset.sum_div]

/-- For any desired saving factor `s/2`, the two-stage wire construction
produces a positive sum-distinct row with at least that factor of compression. -/
theorem counter_row (s : ℕ) (hs : 2 ≤ s) :
    ∃ (N : ℕ) (A : Finset ℕ), 0 < N ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧
      (N : ℝ) ≤ (2/(s : ℝ)) * 2 ^ A.card := by
  have hs₀ : 0 < s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs₀
  -- Preparation, confined to the first `w` wires.
  let w := 8*s
  have hw : 3 ≤ w := by dsimp [w]; omega
  have hf₀ : Fits [0] w := by simpa [Fits] using (show 0+1 < w by omega)
  obtain ⟨_, T, _, hpT, hfT, hT⟩ := flatten hw [] rfl hf₀
  let V := 0 :: T
  have prep (i : ℕ) : den V i < 1/(2*(s : ℝ)) := by
    by_cases hi : i < w
    · apply (hT i hi).2.trans_lt
      dsimp only [w]
      push_cast
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      linarith
    · rw [den_outside (by omega) hfT (show w ≤ i by omega)]
      positivity
  -- Choose the cut AFTER the length of the preparation is known.
  let l := V.length * (2*s) + w + 2
  let D := s*l
  have hwl : w ≤ l := by dsimp only [l]; omega
  have hl₀ : 0 < l := by omega
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl₀
  have hlD : l ≤ D := Nat.le_mul_of_pos_left _ hs₀
  have hD : 3 ≤ D := hw.trans (hwl.trans hlD)
  have hfD : Fits V D := fun j hj => (hfT j hj).trans_le (hwl.trans hlD)
  obtain ⟨pre, U, heq, hpU, hfU, hU⟩ := flatten hD T hpT hfD
  let L := pre ++ V
  have eL : L = 0 :: U := heq
  have hL (i : ℕ) (hi : i < l) : 1 / (2*(D : ℝ)) ≤ den L i ∧ den L i ≤ 2/(D : ℝ) :=
    eL ▸ hU i (hi.trans_le hlD)
  let q := charge L l
  let K := (2:ℝ)^L.length
  have hK : 0 < K := by dsimp [K]; positivity
  have hρ : (q : ℝ)/K = ∑ i ∈ Finset.range l, den L i := charge_density L l
  have hlow : 1/(2*(s:ℝ)) ≤ (q : ℝ)/K := calc
    _ = (l:ℝ) * (1/(2*(D:ℝ))) := by dsimp only [D]; push_cast; field_simp
    _ = ∑ _i ∈ Finset.range l, (1/(2*(D:ℝ))) := by simp
    _ ≤ _ := hρ.symm ▸ Finset.sum_le_sum (fun i hi => (hL i (Finset.mem_range.mp hi)).1)
  have hhigh : (q : ℝ)/K ≤ 2/(s:ℝ) := calc
    _ = _ := hρ
    _ ≤ ∑ _i ∈ Finset.range l, 2/(D:ℝ) := Finset.sum_le_sum fun i hi =>
      (hL i (Finset.mem_range.mp hi)).2
    _ = (l:ℝ)*(2/(D:ℝ)) := by simp
    _ = _ := by dsimp only [D]; push_cast; field_simp
  have hq : 0 < q := by
    have hpos := lt_of_lt_of_le (show (0 : ℝ) < 1/(2*(s:ℝ)) by positivity) hlow
    have : (0:ℝ) < q := (div_pos_iff_of_pos_right hK).mp hpos
    exact_mod_cast this
  have hscale : K ≤ ((2*s:ℕ):ℝ)*(q:ℝ) := by
    push_cast
    have h := (div_le_div_iff₀ (by positivity) hK).mp hlow
    linarith
  have hb := wrap_bound pre V q hq (2*s) hscale (fun i => (prep i).trans_le hlow)
  have hbudget : (∑ i, coef L i / q) < (l : ℤ)-1 := by
    apply hb.trans_lt
    dsimp only [l]; push_cast; omega
  obtain ⟨A, hcard, hsub, hinj⟩ := lift_row (coef L) q hq l (coef_nonneg _)
    (carry_identity (by omega : 0 < D) hlD (eL ▸ hpU) (eL ▸ hfU)) hbudget
  refine ⟨q.toNat, A, Int.pos_iff_toNat_pos.mp hq, hsub, hinj, ?_⟩
  rw [hcard, ← Int.cast_natCast, Int.toNat_of_nonneg hq.le]
  exact (div_le_iff₀ hK).mp hhigh

end ErdosWire
