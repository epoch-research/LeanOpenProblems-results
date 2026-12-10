import Submission.E101.Geometry.RankFlagsExit

/-!
# Physical arity of a finite rank crop

* `FourDiagram.flagBill` counts actual `(wire, vertex)` flags at the shifted
  weak-rank address; `mass_flagBill_le` bounds its total by `n*(n-1)`.
  `rankTariff` adds the two forward differences of the middle count.
* `exists_paid_prefix` and `wireFlagsIn_pay` work on a single named wire.
* `arity_mul_margin_le` only needs a deep incident vertex per used wire and
  one bank one-sided in velocity for that wire. `rankCrop_arity` does this
  for the exact union of the four named witnesses of **any** selected rows.
* `rankCrop_arity_of_budget` is the real, linear-in-side bound for a tested
  top. The tariff may dominate the flag bill and need not be bounded per cell.

The two `WireBank.InDiagram` injections must realize the slopes and offsets
in the very diagram being cropped. The middle bank is only needed to form
the combined tariff. No arity or travel hypothesis on quantile curves.
-/

namespace E101.FourDiagram
noncomputable section
open Finset RankBill RankFlags
open scoped Classical

variable {W R : Type*} [Fintype W] {D : FourDiagram W R} {n m k : ℕ}
variable {aLo aHi bLo bHi cLo cHi : ℝ} {A : WireBank n aLo aHi} {B : WireBank m bLo bHi}

/-- Full nonnegative upper bill; neither collisions of addresses nor ties at
a vertex discard any physical wire's token. -/
def rankTariff (D : FourDiagram W R) (A : WireBank n aLo aHi) (B : WireBank m bLo bHi)
    (gap : aHi < bLo) (C : WireBank k cLo cHi) (o p : ℕ × ℕ) : ℕ :=
  bill (A.paddedCount B gap C o) p + D.flagBill A B o p

theorem mass_rankTariff_le (D : FourDiagram W R) (A : WireBank n aLo aHi) (B : WireBank m bLo bHi)
    (gap : aHi < bLo) (C : WireBank k cLo cHi) (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) (o : ℕ × ℕ) (P : ℕ) :
    (Rect.square 0 0 P).mass (D.rankTariff A B gap C o) ≤
      2*P*(k+1) + Fintype.card W * (Fintype.card W - 1) := by
  unfold rankTariff
  rw [Rect.mass_add]
  exact add_le_add (A.paddedCount_bill_le B gap C hAC hCB o P) (D.mass_flagBill_le A B o _)

/-- Sum over *distinct labels*. No disjointness in rank address or event time
is assumed; flags with different first component are distinct. -/
theorem arity_mul_margin_le (I : A.InDiagram D) (J : B.InDiagram D) (used : Finset W)
    {o : ℕ × ℕ} {H : Rect} {L : ℕ} (extent : H.xHi ≤ o.1+n ∧ H.yHi ≤ o.2+m)
    (seed : ∀ w ∈ used, ∃ z, (w,z) ∈ D.vertexFlags ∧ Deep H L (o + A.knotAddress B z))
    (side : ∀ w ∈ used, A.OneSided (D.vel w) ∨ B.OneSided (D.vel w)) :
    used.card * L ≤ 8 * H.mass (D.flagBill A B o) := calc
  _ = ∑ _ ∈ used, L := by simp
  _ ≤ ∑ w ∈ used, 8*(D.wireFlagsIn A B o H w).card := sum_le_sum fun w hw => by
    obtain ⟨z,hz,hd⟩ := seed w hw
    exact wireFlagsIn_pay I J hz hd extent (side w hw)
  _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (D.sum_wireFlagsIn_le A B o H used)

/-- The actual alphabet to pass to `FourDiagram.crop`, not the rank indices
appearing in a crop. Repeated uses of a wire count only once. -/
def witnessWires (D : FourDiagram W R) (rows : Finset R) : Finset W :=
  rows.biUnion fun r => univ.map (D.slot r)

theorem mem_witnessWires {rows : Finset R} {w : W} : w ∈ D.witnessWires rows ↔
    ∃ r ∈ rows, ∃ j, D.slot r j = w := by simp [witnessWires]

theorem slot_mem_witnessWires (D : FourDiagram W R) (rows : Finset R) :
    ∀ r ∈ rows, ∀ j, D.slot r j ∈ D.witnessWires rows :=
  fun r hr j => mem_witnessWires.mpr ⟨r,hr,j,rfl⟩

/-- Crop to the same positions and all four original slots of these rows. -/
def rankCrop (D : FourDiagram W R) (rows : Finset R) : FourDiagram (D.witnessWires rows) rows :=
  D.crop _ rows (D.slot_mem_witnessWires rows)

/-- Finite physical arity bill for a rank crop. One can use closed vertex
membership in `Q`; all payments are in the *half-open cells* of `H`. -/
theorem rankCrop_arity (I : A.InDiagram D) (J : B.InDiagram D) (gap : aHi < bLo) (rows : Finset R)
    {o : ℕ × ℕ} {Q H : Rect} {L : ℕ} (margin : Margin Q H L)
    (extent : H.xHi ≤ o.1+n ∧ H.yHi ≤ o.2+m)
    (loc : ∀ r ∈ rows, o + A.knotAddress B (D.pos r) ∈ Q.vertices) :
    (D.witnessWires rows).card * L ≤ 8 * H.mass (D.flagBill A B o) := by
  apply arity_mul_margin_le I J _ extent _ (fun w _ => A.oneSided_or_of_gap B gap (D.vel w))
  intro w hw
  obtain ⟨r,hr,j,rfl⟩ := mem_witnessWires.mp hw
  exact ⟨D.pos r,D.slot_mem_vertexFlags r j,margin.deep (loc r hr)⟩

/-- A top of side `4L` and tariff density at most `U` pays at most `128 U L`
physical labels, with no small-cell upper bound. Use `U/2` for the Jensen
good-top convention (`64 U L`). -/
theorem rankCrop_arity_of_budget (I : A.InDiagram D) (J : B.InDiagram D) (gap : aHi < bLo) (rows : Finset R)
    {o : ℕ × ℕ} {Q H : Rect} {L : ℕ} (hL : 0 < L) (margin : Margin Q H L)
    (extent : H.xHi ≤ o.1+n ∧ H.yHi ≤ o.2+m)
    (loc : ∀ r ∈ rows, o + A.knotAddress B (D.pos r) ∈ Q.vertices) {U : ℝ} {tariff : ℕ × ℕ → ℝ}
    (dom : ∀ p ∈ H.cells, (D.flagBill A B o p : ℝ) ≤ tariff p)
    (budget : H.mass tariff ≤ U * (4*(L : ℝ))^2) :
    ((D.witnessWires rows).card : ℝ) ≤ 128 * U * L := by
  have paid : ((D.witnessWires rows).card : ℝ)*L ≤ 8*((H.mass (D.flagBill A B o) : ℕ) : ℝ) := by
    exact_mod_cast rankCrop_arity I J gap rows margin extent loc
  rw [Rect.cast_mass] at paid
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hL : (0:ℝ) < L)
  calc
    _ ≤ _ := paid.trans (mul_le_mul_of_nonneg_left ((Rect.mass_mono dom).trans budget) (by norm_num))
    _ = _ := by ring

end
end E101.FourDiagram
