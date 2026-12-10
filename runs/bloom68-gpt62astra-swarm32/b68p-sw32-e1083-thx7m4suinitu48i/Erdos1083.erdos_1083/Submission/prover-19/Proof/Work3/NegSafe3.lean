import Submission.Proof.Work3.NegInstance3
import Submission.Proof.Work.SafeScene26

/-! # Folding the two ordinary endpoint forests for a safe mask

The selected edges stay in their original parent. In particular, a cross test is
converted to a flag using exactness on `F.X i ×ˢ F.Y i`, not by assuming the
crossed pair is in the selected mask. The two forest folds are uniform in the
parent, the supports, and the choice of scheduling regime. -/

noncomputable section
namespace Erdos1083.NegSafe3
open NegInstance3 PolarForest32 PolarClaims5 FoldedForest RealRank

variable {a b nx ny d h j : ℕ} {ε : ℝ} {F : Family a b} {i : F.ι}
variable {E : Finset (F.Pair i)}

private theorem rectangle_price (M : Native F i nx ny) (hε : 0 ≤ ε)
    (K : Finset (F.Pair i)) (hK : K ⊆ F.flags i)
    (cross : ∀ p ∈ K, ∀ q ∈ K, (p.1, q.2) ∈ F.flags i) :
    (K.card : ℝ) ≤ 2 * price a b (F.R i) ε := calc
  (K.card : ℝ) ≤ 2 * (F.R i : ℝ) ^ (a+b-1) := by exact_mod_cast M.rectangle K hK cross
  _ ≤ 2 * price a b (F.R i) ε := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [price, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast F.R_one i) (le_add_of_nonneg_right hε)

/-- A scene on precisely `E`, with the native tests and the original rectangle price. -/
def scene (M : Native F i nx ny) (hε : 0 ≤ ε) (he : E ⊆ F.flags i) :
    Safe26.Scene F i nx ny 2 2 ε := by
  have ends {z : F.Pair i} (hz : z ∈ E) : z.1 ∈ F.X i ∧ z.2 ∈ F.Y i :=
    Finset.mem_product.mp (F.flags_sub i (he hz))
  exact {
    E := E, sub := he, x := M.x, y := M.y, px := M.px, py := M.py
    degX := fun z hz => M.dx z.2 (ends hz).2
    degY := fun z hz => M.dy z.1 (ends hz).1
    hitX := fun z hz => (M.xexact z.1 (ends hz).1 z.2 (ends hz).2).mpr (he hz)
    hitY := fun z hz => (M.yexact z.1 (ends hz).1 z.2 (ends hz).2).mpr (he hz)
    rectX := fun K hK hh => rectangle_price M hε K (hK.trans he) fun p hp q hq =>
      (M.xexact p.1 (ends (hK hp)).1 q.2 (ends (hK hq)).2).mp (hh p hp q hq)
    rectY := fun K hK hh => rectangle_price M hε K (hK.trans he) fun p hp q hq =>
      (M.yexact p.1 (ends (hK hp)).1 q.2 (ends (hK hq)).2).mp (hh p hp q hq) }

/-- Both the scene and the node count the very same edge mask; neither the witnesses
nor the support tests create extra edges. The format is exactly the input format. -/
def node (M : Native F i nx ny) (hε : 0 ≤ ε) (he : E ⊆ F.flags i)
    {Sx : Set (Point nx)} {Sy : Set (Point ny)} (fx : Fmt Sx d) (fy : Fmt Sy d)
    (hx : dim Sx ≤ h) (hy : dim Sy ≤ j)
    (ends : ∀ z ∈ E, M.x z.1 ∈ Sx ∧ M.y z.2 ∈ Sy) : Safe26.Node F i nx ny 2 2 ε h j where
  scene := scene M hε he
  Sx := Sx
  Sy := Sy
  hx := hx
  hy := hy
  fmt := d
  fx := fx
  fy := fy
  E := E
  sub := fun _ hz => hz
  ends := ends

/-- Uniform upper bound for the actual f26 node score, including both active lists. -/
def scoreBound (nx ny h j : ℕ) := (h+j) * (2^nx + 2^ny + 1) + 2^nx + 2^ny

/-- Every node (not just a root, and not just in degree two) is in the folded mask
at its own format and a rank bound independent of the support and parent. -/
theorem node_mem {D : ℕ} {A : ℝ} (N : Safe26.Node F i nx ny D A ε h j) :
    forestMask (Safe26.strata F nx ny D h j A ε) (scoreBound nx ny h j) N.fmt i N.E := by
  refine ⟨N, ?_, le_rfl, fun _ hz => hz⟩
  change N.score ≤ scoreBound nx ny h j
  have x : (active N.Sx).card ≤ 2^nx := by simpa using depth_bound N.Sx
  have y : (active N.Sy).card ≤ 2^ny := by simpa using depth_bound N.Sy
  exact add_le_add (add_le_add (Nat.mul_le_mul_right _ (add_le_add N.hx N.hy)) x) y

/-- Hereditary codimension `(1,1)` schedule throughout the `(H,H)` forest. -/
theorem schedulable_balanced (ha : 2 ≤ a) (hab : a ≤ b) :
    Safe26.Schedulable a b (a+b-1) (a+b-1) :=
  Safe26.schedulable_of_regime (by omega) (by omega) (.balanced (by simp) (by simp))

/-- Hereditary codimension `(1,1)` schedule throughout the `(H+1,H−1)` forest.
It is the left critical case of the numerical schedule, requiring `a ≤ b`. -/
theorem schedulable_left (ha : 2 ≤ a) (hab : a ≤ b) :
    Safe26.Schedulable a b ((a+b-1)+1) ((a+b-1)-1) :=
  Safe26.schedulable_of_regime (by omega) (by omega)
    (.criticalLeft (by simp only [Nat.mul_one]; omega) (by simp only [Nat.mul_one]; omega) hab)

/-- Fold the two actual f26 forests with the same dirty bill. Every safe mask is a
single node of one arm. Choosing the arm *after* seeing the supports costs no extra
loss in the smaller-radius coefficient (`Affordable.anyOf`). -/
theorem safe_affordable (hε : 0 < ε)
    (balanced : Cuts (Safe26.strata F nx ny 2 (a+b-1) (a+b-1) 2 ε) ε)
    (left : Cuts (Safe26.strata F nx ny 2 ((a+b-1)+1) ((a+b-1)-1) 2 ε) ε)
    (bill : DirtyBill F ε) : Affordable F ε (Safe F nx ny) := by
  let H := a+b-1
  let arm : Bool → Mask F
    | false => forestMask (Safe26.strata F nx ny 2 H H 2 ε) (scoreBound nx ny H H)
    | true => forestMask (Safe26.strata F nx ny 2 (H+1) (H-1) 2 ε) (scoreBound nx ny (H+1) (H-1))
  have paid : ∀ k, Affordable F ε (arm k) := by
    rintro (_ | _)
    · exact Affordable.of_forest _ balanced bill _
    · exact Affordable.of_forest _ left bill _
  apply Affordable.of_subsets (Affordable.anyOf paid)
  intro d
  refine ⟨d, ?_⟩
  rintro i E he ⟨M, Sx, Sy, fx, fy, hx, hy, hx' | hy', ends⟩
  · exact ⟨E, fun _ hz => hz, he, false, node_mem (node M hε.le he fx fy hx' hy ends)⟩
  · have hx' : dim Sx ≤ H+1 := hx.trans (by dsimp [H]; omega)
    have hy' : dim Sy ≤ H-1 := hy'.trans (by dsimp [H]; omega)
    exact ⟨E, fun _ hz => hz, he, true, node_mem (node M hε.le he fx fy hx' hy' ends)⟩

end Erdos1083.NegSafe3
