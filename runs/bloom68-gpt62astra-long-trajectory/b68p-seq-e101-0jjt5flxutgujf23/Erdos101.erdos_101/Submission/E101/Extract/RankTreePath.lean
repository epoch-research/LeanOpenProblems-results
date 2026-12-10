import Submission.E101.Extract.RankTreeBasic

/-!
# The time bill on finite rank-coordinate L-paths

Attach the time advance on the bottom and left edges (eastwards and
southwards respectively) to their unit cell. These are **differences**, not
the oscillation of the cell multiplied by its area. On every row/column of
a leaf they telescope, including the last edge up to its closed boundary.
Thus the whole bill of a side-`r` leaf costs at most `2 r D_S`.

For the lower bound, pair each northern-quarter row with an eastern-quarter
column. Starting on the west boundary, travel east on that row, then south
on that column. The endpoints bracket the central pair. We may pay with the
*whole* row and column. No continuity or vector integration is needed.
-/
namespace E101.RankTree
open Finset RankBill

/-- Exactly the order of meeting time in the slow and fast rank indices. -/
def TimeOrder (t : Addr → ℝ) : Prop := ∀ ⦃p z : Addr⦄, p.1 ≤ z.1 → z.2 ≤ p.2 → t p ≤ t z

/-- It suffices to bound differences on the closed integer vertices. In
particular a diameter of the full real-rank image is an admissible bound. -/
def OscBound (t : Addr → ℝ) (S : Node) (v : ℝ) : Prop :=
  ∀ p ∈ S.rect.vertices, ∀ z ∈ S.rect.vertices, t z - t p ≤ v

/-- When `4*g = S.side` this is the central half (in absolute unit coordinates). -/
def central (S : Node) (g : ℕ) := Rect.square (S.x+g) (S.y+g) (2*g)

private def east (t : Addr → ℝ) (p : Addr) := t (p.1+1,p.2) - t p
private def south (t : Addr → ℝ) (p : Addr) := t p - t (p.1,p.2+1)
private def rays (t : Addr → ℝ) (S : Node) (i : ℕ) :=
  (t (S.x+S.side,S.y+i) - t (S.x,S.y+i)) + (t (S.x+i,S.y) - t (S.x+i,S.y+S.side))

private theorem rays_nonneg {t} (ht : TimeOrder t) (S : Node) (i : ℕ) : 0 ≤ rays t S i :=
  add_nonneg (sub_nonneg.mpr (ht (Nat.le_add_right ..) le_rfl))
    (sub_nonneg.mpr (ht le_rfl (Nat.le_add_right ..)))

private theorem mass_rays (t : Addr → ℝ) (S : Node) :
    S.rect.mass (east t + south t) = ∑ i ∈ range S.side, rays t S i := by
  have row (y : ℕ) : (∑ x ∈ Ico S.x (S.x+S.side), east t (x,y)) =
      t (S.x+S.side,y) - t (S.x,y) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    simpa only [east,Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun i => t (S.x+i,y)) S.side
  have col (x : ℕ) : (∑ y ∈ Ico S.y (S.y+S.side), south t (x,y)) =
      t (x,S.y) - t (x,S.y+S.side) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    simpa only [south,Nat.add_assoc,Nat.add_zero] using sum_range_sub' (fun i => t (x,S.y+i)) S.side
  change S.rect.mass (fun p => east t p + south t p) = _
  rw [Rect.mass_add,Rect.mass_rows _ (east t),Rect.mass_cols _ (south t)]
  simp only [Node.rect,Rect.square,row,col,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,rays,sum_add_distrib]

private theorem upper {t S v} (h : OscBound t S v) :
    S.rect.mass (east t + south t) ≤ 2 * (S.side * v) := by
  rw [mass_rays]
  calc
    _ ≤ ∑ _i ∈ range S.side, (v+v) := by
      apply sum_le_sum; intro i hi; have := mem_range.mp hi
      apply add_le_add <;> apply h <;> simp only [Rect.mem_vertices,Node.rect,Rect.square] <;> omega
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem lower {t S g p z} (ht : TimeOrder t) (hg : S.side = 4*g)
    (hp : p ∈ (central S g).vertices) (hz : z ∈ (central S g).vertices) :
    g * (t z - t p) ≤ S.rect.mass (east t + south t) := by
  rw [mass_rays]
  simp only [central,Rect.square,Rect.mem_vertices] at hp hz
  calc
    _ = ∑ _i ∈ Ico (3*g) (4*g), (t z - t p) := by
      simp [nsmul_eq_mul,Nat.card_Ico,show 4*g-3*g = g by omega,mul_sub]
    _ ≤ ∑ i ∈ Ico (3*g) (4*g), rays t S i := by
      apply sum_le_sum; intro i hi; obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
      have ha : t (S.x,S.y+i) ≤ t p := ht (by omega) (by dsimp; omega)
      have hb : t z ≤ t (S.x+i,S.y) := ht (by dsimp; omega) (by omega)
      have hc : t (S.x+i,S.y+S.side) ≤ t (S.x+S.side,S.y+i) := ht (by dsimp; omega) (by dsimp; omega)
      dsimp only [rays]; linarith only [ha,hb,hc]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (hg ▸ (mem_Ico.mp hi).2))
      fun i _ _ => rays_nonneg ht S i

/-- The finite rank L-path lower bound; applies to **arbitrary** upper
oscillation bounds and any square partition, independently of why it stopped. -/
theorem path_cost {t : Addr → ℝ} (ht : TimeOrder t) {Q : Node} {g : ℕ} (hg : Q.side = 4*g)
    {p z : Addr} (hp : p ∈ (central Q g).vertices) (hz : z ∈ (central Q g).vertices)
    {F : Finset Node} (part : Partition F Q) {v : Node → ℝ} (osc : ∀ S ∈ F, OscBound t S (v S)) :
    Q.side * (t z - t p) ≤ 8 * ∑ S ∈ F, (S.side : ℝ) * v S := by
  have split : Q.rect.mass (east t + south t) = ∑ S ∈ F, S.rect.mass (east t + south t) := by
    simp only [Rect.mass,← sum_biUnion part.disjoint,part.cover]
  have h := (lower ht hg hp hz).trans_eq split |>.trans (sum_le_sum fun S hs => upper (osc S hs))
  rw [← mul_sum] at h
  rw [hg,Nat.cast_mul,Nat.cast_ofNat]; linarith only [h]

/-- Closed real-rank rectangle in absolute (untranslated) board coordinates. -/
def closedRanks (R : Rect) : Set (ℝ × ℝ) :=
  Set.Icc (R.xLo:ℝ) R.xHi ×ˢ Set.Icc (R.yLo:ℝ) R.yHi

private theorem real_mem {p : Addr} {R : Rect} (hp : p ∈ R.vertices) : ((p.1:ℝ),(p.2:ℝ)) ∈ closedRanks R := by
  simpa only [closedRanks,Set.mem_prod,Set.mem_Icc,Nat.cast_le] using Rect.mem_vertices.mp hp

/-- Real central ranks need not be integer sites. Bracket them by the two
integer time-extreme corners of the central half. Monotonicity is needed
**only on `Q`**; clamping supplies a harmless extension for `path_cost`. -/
theorem path_cost_real {Q : Node} {g : ℕ} (hg : Q.side = 4*g) {t : ℝ × ℝ → ℝ}
    (ht : ∀ p ∈ closedRanks Q.rect, ∀ z ∈ closedRanks Q.rect, p.1 ≤ z.1 → z.2 ≤ p.2 → t p ≤ t z)
    {p z : ℝ × ℝ} (hp : p ∈ closedRanks (central Q g)) (hz : z ∈ closedRanks (central Q g))
    {F : Finset Node} (part : Partition F Q) {v : Node → ℝ}
    (osc : ∀ S ∈ F, ∀ a ∈ closedRanks S.rect, ∀ b ∈ closedRanks S.rect, t b - t a ≤ v S) :
    Q.side * (t z - t p) ≤ 8 * ∑ S ∈ F, (S.side:ℝ)*v S := by
  let R := central Q g
  have fit : RankLocal.Fits R Q.rect := by constructor <;> dsimp [R,central,Node.rect,Rect.square] <;> omega
  have sub : closedRanks R ⊆ closedRanks Q.rect := Set.prod_mono
    (Set.Icc_subset_Icc (Nat.cast_le.mpr fit.xl) (Nat.cast_le.mpr fit.xh))
    (Set.Icc_subset_Icc (Nat.cast_le.mpr fit.yl) (Nat.cast_le.mpr fit.yh))
  have hx : (Q.rect.xLo:ℝ) ≤ Q.rect.xHi := Nat.cast_le.mpr (Nat.le_add_right ..)
  have hy : (Q.rect.yLo:ℝ) ≤ Q.rect.yHi := Nat.cast_le.mpr (Nat.le_add_right ..)
  let clip := fun a : Addr => ((Set.projIcc _ _ hx a.1).val,(Set.projIcc _ _ hy a.2).val)
  have inside (a : Addr) : clip a ∈ closedRanks Q.rect := ⟨(Set.projIcc _ _ hx a.1).2,(Set.projIcc _ _ hy a.2).2⟩
  have same {a : Addr} (ha : a ∈ Q.rect.vertices) : clip a = ((a.1:ℝ),(a.2:ℝ)) :=
    Prod.ext (congrArg Subtype.val (Set.projIcc_of_mem hx (real_mem ha).1))
      (congrArg Subtype.val (Set.projIcc_of_mem hy (real_mem ha).2))
  have order : TimeOrder (t ∘ clip) := fun a b h₁ h₂ => ht _ (inside a) _ (inside b)
    (Set.monotone_projIcc hx (Nat.cast_le.mpr h₁)) (Set.monotone_projIcc hy (Nat.cast_le.mpr h₂))
  let a := (R.xLo,R.yHi)
  let b := (R.xHi,R.yLo)
  have ha : a ∈ R.vertices := by simp [a,R,central,Rect.square]
  have hb : b ∈ R.vertices := by simp [b,R,central,Rect.square]
  have left : t (clip a) ≤ t p := by
    apply ht _ (inside a) _ (sub hp) <;> rw [same (fit.vertices ha)]
    · exact hp.1.1
    · exact hp.2.2
  have right : t z ≤ t (clip b) := by
    apply ht _ (sub hz) _ (inside b) <;> rw [same (fit.vertices hb)]
    · exact hz.1.2
    · exact hz.2.1
  apply (mul_le_mul_of_nonneg_left (sub_le_sub right left) (Nat.cast_nonneg Q.side)).trans
  apply path_cost order hg ha hb part
  intro S hs u hu w hw
  have f := Node.fits_of_cells (part.subset hs)
  simpa only [Function.comp_apply,same (f.vertices hu),same (f.vertices hw)] using
    osc S hs _ (real_mem hu) _ (real_mem hw)

end E101.RankTree
