import Submission.ChartOwnership
import Submission.ExceptionalCover
import Submission.PlaneSpecialize

/-! # Euclidean physical and angular occupancy of the exceptional component -/

noncomputable section
namespace Erdos1083.ExceptionalEuclidean

open Set MvPolynomial WittPivot WittPivot.Plane ExceptionalCover

variable {k : Type*} [Field k] [CharZero k] [Algebra k ℂ] {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Eu (ι : Type*) := EuclideanSpace ℝ ι
abbrev Motion (ι : Type*) [Fintype ι] := Eu ι ≃ᵃⁱ[ℝ] Eu ι

def act (g : Motion ι) (v : Eu ι) : Eu ι := g v

/-- The difference labels in the affine chart at a red label `p`. -/
def diff (p q : Eu ι × Eu ι) : Eu ι × Eu ι := (q.1 - p.1, q.2 - p.2)

/-- The correct anchor is matched by the *same* motion matching every marked
endpoint of a common line component. The result includes the singular case
where the intrinsic complex plane has very few real points. -/
theorem anchored_motion (W : Plane k ι) (p : Eu ι × Eu ι) (A : Set (Eu ι × Eu ι))
    (h₀ : W.Rel (0 : ι → ℂ) 0)
    (hA : ∀ q ∈ A, W.Rel (realTuple (diff p q).1) (realTuple (diff p q).2)) :
    ∃ g : Motion ι, Hits act g p ∧ ∀ q ∈ A, Hits act g q := by
  have hh : ∀ z ∈ diff p '' A, W.Rel (realTuple z.1) (realTuple z.2) := by
    rintro z ⟨q,hq,rfl⟩; exact hA _ hq
  obtain ⟨Q,hQ⟩ := W.exists_real_orthogonal h₀ hh
  let g := (AffineIsometryEquiv.constVAdd ℝ (Eu ι) (-p.1)).trans
    (Q.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ (Eu ι) p.2))
  refine ⟨g,?_,?_⟩
  · change p.2 + Q (-p.1 + p.1) = p.2; simp
  · intro q hq
    have he := hQ _ (mem_image_of_mem (diff p) hq)
    change Q (q.1 - p.1) = q.2 - p.2 at he
    change p.2 + Q (-p.1 + q.1) = q.2
    rw [neg_add_eq_sub,he]; abel

/-- A Euclidean exception carrying a physical bag costs at most `min(#A,#B)`
without restriction on the two endpoint clouds or the orientation parity. -/
theorem physical_occupancy (W : Plane k ι) {A B : Finset (Eu ι)} {Z : Finset (Eu ι × Eu ι)}
    (hZ : Z ⊆ A ×ˢ B) (h : ∀ q ∈ Z, W.Rel (realTuple q.1) (realTuple q.2)) : Z.card ≤ min A.card B.card := by
  obtain ⟨g,hg⟩ := W.exists_real_motion (A:=↑Z) h
  refine le_min (ExceptionalCover.card_le_source hZ (act:=act) ⟨g,hg⟩) ?_
  classical
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro q hq; exact (Finset.mem_product.mp (hZ hq)).2
  · intro p hp q hq he
    exact Prod.ext (g.injective ((hg _ hp).trans (he.trans (hg _ hq).symm))) he

/-- Exact cardinality term for a terminal angular bag once pairs covered by
high motions have been separated *globally*, not charged per anchor. -/
theorem angular_occupancy (W : Plane k ι) (p : Eu ι × Eu ι) {P : Finset (Eu ι)}
    {High : Motion ι → Prop} {T : ℕ} {Z : Finset (Eu ι × Eu ι)}
    (hZ : Z ⊆ unhit P act High p) (hlow : ∀ g, ¬ High g → mass P P (act g) ≤ T)
    (h₀ : W.Rel (0 : ι → ℂ) 0)
    (h : ∀ q ∈ Z, W.Rel (realTuple (diff p q).1) (realTuple (diff p q).2)) : Z.card ≤ T :=
  card_le_of_unhit hZ hlow (anchored_motion W p (↑Z) h₀ h)

/-- Vanishing ideal of the fixed actual real pair inside the physical
coordinate-polynomial ring (source-first ordering). -/
def labelIdeal (p : Eu ι × Eu ι) : Ideal (MvPolynomial (ι ⊕ ι) k) :=
  RingHom.ker (aeval (R:=k) (Sum.elim (realTuple p.1) (realTuple p.2))).toRingHom

theorem physical_of_ownership {F : Type*} [Field F] [Algebra k F] {x y : ι → F}
    (W : Plane k ι) (hW : W.Rel x y) {A B : Finset (Eu ι)} {Z : Finset (Eu ι × Eu ι)}
    (hZ : Z ⊆ A ×ˢ B) (h : ∀ q ∈ Z, RingHom.ker (aeval (R:=k) (Sum.elim x y)).toRingHom ≤ labelIdeal q) :
    Z.card ≤ min A.card B.card := physical_occupancy W hZ fun q hq => W.specialize hW (h q hq)

/-- The complete retained angular estimate on a stationary exceptional plane.
Ownership means that the generic-point kernel vanishes along every owned line.
Only its values at parameters `0` and `1` are required. -/
theorem angular_of_ownership {F : Type*} [Field F] [Algebra k F] {x y : ι → F}
    (W : Plane k ι) (hW : W.Rel x y) (p : Eu ι × Eu ι) {P : Finset (Eu ι)}
    {High : Motion ι → Prop} {T : ℕ} {Z : Finset (Eu ι × Eu ι)} (hZ : Z ⊆ unhit P act High p)
    (hlow : ∀ g, ¬ High g → mass P P (act g) ≤ T)
    (h : ∀ q ∈ Z, ∀ t : ℝ, RingHom.ker (aeval (R:=k) (Sum.elim x y)).toRingHom ≤ labelIdeal (t • diff p q)) :
    Z.card ≤ T := by
  by_cases hn : Z.Nonempty
  · obtain ⟨q,hq⟩ := hn
    have h₀ := W.specialize hW (h q hq 0)
    have hz : realTuple (0 : Eu ι) = 0 := funext fun i => by simp [realTuple]
    have h₀' : W.Rel (0 : ι → ℂ) 0 := by
      change W.Rel (realTuple (0 • diff p q).1) (realTuple (0 • diff p q).2) at h₀
      simpa only [zero_smul, Prod.fst_zero, Prod.snd_zero, hz] using h₀
    apply angular_occupancy W p hZ hlow h₀'
    intro r hr
    have hh := h r hr 1
    rw [one_smul] at hh
    exact W.specialize hW hh
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

section Shifted
variable {E W L : Type*} [Field E] [Field W] [Field L] [Algebra k E] [Algebra ℂ E] [IsScalarTower k ℂ E]
  [Algebra E L] [Algebra k W] [Algebra W L] [Algebra k L] [IsScalarTower k W L] [IsScalarTower k E L]

/-- Intrinsic coordinates transported to the frame-coefficient field's
shifted chart. The input of each eval has light coordinates on the left. -/
def genericIDE (U : Matrix ι ι E) (c : ι → E) (x y : ι → W) : Ideal (MvPolynomial (ι ⊕ ι) E) :=
  RingHom.ker (aeval (R:=E) (ChartOwnership.frame U c (algebraMap W L ∘ x) (algebraMap W L ∘ y))).toRingHom

/-- Actual physical real pair evaluated in the same shifted chart. -/
def actualIDE (U : Matrix ι ι E) (c : ι → E) (q : Eu ι × Eu ι) : Ideal (MvPolynomial (ι ⊕ ι) E) :=
  RingHom.ker (aeval (R:=E) (ChartOwnership.frame U c (algebraMap ℂ E ∘ realTuple q.1) (algebraMap ℂ E ∘ realTuple q.2))).toRingHom

theorem physical_of_shifted {x y : ι → W} (H : Plane k ι) (hW : H.Rel x y)
    {A B : Finset (Eu ι)} {Z : Finset (Eu ι × Eu ι)}
    (hZ : Z ⊆ A ×ˢ B) (U : Matrix ι ι E) (c : ι → E)
    (h : ∀ q ∈ Z, genericIDE (L:=L) U c x y ≤ actualIDE U c q) :
    Z.card ≤ min A.card B.card := by
  apply physical_of_ownership H hW hZ
  intro q hq
  exact ChartOwnership.unframe_ownership (L:=L) (L':=E) U c x y _ _ (h q hq)

theorem angular_of_shifted {x y : ι → W} (H : Plane k ι) (hW : H.Rel x y) (p : Eu ι × Eu ι)
    {P : Finset (Eu ι)} {High : Motion ι → Prop} {T : ℕ} {Z : Finset (Eu ι × Eu ι)}
    (hZ : Z ⊆ unhit P act High p) (hlow : ∀ g, ¬ High g → mass P P (act g) ≤ T)
    (U : Matrix ι ι E) (c : ι → E) (h : ∀ q ∈ Z, ∀ t : ℝ, genericIDE (L:=L) U c x y ≤ actualIDE U c (t • diff p q)) :
    Z.card ≤ T := by
  apply angular_of_ownership H hW p hZ hlow
  intro q hq t
  exact ChartOwnership.unframe_ownership (L:=L) (L':=E) U c x y _ _ (h q hq t)

end Shifted

end Erdos1083.ExceptionalEuclidean
