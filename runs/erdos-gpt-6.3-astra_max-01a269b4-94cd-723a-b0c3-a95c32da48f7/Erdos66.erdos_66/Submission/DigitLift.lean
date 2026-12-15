import Submission.Height

/-! # Bounded lifts stable under integral midpoints

In integral-basis coordinates, a box of digits injects into `ZMod p`. Iterated
Cauchy–Davenport gives a bounded representative of every residue. To make the
choice compatible with midpoints, minimize squared length with lexicographic
tie-breaking on the lattice.
-/

namespace Erdos66

open NumberField
open scoped NumberField

noncomputable section

namespace DigitLift

open Finset
open scoped Pointwise

variable {p C B : ℕ} {ι : Type}

/-- A set of density at least `1 / C` with at least two elements covers the
prime cyclic group in `2 * C` summands. -/
private theorem sumset_cover [hp : Fact p.Prime] {A : Finset (ZMod p)}
    (hA : 2 ≤ #A) (hpA : p ≤ C * #A) : (2 * C) • A = univ := by
  have hne : A.Nonempty := card_pos.mp (by omega)
  have growth (n : ℕ) : min p (n * (#A - 1)) ≤ #(n • A) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, Nat.succ_mul]
      refine le_trans ?_ (ZMod.cauchy_davenport hp.out hne.nsmul hne)
      omega
  have hs : p ≤ (2 * C) * (#A - 1) := by
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact hpA.trans (Nat.mul_le_mul_left C (by omega))
  refine eq_univ_of_card _ (le_antisymm (card_le_univ _) ?_)
  rw [ZMod.card]
  simpa only [min_eq_left hs] using growth (2 * C)

/-- Coordinate bounds add when lifting elements of a sumset. -/
private theorem lift_sumset (g : (ι → ℤ) →+ ZMod p) {A : Finset (ZMod p)}
    (hA : ∀ x ∈ A, ∃ v, g v = x ∧ ∀ i, (v i).natAbs ≤ B)
    (n : ℕ) {x : ZMod p} (hx : x ∈ n • A) :
    ∃ v, g v = x ∧ ∀ i, (v i).natAbs ≤ n * B := by
  induction n generalizing x with
  | zero =>
    rw [zero_smul, mem_zero] at hx
    exact ⟨0, by rw [hx, map_zero], fun i => by simp⟩
  | succ n ih =>
    rw [succ_nsmul] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    obtain ⟨u, hu, hbu⟩ := ih hy
    obtain ⟨v, hv, hbv⟩ := hA z hz
    refine ⟨u + v, by rw [map_add, hu, hv], fun i => ?_⟩
    rw [Pi.add_apply, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hbu i) (hbv i))

/-- The images of the `B ^ card ι` digit vectors are distinct since each
coordinate of a difference has absolute value at most `B - 1`. -/
private theorem bounded_lift [Fintype ι] [Nonempty ι] [Fact p.Prime]
    (g : (ι → ℤ) →+ ZMod p) (hB : 2 ≤ B) (hp : p ≤ C * B ^ Fintype.card ι)
    (hker : ∀ v, (∀ i, (v i).natAbs ≤ B - 1) → g v = 0 → v = 0) (x : ZMod p) :
    ∃ v, g v = x ∧ ∀ i, (v i).natAbs ≤ 2 * C * B := by
  classical
  let box (u : ι → Fin B) (i : ι) : ℤ := (u i).val
  let A := univ.image (fun u => g (box u))
  have hi : Function.Injective (fun u => g (box u)) := by
    intro u v huv
    have he : box u - box v = 0 := by
      apply hker
      · intro i
        change (↑(u i).val - ↑(v i).val : ℤ).natAbs ≤ B - 1
        omega
      · rw [map_sub, sub_eq_zero.mpr huv]
    funext i
    exact Fin.ext (Int.ofNat_inj.mp (congrFun (sub_eq_zero.mp he) i))
  have hcard : #A = B ^ Fintype.card ι := by
    unfold A
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fun, Fintype.card_fin]
  have hA : 2 ≤ #A := by
    rw [hcard]
    exact hB.trans (Nat.le_self_pow Fintype.card_pos.ne' B)
  have hx : x ∈ (2 * C) • A := by
    rw [sumset_cover hA (by rw [hcard]; exact hp)]
    exact mem_univ x
  refine lift_sumset g ?_ _ hx
  intro y hy
  obtain ⟨u, _, rfl⟩ := mem_image.mp hy
  refine ⟨box u, rfl, fun i => ?_⟩
  exact (Int.natAbs_natCast _).le.trans (u i).isLt.le

variable [Fintype ι]

/-- Squared Euclidean length, breaking ties by the vector itself in lexicographic
order. The score takes values in an ordered additive group. -/
private def score (v : ι → ℤ) : ℤ ×ₗ Lex (ι → ℤ) :=
  toLex (∑ i, v i ^ 2, toLex v)

private theorem score_injective : Function.Injective (score (ι := ι)) := by
  intro u v h
  exact congrArg (fun s : ℤ ×ₗ Lex (ι → ℤ) => ofLex (ofLex s).2) h

private theorem sq_le_score (v : ι → ℤ) (i : ι) : v i ^ 2 ≤ (ofLex (score v)).1 :=
  single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-- Every sublevel set is contained in a finite integer box. -/
private theorem score_northcott [LinearOrder ι] : Northcott (score (ι := ι)) where
  finite_le b := by
    let r := (ofLex b).1
    refine (Set.finite_Icc (fun _ : ι => -r) (fun _ => r)).subset ?_
    intro v hv
    have hc (i : ι) : v i ^ 2 ≤ r :=
      (sq_le_score v i).trans (Prod.Lex.monotone_fst _ b hv)
    refine ⟨?_, fun i => (Int.le_self_sq _).trans (hc i)⟩
    intro i
    have hi := Int.le_self_sq (-v i)
    rw [neg_sq] at hi
    exact neg_le.mp (hi.trans (hc i))

private theorem coord_bound [LinearOrder ι] {u v : ι → ℤ} (hle : score u ≤ score v)
    (hv : ∀ i, (v i).natAbs ≤ B) (i : ι) : (u i).natAbs ≤ Fintype.card ι * B := by
  rw [← Int.natAbs_natCast (Fintype.card ι * B), Int.natAbs_le_iff_sq_le]
  calc
    u i ^ 2 ≤ (ofLex (score u)).1 := sq_le_score u i
    _ ≤ (ofLex (score v)).1 := Prod.Lex.monotone_fst _ _ hle
    _ ≤ #(univ : Finset ι) • (B : ℤ) ^ 2 := by
      refine sum_le_card_nsmul _ (fun j => v j ^ 2) _ (fun j _ => ?_)
      rw [← Int.natAbs_le_iff_sq_le, Int.natAbs_natCast]
      exact hv j
    _ ≤ _ := by
      rw [card_univ, nsmul_eq_mul, Nat.cast_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (Int.le_self_sq _) (sq_nonneg _)

/-- The change in score on translating by `d` is affine in the starting vector. -/
private theorem score_shift {a b w : ι → ℤ} (h : a + b = w + w) (d : ι → ℤ) :
    (score (a + d) - score a) + (score (b + d) - score b) =
      (score (w + d) - score w) + (score (w + d) - score w) := by
  apply ofLex.injective
  simp only [score, ofLex_add, ofLex_sub, ofLex_toLex]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sub, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := congrFun h i
    simp only [Pi.add_apply] at hi ⊢
    linear_combination 2 * d i * hi
  · simp only [Prod.snd_add, Prod.snd_sub, toLex_add, add_sub_cancel_left]

private theorem score_midpoint [LinearOrder ι] {a b w d : ι → ℤ} (h : a + b = w + w)
    (ha : score a ≤ score (a + d)) (hb : score b ≤ score (b + d)) :
    score w ≤ score (w + d) := by
  apply sub_nonneg.mp
  apply le_of_nsmul_le_nsmul_right (n := 2) (by decide)
  rw [nsmul_zero, two_nsmul, ← score_shift h d]
  exact add_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)

/-- Minimize globally on each fibre. Any translation to a competing representative
at a midpoint translates both endpoints within their fibres as well. -/
private theorem canonical_lift (g : (ι → ℤ) →+ ZMod p)
    (h : ∀ x, ∃ v, g v = x ∧ ∀ i, (v i).natAbs ≤ B) :
    ∃ Y : ZMod p → ι → ℤ, (∀ x, g (Y x) = x) ∧
      (∀ x i, (Y x i).natAbs ≤ Fintype.card ι * B) ∧
      ∀ x y w, Y x + Y y = w + w → Y (g w) = w := by
  let _ : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  let _ := score_northcott (ι := ι)
  have hmin (x : ZMod p) : ∃ u, g u = x ∧ ∀ v, g v = x → score u ≤ score v := by
    obtain ⟨u, hu, _⟩ := h x
    exact Northcott.exists_min_image score {v | g v = x} ⟨u, hu⟩
  choose Y hY hle using hmin
  refine ⟨Y, hY, ?_, ?_⟩
  · intro x i
    obtain ⟨v, hv, hb⟩ := h x
    exact coord_bound (hle x v hv) hb i
  · intro x y w hw
    let d := Y (g w) - w
    have hd : g d = 0 := by unfold d; rw [map_sub, hY, sub_self]
    have hshift (z : ZMod p) : score (Y z) ≤ score (Y z + d) :=
      hle z _ (by rw [map_add, hd, add_zero, hY])
    apply score_injective
    refine le_antisymm (hle _ w rfl) ?_
    have he : w + d = Y (g w) := by rw [add_comm]; exact sub_add_cancel _ _
    simpa only [he] using score_midpoint hw (hshift x) (hshift y)

/-- Flatten the integral-basis coordinates of all `m` entries into a single lattice. -/
private def coords (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (Fin m → 𝓞 K) ≃+ (Fin m × Idx K → ℤ) where
  toFun v ij := zcoord (v ij.1) ij.2
  invFun u i := (RingOfIntegers.basis K).equivFun.symm (fun j => u (i, j))
  left_inv v := funext fun i => (RingOfIntegers.basis K).equivFun.symm_apply_apply (v i)
  right_inv u := funext fun ij =>
    congrFun ((RingOfIntegers.basis K).equivFun.apply_symm_apply (fun j => u (ij.1, j))) ij.2
  map_add' v w := by funext ij; simp [zcoord]

end DigitLift

open DigitLift

/-- A bounded section of `f` whose image is closed under integral midpoints. -/
theorem digit_lift (K : Type) [Field K] [NumberField K] (m C : ℕ) (hm : 0 < m) :
    ∃ L : ℕ, ∀ {p B : ℕ} [Fact p.Prime] (f : (Fin m → 𝓞 K) →+ ZMod p),
      2 ≤ B → p ≤ C * B ^ (m * Fintype.card (Idx K)) →
      (∀ v, (∀ i, Small (B - 1) (v i)) → f v = 0 → v = 0) →
      ∃ X : ZMod p → Fin m → 𝓞 K, (∀ x, f (X x) = x) ∧
        (∀ x i, Small (L * B) (X x i)) ∧
        ∀ x y W, X x + X y = W + W → X (f W) = W := by
  refine ⟨Fintype.card (Fin m × Idx K) * (2 * C), ?_⟩
  intro p B _ f hB hp hker
  let e := coords K m
  let g := f.comp e.symm.toAddMonoidHom
  have he (u : Fin m × Idx K → ℤ) (i : Fin m) (j : Idx K) :
      zcoord (e.symm u i) j = u (i, j) := congrFun (e.apply_symm_apply u) (i, j)
  have hker' : ∀ v, (∀ i, (v i).natAbs ≤ B - 1) → g v = 0 → v = 0 := by
    intro v hv hgv
    apply e.symm.injective
    rw [map_zero]
    refine hker (e.symm v) ?_ hgv
    intro i j
    rw [he]
    exact hv _
  have hp' : p ≤ C * B ^ Fintype.card (Fin m × Idx K) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hp
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨Y, hY, hb, hmid⟩ := canonical_lift g (bounded_lift g hB hp' hker')
  refine ⟨fun x => e.symm (Y x), hY, ?_, ?_⟩
  · intro x i j
    rw [he, Nat.mul_assoc]
    exact hb x _
  · intro x y W hw
    have hw' : Y x + Y y = e W + e W := by
      simpa only [map_add, e.apply_symm_apply] using congrArg e hw
    apply e.symm_apply_eq.mpr
    simpa only [g, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e.symm_apply_apply]
      using hmid x y (e W) hw'

end

end Erdos66
