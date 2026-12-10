import Submission.Radial.PoseBasic

/-!
# An invariant mean on frames

On a discrete abelian group, declare a bounded function positive for the Riesz extension
problem if a nonempty finite sum of its translates is pointwise nonnegative. Two such sums
have a common refinement indexed by the product of their index types. We extend the mean
on constants using this cone. Sums along arithmetic progressions telescope on translation
differences, forcing the extension to be translation invariant.

For a frame readout we first average over position, then over orientation. The inner mean
thus sees a change of origin as an ordinary translation with the orientation held fixed.
-/

namespace Erdos508.Radial

noncomputable section

/-- The domain on which linearity and order are required. -/
private def bounded (X : Type*) : Submodule ℝ (X → ℝ) where
  carrier := {f | UB f}
  zero_mem' := ⟨0, fun _ => norm_zero.le⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun x => ?_⟩
    change ‖c * f x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

private def constant (X : Type*) : ℝ →ₗ[ℝ] bounded X where
  toFun c := ⟨fun _ => c, ⟨‖c‖, fun _ => le_rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pull {X Y : Type*} (φ : X → Y) : bounded Y →ₗ[ℝ] bounded X where
  toFun f := ⟨fun x => f.1 (φ x), by
    obtain ⟨C, hC⟩ := f.2
    exact ⟨C, fun x => hC (φ x)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Abelian

variable {G : Type*} [AddCommGroup G]

/-- Multiplicities of shifts are allowed; the finite index type must be nonempty. -/
private def sumPositive (f : G → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → G), ∀ x, 0 ≤ ∑ i, f (x + a i)

private theorem sumPositive_of_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) : sumPositive f :=
  ⟨Unit, inferInstance, inferInstance, fun _ => 0, fun x => by simpa using hf x⟩

private def sumCone (G : Type*) [AddCommGroup G] : PointedCone ℝ (bounded G) where
  carrier := {f | sumPositive f.1}
  zero_mem' := sumPositive_of_nonneg (fun _ => le_rfl)
  add_mem' := by
    rintro f g ⟨I, hI, nI, a, ha⟩ ⟨J, hJ, nJ, b, hb⟩
    refine ⟨I × J, inferInstance, inferInstance, fun k => a k.1 + b k.2, fun x => ?_⟩
    change 0 ≤ ∑ k : I × J, (f.1 (x + (a k.1 + b k.2)) + g.1 (x + (a k.1 + b k.2)))
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro j _
      simpa only [add_assoc, add_comm, add_left_comm] using ha (x + b j)
    · apply Finset.sum_nonneg
      intro i _
      simpa only [add_assoc] using hb (x + a i)
  smul_mem' := by
    rintro ⟨c, hc⟩ f ⟨I, hI, nI, a, ha⟩
    refine ⟨I, hI, nI, a, fun x => ?_⟩
    change 0 ≤ ∑ i, c * f.1 (x + a i)
    rw [← Finset.mul_sum]
    exact mul_nonneg hc (ha x)

/-- Evaluation at zero, restricted to the constant functions. -/
private def onConstants (G : Type*) [Zero G] : bounded G →ₗ.[ℝ] ℝ where
  domain := (constant G).range
  toFun :=
    { toFun := fun f => f.1.1 0
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

private theorem exists_mean_extension (G : Type*) [AddCommGroup G] :
    ∃ M : bounded G →ₗ[ℝ] ℝ, (∀ c, M (constant G c) = c) ∧ ∀ f ∈ sumCone G, 0 ≤ M f := by
  obtain ⟨M, hc, hp⟩ := riesz_extension (sumCone G) (onConstants G) (by
    rintro ⟨_, c, rfl⟩ ⟨I, hI, nI, a, ha⟩
    have h := ha (0 : G)
    change 0 ≤ ∑ _ : I, c at h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h (by exact_mod_cast Fintype.card_pos)) (by
    intro f
    obtain ⟨C, hC⟩ := f.2
    refine ⟨⟨constant G C, ⟨C, rfl⟩⟩, sumPositive_of_nonneg (fun x => ?_)⟩
    change 0 ≤ C + f.1 x
    linarith only [(abs_le.mp (hC x)).1])
  exact ⟨M, fun c => hc ⟨constant G c, ⟨c, rfl⟩⟩, hp⟩

private abbrev translate (z : G) := pull (fun x => x + z)

private theorem sum_translation_diff (z : G) (f : G → ℝ) (x : G) (n : ℕ) :
    (∑ i : Fin n, (f (x + (i : ℕ) • z + z) - f (x + (i : ℕ) • z))) = f (x + n • z) - f x := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f (x + i • z + z) - f (x + i • z))]
  simpa only [succ_nsmul, ← add_assoc, zero_nsmul, add_zero] using
    Finset.sum_range_sub (fun i : ℕ => f (x + i • z)) n

/-- The two endpoints of the telescoping sum cost at most twice the uniform bound,
whereas the constant `ε` contributes once per term. -/
private theorem diff_mem_cone (z : G) (f : bounded G) {ε : ℝ} (hε : 0 < ε) :
    translate z f - f + constant G ε ∈ sumCone G := by
  obtain ⟨C, hC⟩ := f.2
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨Fin (n + 1), inferInstance, inferInstance, fun i => (i : ℕ) • z, fun x => ?_⟩
  change 0 ≤ ∑ i : Fin (n + 1), (f.1 (x + (i : ℕ) • z + z) - f.1 (x + (i : ℕ) • z) + ε)
  rw [Finset.sum_add_distrib, sum_translation_diff]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add_one, add_mul, one_mul]
  linarith only [(abs_le.mp (hC (x + (n + 1) • z))).1, (abs_le.mp (hC x)).2,
    (div_lt_iff₀ hε).mp hn, hε]

private structure InvariantMean (G : Type*) [AddCommGroup G] where
  lin : bounded G →ₗ[ℝ] ℝ
  const_eq (c : ℝ) : lin (constant G c) = c
  mono (f g : bounded G) (h : f.1 ≤ g.1) : lin f ≤ lin g
  shift (z : G) (f : bounded G) : lin (translate z f) = lin f

private theorem invariantMean_nonempty (G : Type*) [AddCommGroup G] : Nonempty (InvariantMean G) := by
  obtain ⟨M, hc, hp⟩ := exists_mean_extension G
  have le_shift (z : G) (f : bounded G) : M f ≤ M (translate z f) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have h := hp _ (diff_mem_cone z f hε)
    rw [map_add, map_sub, hc] at h
    linarith only [h]
  refine ⟨⟨M, hc, ?_, ?_⟩⟩
  · intro f g h
    have h₀ := hp (g - f) (sumPositive_of_nonneg (fun x => sub_nonneg.mpr (h x)))
    simpa only [map_sub, sub_nonneg] using h₀
  · intro z f
    apply le_antisymm _ (le_shift z f)
    have he : translate (-z) (translate z f) = f := by
      apply Subtype.ext
      funext x
      change f.1 (x + -z + z) = f.1 x
      rw [neg_add_cancel_right]
    simpa only [he] using le_shift (-z) (translate z f)

private theorem InvariantMean.norm_le (M : InvariantMean G) (f : bounded G) {C : ℝ}
    (hC : ∀ x, ‖f.1 x‖ ≤ C) : ‖M.lin f‖ ≤ C := by
  apply abs_le.mpr
  constructor
  · calc
      -C = M.lin (constant G (-C)) := (M.const_eq _).symm
      _ ≤ M.lin f := M.mono _ _ fun x => (abs_le.mp (hC x)).1
  · calc
      M.lin f ≤ M.lin (constant G C) := M.mono _ _ fun x => (abs_le.mp (hC x)).2
      _ = C := M.const_eq C

end Abelian

private def slice (u : Additive Circle) : bounded Frame →ₗ[ℝ] bounded ℂ :=
  pull (fun p => (p, u.toMul))

/-- Taking the position mean at each orientation preserves the same uniform bound. -/
private def averagePosition (P : InvariantMean ℂ) : bounded Frame →ₗ[ℝ] bounded (Additive Circle) where
  toFun f := ⟨fun u => P.lin (slice u f), by
    obtain ⟨C, hC⟩ := f.2
    exact ⟨C, fun u => P.norm_le (slice u f) (fun p => hC (p, u.toMul))⟩⟩
  map_add' f g := Subtype.ext (funext fun u => (P.lin.comp (slice u)).map_add f g)
  map_smul' c f := Subtype.ext (funext fun u => (P.lin.comp (slice u)).map_smul c f)

/-- `PoseMean.mass` is total; its value on unbounded readouts is not constrained. -/
private def totalMass (M : bounded Frame →ₗ[ℝ] ℝ) (f : Frame → ℝ) : ℝ := by
  classical
  exact if h : UB f then M ⟨f, h⟩ else 0

private theorem totalMass_eq (M : bounded Frame →ₗ[ℝ] ℝ) {f : Frame → ℝ} (hf : UB f) :
    totalMass M f = M ⟨f, hf⟩ := dif_pos hf

/-- There is a normalized positive mean on bounded frame readouts, invariant under both
local changes of origin and turns. -/
theorem nonempty_poseMean : Nonempty PoseMean := by
  obtain ⟨P⟩ := invariantMean_nonempty ℂ
  obtain ⟨U⟩ := invariantMean_nonempty (Additive Circle)
  let M := U.lin.comp (averagePosition P)
  refine ⟨{ mass := totalMass M, mass_add := ?_, mass_mul := ?_, mass_mono := ?_,
            mass_const := ?_, mass_move := ?_, mass_turn := ?_ }⟩
  · intro f g hf hg
    change totalMass M (f + g) = _
    rw [totalMass_eq M ((bounded Frame).add_mem hf hg), totalMass_eq M hf, totalMass_eq M hg]
    exact M.map_add ⟨f, hf⟩ ⟨g, hg⟩
  · intro c f hf
    change totalMass M (c • f) = _
    rw [totalMass_eq M ((bounded Frame).smul_mem c hf), totalMass_eq M hf]
    exact M.map_smul c ⟨f, hf⟩
  · intro f g hf hg hle
    rw [totalMass_eq M hf, totalMass_eq M hg]
    apply U.mono
    intro u
    exact P.mono _ _ fun p => hle (p, u.toMul)
  · intro c
    change totalMass M (constant Frame c).1 = c
    rw [totalMass_eq M (constant Frame c).2]
    have h : averagePosition P (constant Frame c) = constant (Additive Circle) c :=
      Subtype.ext (funext fun _ => P.const_eq c)
    exact (congrArg U.lin h).trans (U.const_eq c)
  · intro z f hf
    let F : bounded Frame := ⟨f, hf⟩
    change totalMass M (pull (move z) F).1 = totalMass M F.1
    rw [totalMass_eq M (pull (move z) F).2, totalMass_eq M F.2]
    apply congrArg U.lin
    apply Subtype.ext
    funext u
    exact P.shift ((u.toMul : ℂ) * z) (slice u F)
  · intro v f hf
    let F : bounded Frame := ⟨f, hf⟩
    change totalMass M (pull (turn v) F).1 = totalMass M F.1
    rw [totalMass_eq M (pull (turn v) F).2, totalMass_eq M F.2]
    exact U.shift (Additive.ofMul v) (averagePosition P F)

end

end Erdos508.Radial
