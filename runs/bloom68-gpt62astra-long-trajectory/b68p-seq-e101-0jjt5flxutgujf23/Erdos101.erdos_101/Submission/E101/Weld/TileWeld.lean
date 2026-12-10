import Submission.E101.Weld.TileBill
import Submission.E101.Weld.TileResidue

/-! # Uniform finite welding interface

The seeds and their density are fixed before a pair, place, target frame, or
hyperplane is inspected. The algebraic client can use a single reference
seed; the proof actually works for every ordered pair of seeds. -/
namespace E101.Weld
open Finset
open scoped Classical
noncomputable section
namespace Patch
variable {W P : Type*} {D : Patch W P} {s r N e d R : ℕ} {A η : ℝ} {G : Tile → Bool} {o : Tile}

structure Run (D : Patch W P) (A : ℝ) (s : ℕ) (G : Tile → Bool) (r N e d R : ℕ) (η : ℝ) : Prop where
  quality : D.Quality A s G r N e
  ports : D.PortGap d
  radius_pos : 0 < R
  positive : 0 < η
  cutoff : η ≤ 1/32
  slack : Slack s r N e d η

/-- The retained set depends on physical counts and good-list membership only. -/
def kept (D : Patch W P) (s : ℕ) (G : Tile → Bool) (o : Tile) (R d : ℕ) (η : ℝ) :=
  seeds (D.weight s G) o R (halo d R) η

variable (H : D.Run A s G r N e d R η)
include H

theorem Run.good {u} (hu : u ∈ D.kept s G o R d η) : G u = true := by
  have bud := (mem_filter.mp hu).2 0 (Nat.zero_le _)
  by_contra! bad
  simp [weight,bad] at bud
  linarith [H.cutoff,div_nonneg (Nat.cast_nonneg (α := ℝ) (D.contacts s u).card) (sq_nonneg (s:ℝ))]

theorem Run.same_sign (T : D.Test A s G e) {z w} (hz : z ∈ D.kept s G o R d η)
    (hw : w ∈ D.kept s G o R d η) : T.sign z = T.sign w := by
  obtain ⟨iz,bz⟩ := mem_filter.mp hz; obtain ⟨iw,bw⟩ := mem_filter.mp hw
  obtain ⟨_,ez,ew⟩ := seeds_agree_of_tests H.radius_pos iz iw H.cutoff
    (fun _ hn => physical_test H.quality T H.ports H.radius_pos hn.1 H.positive.le H.slack bz)
    (fun _ hn => physical_test H.quality T H.ports H.radius_pos hn.1 H.positive.le H.slack bw)
  exact (T.of_color ez).2.trans (T.of_color ew).2.symm

/-- A single small uncolored physical halo bill. -/
def Paid (D : Patch W P) (s : ℕ) (G : Tile → Bool) (o : Tile) (R d : ℕ) (η τ : ℝ) : Prop :=
  9 * ∑ u ∈ square o (R + halo d R), D.weight s G u ≤ η*(τ*(square o R).card)

theorem Run.population {τ : ℝ} (paid : D.Paid s G o R d η τ) :
    (1-τ)*(square o R).card ≤ (D.kept s G o R d η).card :=
  many_seeds _ _ _ _ H.positive (fun u _ => D.weight_nn _ _ u) paid

theorem Run.reference {τ : ℝ} (ht : τ < 1) (paid : D.Paid s G o R d η τ) :
    (D.kept s G o R d η).Nonempty := by
  have pos := (mul_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (card_square_pos o R))).trans_le (H.population paid)
  exact card_pos.mp (Nat.cast_pos.mp pos)

/-- Physical output rows in the actual central crop, with their four names.
Their count is linear in the number of retained tiles, not the list arity
summed over overlapping strips. -/
theorem Run.kept_rows :
    r * (D.kept s G o R d η).card ≤ ((D.kept s G o R d η).biUnion (D.rows s)).card := by
  have dis : ((D.kept s G o R d η) : Set Tile).PairwiseDisjoint (D.rows s) := by
    intro u _ v _ ne; apply disjoint_left.mpr; intro p hu hv
    exact ne ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  rw [card_biUnion dis]
  calc _ = ∑ _u ∈ D.kept s G o R d η, r := by simp [Nat.mul_comm]
       _ ≤ _ := sum_le_sum fun u hu => (Nat.le_add_right r _).trans (H.quality.rows_le u (H.good hu))

/-- General pairwise transition, for a *single* place and target (the second
seed). `x` is the local source reduction in the current tile's coordinates;
`y` is one target reading **per wire**. Surjectivity of the first seed's
normalized comparison is forced. On a singular kernel no compatibility is
needed. There is no absolute, stationary or restricted-product chart. -/
theorem Run.surjective_to_seed {F V U : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup U] [Module F U] {z w : Tile} (hz : z ∈ D.kept s G o R d η) (hw : w ∈ D.kept s G o R d η)
    (x : Tile → W → V) (y : W → U) (M : Tile → V →ₗ[F] U)
    (cap : ∀ u, G u = true → Residue.HyperplaneCap F (D.wires A s u) (x u) e)
    (nz : ∀ u, G u = true → M u ≠ 0) (self : Function.Surjective (M w))
    (compat : ∀ u, G u = true → ∀ i ∈ D.wires A s u, M u (x u i) ≠ 0 →
      ∃ a : F, a ≠ 0 ∧ y i = a • M u (x u i)) : Function.Surjective (M z) := by
  by_contra bad
  obtain ⟨f,_,ez,ew⟩ := Residue.exists_opposite_hyperplane (M z) (M w) bad self
  let T : D.Test A s G e := {
    E := fun i => decide (y i ∈ f.ker)
    sign := fun u => Residue.sign (M u) f.ker
    few := fun u hg => Residue.all_few_of_projective_compat y (cap u hg) (M u) (nz u hg) f.ker (compat u hg) }
  have eqn : Residue.sign (M z) f.ker = Residue.sign (M w) f.ker := H.same_sign T hz hw
  simp [ez,ew] at eqn

end Patch
end
end E101.Weld
