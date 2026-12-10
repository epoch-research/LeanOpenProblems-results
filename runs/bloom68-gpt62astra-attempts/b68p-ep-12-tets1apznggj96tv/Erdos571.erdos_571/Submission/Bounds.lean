import Submission.Clean
import Submission.ClusterLayout
import Submission.HeavyCluster
import Submission.LightLayout
import Submission.Regularize
import Submission.Transform
import Submission.Dimension
import Submission.GenericPages
import Submission.Specialize
import Submission.FiniteLower

/-!
# Bounds for powers of rooted shapes

Critical short paths give clusters, which in turn give layouts. Otherwise a
large family of clean paths lifts the upper bound on the original shape to its
capped subdivision. The resulting operation on the excess over one in the
exponent is `x ↦ 1/(k+2-x)`.

For the lower bound, a polynomial graph of matching density avoids a
sufficiently large power. This uses the dimension bound over a field with
independent polynomial coefficients and its finite-field specialization.
-/
namespace E571

open Filter Asymptotics SimpleGraph

private theorem heavy_bound (H : Shape) (k j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k+1) (Q L : ℕ) :
    HeavyBound H k j Q L := by
  obtain ⟨s, -, hforce⟩ := cluster_layout H k j hj hjk
  obtain ⟨B, hextract⟩ := heavy_cluster j L Q s hj
  obtain ⟨M, D₁, hM⟩ := hforce B
  obtain ⟨T, D₂, hT⟩ := hextract M
  refine ⟨T, max D₁ D₂, ?_⟩
  intro W _ G _ D hD hdeg hno A hA hL
  by_contra! he
  exact hno <| hM W G D ((le_max_left ..).trans hD) hdeg
    (hT W G D ((le_max_right ..).trans hD) hdeg A hA hL he)

/-- The capped-subdivision step: `k` counts the new interior vertices per edge. -/
theorem Shape.capped_upper (H : Shape) (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hu : H.Upper x)
    (k : ℕ) : H.LayoutUpper k (1 / ((k : ℝ)+2-x)) := by
  have hs : 1 < (k:ℝ)+2-x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  apply layout_upper_of_regular_forces
  · exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr hs⟩
  apply regular_forces_of_clean H k x hx₀ hx₁ hu
  intro K
  exact clean_of_heavy_bound H k K fun j hj hjk Q L _ _ => heavy_bound H k j hj hjk Q L

/-- A large power of each rooted shape has the algebraic extremal lower bound. -/
theorem Rooted.power_lower (P : Rooted) (ha : 0 < Fintype.card P.F)
    (hae : Fintype.card P.F ≤ Fintype.card P.E) :
    ∃ p : ℕ, 1 ≤ p ∧
      (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card P.F : ℝ) / Fintype.card P.E))
        =O[atTop] (fun n : ℕ => (extremalNumber n (P.power p).graph : ℝ)) := by
  have : Nonempty P.F := Fintype.card_pos_iff.mp ha
  have : Nonempty P.E := Fintype.card_pos_iff.mp (ha.trans_le hae)
  have bound (K : Type) [Field K] [Algebra (ZMod 2) K] : ScoreDimensionBound K :=
    fun v z hinj hz hd b c hs g hi hg => score_dimension v z hinj hz hd b c hs g hi hg
  obtain ⟨p, hp, f, hf, hcert⟩ := P.specialize (fun c => P.genericPages_obstruction (bound _) c)
  exact ⟨p,hp,P.finiteLower ha hae hp f hf hcert⟩

/-- A realization requires the upper bound for each fixed number of pages;
the algebraic lower bound will then select a single one. -/
def Realized (x : ℝ) : Prop := ∃ P : Rooted, 0 < Fintype.card P.F ∧
  Fintype.card P.F ≤ Fintype.card P.E ∧ x = 1 - (Fintype.card P.F : ℝ) / Fintype.card P.E ∧
  ∀ p : ℕ, 1 ≤ p → (P.power p).Upper x

/-- The transformation preserves the numerical identity between the upper
exponent and the lower exponent predicted by the free-vertex/edge ratio. -/
theorem realized_step (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hr : Realized x) (k : ℕ) :
    Realized (1 / ((k : ℝ)+2-x)) := by
  obtain ⟨P, ha, hae, hratio, hall⟩ := hr
  let a := Fintype.card P.F
  let e := Fintype.card P.E
  have he : 0 < e := ha.trans_le hae
  refine ⟨P.transform k, ?_, ?_, ?_, ?_⟩
  · rw [Rooted.transform_card_F]; positivity
  · rw [Rooted.transform_card_F, Rooted.transform_card_E, Nat.mul_succ]; omega
  · rw [Rooted.transform_card_F, Rooted.transform_card_E, hratio]
    change 1 / ((k : ℝ) + 2 - (1 - (a:ℝ)/e)) = 1 - ((a + e*k : ℕ) : ℝ) / ((e*(k+1)+a : ℕ):ℝ)
    push_cast
    have he' : (0:ℝ) < e := by exact_mod_cast he
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hden : 0 < (e:ℝ)*((k:ℝ)+1)+a := by positivity
    have eqden : (k : ℝ)+2-(1-(a:ℝ)/e) = ((e:ℝ)*(k+1)+a)/e := by
      field_simp
      ring
    rw [eqden, one_div_div]
    field_simp
    ring
  · intro p hp
    exact P.transform_power_upper k hp (Fintype.card_pos_iff.mp he)
      ((P.power p).capped_upper x hx₀ hx₁ (hall p hp) k)

end E571
