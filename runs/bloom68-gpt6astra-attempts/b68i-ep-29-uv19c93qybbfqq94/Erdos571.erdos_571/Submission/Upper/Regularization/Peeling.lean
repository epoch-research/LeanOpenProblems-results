import Submission.Upper.Regularization.HighDegree

/-! Low-degree peeling via a finite maximum of edge mass minus a vertex cost. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Regularization
open Finset Function SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Peeling all vertices of degree below `t` loses at most `2*t*|B|` ordered
edge mass. Maximizing a finite potential implements the entire peeling process. -/
theorem peel (B : Finset V) (t : ℝ) (ht : 0 ≤ t) :
    ∃ S ⊆ B, (mass G B : ℝ)-2*t*(B.card : ℝ) ≤ (mass G S : ℝ) ∧
      ∀ v ∈ S, t ≤ (degreeInto G S v : ℝ) := by
  let potential (S : Finset V) : ℝ := (mass G S : ℝ)-2*t*(S.card : ℝ)
  obtain ⟨S, hS, hmax⟩ := B.powerset.exists_max_image potential ⟨∅, mem_powerset.mpr (empty_subset B)⟩
  have hSB : S ⊆ B := mem_powerset.mp hS
  have hmass : (mass G B : ℝ)-2*t*(B.card : ℝ) ≤ (mass G S : ℝ) := by
    apply (hmax B (mem_powerset.mpr Subset.rfl)).trans
    dsimp [potential]
    exact sub_le_self _ (by positivity)
  refine ⟨S, hSB, hmass, ?_⟩
  intro v hv
  have hh := hmax (S.erase v) (mem_powerset.mpr ((erase_subset _ _).trans hSB))
  have he : (mass G (S.erase v) : ℝ)+2*(degreeInto G S v : ℝ) = (mass G S : ℝ) := by
    exact_mod_cast mass_erase_add G S v hv
  have hc : ((S.erase v).card : ℝ)+1 = (S.card : ℝ) := by
    exact_mod_cast card_erase_add_one hv
  have hm : (mass G (S.erase v) : ℝ) = (mass G S : ℝ)-2*(degreeInto G S v : ℝ) := by linarith
  have hc' : ((S.erase v).card : ℝ) = (S.card : ℝ)-1 := by linarith
  dsimp [potential] at hh
  rw [hm, hc'] at hh
  linarith

/-- A density-maximal host has an induced almost-regular subgraph with at
least one quarter of its edge mass. The degree parameter is the ceiling of
the real peeling threshold, so no extra large-density assumption is needed. -/
theorem regular_subset (U : Finset V) (hU : U.Nonempty) (hE : 0 < mass G U)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (K : ℕ) (hK : 2 ≤ K)
    (hKpow : (20 : ℝ) ≤ (K : ℝ)^α)
    (hmax : ∀ S ⊆ U, (mass G S : ℝ) ≤
      (mass G U : ℝ)*((S.card : ℝ)/(U.card : ℝ))^(1+α)) :
    ∃ (S : Finset V) (d : ℕ), S ⊆ U ∧ S.Nonempty ∧ 1 ≤ d ∧
      (mass G U : ℝ) ≤ 4*(mass G S : ℝ) ∧
      ∀ v ∈ S, d ≤ degreeInto G S v ∧ degreeInto G S v ≤ (8*K)*d := by
  obtain ⟨B, hBU, hBmass, hBdeg⟩ := delete_high_degree G U hU hE α hα hα1 K hK hKpow hmax
  let E : ℝ := mass G U
  let p : ℝ := U.card
  let t : ℝ := E/(8*p)
  have hER : 0 < E := by dsimp [E]; exact_mod_cast hE
  have hp : 0 < p := by dsimp [p]; exact_mod_cast card_pos.mpr hU
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨S, hSB, hSmass, hSdeg⟩ := peel G B t ht.le
  have hSU : S ⊆ U := hSB.trans hBU
  have hBcard : (B.card : ℝ) ≤ p := by dsimp [p]; exact_mod_cast card_le_card hBU
  have hcost : 2*t*(B.card : ℝ) ≤ E/4 := by
    calc
      _ ≤ 2*t*p := mul_le_mul_of_nonneg_left hBcard (by positivity)
      _ = _ := by dsimp [t]; field_simp; ring
  have hkeep : E ≤ 4*(mass G S : ℝ) := by
    change E ≤ 2*(mass G B : ℝ) at hBmass
    linarith
  have hSne : S.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    simp only [he, mass_empty, Nat.cast_zero, mul_zero] at hkeep
    linarith
  let d : ℕ := ⌈t⌉₊
  have htd : t ≤ (d : ℝ) := Nat.le_ceil t
  have hd : 1 ≤ d := by
    by_contra hn
    have he : d = 0 := by omega
    rw [he, Nat.cast_zero] at htd
    linarith
  refine ⟨S, d, hSU, hSne, hd, hkeep, ?_⟩
  intro v hv
  refine ⟨Nat.ceil_le.mpr (hSdeg v hv), ?_⟩
  have hdeg : (degreeInto G S v : ℝ) ≤ ((8*K : ℕ) : ℝ)*(d : ℝ) := by
    calc
      _ ≤ (degreeInto G U v : ℝ) := Nat.cast_le.mpr (degreeInto_mono G hSU v)
      _ ≤ (K : ℝ)*E/p := hBdeg v (hSB hv)
      _ = ((8*K : ℕ) : ℝ)*t := by push_cast; dsimp [t]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left htd (by positivity)
  exact_mod_cast hdeg

end Erdos571.Upper.Regularization
