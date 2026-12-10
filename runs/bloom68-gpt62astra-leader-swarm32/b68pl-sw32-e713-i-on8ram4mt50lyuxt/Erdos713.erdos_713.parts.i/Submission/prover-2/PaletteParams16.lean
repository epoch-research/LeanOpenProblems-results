import Submission.Reroute16
import Submission.HeavyKST5

/-! # Independent heavy-codegree cutoff for the trimming of book palettes

The threshold `T=d/(2Q)` is set *before* applying the packet-density result at its own
(smaller) cutoff. Here `d` is the minimum degree promised on both sides and `Q` is a
fixed integer depending only on the number of collared vertices, the number of pages and
the size of the scaffold. -/

namespace Erdos713.PaletteParams

open Finset Fintype SimpleGraph Filter
open scoped Classical

def cutoff (d Q : ℕ) := d / (2*Q)

/-- The overlap budget when any two paired books are both oriented towards a light side.
`r` is the number of pages supplied, not the maximal number allowed in the final graph. -/
theorem width_budget (b M C : ℕ) (hC : 4*(M+2) ≤ C) :
    let r := 2*b+C+1
    let k := b+b/2+1
    let q := (r+3)/4
    r/2 ≤ 2*q ∧ k+q+M ≤ r := by
  dsimp
  omega

private theorem large_rpow {p A : ℝ} (hp : 0 < p) (hA : 0 < A) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ A*(n:ℝ)^p :=
  ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop |>.const_mul_atTop hA).eventually_ge_atTop C

/-- Scalar form: for minimum degree `d ≥ A n^p`, the marginal overhead `L` plus the
threshold is small enough for `Q` finite comparisons; at the same time the threshold is
large (beyond the constant restoration cost `F`) and is still a positive fixed fraction
of the diverging polynomial degree scale. -/
theorem eventual_cutoff {p A : ℝ} (hp : 0 < p) (hA : 0 < A) (Q L F : ℕ) (hQ : 0 < Q) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, A*(n:ℝ)^p ≤ d →
      F ≤ cutoff d Q ∧ Q*(L+cutoff d Q) < d ∧
        (A/(4*(Q:ℝ)))*(n:ℝ)^p ≤ (cutoff d Q : ℝ) := by
  filter_upwards [large_rpow hp hA (((L+F+1)*(2*Q):ℕ):ℝ)] with n hn
  intro d hd
  have h2Q : 0 < 2*Q := by positivity
  have hT : L+F+1 ≤ cutoff d Q := (Nat.le_div_iff_mul_le h2Q).mpr (by exact_mod_cast hn.trans hd)
  have hu : cutoff d Q * (2*Q) ≤ d := Nat.div_mul_le_self ..
  have hl : d < 2*Q*(cutoff d Q+1) := Nat.lt_mul_div_succ d h2Q
  refine ⟨by omega, ?_, ?_⟩
  · calc Q*(L+cutoff d Q) < Q*(cutoff d Q+cutoff d Q) := Nat.mul_lt_mul_of_pos_left (by omega) hQ
         _ = cutoff d Q * (2*Q) := by ring
         _ ≤ d := hu
  · have hl' : d ≤ 4*Q*cutoff d Q := hl.le.trans <| calc
      2*Q*(cutoff d Q+1) ≤ 2*Q*(2*cutoff d Q) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    exact hd.trans <| by exact_mod_cast (show d ≤ cutoff d Q * (4*Q) by simpa [Nat.mul_comm (4*Q)] using hl')

open HeavyKST

variable {V W : Type*} [Fintype V]

/-- Upper support for rigid labels, and symmetric reflexive conflict neighborhoods; the
strict threshold in `Reroute.marked` becomes threshold `T+1` in `HeavyKST.partners`. -/
noncomputable def support (G : SimpleGraph V) (T : ℕ) := ball₁ G (T+1)
noncomputable def conf (G : SimpleGraph V) (T : ℕ) := ball₂ G (T+1)

theorem rigid_subset_support (G : SimpleGraph V) (T : ℕ) {r : ℕ} (P : Reroute.Raw V r)
    (hP : P.Separated) (b : Bool) :
    Reroute.rigid G T P b ⊆ support G T (P.root b) := by
  classical
  intro w hw
  have h := (Reroute.rigid_subset G T P hw hP).2
  apply mem_insert_of_mem
  apply (mem_partners G (T+1) (P.root b) w).mpr
  simpa only [codeg_eq_card_filter, Reroute.cn] using Nat.succ_le_of_lt h

@[simp] theorem conf_refl (G : SimpleGraph V) (T : ℕ) (x : V) : x ∈ conf G T x := by
  classical
  rw [conf,mem_ball₂, Finset.not_disjoint_iff]
  exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩

theorem conf_symm {G : SimpleGraph V} {T : ℕ} {x y : V} : x ∈ conf G T y ↔ y ∈ conf G T x := by
  simp only [conf,mem_ball₂]; rw [disjoint_comm]

theorem not_conf_disjoint {G : SimpleGraph V} {T : ℕ} {x y : V} (h : y ∉ conf G T x) :
    Disjoint (support G T x) (support G T y) := by
  exact Classical.not_not.mp ((not_congr HeavyKST.mem_ball₂).mp h)

/-- Choose a *single* constant `J` bounding sizes of all conflict neighborhoods at all
large orders. `J` may be arbitrarily large compared with the graph/gadget constants, the
threshold used in the later independent packet bound will be chosen after this `J`.
This separation is important: the present cutoff may depend on `Q` but not on the size of
the very same conflict neighborhood. -/
theorem palette_params [Fintype W] (H : SimpleGraph W) (hb : H.IsBipartite)
    {p A C : ℝ} (hp : 0 < p) (hA : 0 < A) (hC : 0 ≤ C) (Q L F : ℕ) (hQ : 0 < Q) :
    ∃ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (d : ℕ), H.Free G →
      A*(n:ℝ)^p ≤ d → (∀ x, (G.degree x : ℝ) ≤ C*(n:ℝ)^p) →
        F ≤ cutoff d Q ∧ Q*(L+cutoff d Q) < d ∧ ∀ x, #(conf G (cutoff d Q) x) ≤ J := by
  classical
  let θ : ℝ := A/(4*(Q:ℝ))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let K := ⌈2*C/θ⌉₊^(Fintype.card W)*(Fintype.card W - 1)
  refine ⟨(K+1)^2, ?_⟩
  filter_upwards [large_rpow hp hθ (2*(Fintype.card W:ℝ)), eventual_cutoff hp hA Q L F hQ] with n hs hcut
  intro G d hfree hmin hmax
  obtain ⟨hl,hu,hθc⟩ := hcut d hmin
  refine ⟨hl,hu, fun x ↦ card_ball₂_le (m := cutoff d Q+1) (J := K) (fun y ↦ ?_) x⟩
  apply (Finset.card_le_card (t := univ.filter fun z ↦ θ*(n:ℝ)^p ≤ (codeg G y z:ℝ)) ?_).trans
  · exact card_partners_real G (free_biclique_of_free hb hfree) y hθ hC (hmax y) hs
  intro z hz
  have hz := (mem_partners ..).mp hz
  apply mem_filter.mpr ∘ And.intro (mem_univ _)
  exact hθc.trans (by exact_mod_cast (show cutoff d Q ≤ codeg G y z by omega))

end Erdos713.PaletteParams
