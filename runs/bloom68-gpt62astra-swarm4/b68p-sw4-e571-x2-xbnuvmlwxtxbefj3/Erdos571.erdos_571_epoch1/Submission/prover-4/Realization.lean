import Submission.CorridorAll
import Submission.RootLaws
import Submission.RootLower
import Submission.RootEmbedding
import Submission.RootConnected
import Submission.RationalSteps

/-!
# Single-graph realization of the rational exponents

The induction object is one rooted template with `a` internal vertices and `b`
edges, together with upper bounds for every positive power of that template.
The operation of adjoining two direct guards to a corridor of length `k`
retains this property, with counts `(a+(k-1)b, a+kb)`. The inverse of the
resulting exponent transformation reduces the numerator of the rational excess
over one. The algebraic lower bound is applied only at the end, giving a
sufficiently large **fixed** power of the constructed template.
-/

open Filter SimpleGraph Asymptotics

namespace Erdos571.Realization

/-- Induction hypothesis for normalized edge exponent `2 - a/b`. -/
def UpperTemplate (a b : ℕ) : Prop :=
  ∃ P : RootTemplate, Fintype.card P.U = a ∧ Fintype.card P.E = b ∧ P.Both ∧
    ∀ t : ℕ, 1 ≤ t → (P.graph t).Connected ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (extremalNumber n (P.graph t) : ℝ) ≤ C * (n:ℝ)^(2 - (a:ℝ)/b)

/-- Turn a linear equal-count seed into the induction base. -/
theorem of_linear_seed
    (h : ∃ P : RootTemplate, Fintype.card P.U = 2 ∧ Fintype.card P.E = 2 ∧ P.Both ∧
      ∀ t : ℕ, 1 ≤ t → (P.graph t).Connected ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, (extremalNumber n (P.graph t) : ℝ) ≤ C * (n:ℝ)) :
    UpperTemplate 2 2 := by
  obtain ⟨P, ha, hb, hboth, hup⟩ := h
  refine ⟨P, ha, hb, hboth, ?_⟩
  intro t ht
  norm_num
  exact hup t ht

/-- Advance the induction by one guarded subdivision. -/
theorem grow {a b k : ℕ} (ha : 0 < a) (hab : a ≤ b) (hk : 1 ≤ k)
    (h : UpperTemplate a b) : UpperTemplate (a+(k-1)*b) (a+k*b) := by
  classical
  obtain ⟨P, hPa, hPb, hboth, hup⟩ := h
  let law := P.nextLaws k hk
  have hb : 0 < b := ha.trans_le hab
  have hE : Nonempty P.E := Fintype.card_pos_iff.mp (hPb ▸ hb)
  refine ⟨P.grow k law, by rw [P.grow_cardU, hPa, hPb], by rw [P.grow_cardE, hPa, hPb],
    P.grow_both k hk law hboth hE, ?_⟩
  intro t ht
  obtain ⟨hcon, C, hC, he⟩ := hup t ht
  refine ⟨P.grow_connected k hk law t ht hboth hcon, ?_⟩
  let x : ℝ := 1 - (a:ℝ)/b
  have haR : 0 < (a:ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_one hbR).mpr (by exact_mod_cast hab))
  have hx' : x < 1 := sub_lt_self _ (div_pos haR hbR)
  have hxsum : 1+x = 2 - (a:ℝ)/b := by dsimp [x]; ring
  let I := P.relGraphIso t
  have hcon' : (Densification.relGraph (P.rel t)).Connected := hcon.map I.symm.toHom I.symm.surjective
  have hex : ∀ n : ℕ, (extremalNumber n (Densification.relGraph (P.rel t)) : ℝ) ≤ C*(n:ℝ)^(1+x) := by
    intro n; rw [extremalNumber_congr_right I, hxsum]; exact he n
  obtain ⟨C', hC', he'⟩ := Corridor.guardGraph_bound_all (P.rel t) hk hcon' hx hx' hC hex
  refine ⟨C', hC', fun n => ?_⟩
  have heq : 1 + 1/((k:ℝ)+1-x) = 2 - ((a+(k-1)*b:ℕ):ℝ)/((a+k*b:ℕ):ℝ) := by
    dsimp only [x]; rw [corridor_step_exponent ha hab hk]; ring
  rw [← heq]
  exact (show (extremalNumber n ((P.grow k law).graph t) : ℝ) ≤
    (extremalNumber n (Corridor.guardGraph k (P.rel t)):ℝ) by
      exact_mod_cast (P.grow_contained k hk law t).extremalNumber_le (n:=n)).trans (he' n)

/-- The strictly superlinear case, deduced from the one linear template. -/
theorem above_one (seed : UpperTemplate 2 2) (α : ℚ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n:ℝ)^(α:ℝ)) := by
  obtain ⟨a, b, ha, hab, ⟨P, hPa, hPb, _, hu⟩, hratio⟩ :=
    corridor_count_induction UpperTemplate (by decide : 0 < 2) seed (fun _ _ _ => grow) α hα.le hα2
  have hab' : a < b := lt_of_le_of_ne hab (by
    intro heq; rw [← heq, div_self (by exact_mod_cast ha.ne' : (a:ℚ) ≠ 0)] at hratio
    linarith)
  have hratioR : (α:ℝ) = 2 - (a:ℝ)/b := by rw [hratio]; push_cast; rfl
  have lower := P.lower (hPa ▸ ha) (by rw [hPa, hPb]; exact hab')
  rw [hPa, hPb, ← hratioR] at lower
  obtain ⟨t₀, hl⟩ := lower
  let t := max 1 t₀
  obtain ⟨_, C, _, he⟩ := hu t (le_max_left ..)
  rw [← hratioR] at he
  exact finWitnessOfBounds (P.graph t) (P.isBipartite t) (α:ℝ) (graph_bound_isBigO _ he)
    (hl t (le_max_right ..))

end Erdos571.Realization
