import Submission.EndpointFromCore31
import Submission.MacroRoots27
import Submission.WireFill13
import Submission.Peak18

/-! # Composite scaffold step for the non-Fano diamond closure

These results combine the complete endpoint count, the non-Fano branch selection
and the allocation of fresh internal wire labels. All constants in the eventual
statement are uniform over the trimmed physical graph and its bounded conflict
relation. -/

open Filter SimpleGraph Asymptotics
open scoped Classical
namespace Erdos713.ScaffoldFromCore
open PacketCore WireFill

/-- Every feasible endpoint in the counting API is suitable for wire allocation. -/
lemma route_flexible {X Y : Type*} {R : X → Y → Prop} {h : ℕ} {x : X} {l : Y}
    (hh : Route R h x l) : WireFill.Flexible R h x l := by
  intro A B hA hB
  obtain ⟨p,u,v,hp,hu,hv,_,_,_,huv,hxu,hxv,hpu,hpv,hpl⟩ := hh A B hA hB
  exact ⟨p,u,v,hp,hu,hv,huv,hxu,hxv,hpu,hpv,hpl⟩

/-- Concrete output of the doubled-diamond wire allocation. -/
def Labels {X Y Z : Type*} (R : X → Y → Prop) (ix : X ↪ Z) (iy : Y ↪ Z) (C : Z → Finset Z) : Prop :=
  ∃ (a : Fin 7 → X) (b : Fin 9 → Y) (port : BinaryStage.I → X) (post : BinaryStage.I → Bool → Y),
    Function.Injective (Sum.elim (rootLabel ix iy a b post) (ix ∘ port)) ∧
    (∀ e h, R (a (BinaryStage.X e)) (post e h)) ∧
    (∀ e h, R (port e) (post e h)) ∧
    (∀ e, R (port e) (b (BinaryStage.Y e))) ∧
    ∀ c c', c' ≠ c → c' ≠ mate c → Far C (rootLabel ix iy a b post c) (rootLabel ix iy a b post c')

/-- The two enumeration APIs refer to the same non-Fano lines. -/
lemma rows_eq (j : Fin 9) : DRC.NFrows j = FanoTwins.rows j := rfl

theorem labels_of_branches {X Y Z : Type*} [Fintype X] [Fintype Y] (R : X → Y → Prop)
    (ix : X ↪ Z) (iy : Y ↪ Z) (sides : ∀ x y, ix x ≠ iy y) (C : Z → Finset Z)
    {J k : ℕ} (cs : ∀ u v, v ∈ C u → u ∈ C v) (hC : ∀ v, (C v).card ≤ J)
    (hbudget : (16 + Fintype.card BinaryStage.I * 3) * (1 + J) ≤ k)
    (br : DRC.Branches (endpoints R k) ix iy C) : Labels R ix iy C := by
  obtain ⟨a,b,hinj,hdis,hinc⟩ := br
  have hflex (e : BinaryStage.I) := route_flexible ((mem_endpoints R).mp (hinc _ _ e.property))
  have hh := WireFill.assemble BinaryStage.X BinaryStage.Y R ix iy sides C (fun x y ↦ cs y x) hC
    (L := k) (by simpa only [Fintype.card_fin] using hbudget) a b
    (fun i j hij ↦ ⟨fun he ↦ hij (hinj he), hdis i j hij⟩) hflex
  exact ⟨a,b,hh⟩

/-- A single eventual branch-selection theorem: no intermediate scale coefficients
are needed by the caller. -/
theorem eventually_branches {W : Type*} [Fintype W] {H : SimpleGraph W} (hB : H.IsBipartite)
    {p c A C γ : ℝ} (hp₁ : 1/2 ≤ p) (hp₂ : p < 1) (hc : c ≠ 0) (hA : 0 < A) (hC : 0 < C)
    (hcritical : p = 1/2 → 8 * C ≤ A ^ 3) (hγ : 0 < γ) (k J : ℕ)
    (hLaw : IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ)) (fun n : ℕ ↦ c * (n : ℝ) ^ (p + 1))) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), H.Free G →
      ∀ d D : ℕ, A * (n : ℝ) ^ p ≤ (d : ℝ) → d ≤ D → (D : ℝ) ≤ C * (n : ℝ) ^ p →
      (∀ v, G.degree v ≤ D) → ∀ (X : Type*) (Y : Type*) [Fintype X] [Fintype Y]
        (ix : X ↪ Fin n) (iy : Y ↪ Fin n) (R : X → Y → Prop) (conf : Fin n → Finset (Fin n)),
        (∀ x y, R x y → G.Adj (ix x) (iy y)) → (∀ x, d ≤ (N R x).card) → (∀ y, d ≤ (P R y).card) →
        γ * ↑n ≤ (Fintype.card X : ℝ) → (∀ v, (conf v).card ≤ J) → (∀ v, v ∈ conf v) →
        (∀ u v, v ∈ conf u → u ∈ conf v) → DRC.Branches (endpoints R k) ix iy conf := by
  classical
  obtain ⟨κ,hκ,hn⟩ := EndpointFromCore.eventually_many_endpoints hB hp₁ hp₂ hc hA hC hcritical k hLaw
  filter_upwards [hn, DRC.macro_roots_large J hγ hκ] with n hn hbr
  intro G hf d D hd hdD hD hmax X Y _ _ ix iy R conf hR hmin hmin' hX hconf hrefl hsym
  exact hbr X Y (Fin n) (endpoints R k) ix iy conf hconf hrefl hsym
    (by simpa using Fintype.card_le_of_embedding ix) (by simpa using Fintype.card_le_of_embedding iy) hX
    (hn G hf d D hd hdD hD hmax X Y ix iy R hR hmin hmin')

end Erdos713.ScaffoldFromCore
