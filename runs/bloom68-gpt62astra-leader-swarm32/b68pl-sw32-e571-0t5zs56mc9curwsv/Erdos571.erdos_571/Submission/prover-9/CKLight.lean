import Submission.CKLightPack
import Submission.CKLightScale
import Submission.CKPortLift
import Submission.CKReadyDef

/-! # Light path case of the anchored subdivision reduction -/
open SimpleGraph Function Finset Asymptotics Filter
open scoped Classical
namespace Erdos571.CK

/-- Light-path case of the anchored subdivision reduction. Localizing at two anchors and
separating the path positions produce a proxy on `O(d)` vertices. Bounded endpoint
multiplicity of all short windows ensures only constant loss to path conflicts. -/
theorem light_force {U : Type*} [Fintype U] (H : SimpleGraph U) (c : U → Bool)
    (hc : IsColor H c) (hconn : H.Connected) (l : ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hO : (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n ↦ (n : ℝ)^(2-δ)))
    (K L : ℕ) (hK : 0 < K) : ∃ C : ℝ,
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → Ready G l d L →
          C*(Fintype.card V : ℝ)^(1/((l:ℝ)+1+δ)) < d → Nonempty (AnchorModel H c l G) := by
  classical
  let u := 1-δ
  have hr : 0 ≤ 1+u := by dsimp [u]; linarith
  have eq₁ : 1+u = 2-δ := by dsimp [u]; ring
  have eq₂ : (l:ℝ)+2-u = l+1+δ := by dsimp [u]; ring
  have hden : 0 < (l:ℝ)+2-u := by rw [eq₂]; positivity
  obtain ⟨C,hC,hprobe⟩ := proxy_of_counts H l K (2^(l+4)) ((l+4)^(l+4)) (thinLoss l L)
    hr hden (eq₁ ▸ hO) hK (by positivity) (by positivity) (thinLoss_pos ..)
  refine ⟨C,?_⟩
  intro V VF vne G Gdec d hdeg hready hscale
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hd : 0 < d := by exact_mod_cast (mul_pos hC (Real.rpow_pos_of_pos hn' _)).trans hscale
  obtain ⟨S,hS,hsize,hcap⟩ := hready
  have hSne : S.Nonempty := by
    apply card_pos.mp
    by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, Nat.mul_zero] at hsize
    exact (Nat.mul_pos hn (Nat.pow_pos hd)).not_ge hsize
  have hinj (w) (hw:w∈S) := (mem_seqPaths.mp (hS hw)).1
  obtain ⟨x,y,φ,Q,hQS,hxy,ha,he,hdis,p,hpal,hthin⟩ := light_pack S hSne hinj hcap
  have hsteps (w) (hw:w∈Q) : Port.Steps G w := (mem_seqPaths.mp (hS (hQS hw))).2
  let left : Port.Word l V → V := (· (Port.L l))
  let right : Port.Word l V → V := (· (Port.R l))
  let B := portProxy Q left right he
  have hports (w) (hw:w∈Q) : G.Adj x (left w) ∧ G.Adj y (right w) := by
    rw [← (ha w hw).1, ← (ha w hw).2.1]
    exact ⟨Port.steps_left (hsteps w hw), (Port.steps_right (hsteps w hw)).symm⟩
  have hcard := portProxy_card_le Q left right G hports (hdeg x).2 (hdeg y).2
  have hcopy : H ⊑ B := hprobe _ d _ _ _ hn (eq₂.symm ▸ hscale) hsize hpal hthin B
    (by simpa only [Nat.mul_assoc] using hcard) (portProxy_card_edges Q left right he)
  exact model_of_port_copy Q φ hxy ha hsteps he hdis hconn.preconnected hc hcopy

end Erdos571.CK
