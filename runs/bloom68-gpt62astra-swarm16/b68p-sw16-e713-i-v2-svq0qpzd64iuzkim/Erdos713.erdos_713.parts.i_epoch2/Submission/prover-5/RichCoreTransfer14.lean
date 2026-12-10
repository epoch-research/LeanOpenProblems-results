import Submission.RichTransfer14
import Submission.CoreScale2
import Submission.RichChoice11

/-! From a packed host avoiding a marked template, extract a core with all geometric,
load, and (unnormalized) good-pair bounds needed by the oriented-dart selector. -/

namespace Erdos713.Rich
open Finset Filter SimpleGraph Mark E713.RichMass E713.RichSelect E713.Packing
open scoped Classical

/-- The biclique exclusion used in the diffuse estimate follows from avoiding the marked
graph in the original host. All page books stay in that original host when pruning `J₀`. -/
theorem eventually_packed_core {U I : Type*} [Fintype U] [Fintype I]
    (side : U → Bool) (ends : I → Bool → U) (hs : ∀ i s, side (ends i s) = s) (d m : ℕ)
    {A L ε : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G J₀ : SimpleGraph (Fin n)) {C : ℕ},
      (H ends d).Free G → (G.maxDegree : ℝ) ≤ A*Real.sqrt n → J₀ ≤ G →
      8*(n:ℝ)*Real.sqrt n ≤ J₀.edgeFinset.card → Palette G J₀ m C → (C:ℝ) ≤ L*Real.sqrt n →
      ∃ J ≤ J₀, ∃ P : Palette G J m C,
        (J.maxDegree : ℝ) ≤ A*Real.sqrt n ∧ (n:ℝ)*Real.sqrt n ≤ J.edgeFinset.card ∧
        (∀ x ∈ J.support, 2*Real.sqrt n ≤ J.degree x) ∧
        (∀ w, (((univ : Finset J.Dart).filter fun t ↦ w ∈ P.flag t.fst t.snd).card : ℝ) ≤
          (2*L)*Real.sqrt n) ∧
        (∑ x, ∑ y, if Good G m (oracleBudget U I m) x y then (0 : ℝ) else (walks J x y : ℝ)) ≤
          ε*(n:ℝ)^3*Real.sqrt n := by
  let h := Fintype.card (Vertex U I d)
  have hbip : (H ends d).IsBipartite := bip side fun i ↦ by simp only [hs]; decide
  filter_upwards [eventually_bad_walks.{0} h m (oracleBudget U I m) hA hL he]
    with n hn G J₀ C hfree hΔ hle hE P₀ hC
  obtain ⟨J,hJ,_,hd,heJ,_,hmin⟩ := E713.RichBip.exists_sqrt_core hle hE
  let P := P₀.restrict hJ
  have hf : (completeBipartiteGraph (Fin h) (Fin h)).Free J :=
    Diffuse.completeBipartite_free_of_bipartite_free hbip
      (fun hcopy ↦ hfree (hcopy.trans (.of_le (hJ.trans hle))))
  have hD : (J.maxDegree : ℝ) ≤ A*Real.sqrt n := (Nat.cast_le.mpr hd).trans hΔ
  refine ⟨J,hJ,P,hD,?_,hmin,?_,hn J (by simp) hf hD P hC⟩
  · linarith only [heJ, show 0 ≤ (n:ℝ)*Real.sqrt n by positivity]
  · intro w
    calc
      _ ≤ (2:ℝ)*C := by exact_mod_cast P.card_dart_flag_le w
      _ ≤ _ := by rw [mul_assoc]; gcongr

/-- A dense, capped packing in a bounded-degree host forces an actual marked copy.
There is no remaining oracle, collision, threshold, or graph sampler hypothesis. -/
theorem eventually_packed_contains {U I : Type*} [Fintype U] [Fintype I]
    (side : U → Bool) (ends : I → Bool → U) (hs : ∀ i s, side (ends i s) = s) {d m : ℕ}
    (hm : 2*d+3 ≤ m) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ (G J₀ : SimpleGraph (Fin n)) {C : ℕ},
      (G.maxDegree : ℝ) ≤ A*Real.sqrt n → J₀ ≤ G → 8*(n:ℝ)*Real.sqrt n ≤ J₀.edgeFinset.card →
      Palette G J₀ m C → (C:ℝ) ≤ L*Real.sqrt n → H ends d ⊑ G := by
  filter_upwards [eventually_packed_core side ends hs d m hA hL (E713.RichChoice.epsilon_pos I),
    E713.RichChoice.eventually_choose.{_,_,0} side ends hs (2*m+2) hA (C := 2*L) (by positivity)]
    with n core pick G J₀ C hΔ hle hE P₀ hC
  by_contra hfree
  obtain ⟨J, _, P, hd, he, hmin, hl, hb⟩ := core G J₀ hfree hΔ hle hE P₀ hC
  apply hfree (P.mark_of_selected_darts ends hm ?_)
  exact pick J (by simp) hmin hd he (fun t ↦ P.flag t.fst t.snd)
    (Good G m (oracleBudget U I m)) (fun t ↦ P.card_flag_le t.fst t.snd) hl hb

end Erdos713.Rich
