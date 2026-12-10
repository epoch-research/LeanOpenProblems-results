import Submission.Proof.Work.WittFrame5
import Submission.Proof.Work.TermBareScene8
import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.CanonicalBill
import Submission.Proof.Work.SafeCuts26
import Submission.Proof.Work3.FoldedForest

/-! # Ordinary safe-cut proof of the native-high compressed exit

This version has no dependency on the negative zone charts. The ordinary cutter,
its endpoint scenes, and the complete rectangle theorem concern the original flags.
-/
noncomputable section
namespace Erdos1083.NativeHighLite9
open PolarClaims5 PolarForest32 FoldedForest WittFrame5 TermNative8

private abbrev F (m : Mode) (a b : ℕ) := termFamily RealCanon m a b 0 0
variable {m : Mode} {a b : ℕ} {ε : ℝ}

private def scene (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε) {i : (F m a b).ι}
    (C : Names (F m a b) i) (E : Finset ((F m a b).Pair i)) (hE : E ⊆ (F m a b).flags i) :
    Safe26.Scene (F m a b) i (a+b+1) (a+b+1) 2 2 ε := by
  have ends {z : (F m a b).Pair i} (hz : z ∈ E) := Finset.mem_product.mp ((F m a b).flags_sub i (hE hz))
  have hit z (hz : z ∈ E) := (C.exact_iff _ (ends hz).1 _ (ends hz).2).mpr (hE hz)
  have rect (T : Finset ((F m a b).Pair i)) (hT : T ⊆ E)
      (cross : ∀ z ∈ T, ∀ w ∈ T, dotProduct (C.x z.1) (C.y w.2) = 0) :
      (T.card : ℝ) ≤ 2 * price a b i.R ε := by
    have H := CanonicalBill.term_rectangle ha hb i.R_one ⟨QuadraticMap.associated_isSymm ℝ i.A.Q⟩ i.hdim
      i.hX i.hY T (fun _ hz ↦ Finset.mem_product.mpr (ends (hT hz)))
      (fun z hz w hw ↦ (mem_flags.mp ((C.exact_iff _ (ends (hT hz)).1 _ (ends (hT hw)).2).mp (cross z hz w hw))).2.2)
    calc (T.card : ℝ) ≤ 2 * (i.R:ℝ)^(a+b-1) := by exact_mod_cast H
         _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
          rw [price, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast i.R_one) (le_add_of_nonneg_right hε)
  refine ⟨E,hE,C.x,C.y,(fun v ↦ dotPoly (C.y v)),(fun u ↦ dotPoly (C.x u)),
    (fun _ _ ↦ (totalDegree_dotPoly _).trans (by decide)),(fun _ _ ↦ (totalDegree_dotPoly _).trans (by decide)),
    (fun z hz ↦ ?_),(fun z hz ↦ ?_),(fun T hT h ↦ rect T hT ?_),(fun T hT h ↦ rect T hT ?_)⟩
  · rw [eval_dotPoly,dotProduct_comm]; exact hit z hz
  · rw [eval_dotPoly]; exact hit z hz
  · intro z hz w hw; simpa only [eval_dotPoly, dotProduct_comm (C.y w.2) _] using h z hz w hw
  · intro z hz w hw; simpa only [eval_dotPoly] using h z hz w hw

private abbrev A (F : Family a b) (ε : ℝ) (n h j : ℕ) :=
  forestMask (Safe26.strata F n n 2 h j 2 ε) ((h+j)*(2^n+2^n+1)+2^n+2^n)

private theorem pack {F : Family a b} {i : F.ι} {n d h j : ℕ}
    (G : Safe26.Scene F i n n 2 2 ε)
    (Sx Sy : Set (Fin n → ℝ)) (fx : Safe26.Format Sx d) (fy : Safe26.Format Sy d)
    (hx : RealRank.dim Sx ≤ h) (hy : RealRank.dim Sy ≤ j)
    (ends : ∀ z ∈ G.E, G.x z.1 ∈ Sx ∧ G.y z.2 ∈ Sy) : A F ε n h j d i G.E :=
  let N : Safe26.Node F i n n 2 2 ε h j := ⟨G,Sx,Sy,hx,hy,d,fx,fy,G.E,(fun _ hz ↦ hz),ends⟩
  ⟨N,N.score_le,le_rfl,(fun _ hz ↦ hz)⟩

/-- Fold either of the two original ordinary-cut forests. Every selected pair keeps
its original red and blue entity and its original mask eligibility. -/
theorem affordable (ha : 2 ≤ a) (hab : a ≤ b) (hε : 0 < ε)
    (provider : Safe26.Provider (termFamily RealCanon m a b 0 0) ε)
    (bill : DirtyBill (termFamily RealCanon m a b 0 0) ε) :
    Affordable (termFamily RealCanon m a b 0 0) ε (NativeHigh (termFamily RealCanon m a b 0 0)) := by
  let n := a+b+1
  let H := a+b-1
  let U : Bool → Mask (F m a b) := fun k ↦ if k then A (F m a b) ε n (H+1) (H-1) else A (F m a b) ε n H H
  have pay (h j : ℕ) (reg : Polar24.Regime a b h j 1 1) : Affordable (F m a b) ε (A (F m a b) ε n h j) :=
    Affordable.of_forest _ (Safe26.cuts (by norm_num) provider (Safe26.schedulable_of_regime (by omega) (by omega) reg)) bill _
  have paid : ∀ k, Affordable (F m a b) ε (U k) := by
    rintro (_|_)
    · apply pay; exact .balanced (by simp [H]) (by simp [H])
    · apply pay; exact .criticalLeft (by simp only [H,Nat.mul_one]; omega) (by simp only [H,Nat.mul_one]; omega) hab
  apply (Affordable.anyOf paid).of_subsets
  intro d
  let D := max d (formatBound (Fin n))
  refine ⟨D,?_⟩
  rintro i E he ⟨C,S,hS,hx|hy⟩
  · have hom := TermBareScene8.dim_fullBlue C.Q_ne
    simp only [Fintype.card_fin] at hom
    refine ⟨E,(fun _ hz ↦ hz),he,false,pack (h:=H) (j:=H) (scene (by omega) (by omega) hε.le C E he) S (FullBlue C.Q)
      (Safe26.Format.mono hS (le_max_left ..)) (Safe26.Format.mono (fullBlue_hasFormat C.Q) (le_max_right ..)) hx.1 (by dsimp [H]; omega) ?_⟩
    intro z hz
    have hY := (Finset.mem_product.mp ((F m a b).flags_sub i (he hz))).2
    exact ⟨hx.2 z hz,C.y_norm z.2 hY,C.y_null z.2 hY⟩
  · have hom := TermBareScene8.dim_fullRed (Fin n)
    simp only [Fintype.card_fin] at hom
    refine ⟨E,(fun _ hz ↦ hz),he,true,pack (h:=H+1) (j:=H-1) (scene (by omega) (by omega) hε.le C E he)
      (FullRed (Fin n)) S (Safe26.Format.mono (fullRed_hasFormat (RingHom.id ℝ)) (le_max_right ..)) (Safe26.Format.mono hS (le_max_left ..))
      (hom.trans (by dsimp [n,H]; omega)) (hy.1.trans (by dsimp [H]; omega)) ?_⟩
    intro z hz
    exact ⟨C.x_norm _ (Finset.mem_product.mp ((F m a b).flags_sub i (he hz))).1,hy.2 z hz⟩

end Erdos1083.NativeHighLite9
