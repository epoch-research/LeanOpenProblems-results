import Submission.Front7
import Submission.StageB19
import Submission.RichFront8
import Submission.BranchCopy9
import Submission.ScaffoldFromCore31

/-! Rich-book elimination for the collared binary-plane gadget. -/

open SimpleGraph Finset Erdos713 Erdos713.Collar Erdos713.RichInterface
open Filter Asymptotics
open scoped Classical
namespace Erdos713.VerticalB
local notation "I" => BinaryStage.I
local notation "C" => Ctr (Fin 7) (Fin 9) I

/-- Concrete preconditions exactly as delivered by the palette-bound and branch-selection interfaces. -/
theorem embed_of_branches {n b T d J : ℕ} (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n))
    (hXY : Disjoint X Y) (R : ↥X → ↥Y → Prop)
    (sub : ∀ x y, R x y → G.Adj x.val y.val)
    (br : DRC.Branches (PacketCore.endpoints R ((16+3*Fintype.card I)*(1+J)))
      (Function.Embedding.subtype _) (Function.Embedding.subtype _) (PaletteParams.conf G T))
    (mx : ∀ x : X, Nonempty (Menu G (2*b+10000+1) T (3*(2*b+10000+1)+1) d x.val False))
    (my : ∀ y : Y, Nonempty (Menu G (2*b+10000+1) T (3*(2*b+10000+1)+1) d y.val True))
    (hpal : fillBound (Fin 7) (Fin 9) I (width b) ≤ T ∧
      (Fintype.card C^2*(2*(2*b+10001)+1+Fintype.card (C⊕I)))*(3*(2*b+10001)+1+T)<d ∧
      ∀ v,(PaletteParams.conf G T v).card ≤ J) : BinaryStage.H b ⊑ G := by
  have hI : Fintype.card I ≤ 63 := calc
    Fintype.card I ≤ Fintype.card (Fin 7 × Fin 9) := Fintype.card_le_of_injective _ Subtype.val_injective
    _ = 63 := by simp
  exact MenuCompletion.copy_from_branches BinaryStage.X BinaryStage.Y (fun e ↦ e.property) hI G R
    (Function.Embedding.subtype _) (Function.Embedding.subtype _) (fun {_ _} h ↦ sub _ _ h)
    (by intro x y e; have e' : x.val = y.val := e; exact Finset.disjoint_left.mp hXY x.property (e'.symm ▸ y.property))
    b T _ d J _ le_rfl hpal.2.2 br mx my hpal.2.1 hpal.1


/-- Sufficiently dense collections of rich anchor edges force the gadget. -/
theorem eventually_reduce_rich (b : ℕ) {p c A E γ : ℝ} (hp₁ : 1/2 ≤ p) (hp₂ : p < 1) (hc : c ≠ 0)
    (hA : 0 < A) (hE : 0 < E) (hcritical : p = 1/2 → 8 * E ≤ A ^ 3) (hγ : 0 < γ)
    (hLaw : IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n (BinaryStage.H b) : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ) ^ (p + 1))) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (BinaryStage.H b).Free G → ∀ (d D : ℕ) (loss : ℝ),
      A * (n:ℝ)^p ≤ d → d ≤ D → (D:ℝ) ≤ E * (n:ℝ)^p → (∀ v, G.degree v ≤ D) →
      (16:ℝ)*d*n ≤ loss → (∀ x : ℕ, loss < 16*(x:ℝ)*D → γ*(n:ℝ) ≤ x) →
      ∃ K : SimpleGraph (Fin n), K ≤ G ∧ BookCount.BookFree K (2*b+10000) ∧
        (G.edgeFinset.card:ℝ) ≤ K.edgeFinset.card + loss := by
  classical
  let r := 2*b+10001
  let L := 3*r+1
  let Q := Fintype.card C^2*(2*r+1+Fintype.card (C⊕I))
  let F := fillBound (Fin 7) (Fin 9) I (width b)
  have hCpos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨.point 0⟩
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  obtain ⟨J,hP⟩ := PaletteParams.palette_params (BinaryStage.H b) (BinaryStage.bip b)
    (by linarith only [hp₁] : 0 < p) hA hE.le Q L F hQ
  let cap := (16+3*Fintype.card I)*(1+J)
  filter_upwards [hP, ScaffoldFromCore.eventually_branches.{0,0,0} (BinaryStage.bip b) hp₁ hp₂ hc
    hA hE hcritical hγ cap J hLaw] with n hpal hbranches
  intro G hf d D loss hd hdD hD hmax hscale hfrac
  let T := PaletteParams.cutoff d Q
  have pal := hpal G d hf hd (fun v ↦ (show (G.degree v:ℝ) ≤ (D:ℝ) by exact_mod_cast hmax v).trans hD)
  rcases RichFront.clean_or_core G (2*b+10000) T d D loss hmax (by simpa using hscale) with clean | rich
  · exact clean
  · obtain ⟨X,Y,R,hXY,_,_,hR,hx,hy,hX,_,mx,my⟩ := rich
    let ix : X ↪ Fin n := Function.Embedding.subtype _
    let iy : Y ↪ Fin n := Function.Embedding.subtype _
    have hXbig : γ*(n:ℝ) ≤ (Fintype.card X:ℝ) := by simpa using hfrac X.card hX
    have br := hbranches G hf d D hd hdD hD hmax X Y ix iy R (PaletteParams.conf G T) hR
      (fun x ↦ (hx x).1) (fun y ↦ (hy y).1) hXbig pal.2.2 (PaletteParams.conf_refl G T)
      (fun _ _ h ↦ PaletteParams.conf_symm.mp h)
    exact (hf (embed_of_branches G X Y hXY R hR br mx my pal)).elim


/-- Asymptotically relative edge deletion to eliminate books. -/
theorem lawDeletion : Uniform.LawDeletion BinaryStage.H
    (fun b _ G ↦ BookCount.BookFree G (2*b+10000)) := by
  classical
  intro K hK ε hε hε'
  let U := 4*K
  have hU : 1 ≤ U := by dsimp [U]; omega
  have hUp : (0:ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hε1 : ε ≤ 1 := by linarith
  filter_upwards [PacketGrowth.eventual_coefficients U hε] with b hcrit
  intro a c ha₀ ha₁ hc hlo hLaw
  let p := a-1
  have hp₁ : 1/2 ≤ p := by dsimp [p]; linarith
  have hp₂ : p < 1 := by dsimp [p]; linarith
  have hp₀ : 0 < p := by linarith
  have hpa : p+1 = a := sub_add_cancel ..
  have hcrit' := hcrit c p hc (fun he ↦ hlo <| by dsimp [p] at he; linarith)
  have hclean := eventually_reduce_rich b (A:=ε*c/64) (E:=2*(U:ℝ)*c) (γ:=ε/(32*(U:ℝ)))
    hp₁ hp₂ hc.ne' (by positivity) (by positivity) hcrit' (by positivity) (by simpa only [hpa] using hLaw)
  filter_upwards [hclean,PacketGrowth.eventual_degree_scales U hU hε hε1 hc hp₀,
    PacketGrowth.eventual_front U hU hε hε1 hc hp₀] with n hclean hd hfront
  intro J hf hcap _ _
  obtain ⟨_,hdD,hdmin,hDlo,hDmax,_,_⟩ := hd
  have hcap' (v : Fin n) : J.degree v ≤ PacketGrowth.degCap U c p n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ hDlo
    simpa only [U, Nat.cast_mul, Nat.cast_ofNat, p] using hcap v
  have h := hclean J hf (PacketGrowth.degMin ε c p n) (PacketGrowth.degCap U c p n)
    (ε*(c*(n:ℝ)^(p+1))) hdmin hdD hDmax hcap' hfront.1 hfront.2
  simpa only [hpa] using h

/-- Uniform lower density while forbidding the gadget as well as books. -/
theorem stageB : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ᶠ b : ℕ in atTop, ∀ a c : ℝ,
    a ∈ Set.Ico 1 2 → 3/2 ≤ a → 0 < c → (a = 3/2 → Real.sqrt b/2 ≤ c) →
    IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n (BinaryStage.H b) : ℝ)) (fun n ↦ c*(n:ℝ)^a) →
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), (BinaryStage.H b).Free G ∧
      BookCount.BookFree G (2*b+10000) ∧ (1-δ)*(Real.sqrt ((b:ℝ)*n) * n) ≤ 2*(G.edgeFinset.card:ℝ) :=
  Uniform.stageB_of_lawDeletion BinaryStage.H (fun b _ G ↦ BookCount.BookFree G (2*b+10000))
    (Filter.Eventually.of_forall BinaryStage.nondeg) lawDeletion

end Erdos713.VerticalB
