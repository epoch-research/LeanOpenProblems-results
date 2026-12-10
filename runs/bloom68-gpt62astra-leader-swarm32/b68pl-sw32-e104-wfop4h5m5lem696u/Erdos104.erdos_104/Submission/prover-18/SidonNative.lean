import Submission.SidonExtreme

/-! # Actual child at a parabolic split or a diagonal congruence split
The uniform tolerances refer only to baseline density, desired site fraction and
`n²/W`. The conclusion identifies one occupied original mark and its *geometric
fiber*, not an abstract tree position or product of record classes.
-/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Erdos104.ParabolicCells
open Finset
variable {F I J K E U V P W : Type*}

def fiber [DecidableEq P] (T : Finset E) (y : E→P) (e : E) := T.filter (fun f ↦ y f=y e)

def Near [DecidableEq I] [DecidableEq J] [DecidableEq K] (η : ℝ) (M S : Finset E) (a : E→I) (b : E→J) (c : E→K) :=
  (1-η)*(M.image a).card < ((S.image a).card:ℝ) ∧ (1-η)*(M.image b).card < ((S.image b).card:ℝ) ∧ (1-η)*(M.image c).card < ((S.image c).card:ℝ)

theorem Layout.near_fiber [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq W] [DecidableEq U] [DecidableEq V] [DecidableEq P]
    (D : Layout W U V I J K E) (k : E→P) (hk : ∀ e∈D.T,∀ f∈D.T, D.key e=D.key f ↔ k e=k f)
    {η ρ K₀ : ℝ} (he : 0<η) (he' : η≤1) (hρ : 0<ρ) (g : Tolerance ρ η K₀)
    (L n : ℕ) (hn : 2*(g.h*L)^2≤n) (hB : (D.M.image D.b).card≤n) (hC : (D.M.image D.c).card≤n)
    (hM : D.M.Nonempty) (hK : (n:ℝ)^2≤K₀*D.size D.M) (hden : (ρ-g.r)*D.size D.M ≤ D.M.card)
    (hd : (g.h:ℝ)*((D.M \ D.T).card:ℝ) ≤ n^2)
    (hm : ∀ e∈D.T, L<(fiber D.T k e).card → ((fiber D.T k e).card:ℝ) ≤ (ρ+g.r)*D.size (fiber D.T k e)) :
    ∃ e∈D.T, Near η D.M (fiber D.T k e) D.a D.b D.c := by
  have hcell {e} (he : e∈D.T) : D.cell (D.key e)=fiber D.T k e := filter_congr (fun f hf ↦ hk f hf e he)
  obtain ⟨p,hp,H⟩ := D.near he he' hρ g L n hn hB hC hM hK hden hd (by
    intro p hp; obtain ⟨e,he,rfl⟩ := mem_image.mp hp; rw [hcell he]; exact hm e he)
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  exact ⟨e, he, by rwa [← hcell he]⟩

/-- Native line/parabola child key `(ξ,ord,u_b,u_c)` on actual tangent marks. -/
theorem Chart.near_fiber [Field F] [CharZero F] [DecidableEq F] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (D : Chart F I J K E) {η ρ K₀ : ℝ} (he : 0<η) (he' : η≤1) (hρ : 0<ρ) (g : Tolerance ρ η K₀)
    (L n : ℕ) (hn : 2*(g.h*L)^2≤n) (hB : (D.M.image D.b).card≤n) (hC : (D.M.image D.c).card≤n)
    (hM : D.M.Nonempty) (hK : (n:ℝ)^2≤K₀*weight D.M D.a D.b D.c)
    (hden : (ρ-g.r)*weight D.M D.a D.b D.c ≤ D.M.card) (hd : (g.h:ℝ)*((D.M \ D.T).card:ℝ) ≤ n^2)
    (hm : ∀ e∈D.T, L<(fiber D.T D.pos e).card → ((fiber D.T D.pos e).card:ℝ) ≤ (ρ+g.r)*weight (fiber D.T D.pos e) D.a D.b D.c) :
    ∃ e∈D.T, Near η D.M (fiber D.T D.pos e) D.a D.b D.c :=
  D.layout.near_fiber D.pos (fun _ he _ hf ↦ D.key_iff he hf) he he' hρ g L n hn hB hC hM hK hden hd hm

/-- A true mark tag constant on each participating site-star descends to a unary
site tag, with totally unrestricted values off the finite parent roster. -/
theorem site_factor (M : Finset E) (hM : M.Nonempty) (f : E→I) (t : E→U)
    (h : ∀ e∈M,∀ e'∈M, f e=f e' → t e=t e') : ∃ X : I→U, ∀ e∈M,X (f e)=t e := by
  classical
  let g i := if h : ∃ e∈M,f e=i then h.choose else hM.choose
  refine ⟨t ∘ g,fun e he ↦ ?_⟩
  have hf : ∃ e'∈M,f e'=f e := ⟨e,he,rfl⟩
  change t (g (f e))=t e
  simp only [g,dif_pos hf]; exact h _ hf.choose_spec.1 e he hf.choose_spec.2

/-- Native ordinate-class or BC-component split. Only a single mark tag and its
starwise constancy are required; no unary global chart choices are necessary. -/
theorem diagonal_near [DecidableEq U] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (M : Finset E) (a : E→I) (b : E→J) (c : E→K) (t : E→U)
    (htb : ∀ e∈M,∀ f∈M,b e=b f→t e=t f) (htc : ∀ e∈M,∀ f∈M,c e=c f→t e=t f)
    {η ρ K₀ : ℝ} (he : 0<η) (he' : η≤1) (hρ : 0<ρ) (g : Tolerance ρ η K₀)
    (L n : ℕ) (hn : 2*(g.h*L)^2≤n) (hB : (M.image b).card≤n) (hC : (M.image c).card≤n)
    (hM : M.Nonempty) (hK : (n:ℝ)^2≤K₀*weight M a b c) (hden : (ρ-g.r)*weight M a b c ≤ M.card)
    (hm : ∀ e∈M, L<(fiber M t e).card → ((fiber M t e).card:ℝ) ≤ (ρ+g.r)*weight (fiber M t e) a b c) :
    ∃ e∈M, Near η M (fiber M t e) a b c := by
  obtain ⟨Y,hY⟩ := site_factor M hM b t htb; obtain ⟨Z,hZ⟩ := site_factor M hM c t htc
  let D := components M a b c Y Z (fun e he ↦ (hY e he).trans (hZ e he).symm)
  refine D.near_fiber t (fun e hem f hfm ↦ ?_) he he' hρ g L n hn hB hC hM hK hden ?_ hm
  · change (Y (b e), Z (c e))=(Y (b f), Z (c f)) ↔ _
    simp only [hY e hem,hZ e hem,hY f hfm,hZ f hfm,Prod.mk.injEq,and_self]
  · change (g.h:ℝ)*((M \ M).card:ℝ) ≤ (n:ℝ)^2; simp
end Erdos104.ParabolicCells
