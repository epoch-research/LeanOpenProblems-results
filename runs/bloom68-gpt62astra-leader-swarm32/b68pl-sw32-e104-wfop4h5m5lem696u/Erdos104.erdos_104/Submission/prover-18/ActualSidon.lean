import Submission.SidonFrame

/-! # Uniform balanced-node deficit with actual sites and marks

The normalized children are ordinary fibers of the enhanced key on the *tangent*
subroster; they need not exhaust the parent. Exceptional nontangent marks are charged
only by their true count (not by any nominal site product). Component splits allow
the entire first role to repeat between components.
-/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Erdos104.ParabolicCells
open Finset
variable {F I J K E W U V : Type*}

/-- Relative size uses all actual site images. -/
def weight [DecidableEq I] [DecidableEq J] [DecidableEq K] (S : Finset E) (a : E→I) (b : E→J) (c : E→K) : ℝ :=
  geom (S.image a).card (S.image b).card (S.image c).card

/-- Sidon at the key level; sizes in every theorem below are taken only from the
actual parent and child marks. The second and third records store the key, the first
record a partial Latin color. -/
structure Layout (W U V I J K E : Type*) [DecidableEq U] [DecidableEq V] where
  M : Finset E
  T : Finset E
  sub : T⊆M
  a : E→I
  b : E→J
  c : E→K
  X : I→W
  Y : J→U
  Z : K→V
  x : U×V→W
  hit : ∀ e∈T,x (Y (b e),Z (c e)) = X (a e)
  xy : UniquePair (T.image fun e ↦ (Y (b e),Z (c e))) x Prod.fst
  xz : UniquePair (T.image fun e ↦ (Y (b e),Z (c e))) x Prod.snd
  sidon : NoBox (fun i j ↦ (i,j)∈T.image (fun e ↦ (Y (b e),Z (c e))))

/-- The enhanced line/parabola split. -/
def Chart.layout [Field F] [CharZero F] [DecidableEq F] (D : Chart F I J K E) :
    Layout (F×F) (F×F) (F×F) I J K E where
  M := D.M; T := D.T; sub := D.sub; a := D.a; b := D.b; c := D.c
  X := D.X; Y := D.Y; Z := D.Z; x := fun p ↦ p.1+p.2; hit := fun _ he ↦ D.relation he
  xy := fun p _ q _ h h' ↦ Prod.ext h' (add_left_cancel (a := q.1) (by simpa only [← h'] using h))
  xz := fun p _ q _ h h' ↦ Prod.ext (add_right_cancel (b := q.2) (by simpa only [← h'] using h)) h'
  sidon := D.noBox

/-- A disconnected BC-roster. The component identifier agrees on true BC pairs;
the first role need not separate any components. `h` does not impose any condition
on nonmarked BC pairs. -/
def components [DecidableEq U] (M : Finset E) (a : E→I) (b : E→J) (c : E→K)
    (Y : J→U) (Z : K→U) (h : ∀ e∈M, Y (b e)=Z (c e)) : Layout Unit U U I J K E := by
  let S := M.image fun e ↦ (Y (b e),Z (c e))
  have diag {p : U×U} (hp : p∈S) : p.1=p.2 := by obtain ⟨e,he,rfl⟩ := mem_image.mp hp; exact h e he
  exact {
    M := M, T := M, sub := Subset.rfl, a := a, b := b, c := c, X := fun _ ↦ (), Y := Y, Z := Z
    x := fun _ ↦ (), hit := fun _ _ ↦ rfl,
    xy := fun p hp q hq _ hh ↦ Prod.ext hh ((diag hp).symm.trans (hh.trans (diag hq))),
    xz := fun p hp q hq _ hh ↦ Prod.ext ((diag hp).trans (hh.trans (diag hq).symm)) hh,
    sidon := fun i k j l h1 h2 _ _ ↦ Or.inr ((diag h1).symm.trans (diag h2)) }

def Law.ofSites [DecidableEq U] (A : Finset I) (X : I→U) (hA : A.Nonempty) : Law U where
  S := A.image X
  w := fun t ↦ ((A.filter (fun i ↦ X i=t)).card:ℝ)/(A.card:ℝ)
  nn := fun _ _ ↦ by positivity
  total := by
    have hp : (A.card:ℝ)≠0 := by exact_mod_cast hA.card_pos.ne'
    rw [← sum_div,← Nat.cast_sum,← card_eq_sum_card_fiberwise (s := A) (t := A.image X) (f := X) (fun i hi ↦ mem_image_of_mem _ hi),div_self hp]

namespace Layout
variable [DecidableEq U] [DecidableEq V] (D : Layout W U V I J K E)
abbrev key (e : E) := (D.Y (D.b e),D.Z (D.c e))
abbrev parts := D.T.image D.key
abbrev cell (p : U×V) := D.T.filter fun e ↦ D.key e=p

private theorem coe_fraction {L H : Type*} [DecidableEq L] [DecidableEq H] (p : U×V) (a : E→L) (X : L→H) (t : H)
    (he : ∀ e∈D.cell p, X (a e)=t) :
    ((D.cell p).image a).card / ((D.M.image a).card:ℝ) ≤ ((D.M.image a).filter (fun i ↦ X i=t)).card / ((D.M.image a).card:ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _); exact_mod_cast card_le_card (show (D.cell p).image a ⊆ _ from by
    intro i hi; obtain ⟨e,he',rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ (D.sub (mem_filter.mp he').1), he e he'⟩)

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq W]
def frame (hM : D.M.Nonempty) : Frame W U V (U×V) where
  A := Law.ofSites (D.M.image D.a) D.X (hM.image _)
  B := Law.ofSites (D.M.image D.b) D.Y (hM.image _)
  C := Law.ofSites (D.M.image D.c) D.Z (hM.image _)
  S := D.parts; x := D.x; y := Prod.fst; z := Prod.snd
  ax := by rintro p hp; obtain ⟨e,he,rfl⟩ := mem_image.mp hp; rw [show D.x (D.key e)=_ from D.hit e he]; exact mem_image_of_mem _ (mem_image_of_mem _ (D.sub he))
  by_ := by rintro p hp; obtain ⟨e,he,rfl⟩ := mem_image.mp hp; exact mem_image_of_mem _ (mem_image_of_mem _ (D.sub he))
  cz := by rintro p hp; obtain ⟨e,he,rfl⟩ := mem_image.mp hp; exact mem_image_of_mem _ (mem_image_of_mem _ (D.sub he))
  xy := D.xy; xz := D.xz; yz := fun _ _ _ _ ↦ Prod.ext
  sidon := D.sidon.mono (fun i j h ↦ by obtain ⟨p,hp,rfl,rfl⟩ := h; exact hp)
  a := fun p ↦ ((D.cell p).image D.a).card / ((D.M.image D.a).card:ℝ)
  b := fun p ↦ ((D.cell p).image D.b).card / ((D.M.image D.b).card:ℝ)
  c := fun p ↦ ((D.cell p).image D.c).card / ((D.M.image D.c).card:ℝ)
  ba := fun p _ ↦ ⟨by positivity, D.coe_fraction p D.a D.X _ (fun e he ↦ (D.hit e (mem_filter.mp he).1).symm.trans (congrArg D.x (mem_filter.mp he).2))⟩
  bb := fun p _ ↦ ⟨by positivity, D.coe_fraction p D.b D.Y _ (fun _ he ↦ congrArg Prod.fst (mem_filter.mp he).2)⟩
  bc := fun p _ ↦ ⟨by positivity, D.coe_fraction p D.c D.Z _ (fun _ he ↦ congrArg Prod.snd (mem_filter.mp he).2)⟩

/-- Each child omits a definite fraction of at least one *actual* site roster. -/
def Balanced (η : ℝ) := ∀ p∈D.parts,
    (((D.cell p).image D.a).card:ℝ) ≤ (1-η)*(D.M.image D.a).card ∨
    (((D.cell p).image D.b).card:ℝ) ≤ (1-η)*(D.M.image D.b).card ∨
    (((D.cell p).image D.c).card:ℝ) ≤ (1-η)*(D.M.image D.c).card

abbrev size (H : Finset E) := weight H D.a D.b D.c

private theorem pos_card {A : Type*} [DecidableEq A] (S : Finset E) (a : E→A) (h : S.Nonempty) : 0<((S.image a).card:ℝ) := Nat.cast_pos.mpr (h.image a).card_pos

/-- Size-contraction with a numerical gap uniform across scales and label types. -/
theorem deficit {η : ℝ} (he : 0<η) (he' : η≤1) (hM : D.M.Nonempty) (h : D.Balanced η) :
    (∑ p∈D.parts, D.size (D.cell p)) ≤ (1-((η/24)^3)^2/12)*D.size D.M := by
  let G := D.frame hM
  have hA := pos_card D.M D.a hM; have hB := pos_card D.M D.b hM; have hC := pos_card D.M D.c hM
  have hpos : 0<D.size D.M := by unfold size weight geom; positivity
  have hg : ∀ p∈G.S, G.a p≤1-η ∨ G.b p≤1-η ∨ G.c p≤1-η := by
    intro p hp; rcases h p hp with H|H|H
    · exact Or.inl ((div_le_iff₀ hA).mpr H)
    · exact Or.inr (Or.inl ((div_le_iff₀ hB).mpr H))
    · exact Or.inr (Or.inr ((div_le_iff₀ hC).mpr H))
  have hw (p) : G.g p = D.size (D.cell p)/D.size D.M := by
    dsimp only [G,Frame.g,frame,size,weight,geom]
    rw [← Real.div_rpow (by positivity) (by positivity)]; congr 1; ring
  have Hz := G.deficit he he' hg
  change ∑ p∈D.parts,G.g p ≤ _ at Hz
  simp only [hw,← sum_div] at Hz
  exact (div_le_iff₀ hpos).mp Hz

private theorem count_keys (n : ℕ) (hB : (D.M.image D.b).card ≤ n) (hC : (D.M.image D.c).card ≤ n) :
    D.parts.card^2 ≤ 2*n^3 := by
  let S := (D.M.image D.b).image D.Y; let T := (D.M.image D.c).image D.Z
  have hs : D.parts ⊆ S×ˢT := by
    rintro p hp; obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ (D.sub he)),mem_image_of_mem _ (mem_image_of_mem _ (D.sub he))⟩
  have hS : S.card≤n := card_image_le.trans hB; have hT : T.card ≤ n := card_image_le.trans hC
  calc
    _ ≤ T.card*(S.card^2+S.card*T.card) := count_sq _ _ _ D.sidon hs
    _ ≤ n*(n^2+n*n) := by gcongr
    _ = _ := by ring

/-- The balanced near-extremal node contradiction in local density form. `ρ` bounds
only large children; `h` controls the total contribution of all small ones. There
is no quota on injectively tagged subrosters and no dependence on how many small
children exist. `M\T` consists of the discarded original marks. -/
theorem node (n h L : ℕ) (hn : 2*(h*L)^2 ≤ n) (hB : (D.M.image D.b).card≤n) (hC : (D.M.image D.c).card≤n)
    (hM : D.M.Nonempty) {η ρ : ℝ} (he : 0<η) (he' : η≤1) (hb : D.Balanced η) (hρ : 0≤ρ)
    (hm : ∀ p∈D.parts, L<(D.cell p).card → ((D.cell p).card:ℝ) ≤ ρ * D.size (D.cell p)) :
    (h:ℝ)*D.M.card ≤ h*((D.M \ D.T).card:ℝ) + n^2 + h*ρ*(1-((η/24)^3)^2/12)*D.size D.M := by
  classical
  have hsum : ∑ p∈D.parts, (D.cell p).card = D.T.card := (card_eq_sum_card_fiberwise (f := D.key) (fun e he ↦ mem_image_of_mem _ he)).symm
  have hst : (D.T.card:ℝ) ≤ D.parts.card*(L:ℝ) + ρ*(∑ p∈D.parts,D.size (D.cell p)) := by
    rw [← hsum,Nat.cast_sum]
    calc
      _ ≤ ∑ p∈D.parts, ((L:ℝ)+ρ*D.size (D.cell p)) := by
        apply sum_le_sum; intro p hp; by_cases hh : L<(D.cell p).card
        · linarith [hm p hp hh,Nat.cast_nonneg L (α := ℝ)]
        · have hle : ((D.cell p).card:ℝ) ≤ L := by exact_mod_cast Nat.le_of_not_gt hh
          exact hle.trans (le_add_of_nonneg_right (mul_nonneg hρ (geom_nn (by positivity) (by positivity) (by positivity))))
      _ = _ := by simp [sum_add_distrib,←mul_sum]
  have hk := D.count_keys n hB hC
  have hsmall : h*(D.parts.card*L)≤n^2 := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    calc
      _ = (h*L)^2*D.parts.card^2 := by ring
      _ ≤ (h*L)^2*(2*n^3) := Nat.mul_le_mul_left _ hk
      _ = (2*(h*L)^2)*n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ hn
      _ = _ := by ring
  have hsmall' : (h:ℝ)*(D.parts.card*L) ≤ (n:ℝ)^2 := by exact_mod_cast hsmall
  have hcard : ((D.M \ D.T).card:ℝ) + (D.T.card:ℝ) = (D.M.card:ℝ) := by exact_mod_cast card_sdiff_add_card_eq_card D.sub
  calc
    _ = (h:ℝ)*((D.M \ D.T).card:ℝ)+h*(D.T.card:ℝ) := by rw [←mul_add,hcard]
    _ ≤ (h:ℝ)*((D.M \ D.T).card:ℝ)+h*(D.parts.card*(L:ℝ) + ρ*((1-((η/24)^3)^2/12)*D.size D.M)) := by
      gcongr; exact hst.trans (by gcongr; exact D.deficit he he' hM hb)
    _ ≤ _ := by linarith
end Layout
end Erdos104.ParabolicCells
