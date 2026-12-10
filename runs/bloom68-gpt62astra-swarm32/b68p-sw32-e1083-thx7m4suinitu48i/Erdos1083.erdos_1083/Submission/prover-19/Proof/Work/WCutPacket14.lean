import Submission.Proof.Work.WCutTrace14
import Submission.Proof.Work.WCutPrice14
import Submission.Proof.Work.PolarForest32

/-! # Witness partition packets of actual parent-eligible polar edges

The uniform parameters of a packet are chosen before the parent, selected edge mask,
projection and witnesses. The cut uses the genuine finite polynomial ham-sandwich and
component trace theorems. A strict leaf is an actual `PolarForest32.StrictLeaf`: only
the parent mask and the two upper size bounds are imposed; no rescaled cap is claimed.
-/

noncomputable section
namespace Erdos1083.WitnessCut14.Forest

open Finset HamCut.Partition PolarForest32 PolarClaims5
open scoped Classical

/-- Input-independent constants for one rank and format of a witness-space cut. -/
structure Bounds where
  ratio : ℕ
  fan : ℕ
  degree : ℕ
  Rmin : ℕ
  deriving Inhabited

variable {a b z : ℕ} {F : Family a b} {i : F.ι}

/-- The selected occurrences on the native witness-space wall. -/
def zeroMask (E : Finset (F.Pair i)) (p : F.Pair i → Point z) (g : Poly z) : Finset (F.Pair i) :=
  E.filter fun e ↦ MvPolynomial.eval (p e) g = 0

/-- The whole remaining bill after deleting the two heavy-shore tails. There is exactly
one native wall polynomial common to all the retained leaves. -/
structure Packet (F : Family a b) {i : F.ι} (E : Finset (F.Pair i)) (p : F.Pair i → Point z)
    (ε η : ℝ) (B : Bounds) where
  g : Poly z
  nz : g ≠ 0
  deg : g.totalDegree ≤ B.degree
  ns : ℕ
  bound : ns ≤ B.fan
  strict : Fin ns → StrictLeaf F B.ratio i
  strict_sub : ∀ k, (strict k).E ⊆ E
  cover : (3/4:ℝ)*E.card ≤ ((zeroMask E p g).card:ℝ) + ∑ k, ((strict k).E.card:ℝ)
  pack : (∑ k, price a b (strict k).r ε) ≤ η * price a b (F.R i) ε

private theorem sum_numbered {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    ∑ j : Fin s.card, f (s.equivFin.symm j) = ∑ x ∈ s, f x := by
  rw [← s.sum_attach f]
  exact s.equivFin.symm.sum_comp (fun x : s ↦ f x)

/-- Upper ratio for a padded radius, used for the *nonrecursive* strict-leaf bill. -/
theorem radius_le {T M : ℕ} (hT : 0 < T) (hM : 1 ≤ M) (R : ℕ) : R ≤ T * padded M R T := by
  have hdiv := Nat.div_add_mod R T
  have hmod := Nat.mod_lt R hT
  calc R ≤ T*(R/T+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
       _ ≤ T*padded M R T := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hM)

private def leaf {H k r M : ℕ} {E : Finset (F.Pair i)} {p : F.Pair i → Point z}
    (c : WitnessCut14.Cut E p Prod.fst Prod.snd a b H k r) (hel : E ⊆ F.flags i)
    (h1 : 1 ≤ r) (hh : 2*r ≤ F.R i) (hr : F.R i ≤ M*r) (s : c.good) : StrictLeaf F M i where
  r := r
  r_one := h1
  half := hh
  comparable := hr
  Xc := shore E p c.F Prod.fst s
  Yc := shore E p c.F Prod.snd s
  X_sub := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (F.flags_sub i (hel (mem_filter.mp he).1))).1
  Y_sub := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact (mem_product.mp (F.flags_sub i (hel (mem_filter.mp he).1))).2
  X_size := c.left_le s s.property
  Y_size := c.right_le s s.property
  E := part E p c.F s
  eligible := (filter_subset ..).trans hel
  ends := by
    intro e he
    exact mem_product.mpr ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩

/-- Lower active rank is handled separately from `Packet`, since positive-dimensional
supports of the same dimension can have different numbers of remaining active charts. -/
def Available (a b z jx jy Dx Dy : ℕ) (ε η : ℝ) (B : Bounds) : Prop :=
  ∀ (F : Family a b) (i : F.ι), B.Rmin ≤ F.R i → ∀ (E : Finset (F.Pair i))
    (p : F.Pair i → Point z), E ⊆ F.flags i →
    (∀ u ∈ E.image Prod.fst, Trace.WallDep ((E.filter fun e ↦ e.1 = u).image p) jx Dx) →
    (∀ v ∈ E.image Prod.snd, Trace.WallDep ((E.filter fun e ↦ e.2 = v).image p) jy Dy) →
    Nonempty (Packet F E p ε η B)

/-- Construct the before-input packet producer from the two integral trace thresholds.
Empty endpoint lists and coincident chosen positions require no special hypotheses. -/
theorem available {jx jy : ℕ} (Dx Dy : ℕ) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (hx : jx*(a+b-1) ≤ z*((a+b-1)-a)) (hy : jy*(a+b-1) ≤ z*((a+b-1)-b))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ B : Bounds, Available a b z jx jy Dx Dy ε η B := by
  let H := a+b-1
  obtain ⟨Cx,hCx⟩ := exists_tracePower z jx Dx
  obtain ⟨Cy,hCy⟩ := exists_tracePower z jy Dy
  let M := 1+8*(Cx*(2*z^2+1)^jx)+8*(Cy*(2*z^2+1)^jy)
  have hM : 1 ≤ M := by dsimp [M]; omega
  obtain ⟨k,hk⟩ := refinement z M H hz hM hε hη
  let T := 2^(z*k)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨⟨T,T^H,2*z^2*2^(H*k),T⟩,?_⟩
  intro F i hR E p he hdx hdy
  change T ≤ F.R i at hR
  let r := padded M (F.R i) T
  obtain ⟨h1,hh,hsh⟩ := hk (F.R i) hR
  let X := E.image Prod.fst
  let Y := E.image Prod.snd
  have hX : X ⊆ F.X i := by
    rintro _ hu; obtain ⟨e,he',rfl⟩ := mem_image.mp hu
    exact (mem_product.mp (F.flags_sub i (he he'))).1
  have hY : Y ⊆ F.Y i := by
    rintro _ hv; obtain ⟨e,he',rfl⟩ := mem_image.mp hv
    exact (mem_product.mp (F.flags_sub i (he he'))).2
  obtain ⟨c⟩ := cut_at hz ha hb (by dsimp [H]; omega : a ≤ H) (by dsimp [H]; omega : b ≤ H)
    hx hy hM (by dsimp [M]; omega) (by dsimp [M]; omega) k (F.R i) X Y E p Prod.fst Prod.snd
    ((card_le_card hX).trans (F.X_size i)) ((card_le_card hY).trans (F.Y_size i))
    (fun _ he' ↦ mem_image_of_mem _ he') (fun _ he' ↦ mem_image_of_mem _ he')
    (fun u hu ↦ hCx _ (hdx u hu)) (fun v hv ↦ hCy _ (hdy v hv))
  let L := leaf c he h1 hh (radius_le hT hM (F.R i))
  refine ⟨⟨∏ j, c.F j, c.poly_ne_zero, c.degree_le, c.good.card, c.fanout,
    (fun k ↦ L (c.good.equivFin.symm k)), (fun _ ↦ filter_subset ..), ?_, ?_⟩⟩
  · change (3/4:ℝ) * E.card ≤ (wall E p c.F).card +
      ∑ k : Fin c.good.card, ((part E p c.F (c.good.equivFin.symm k)).card:ℝ)
    rw [sum_numbered c.good (fun s ↦ ((part E p c.F s).card:ℝ))]
    have hm : 3*(E.card:ℝ) ≤ 4*(((wall E p c.F).card:ℝ)+∑ s ∈ c.good, ((part E p c.F s).card:ℝ)) := by
      exact_mod_cast c.mass
    linarith only [hm]
  · change (∑ _ : Fin c.good.card, price a b r ε) ≤ η*price a b (F.R i) ε
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    have ht : (c.good.card : ℝ) ≤ (T:ℝ)^H := by exact_mod_cast c.fanout
    have hn : 0 ≤ (T:ℝ)^H * price a b r ε := by unfold price; positivity
    change 2*(T:ℝ)^H*price a b r ε ≤ η*price a b (F.R i) ε at hsh
    calc
      (c.good.card:ℝ)*price a b r ε ≤ (T:ℝ)^H * price a b r ε :=
        mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (Nat.cast_nonneg r) _)
      _ ≤ _ := by linarith only [hsh,hn]

end Erdos1083.WitnessCut14.Forest
