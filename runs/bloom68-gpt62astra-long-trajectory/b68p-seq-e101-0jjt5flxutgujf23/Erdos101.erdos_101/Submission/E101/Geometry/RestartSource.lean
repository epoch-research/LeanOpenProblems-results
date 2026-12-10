import Submission.E101.Geometry.Port
import Submission.E101.Geometry.RankFlagsSource
import Submission.E101.Geometry.RankLocal

/-! # The finite rank table of a ported drawing

Knot 0 is at board address 0 in both coordinates. A bank of `a` distinct
physical labels has **last knot `a-1`**, including when `a = 1`.
No velocity restriction is imposed on unused names in the input diagram.
-/
namespace E101.Restart
noncomputable section
open Finset RankBill RankLocal
open scoped Classical

-- Bundle the two name types without equating their universe levels.
set_option linter.checkUnivs false in
/-- A member of the input family. Only the selected rows need be finite. -/
structure Source.{u,v} (gap δ : ℝ) where
  W : Type u
  R : Type v
  [finiteW : Fintype W]
  D : FourDiagram W R
  rows : Finset R
  ports : Ports D rows gap
  dense : δ * (Fintype.card W : ℝ)^2 ≤ rows.card

attribute [instance] Source.finiteW

abbrev Source.numW {gap δ} (S : Source gap δ) := Fintype.card S.W

variable {W R : Type*} [Fintype W] {D : FourDiagram W R} {A : Finset R} {gap δ : ℝ}

private def names (D : FourDiagram W R) (A : Finset R) (i : Fin 4) := A.image (fun r => D.slot r i)

/-- Enumerate the *distinct* witnesses in this role, not the rows and not
rank curves at a chosen time. -/
private def enumNames (hA : A.Nonempty) (i : Fin 4) :
    Fin ((names D A i).card - 1 + 1) ≃ (names D A i) := by
  have hp : 0 < (names D A i).card := (hA.image _).card_pos
  exact (Finset.equivFinOfCardEq (by omega)).symm

private def bank (P : Ports D A gap) (hA : A.Nonempty) (i : Fin 4) :
    WireBank ((names D A i).card - 1) (P.lo i) (P.hi i) where
  slope j := D.vel (enumNames hA i j).val
  offset j := D.off (enumNames hA i j).val
  slope_mem j := by
    obtain ⟨r, hr, he⟩ := mem_image.mp (enumNames (D := D) hA i j).property
    rw [← he]; exact P.hits r hr i

private def realized (P : Ports D A gap) (hA : A.Nonempty) (i : Fin 4) : (bank P hA i).InDiagram D where
  label := (enumNames hA i).toEmbedding.trans (Function.Embedding.subtype _)
  vel_eq _ := rfl
  off_eq _ := rfl

private theorem bank_hits (P : Ports D A gap) (hA : A.Nonempty) (i : Fin 4) (r : R) (hr : r ∈ A) :
    (bank P hA i).Hits (D.pos r) := by
  let w : names D A i := ⟨D.slot r i, mem_image_of_mem _ hr⟩
  refine ⟨(enumNames hA i).symm w, ?_⟩
  simp only [WireBank.height, bank, Equiv.apply_symm_apply, w, add_comm (D.off _)]
  exact D.on_wire r i

/-- The realization maps and the hit certificates refer to the same banks. -/
structure Table (D : FourDiagram W R) (A : Finset R) (gap : ℝ) where
  G : Chart
  origin : G.o = 0
  left : G.A.InDiagram D
  right : G.B.InDiagram D
  middle : G.C.InDiagram D
  hits : ∀ r ∈ A, G.A.Hits (D.pos r) ∧ G.B.Hits (D.pos r) ∧ G.C.Hits (D.pos r)
  speed : Speeds G 1 gap

def tableOfPorts (P : Ports D A gap) (hg : 0 < gap) (hA : A.Nonempty) : Table D A gap := by
  have ac := P.gaps 0 1 (by decide)
  have cb := P.gaps 1 2 (by decide)
  have bound i : max |P.lo i| |P.hi i| ≤ 1 := by
    obtain ⟨lo, ord, hi⟩ := P.bounds i
    exact max_le (abs_le.mpr ⟨lo, ord.trans hi⟩) (abs_le.mpr ⟨lo.trans ord, hi⟩)
  let G : Chart := { A := bank P hA 0, B := bank P hA 2, C := bank P hA 1,
                     ac := by linarith, cb := by linarith, o := 0 }
  exact ⟨G, rfl, realized P hA 0, realized P hA 2, realized P hA 1,
    fun r hr => ⟨bank_hits P hA 0 r hr, bank_hits P hA 2 r hr, bank_hits P hA 1 r hr⟩,
    ⟨le_rfl, hg, bound 0, bound 1, bound 2, by change gap ≤ P.lo 1 - P.hi 0; linarith,
      by change gap ≤ P.lo 2 - P.hi 1; linarith⟩⟩

/-- The last knots of the three closed rank intervals count exactly the
specified roles (in chart order slow, fast, middle), with no dummy labels. -/
theorem tableOfPorts_sizes (P : Ports D A gap) (hg : 0 < gap) (hA : A.Nonempty) :
    let G := (tableOfPorts P hg hA).G
    G.n+1 = (A.image fun r => D.slot r 0).card ∧ G.m+1 = (A.image fun r => D.slot r 2).card ∧
      G.k+1 = (A.image fun r => D.slot r 1).card := by
  have count (i : Fin 4) : (names D A i).card - 1 + 1 = (names D A i).card := by
    have : 0 < (names D A i).card := (hA.image _).card_pos
    omega
  exact ⟨count 0, count 2, count 1⟩

/-- Choose thresholds using only the density in **original wire arity**. -/
def lower (δ : ℝ) := (δ / 16) / 4
def cap (δ : ℝ) := max 1 (2*3 / lower δ)

def height (n : ℕ) := Nat.clog 2 (n+2)

theorem square_cells (n : ℕ) : (Rect.square 0 0 (paddedSide n)).cells = Jensen.squareBoard (height n) := by
  simp [Rect.square, Rect.cells, Jensen.squareBoard, height, paddedSide, Nat.Ico_zero_eq_range]

theorem board_card (N : ℕ) : (Jensen.squareBoard N).card = (2^N)^2 := by simp [Jensen.squareBoard, sq]

theorem board_nonempty (N : ℕ) : (Jensen.squareBoard N).Nonempty := by
  rw [← card_pos, board_card]; positivity

namespace Table
variable (T : Table D A gap)

def sites := T.G.A.paddedSites T.G.B T.G.o (A.image D.pos)
def tariff (p : RankLocal.Addr) : ℝ := D.rankTariff T.G.A T.G.B T.G.ab T.G.C T.G.o p

theorem cert (p) (hp : p ∈ T.sites) : T.G.Site p := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb,hc⟩ := T.hits r hr
  exact ⟨_,ha,hb,hc,rfl⟩

/-- Bits do not replicate beyond the last closed knot. -/
theorem site_extent {p} (hp : p ∈ T.sites) : p.1 ≤ T.G.n ∧ p.2 ≤ T.G.m := by
  obtain ⟨z, _, rfl⟩ := mem_image.mp hp
  rw [T.origin, zero_add]
  exact ⟨Nat.le_of_lt_succ (T.G.A.upperKnot z).isLt,
    Nat.le_of_lt_succ (T.G.B.upperKnot z).isLt⟩

private theorem size_le {n : ℕ} {lo hi : ℝ} {B : WireBank n lo hi} (I : B.InDiagram D) :
    n+1 ≤ Fintype.card W := by simpa using Fintype.card_le_of_embedding I.label

theorem sites_subset : T.sites ⊆ Jensen.squareBoard (height (Fintype.card W)) := by
  rw [← square_cells]
  apply WireBank.paddedSites_subset
  all_goals rw [T.origin]; have := (paddedSide_bounds (Fintype.card W)).1
  · have := size_le T.left; change 0 + T.G.n < _; omega
  · have := size_le T.right; change 0 + T.G.m < _; omega

theorem card_sites : T.sites.card = A.card := by
  rw [sites, WireBank.card_paddedSites _ _ T.G.ab, card_image_of_injective _ D.pos_inj]
  intro z hz
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
  exact ⟨(T.hits r hr).1, (T.hits r hr).2.1⟩

theorem bit_mass : ∑ p ∈ Jensen.squareBoard (height (Fintype.card W)), siteBit T.sites p = (A.card : ℝ) := by
  rw [← T.card_sites]; simp only [siteBit, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr T.sites_subset]

theorem rank_le (p) : (bill T.G.count p : ℝ) ≤ T.tariff p :=
  Nat.cast_le.mpr (Nat.le_add_right ..)

theorem flag_le (p) : (D.flagBill T.G.A T.G.B T.G.o p : ℝ) ≤ T.tariff p :=
  Nat.cast_le.mpr (Nat.le_add_left ..)

theorem tariff_mass : ∑ p ∈ Jensen.squareBoard (height (Fintype.card W)), T.tariff p ≤
    3 * (paddedSide (Fintype.card W) : ℝ)^2 := by
  let n := Fintype.card W
  let P := paddedSide n
  have hn : n ≤ P := (Nat.le_add_right n 2).trans (paddedSide_bounds n).1
  have hc := (size_le T.middle).trans hn
  have bound := D.mass_rankTariff_le T.G.A T.G.B T.G.ab T.G.C T.G.ac.le T.G.cb.le T.G.o P
  have h : (Rect.square 0 0 P).mass (D.rankTariff T.G.A T.G.B T.G.ab T.G.C T.G.o) ≤ 3*P^2 := calc
    _ ≤ _ := bound
    _ ≤ 2*P*P + P*P := Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul hn ((Nat.sub_le ..).trans hn))
    _ = _ := by ring
  rw [← square_cells]
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  push_cast only [Rect.cast_mass, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hc
  exact hc

/-- Jensen input on the entire square, not assumptions on any of its parts. -/
theorem bounds (hδ : 0 < δ) (hn : 2 ≤ Fintype.card W) (dense : δ * (Fintype.card W : ℝ)^2 ≤ A.card) :
    Jensen.Bounds (Jensen.squareBoard (height (Fintype.card W))) (siteBit T.sites) T.tariff (lower δ) (cap δ) := by
  let n := Fintype.card W
  let B := Jensen.squareBoard (height n)
  let P := paddedSide n
  have hcard : (B.card : ℝ) = (P:ℝ)^2 := by exact_mod_cast board_card (height n)
  have pos : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (board_nonempty _).card_pos
  have small : P ≤ 4*n := by have := (paddedSide_bounds n).2; change 2 ≤ n at hn; dsimp [P]; omega
  have sqle : (P:ℝ)^2 ≤ (4*(n:ℝ))^2 := by
    apply pow_le_pow_left₀ (by positivity); exact_mod_cast small
  apply Jensen.Bounds.of_means (W := 3) (δ := δ/16) (by positivity)
  · intro x _; simp only [siteBit]; split <;> norm_num
  · intro x _; simp only [siteBit]; split <;> norm_num
  · intro x _; exact Nat.cast_nonneg _
  · change δ/16 ≤ (∑ p ∈ B, siteBit T.sites p) / B.card
    rw [le_div_iff₀ pos, hcard, T.bit_mass]
    calc
      _ ≤ δ/16 * (4*(n:ℝ))^2 := mul_le_mul_of_nonneg_left sqle (by positivity)
      _ = δ * (n:ℝ)^2 := by ring
      _ ≤ _ := dense
  · change (∑ p ∈ B, T.tariff p) / B.card ≤ 3
    rw [div_le_iff₀ pos, hcard]; exact T.tariff_mass

end Table
end
end E101.Restart
