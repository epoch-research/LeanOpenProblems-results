import Submission.Proof.LinePack125Triples

/-! # Executable rational line cover for a finite weak list

Process the actual fitted graph once. Keep a point precisely when none of the
lines already spanned covers it; diagonal pairs stand for horizontal lines.
Thus singleton and empty fit sets need no exceptional convention in the API.
-/

namespace Erdos970.Research.LinePack125
open Finset

structure Line where
  slope : ℚ
  beta : ℚ
  deriving DecidableEq, Repr

def Line.On (L : Line) (a : ℕ → ℤ) (p : ℕ) : Prop := (a p : ℚ) = L.beta + L.slope * p

instance (L : Line) (a : ℕ → ℤ) (p : ℕ) : Decidable (L.On a p) := inferInstanceAs (Decidable (_ = _))

/-- With `x = y`, division by zero in `ℚ` gives slope zero, as intended. -/
def join (a : ℕ → ℤ) (x y : ℕ) : Line :=
  let v := ((a y : ℚ) - a x) / ((y : ℚ) - x)
  ⟨v, (a x : ℚ) - v * x⟩

theorem join_left (a : ℕ → ℤ) (x y : ℕ) : (join a x y).On a x := by simp [join, Line.On]

theorem on_join_iff {a : ℕ → ℤ} {x y z : ℕ} (hxy : x ≠ y) :
    (join a x y).On a z ↔ det a x y z = 0 := by
  have hn : (y : ℚ) - x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy.symm)
  have he : det a x y z = 0 ↔ ((y : ℚ) - x) * ((a z : ℚ) - a x) -
      ((z : ℚ) - x) * ((a y : ℚ) - a x) = 0 := by unfold det; norm_cast
  rw [he]; dsimp [join, Line.On]
  field_simp [hn]; constructor <;> intro h <;> linear_combination h

private def lines (a : ℕ → ℤ) (U : Finset ℕ) : Finset Line :=
  (U ×ˢ U).image fun xy => join a xy.1 xy.2

private theorem join_mem {a : ℕ → ℤ} {U : Finset ℕ} {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) :
    join a x y ∈ lines a U := mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩

private theorem lines_mono {a : ℕ → ℤ} {U V : Finset ℕ} (h : U ⊆ V) : lines a U ⊆ lines a V :=
  image_subset_image (product_subset_product h h)

private def Covered (a : ℕ → ℤ) (U : Finset ℕ) (p : ℕ) : Prop := ∃ L ∈ lines a U, L.On a p

private instance (a : ℕ → ℤ) (U : Finset ℕ) (p : ℕ) : Decidable (Covered a U p) :=
  inferInstanceAs (Decidable (∃ L ∈ lines a U, L.On a p))

private theorem arc_insert {a : ℕ → ℤ} {U : Finset ℕ} {p : ℕ} (h : Arc a U)
    (skip : ¬Covered a U p) : Arc a (insert p U) := by
  have fresh {x y} (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) : det a x y p ≠ 0 :=
    fun e => skip ⟨_, join_mem hx hy, (on_join_iff hne).mpr e⟩
  intro x hx y hy z hz hxy hxz hyz
  rcases mem_insert.mp hx with rfl | hxU
  · have hy := mem_of_mem_insert_of_ne hy hxy.symm
    have hz := mem_of_mem_insert_of_ne hz hxz.symm
    intro e; apply fresh hy hz hyz; unfold det at *; linear_combination e
  rcases mem_insert.mp hy with rfl | hyU
  · have hz := mem_of_mem_insert_of_ne hz hyz.symm
    intro e; apply fresh hxU hz hxz; unfold det at *; linear_combination -e
  rcases mem_insert.mp hz with rfl | hzU
  · exact fresh hxU hyU hxy
  · exact h x hxU y hyU z hzU hxy hxz hyz

private def greedy (a : ℕ → ℤ) : List ℕ → Finset ℕ
  | [] => ∅
  | p :: ps => let U := greedy a ps; if Covered a U p then U else insert p U

private theorem greedy_spec (a : ℕ → ℤ) (ps : List ℕ) :
    greedy a ps ⊆ ps.toFinset ∧ Arc a (greedy a ps) ∧ ∀ p ∈ ps, Covered a (greedy a ps) p := by
  induction ps with
  | nil => simp [greedy, Arc]
  | cons p ps ih =>
    obtain ⟨hs, ha, hc⟩ := ih
    rw [greedy]
    split_ifs with h
    · refine ⟨?_, ha, ?_⟩
      · simpa only [List.toFinset_cons] using hs.trans (subset_insert p ps.toFinset)
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact hc _ hx
    · refine ⟨by simpa only [List.toFinset_cons] using insert_subset_insert p hs, arc_insert ha h, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, join_mem (mem_insert_self ..) (mem_insert_self ..), join_left a x x⟩
      · obtain ⟨L, hL, he⟩ := hc _ hx
        exact ⟨L, lines_mono (subset_insert ..) hL, he⟩

/-- An executable cover (no noncomputable maximal-subfamily choice). -/
def lineCover (X : OwnerBox) (B : Bank) (g : Glyph) (M : Menu) (ρ : ℚ) : Finset Line :=
  lines X.a (greedy X.a ((X.H.filter (Fits B g M ρ)).sort (· ≤ ·)))

def lineBudget (S : ℕ) (ρ : ℚ) : ℕ := ⌊4 * (S : ℚ) / ρ⌋₊ ^ 2

/-- Inputs shared across a catalogue; the normalized collision bound is
computed from the *numerical* window and the size of the integer box. -/
structure Packing (X : OwnerBox) (B : Bank) (S : ℕ) (ρ : ℚ) (Y : ℕ) (W : ℚ) : Prop where
  width_pos : 0 < S
  fit_pos : 0 < ρ
  window : Window B Y W
  gap : 8 * (S : ℚ)^2 * collisionCap X Y W < ρ^3

theorem lineCover_spec {X : OwnerBox} {B : Bank} {g : Glyph} {M : Menu} {b : (q : ℕ) → ZMod q}
    {S Y : ℕ} {ρ W : ℚ} (h : Packing X B S ρ Y W) (hw : Width B M S) (hc : Compatible X B g b M) :
    (lineCover X B g M ρ).card ≤ lineBudget S ρ ∧
      ∀ p ∈ X.H, Fits B g M ρ p → ∃ L ∈ lineCover X B g M ρ, L.On X.a p := by
  let A := X.H.filter (Fits B g M ρ)
  let ps := A.sort (· ≤ ·)
  let U := greedy X.a ps
  obtain ⟨hsub, ha, hcover⟩ := greedy_spec X.a ps
  have hs : U ⊆ A := by simpa [ps] using hsub
  have hH {p} (hp : p ∈ U) : p ∈ X.H := (mem_filter.mp (hs hp)).1
  have hQ : B.Q.Nonempty := by
    by_contra! he; have := B.total; simp [he] at this
  obtain ⟨q, hq⟩ := hQ
  have hW := (B.nonneg _ hq).trans (h.window.cap _ hq)
  have hn := weak_list_bound h.width_pos h.fit_pos hw (fun p hp => (mem_filter.mp (hs hp)).2)
    (fun x hx y hy z hz hxy hxz hyz => common_mass_le hc (hH hx) (hH hy) (hH hz)
      (ha x hx y hy z hz hxy hxz hyz) h.window) (by unfold collisionCap; positivity) h.gap
  refine ⟨?_, ?_⟩
  · change (lines X.a U).card ≤ _
    calc
      _ ≤ (U ×ˢ U).card := card_image_le
      _ = U.card^2 := by simp [sq]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_floor hn.le) 2
  · intro p hp hf
    apply hcover
    exact (mem_sort (· ≤ ·)).mpr (mem_filter.mpr ⟨hp, hf⟩)

end Erdos970.Research.LinePack125
