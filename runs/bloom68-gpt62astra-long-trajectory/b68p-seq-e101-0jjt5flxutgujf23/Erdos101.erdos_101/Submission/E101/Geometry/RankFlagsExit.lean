import Submission.E101.Geometry.RankFlagsTravel

/-!
# Paying before leaving a half-open rank top

Go toward full count in a one-sided bank. Among outside times on this
segment minimize the number of strictly preceding flags. All times up to
*each charged flag* must still be inside: even an excursion and re-entry
between consecutive vertices would contradict minimality. This avoids an
assumption that a first outside time exists for weak counts.
-/

namespace E101
noncomputable section
open Finset RankBill
open scoped Classical

namespace RankFlags

/-- Unit address buffered on all four sides of `H`. Upper endpoints of `H`
are exclusive for the bill; distance `L` suffices even on an upper edge. -/
structure Deep (H : Rect) (L : ℕ) (p : ℕ × ℕ) : Prop where
  xl : H.xLo + L ≤ p.1
  xh : p.1 + L ≤ H.xHi
  yl : H.yLo + L ≤ p.2
  yh : p.2 + L ≤ H.yHi

theorem Deep.le_dist {H : Rect} {L : ℕ} {p q : ℕ × ℕ} (h : Deep H L p) (out : q ∉ H.cells) :
    L ≤ max (Nat.dist p.1 q.1) (Nat.dist p.2 q.2) := by
  obtain ⟨a,b,c,d⟩ := h
  rw [Rect.mem_cells] at out
  simp only [Nat.dist,le_max_iff]; omega

/-- Every vertex of `Q` (in particular every unit address) has margin `L`. -/
structure Margin (Q H : Rect) (L : ℕ) : Prop where
  xl : H.xLo + L ≤ Q.xLo
  xh : Q.xHi + L ≤ H.xHi
  yl : H.yLo + L ≤ Q.yLo
  yh : Q.yHi + L ≤ H.yHi

theorem Margin.deep {Q H : Rect} {L : ℕ} (h : Margin Q H L) {p : ℕ × ℕ} (hp : p ∈ Q.vertices) :
    Deep H L p := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨⟨x,y⟩,z,t⟩ := Rect.mem_vertices.mp hp
  constructor <;> omega

/-- The `(1,1)` quarter in the four-by-four array of a top. -/
theorem margin_quarter (x y L : ℕ) :
    Margin (Rect.square (x+L) (y+L) L) (Rect.square x y (4*L)) L := by
  constructor <;> dsimp only [Rect.square] <;> omega

end RankFlags

namespace FourDiagram
open RankFlags

variable {W R : Type*} [Fintype W] {D : FourDiagram W R}
variable {n m : ℕ} {aLo aHi bLo bHi : ℝ} {A : WireBank n aLo aHi} {B : WireBank m bLo bHi}

/-- Starting from `s`, if we have reached a flag strictly before `t`, every
cut at or on the way to that flag has a strictly smaller preceding bill. -/
private theorem before_ssubset {w : W} {s t u : ℝ} {f : W × (ℝ × ℝ)}
    (hf : f ∈ D.flagsBefore w s t) (hu : u ∈ Set.uIcc s f.2.1) :
    D.flagsBefore w s u ⊂ D.flagsBefore w s t := by
  obtain ⟨hft,hnt⟩ := mem_filter.mp hf
  have hseg := (mem_filter.mp hft).2.2
  have miss : t ∉ Set.uIcc s f.2.1 := fun ht => hnt (Set.eq_of_mem_uIcc_of_mem_uIcc' hseg ht)
  have sub : D.flagsBefore w s u ⊆ D.flagsBefore w s t := by
    intro g hg
    obtain ⟨hv,hw,hg'⟩ := mem_filter.mp (mem_filter.mp hg).1
    have h := Set.uIcc_subset_uIcc_left hu hg'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hw,Set.uIcc_subset_uIcc_left hseg h⟩,fun he => miss (he ▸ h)⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨f,hf,fun hg =>
    (mem_filter.mp hg).2 (Set.eq_of_mem_uIcc_of_mem_uIcc' hu (mem_filter.mp (mem_filter.mp hg).1).2.2).symm⟩

private theorem prefix_to_failure (D : FourDiagram W R) (w : W) (good : ℝ → Prop) (s e : ℝ) (bad : ¬good e) :
    ∃ t ∈ Set.uIcc s e, ¬good t ∧ ∀ f ∈ D.flagsBefore w s t, ∀ u ∈ Set.uIcc s f.2.1, good u := by
  let outside := {u ∈ Set.uIcc s e | ¬good u}
  obtain ⟨t,⟨ht,ho⟩,hmin⟩ := (measure fun u => (D.flagsBefore w s u).card).wf.has_min outside
    ⟨e,Set.right_mem_uIcc,bad⟩
  refine ⟨t,ht,ho,?_⟩
  intro f hf u hu
  by_contra h
  have hseg := (mem_filter.mp (mem_filter.mp hf).1).2.2
  exact hmin u ⟨Set.uIcc_subset_uIcc_left ht (Set.uIcc_subset_uIcc_left hseg hu),h⟩
    (card_lt_card (before_ssubset hf hu))

/-- A real path certificate for **one named wire** starting at a physical
vertex. All flags counted in `[s,t)` (or `(t,s]`) are before any exit, not
just later returns to `H`. We only need the two *last knots* outside the
half-open top; in particular a top interior to the actual rank domain works. -/
theorem exists_paid_prefix (I : A.InDiagram D) (J : B.InDiagram D) {w : W} {z : ℝ × ℝ}
    {o : ℕ × ℕ} {H : Rect} {L : ℕ} (seed : (w,z) ∈ D.vertexFlags)
    (deep : Deep H L (o + A.knotAddress B z))
    (extent : H.xHi ≤ o.1+n ∧ H.yHi ≤ o.2+m) (side : A.OneSided (D.vel w) ∨ B.OneSided (D.vel w)) :
    let addr (u : ℝ) := o + A.knotAddress B (D.wirePoint w u)
    ∃ t : ℝ, addr t ∉ H.cells ∧ L ≤ 8*(D.flagsBefore w z.1 t).card ∧
      ∀ f ∈ D.flagsBefore w z.1 t, ∀ u ∈ Set.uIcc z.1 f.2.1, addr u ∈ H.cells := by
  intro addr
  have reaches : ∃ e : ℝ, addr e ∉ H.cells := by
    rcases side with ha | hb
    · obtain ⟨e,he⟩ := ha.exists_full_knot
      refine ⟨e,fun hin => ?_⟩
      have h := (Rect.mem_cells.mp hin).1.2
      change o.1 + (A.upperKnot _).val < H.xHi at h
      rw [he] at h; exact h.not_ge extent.1
    · obtain ⟨e,he⟩ := hb.exists_full_knot
      refine ⟨e,fun hin => ?_⟩
      have h := (Rect.mem_cells.mp hin).2.2
      change o.2 + (B.upperKnot _).val < H.yHi at h
      rw [he] at h; exact h.not_ge extent.2
  obtain ⟨e,he⟩ := reaches
  obtain ⟨t,_,out,inside⟩ := prefix_to_failure D w (fun u => addr u ∈ H.cells) z.1 e he
  refine ⟨t,out,?_,inside⟩
  have hstart := (D.mem_vertexFlags.mp seed).1
  have hdeep : Deep H L (addr z.1) := by simpa only [addr,hstart] using deep
  have far := hdeep.le_dist out
  by_cases heq : z.1 = t
  · simp [heq,Nat.dist] at far
    omega
  · have drift := address_travel I J o w z.1 t
    have cost : L ≤ 4*(D.flagsAlong w z.1 t).card := far.trans drift
    have start : (w,z) ∈ D.flagsBefore w z.1 t :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨seed,rfl,Set.left_mem_uIcc⟩,heq⟩
    have pos := card_pos.mpr ⟨_,start⟩
    have len := D.card_flagsAlong_le w z.1 t
    omega

/-- Per-wire top bill, packaged without the time parameter. -/
theorem wireFlagsIn_pay (I : A.InDiagram D) (J : B.InDiagram D) {w : W} {z : ℝ × ℝ}
    {o : ℕ × ℕ} {H : Rect} {L : ℕ} (seed : (w,z) ∈ D.vertexFlags)
    (deep : Deep H L (o + A.knotAddress B z))
    (extent : H.xHi ≤ o.1+n ∧ H.yHi ≤ o.2+m) (side : A.OneSided (D.vel w) ∨ B.OneSided (D.vel w)) :
    L ≤ 8*(D.wireFlagsIn A B o H w).card := by
  obtain ⟨t,_,paid,inside⟩ := exists_paid_prefix I J seed deep extent side
  apply paid.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro ⟨v,p⟩ hf
  obtain ⟨flag,rfl,_⟩ := mem_filter.mp (mem_filter.mp hf).1
  have hp := inside _ hf _ Set.right_mem_uIcc
  change o + A.knotAddress B (D.wirePoint v p.1) ∈ H.cells at hp
  rw [(D.mem_vertexFlags.mp flag).1] at hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨flag,hp⟩,rfl⟩

end FourDiagram
end
end E101
