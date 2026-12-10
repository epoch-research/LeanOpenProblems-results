import Submission.Winding

/-! # Ordered rows and their paired blocks

In each of two systems of rows, put consecutive entries into blocks of two,
allowing a final singleton. A common coloring gives the two entries of any
full block different colors, in both systems at once.
-/

namespace Erdos184.PathPacking
open Finset

variable {E V : Type*}

/-- The positions in row `v` are exactly `0, ..., size v - 1`. -/
structure Rows (home : E → V) where
  size : V → ℕ
  pos : E → ℕ
  bound : ∀ e, pos e < size (home e)
  ext_pos : ∀ {e f}, home e = home f → pos e = pos f → e = f
  fill : ∀ v i, i < size v → ∃ e, home e = v ∧ pos e = i

/-- Number the entries of each fiber in increasing key order. -/
theorem sorted_rows [Fintype E] {K : Type*} [LinearOrder K] (home : E → V)
    (key : E → K) (sep : ∀ {e f}, home e = home f → key e = key f → e = f) :
    ∃ R : Rows home, ∀ {e f}, home e = home f → R.pos e < R.pos f → key e < key f := by
  classical
  let F (v : V) := {e : E // home e = v}
  let (v : V) : LinearOrder (F v) := LinearOrder.lift' (fun e : F v ↦ key e.val)
    (fun x y h ↦ Subtype.ext (sep (x.property.trans y.property.symm) h))
  let size (v : V) := Fintype.card (F v)
  let en (v : V) : Fin (size v) ≃o F v := monoEquivOfFin (F v) rfl
  let ix (v : V) (e : E) (h : home e = v) := (en v).symm ⟨e, h⟩
  let pos (e : E) := (ix (home e) e rfl).val
  have idx {e v} (h : home e = v) : pos e = (ix v e h).val := by subst v; rfl
  refine ⟨⟨size, pos, fun e ↦ (ix _ e rfl).isLt, ?_, ?_⟩, ?_⟩
  · intro e f h heq
    have hh : ix (home f) e h = ix (home f) f rfl := Fin.ext ((idx h).symm.trans heq)
    exact congrArg Subtype.val ((en _).symm.injective hh)
  · intro v i hi
    let j : Fin (size v) := ⟨i,hi⟩
    let x := en v j
    refine ⟨x.val, x.property, (idx x.property).trans ?_⟩
    exact congrArg Fin.val ((en v).symm_apply_apply j)
  · intro e f h hlt
    change pos e < pos f at hlt
    have hh : ix (home f) e h < ix (home f) f rfl := by
      change (ix (home f) e h).val < pos f
      rwa [← idx h]
    exact (en _).symm.lt_iff_lt.mp hh

namespace Rows
variable {home : E → V}

/-- Index of a two-entry block (the final block may be a singleton). -/
def block (R : Rows home) (e : E) : ℕ := R.pos e / 2

/-- Within a row and block, color distinguishes entries. -/
def Proper (R : Rows home) (c : E → Bool) : Prop :=
  ∀ {e f}, home e = home f → R.block e = R.block f → c e = c f → e = f

/-- A full block contains either prescribed color. -/
theorem full_of_proper (R : Rows home) {c : E → Bool} (hc : R.Proper c)
    (v : V) (k : ℕ) (h : 2*k+1 < R.size v) (b : Bool) :
    ∃ e, home e = v ∧ R.block e = k ∧ c e = b := by
  obtain ⟨x, hx, ix⟩ := R.fill v (2*k) (by omega)
  obtain ⟨y, hy, iy⟩ := R.fill v (2*k+1) h
  have bx : R.block x = k := by unfold block; omega
  have by' : R.block y = k := by unfold block; omega
  by_cases cx : c x = b
  · exact ⟨x,hx,bx,cx⟩
  · refine ⟨y,hy,by',?_⟩
    by_contra cy
    have hxy := hc (hx.trans hy.symm) (bx.trans by'.symm)
      ((Bool.eq_not_of_ne cx).trans (Bool.eq_not_of_ne cy).symm)
    rw [hxy] at ix
    omega

private def swapPos (n i : ℕ) :=
  if i % 2 = 0 then (if i+1 < n then i+1 else i) else i-1

private theorem swapPos_lt {n i : ℕ} (h : i < n) : swapPos n i < n := by
  unfold swapPos; split_ifs <;> omega

private theorem swapPos_twice {n i : ℕ} (h : i < n) : swapPos n (swapPos n i) = i := by
  unfold swapPos; split_ifs <;> omega

private theorem swapPos_eq {n i j : ℕ} (hi : i < n) (hj : j < n) (h : i/2 = j/2) (hne : i ≠ j) :
    swapPos n i = j := by
  unfold swapPos; split_ifs <;> omega

private noncomputable def mate (R : Rows home) (e : E) : E :=
  (R.fill (home e) (swapPos (R.size (home e)) (R.pos e)) (swapPos_lt (R.bound e))).choose

private theorem mate_spec (R : Rows home) (e : E) :
    home (mate R e) = home e ∧ R.pos (mate R e) = swapPos (R.size (home e)) (R.pos e) :=
  (R.fill _ _ (swapPos_lt (R.bound e))).choose_spec

private theorem mate_twice (R : Rows home) (e : E) : mate R (mate R e) = e := by
  apply R.ext_pos ((mate_spec ..).1.trans (mate_spec ..).1)
  rw [(mate_spec ..).2, (mate_spec R e).1, (mate_spec R e).2, swapPos_twice (R.bound e)]

private theorem proper_of_mates (R : Rows home) (c : E → Bool)
    (hc : ∀ e, mate R e ≠ e → c (mate R e) ≠ c e) : R.Proper c := by
  intro e f hf hb heq
  by_contra hne
  have hpos : R.pos e ≠ R.pos f := fun h ↦ hne (R.ext_pos hf h)
  have hmate : mate R e = f := R.ext_pos ((mate_spec ..).1.trans hf)
    ((mate_spec ..).2.trans (swapPos_eq (R.bound e) (hf ▸ R.bound f) hb hpos))
  exact hc e (hmate ▸ Ne.symm hne) ((congrArg c hmate).trans heq.symm)

/-- In a second copy of the ground set we can complete an involution to a
fixed-point-free matching: precisely its fixed points cross between copies. -/
private theorem lift_mates (m : E → E) (hm : ∀ e, m (m e) = e) :
    ∃ p : Equiv.Perm (E × Bool), p*p = 1 ∧ (∀ z, p z ≠ z) ∧
      ∀ e, m e ≠ e → p (e,false) = (m e,false) := by
  classical
  let f (z : E × Bool) := if m z.1 = z.1 then (z.1,!z.2) else (m z.1,z.2)
  have ff : ∀ z, f (f z) = z := by
    rintro ⟨e,b⟩
    by_cases h : m e = e
    · simp [f,h]
    · have h' : e ≠ m e := Ne.symm h
      simp [f,h,h',hm]
  let p : Equiv.Perm (E × Bool) := ⟨f,f,ff,ff⟩
  refine ⟨p, Equiv.ext ff, ?_, fun e he ↦ ?_⟩
  · rintro ⟨e,b⟩
    change f (e,b) ≠ (e,b)
    by_cases h : m e = e <;> simp [f,h]
  · change f (e,false) = _
    simp [f,he]

/-- Two systems of rows have a single coloring proper on every block in both. -/
theorem color_two [Fintype E] {sites : Bool → E → V} (R : ∀ b, Rows (sites b)) :
    ∃ c : E → Bool, ∀ b, (R b).Proper c := by
  classical
  obtain ⟨s,ss,hs,hms⟩ := lift_mates (mate (R false)) (mate_twice _)
  obtain ⟨t,tt,ht,hmt⟩ := lift_mates (mate (R true)) (mate_twice _)
  obtain ⟨d,ds,dt⟩ := OrderedTransitions.bicolor_of_two_pairs s t ss tt hs ht
  let c (e : E) := decide (d (e,false))
  refine ⟨c, fun b ↦ proper_of_mates (R b) c (fun e he ↦ ?_)⟩
  cases b
  · have hh := ds (e,false)
    rw [hms _ he] at hh
    simp [c,hh]
  · have hh := dt (e,false)
    rw [hmt _ he] at hh
    simp [c,hh]

end Rows
end Erdos184.PathPacking

namespace Erdos184.PathPacking
open SimpleGraph

/-- The `false` site is the lower ranked endpoint and the `true` site the upper.
In either site's row, moving forward brings the other endpoint strictly inward. -/
structure Layout {V : Type*} (G : SimpleGraph V) where
  rank : V → ℕ
  site : Bool → G.edgeSet → V
  edge_eq : ∀ e, s(site false e, site true e) = e.val
  increasing : ∀ e, rank (site false e) < rank (site true e)
  rows : ∀ b, Rows (site b)
  low_sorted : ∀ {e f}, site false e = site false f → (rows false).pos e < (rows false).pos f →
    rank (site true f) < rank (site true e)
  high_sorted : ∀ {e f}, site true e = site true f → (rows true).pos e < (rows true).pos f →
    rank (site false e) < rank (site false f)

/-- Construct the two nested-interval orders. Simplicity of the graph says the
opposite endpoint is a distinguishing sort key in each row. -/
theorem layout_exists {V : Type*} [Fintype V] (G : SimpleGraph V) : Nonempty (Layout G) := by
  classical
  let r (v : V) := (Fintype.equivFin V v).val
  have hr : Function.Injective r := Fin.val_injective.comp (Fintype.equivFin V).injective
  let : LinearOrder V := LinearOrder.lift' r hr
  let lo (e : G.edgeSet) := e.val.inf
  let hi (e : G.edgeSet) := e.val.sup
  have edge_eq (e : G.edgeSet) : s(lo e,hi e) = e.val := Sym2.sortEquiv.symm_apply_apply _
  have increasing (e : G.edgeSet) : r (lo e) < r (hi e) := by
    have adj : G.Adj (lo e) (hi e) := by rw [← G.mem_edgeSet, edge_eq]; exact e.property
    exact (lt_of_le_of_ne e.val.inf_le_sup adj.ne : lo e < hi e)
  have sep {e f} (hl : lo e = lo f) (hh : hi e = hi f) : e = f :=
    Subtype.ext (Sym2.inf_eq_inf_and_sup_eq_sup.mp ⟨hl,hh⟩)
  obtain ⟨L, hL⟩ := sorted_rows lo (fun e ↦ OrderDual.toDual (r (hi e)))
    (fun hl hk ↦ sep hl (hr hk))
  obtain ⟨H, hH⟩ := sorted_rows hi (fun e ↦ r (lo e)) (fun hh hk ↦ sep (hr hk) hh)
  let site (b : Bool) := if b then hi else lo
  let rows : ∀ b, Rows (site b) := fun | false => L | true => H
  exact ⟨⟨r,site,edge_eq,increasing,rows,fun he hf ↦ hL he hf,fun he hf ↦ hH he hf⟩⟩

end Erdos184.PathPacking
