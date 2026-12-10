import Submission.Proof.MinorExtractGeneric
import Submission.Proof.MinorExtractNorm
import Submission.Proof.MinorExtractCartesian
import Submission.Proof.MinorExtractCommon

/-! # Extract a `MixedMinor.Good` matrix on the original cells
Delete one sign-norm wall by a 32+96 product argument at the ordinary
configuration. Transfer two open tests written *in the actual coordinates*;
no specialized polynomial with chosen complex coefficients is lifted. -/
namespace MinorExtract
noncomputable section
open MixedMinor MvPolynomial Finset
open scoped Classical ComplexConjugate
variable {I E K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F]

def areaTurn {R : Type*} [CommRing R] (P A W : Pt R) : R :=
  (P.1-W.1)*(A.2-W.2) - (A.1-W.1)*(P.2-W.2)

omit [CharZero K] in
theorem gamma_actual {P A W : Pt K} (hp : distSq P W = 1) (ha : distSq A W = 1) :
    gamma (spokeTurn P A W) = areaTurn P A W := by
  have p := left_ne_zero_of_mul (hp.trans_ne one_ne_zero)
  have a := left_ne_zero_of_mul (ha.trans_ne one_ne_zero)
  simp only [areaTurn,((mul_eq_one_iff_inv_eq₀ p).mp hp).symm,((mul_eq_one_iff_inv_eq₀ a).mp ha).symm,
    gamma,spokeTurn,div_eq_mul_inv,mul_inv_rev,inv_inv]

private def input (l : I ⊕ E) : Pt (MvPolynomial (Slot I E) ℚ) := (X (l,0),X (l,1))

def dirTest {R : Type*} [CommRing R] (p : Pt R) (a w : Fin 4 → Pt R) :=
  triple (fun j => p.1-(a j).1) (fun j => p.2-(a j).2) (fun j => areaTurn p (a j) (w j)) 0 1 2

private theorem read_dir (p : I → Pt K) (s : E → Pt K) (i : I) (a : Fin 4 → I) (w : Fin 4 → E) :
    testAt (tuple p s) (dirTest (input (.inl i)) (fun j => input (.inl (a j))) (fun j => input (.inr (w j)))) =
    dirTest (p i) (p ∘ a) (s ∘ w) := by simp [dirTest,triple,bracket,areaTurn,input,testAt,tuple]

theorem generic_direction {lo : I → Pt K} {ls : E → Pt K} {up : I → Pt F} {us : E → Pt F}
    (gen : Generic (tuple lo ls) (tuple up us)) (i : I) (a : Fin 4 → I) (w : Fin 4 → E)
    (nd : dirTest (lo i) (lo ∘ a) (ls ∘ w) ≠ 0) : dirTest (up i) (up ∘ a) (us ∘ w) ≠ 0 := by
  rw [← read_dir] at nd ⊢; exact gen _ nd

theorem generic_chord {lo : I → Pt K} {ls : E → Pt K} {up : I → Pt F} {us : E → Pt F}
    (gen : Generic (tuple lo ls) (tuple up us)) (i j : I) (ne : distSq (lo i) (lo j) ≠ 0) : distSq (up i) (up j) ≠ 0 := by
  let P : MvPolynomial (Slot I E) ℚ := ((input (.inl i)).1-(input (.inl j)).1)*((input (.inl i)).2-(input (.inl j)).2)
  have h := gen P (by simpa [P,input,testAt,tuple,distSq] using ne); simpa [P,input,testAt,tuple,distSq] using h

/-- Numbered *actual* labelled rows, columns and sites; this object is not
just a rank certificate for an abstract turn array. -/
structure Cells (row col : E → I) (G : Finset E) where
  r : Index 96 → I
  a : Fin 4 → I
  rows_inj : Function.Injective r
  cols_inj : Function.Injective a
  e : Index 96 → Fin 4 → E
  mem : ∀ i j, e i j ∈ G
  re : ∀ i j, row (e i j) = r i
  ce : ∀ i j, col (e i j) = a j

variable {row col : E → I} {G : Finset E}

def Cells.turn (C : Cells row col G) (pin : I → Pt F) (site : E → Pt F) (i : Index 96) (j : Fin 4) :=
  spokeTurn (pin (C.r i)) (pin (C.a j)) (site (C.e i j))

theorem split_noniso {a b : ℂ} (ne : a ≠ b) : distSq (split a) (split b) ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr ((starRingEnd ℂ).injective.ne ne))

theorem split_unit {a h : ℂ} (bar : dist h a = 1) : distSq (split a) (split h) = 1 := by
  change (a-h)*(conj a-conj h) = 1; rw [← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [dist_comm,Complex.dist_eq] at bar; simp [bar]

/-- The only non-incidence assumption at the reading is `gen` (a joint
rational open-test condition, composable across two levels). The three-rank
test uses precisely the radial signs observed at each original incident site. -/
theorem witness {n D L : ℕ} (pos : I → ℂ) (key : E → ℂ) (pin : I → Pt F) (site : E → Pt F)
    (C : Common row col G (Carried pos 128) n D L 4) (lp : (16*D)^5 ≤ L)
    (acol : Set.InjOn pos ↑C.cols) (phys : ∀ e ∈ G, dist (key e) (pos (row e)) = 1 ∧ dist (key e) (pos (col e)) = 1)
    (bars : ∀ e ∈ G, distSq (pin (row e)) (site e) = 1 ∧ distSq (pin (col e)) (site e) = 1)
    (gen : Generic (tuple (split ∘ pos) (split ∘ key)) (tuple pin site)) :
    ∃ c : Cells row col G, Good (pin ∘ c.r) (pin ∘ c.a) (c.turn pin site) := by
  let ix := (C.cols.equivFinOfCardEq C.count).symm
  let a (j : Fin 4) : I := ix j
  have ai : Function.Injective a := Subtype.val_injective.comp ix.injective
  let lo := split ∘ pos; let ls := split ∘ key
  have sep (i j : Fin 4) (ne : i ≠ j) : distSq (lo (a i)) (lo (a j)) ≠ 0 :=
    split_noniso fun eq => ne (ai (acol (ix i).property (ix j).property eq))
  obtain ⟨W,nw,dw,safe⟩ := direction_wall (lo ∘ a) sep
  let S := C.rows.filter fun i => atPt (lo i) W ≠ 0
  have free := C.diffuse C.rows Subset.rfl (C.many.trans (Nat.mul_le_mul_right _ lp))
  have test (p : Plane ℂ) (dp : p.totalDegree ≤ 96) (h : ∀ i ∈ S, atPt (lo i) p = 0) : p = 0 := by
    apply (mul_eq_zero.mp (split_free free (W*p) ((totalDegree_mul ..).trans (Nat.add_le_add dw dp)) ?_)).resolve_left nw
    intro i hi; rw [map_mul]; by_cases zero : atPt (lo i) W = 0
    · exact mul_eq_zero_of_left zero _
    · exact mul_eq_zero_of_right _ (h i (mem_filter.mpr ⟨hi,zero⟩))
  obtain ⟨r,hr,ri,nd⟩ := basis_rows lo S 96 test
  choose e he re ce using fun i j => C.adj (r i) (mem_filter.mp (hr i)).1 (a j) (ix j).property
  let c : Cells row col G := ⟨r,a,ri,ai,e,he,re,ce⟩
  have lb (i j) : distSq (lo (r i)) (ls (e i j)) = 1 ∧ distSq (lo (a j)) (ls (e i j)) = 1 := by
    obtain ⟨p,q⟩ := phys _ (he i j); rw [re] at p; rw [ce] at q; exact ⟨split_unit p,split_unit q⟩
  have ub (i j) : distSq (pin (r i)) (site (e i j)) = 1 ∧ distSq (pin (a j)) (site (e i j)) = 1 := by
    simpa only [re,ce] using bars _ (he i j)
  refine ⟨c,good_of_witness (pin ∘ r) (pin ∘ a) (fun i j => site (e i j)) (fun i j => (ub i j).1)
    (fun i j => (ub i j).2) (fun i j ne => generic_chord gen _ _ (sep i j ne)) (generic_rank gen r nd) ?_⟩
  intro i
  let g (j : Fin 4) := gamma (spokeTurn (lo (r i)) (lo (a j)) (ls (e i j)))
  have hg (j) : g j ^ 2 = atPt (lo (r i)) (rad (lo (a j))) := by
    obtain ⟨nz,tr⟩ := trace_of_unit (lb i j).1 (lb i j).2
    simp only [rad,map_mul,map_sub,map_ofNat,atPt_dx,atPt_dy]
    change _ = distSq _ _ * (distSq _ _ - 4); rw [tr]; exact turn_square nz
  have good := safe (lo (r i)) g hg (mem_filter.mp (hr i)).2
  have converted : dirTest (lo (r i)) (lo ∘ a) (ls ∘ e i) ≠ 0 := by
    simpa only [g,Function.comp_apply,dirTest,gamma_actual (lb i _).1 (lb i _).2] using good
  simpa only [dirTest,Function.comp_apply,gamma_actual (ub i _).1 (ub i _).2] using generic_direction gen (r i) a (e i) converted

end
end MinorExtract
