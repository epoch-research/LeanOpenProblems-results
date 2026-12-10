import Submission.BndEval
import Submission.Grid

/-! Enclosures for all sites in the cyclic grid. The intermediate boxes (`rptTab`,
`factTab`) break the calculation into a DAG, so the bounds for a block and its radicals
are checked once, independently of how many sites use the block. All final comparisons
are integer inequalities; the last lemma rescales them to the published grid. -/

namespace E97Cert.Bnd

private theorem rptCheck : ∀ j < 8, (rptTab j).includes (cRpt j) = true := by decide +kernel
private theorem factorCheck : ∀ k < 8, ∀ a < 9, (factTab k a).includes (cFactor k a) = true := by decide +kernel

private abbrev Label := ℕ × ℕ × ℕ

private def legal (p : Label) : Bool := decide (p.1 < 8 ∧ p.2.1 < 8 ∧ p.2.2 < 9)
private def siteBox (o : ℕ) (p : Label) : Rect :=
  (cRot o).mul ((rptTab p.1).mul (factTab p.2.1 p.2.2))

private theorem fits_site (o : ℕ) (p : Label) (h : legal p = true) :
    (siteBox o p).fits (site o p.1 p.2.1 p.2.2) := by
  obtain ⟨hj,hk,ha⟩ := of_decide_eq_true (p := p.1 < 8 ∧ p.2.1 < 8 ∧ p.2.2 < 9) h
  have r : (rptTab p.1).fits (rpt p.1) :=
    Rect.fits_includes (a := cRpt p.1) (rptCheck p.1 hj) (fits_rpt p.1)
  have f : (factTab p.2.1 p.2.2).fits (factor p.2.1 p.2.2) :=
    Rect.fits_includes (a := cFactor p.2.1 p.2.2) (factorCheck p.2.1 hk p.2.2 ha) (fits_factor p.2.1 p.2.2)
  exact Rect.fits_mul (fits_rot o) (Rect.fits_mul r f)

private theorem at_all {α : Type} [Inhabited α] (a : Array α) (p : α → Bool) (i : ℕ)
    (h : i < a.size) (hp : a.toList.all p = true) : p a[i]! = true := by
  rw [getElem!_pos a i h]
  exact List.all_eq_true.mp hp _ (Array.getElem_mem_toList h)

private theorem codeSize : code.size = 224 := by decide +kernel
private theorem gridSize : grid.size = 672 := by decide +kernel
private theorem allLegal : code.toList.all legal = true := by decide +kernel

private theorem fits_vertex (n : ℕ) : (siteBox ((n/224)%3) (label n)).fits (vertex n) :=
  fits_site _ (label n) (at_all code legal _ (codeSize.symm ▸ Nat.mod_lt n (by decide)) allLegal)

/-- Number of interval units per unit of `grid`. -/
def unit : ℤ := 2^384

def close (b : Box) (k : ℤ) : Bool :=
  b.ok && decide ((k-2)*unit ≤ b.lo ∧ b.hi ≤ (k+2)*unit)

private theorem close_bound {b : Box} {x : ℝ} {k : ℤ} (hc : close b k = true) (hx : b.fits x) :
    |(scale:ℝ)*x - (k:ℝ)| ≤ 2 := by
  simp only [close, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨l,h⟩ := hx hc.1
  have L : ((k:ℝ)-2)*(unit:ℝ) ≤ (b.lo:ℝ) := by exact_mod_cast hc.2.1
  have H : (b.hi:ℝ) ≤ ((k:ℝ)+2)*(unit:ℝ) := by exact_mod_cast hc.2.2
  have eq : (scale:ℝ)*x*(unit:ℝ) = (den:ℝ)*x := by
    have hh : scale * unit = den := by decide +kernel
    calc
      _ = ((scale * unit : ℤ) : ℝ)*x := by push_cast; ring
      _ = _ := by rw [hh]
  have hu : (0:ℝ) < (unit:ℝ) := by exact_mod_cast (show (0:ℤ) < unit by decide +kernel)
  have l' := (mul_le_mul_iff_left₀ hu).mp ((L.trans l).trans_eq eq.symm)
  have h' := (mul_le_mul_iff_left₀ hu).mp (eq.le.trans (h.trans H))
  exact abs_le.mpr ⟨by linarith only [l'], by linarith only [h']⟩

private def entry (o : ℕ) (p : Label) (g : ℤ × ℤ) : Bool :=
  let b := siteBox o p
  close b.re g.1 && close b.im g.2

-- A linear traversal of both tables, with no repeated reductions of array lookups.
private def sweep {α β : Type} (a : Array α) (b : Array β) (off : ℕ) (f : α → β → Bool) : Bool :=
  (a.toList.zip (b.toList.drop off)).all (fun (x,y) => f x y)

private theorem sweep_at {α β : Type} [Inhabited α] [Inhabited β] (a : Array α) (b : Array β)
    (off i : ℕ) (f : α → β → Bool) (ha : i < a.size) (hb : off+i < b.size)
    (hs : sweep a b off f = true) : f a[i]! b[off+i]! = true := by
  have h : i < (a.toList.zip (b.toList.drop off)).length := by
    simp only [List.length_zip, List.length_drop, Array.length_toList]; omega
  have hmem := List.getElem_mem h
  unfold sweep at hs
  have hw := List.all_eq_true.mp hs _ hmem
  simpa only [List.getElem_zip, List.getElem_drop, Array.getElem_toList,
    getElem!_pos a i ha, getElem!_pos b (off+i) hb] using hw

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
private theorem sweeps : ∀ o < 3, sweep code grid (224*o) (entry o) = true := by decide +kernel

private theorem gridCheck (n : ℕ) (hn : n < 672) :
    entry ((n/224)%3) (label n) grid[n]! = true := by
  have ho : n/224 < 3 := by omega
  have hc : n%224 < code.size := codeSize.symm ▸ Nat.mod_lt n (by decide)
  have e : 224*(n/224) + n%224 = n := Nat.div_add_mod n 224
  have hg : 224*(n/224) + n%224 < grid.size := by rw [e, gridSize]; exact hn
  have h := sweep_at code grid _ (n%224) (entry (n/224)) hc hg (sweeps _ ho)
  rw [e] at h
  rw [Nat.mod_eq_of_lt ho]; exact h

private theorem of_entry (o : ℕ) (p : Label) (g : ℤ × ℤ) (z : ℂ) (h : entry o p g = true)
    (hz : (siteBox o p).fits z) : |(scale:ℝ)*z.re - (g.1:ℝ)| ≤ 2 ∧ |(scale:ℝ)*z.im - (g.2:ℝ)| ≤ 2 :=
  ⟨close_bound (Bool.and_eq_true_iff.mp h).1 hz.1, close_bound (Bool.and_eq_true_iff.mp h).2 hz.2⟩

end E97Cert.Bnd

namespace E97Cert
open Bnd

/-- Each coordinate of every site is within two units of its published grid value. -/
theorem gridBound (n : Nat) (hn : n < 672) :
    |(scale : ℝ) * (vertex n).re - (gx n : ℝ)| ≤ 2 ∧
    |(scale : ℝ) * (vertex n).im - (gy n : ℝ)| ≤ 2 :=
  Bnd.of_entry _ (label n) grid[n]! (vertex n) (Bnd.gridCheck n hn) (Bnd.fits_vertex n)

end E97Cert
