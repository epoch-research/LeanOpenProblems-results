import Submission.L.Cover

/-! A central family of lines for normalization. The offsets in the family
are measured as distances to the origin, not vertical intercepts. -/
noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

abbrev disk (b m : ℝ) := b^2 ≤ 1+m^2
abbrev footX (b m : ℝ) := -(m*b)/(1+m^2)

def center (z : Lens Y C F) (i : ℕ) := (z.atI i).L.filter fun l =>
  disk ((z.atI i).b l) ((z.atI i).m l) ∧ (z.atI i).home l ∈ Y.A (parent i)

abbrev central (l : Line z) := ∀ᶠ i in z.U, l.seq i ∈ center z i

def star (w : View a) (l : V) (x r : ℝ) :=
  w.E.filter fun e => v e l.1 = l ∧ |(w.pt e).1 - x| < r

lemma mem_center {i : ℕ} {l : V} : l ∈ center z i ↔ l ∈ (z.atI i).L ∧
    disk ((z.atI i).b l) ((z.atI i).m l) ∧ (z.atI i).home l ∈ Y.A (parent i) := Finset.mem_filter

lemma mem_star {w : View a} {l : V} {x r : ℝ} {e : Edge} : e ∈ star w l x r ↔
    e ∈ w.E ∧ v e l.1 = l ∧ |(w.pt e).1 - x| < r := Finset.mem_filter

lemma central.active {l : Line z} (hl : central l) : l.Active :=
  hl.mono fun _ hi => (mem_center.mp hi).2.2
lemma central.disk {l : Line z} (hl : central l) : disk l.b l.m :=
  le_of_tendsto_of_tendsto (l.intercept.pow 2) ((l.slope.pow 2).const_add 1)
    (hl.mono fun _ hi => (mem_center.mp hi).2.1)

lemma bd_disk {b m : ℝ} (h : disk b m) (hm : |m| ≤ a.K) : |b| ≤ a.K+1 := by
  have hk := a.hk
  apply le_of_sq_le_sq _ (by linarith : 0 ≤ a.K+1)
  rw [sq_abs]
  have hb := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hb
  exact h.trans (by linarith [sq_nonneg a.K])

lemma centers (z : Lens Y C F) (i : ℕ) : center z i ⊆ (z.atI i).zone (a.K+1) := by
  intro l hl
  obtain ⟨hm,hd,_⟩ := mem_center.mp hl
  exact View.mem_zone.mpr ⟨hm,bd_disk hd (View.bnd hm)⟩

end Erdos104.B

namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

-- A marked point of the picture with three regular rows.
noncomputable section
structure Trio (z : Lens Y C F) where
  e : ℕ → Edge
  mem : ∀ᶠ i in z.U, e i ∈ (z.atI i).E
  loc : Bd z.time (fun i => (z.atI i).pt (e i))
  lines : R → Line z
  matchV : ∀ᶠ i in z.U, ∀ j, v (e i) j = (lines j).seq i

abbrev Trio.pt (t : Trio z) := limU z.time (fun i => (z.atI i).pt (t.e i))

def Along (t : Trio z) (l : Line z) : Prop := ∀ᶠ i in z.U, v (t.e i) l.role = l.seq i

end
end Erdos104.B
