import Submission.FixedQuota
import Submission.ScalarScoreLaw
import Submission.CartesianMarks

/-! # Ordinary physical quotas on a varying fixed-median family -/

namespace Erdos104.FixedQuota
open Finset FixedSpokes PolarScores StaticGerms
universe u g i a b c τ

/-- A snapshot on the actual marks, in the original slot order. Its coordinates
need not equal the field-valued coordinates of `P`. For complex coordinates
use `snap.placed` on the final `RealMark.Cartesian` witness. -/
def Row.Physical {F I A B C : Type*} (P : Row F I A B C) (M : Finset I) : Prop :=
  ∃ (q : I → Pt ℝ) (pa : A → Pt ℝ) (pb : B → Pt ℝ) (pc : C → Pt ℝ),
    RealMark.Cartesian M P.a P.b P.c q pa pb pc

theorem Row.Physical.mono {F I A B C : Type*} {P : Row F I A B C} {M S : Finset I}
    (p : P.Physical S) (h : M ⊆ S) : P.Physical M := by
  obtain ⟨q, pa, pb, pc, snap⟩ := p
  exact ⟨q, pa, pb, pc, snap.mono h⟩

variable {ι : Type τ} (r : ι → Fiber.{u,g,i,a,b,c})

/-- Only true incidences and active label images of each source row are placed. -/
def Placements : Prop := ∀ t, (r t).P.Physical (r t).P.E

/-- The scalar law uses just CA and BA; the tagged law needs neither cap. -/
def TerminalPhysical (k : ℕ) : Prop := Placements r ∧ ∀ t,
  Cap (r t).P.E (r t).P.c (r t).P.a k ∧ Cap (r t).P.E (r t).P.b (r t).P.a k

theorem TerminalPhysical.on_mask {k : ℕ} (ph : TerminalPhysical r k) (t : ι)
    {M : Finset (r t).I} (h : M ⊆ (r t).P.E) : (r t).P.Physical M ∧
    Cap M (r t).P.c (r t).P.a k ∧ Cap M (r t).P.b (r t).P.a k :=
  ⟨(ph.1 t).mono h, FixedScores.cap_restrict (ph.2 t).1 h, FixedScores.cap_restrict (ph.2 t).2 h⟩

open Classical in
/-- The same three injections and sum-zero equation as `PreparedAlternative.Tags`,
in A,B,C order; this terminal module does not import the prepared alternatives. -/
def Tagged (t : ι) (M : Finset (r t).I) : Prop :=
  ∃ (u : (r t).A → Additive (r t).Γˣ) (v : (r t).B → Additive (r t).Γˣ)
    (w : (r t).C → Additive (r t).Γˣ),
    Set.InjOn u (M.image (r t).P.a) ∧ Set.InjOn v (M.image (r t).P.b) ∧
    Set.InjOn w (M.image (r t).P.c) ∧ ∀ e ∈ M, u ((r t).P.a e) + v ((r t).P.b e) + w ((r t).P.c e) = 0

/-- The scalar cutoff precedes the row, its residue field, its chart and the mask. -/
theorem scalar_law (static : RationalQuota.Static ℝ) [∀ t, CharZero (Residue (r t).v)]
    {k : ℕ} (ph : TerminalPhysical r k) (T : ℕ) : Law r (fun t => (r t).P.Scalar (r t).v T) := by
  intro s
  obtain ⟨N, H⟩ := ScalarScoreLaw.sparse_of_injOn.{0,i,u,b,c,a} ℝ static T k s
  refine ⟨N, ?_⟩
  intro t M hM n hn hw ⟨level, roster⟩
  obtain ⟨⟨q, pa, pb, pc, snap⟩, ca, ba⟩ := TerminalPhysical.on_mask r ph t hM
  have p := snap.rot
  exact (H n hn M (r t).P.b (r t).P.c (r t).P.a q pb pc pa level hw
    p.qinj p.ainj p.binj p.cinj p.colors p.units ba ca roster).le

/-- The cutoff also precedes the ordered group. Only the two outer tag
injections are needed by the ordinary bound; `Tagged` retains all three. -/
theorem tagged_law (static : RationalQuota.Static ℝ) (ph : Placements r) : Law r (Tagged r) := by
  classical
  intro s
  obtain ⟨N, H⟩ := RealMark.ordered_cartesian.{g,i,a,b,c} static s
  refine ⟨N, ?_⟩
  intro t M hM n hn hw ⟨u, v, w, hu, _, hW, eq⟩
  obtain ⟨q, pa, pb, pc, snap⟩ := ph t
  exact (H (Additive (r t).Γˣ) n hn (r t).P.E (r t).P.a (r t).P.b (r t).P.c
    q pa pb pc snap M hM (by simpa only [Row.w, width, max_assoc, max_left_comm, max_comm] using hw)
    u v w hu hW eq).le

end Erdos104.FixedQuota
