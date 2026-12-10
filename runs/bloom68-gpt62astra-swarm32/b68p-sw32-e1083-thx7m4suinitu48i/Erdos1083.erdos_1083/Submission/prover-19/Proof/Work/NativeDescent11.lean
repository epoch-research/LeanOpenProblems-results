import Submission.Proof.NativeScreen29
import Submission.Proof.Work.NativeRoute11

/-! # The two literal native low walls descend at the original split parent -/
noncomputable section
namespace Erdos1083.NativeDescent11
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 SceneCover29
open NativeScreen29 NativeRaw11 PositiveScreenFold11 Safe26 Finset
open scoped Classical

variable {d e f L δ θ D F : ℕ} {i : SplitInput RealCanon d e f L}
variable {X Y : Finset (Space i.A.V)} {I J : Type*}
    {S : Set (SplitEndpoint32.Pt (width d (e+δ)))} {V : Set (SplitEndpoint32.Pt (width d (f+θ)))}
    {T : Charts i X Y δ θ} {E : Finset (Space i.A.V × Space i.A.V)}
    {R : Cover (RingHom.id ℝ) S I} {B : Cover (RingHom.id ℝ) V J}
    {C : Scene T E R B D F} {ij : I × J} (c : NativeScreen29.Cell C ij)
variable {r fmt N : ℕ} {ε : ℝ} {H : SourceMask (splitFamily RealCanon d e f L)}

/-- Occupied regular patches have exactly the free ranks used by the screen. -/
theorem ranks (hr : RealRank.dim S + RealRank.dim V ≤ r) : c.red.h + c.blue.h ≤ r := by
  rw [← c.red.dim_U, ← c.blue.dim_U]
  exact (Nat.add_le_add (NativeRaw11.dim_mono (R.sub _ c.slots.1)) (NativeRaw11.dim_mono (B.sub _ c.slots.2))).trans hr

/-- One slot suffices even though the wall need not be clean or regular. Its
next atlas will be selected afresh on precisely these raw supports. -/
def red (hr : RealRank.dim S + RealRank.dim V ≤ r) (hm : max (max (D+1) (F+1)) N ≤ fmt)
    (g : Poly c.red.h) (hne : g ≠ 0) (hd : g.totalDegree ≤ N) :
    Exit (Prior (NativeRaw11.Mask d e f L) H r) ε i fmt 1 0 (wallMask c.mask.low Prod.fst c.red.loc g).card := by
  classical
  let A := wallMask c.mask.low Prod.fst c.red.loc g
  have sub : A ⊆ c.mask.E := fun _ hz => (c.mask.mem_low.mp (mem_filter.mp hz).1).1
  apply lowerExit (sub.trans c.eligible)
  intro ha
  have sites : ∀ z ∈ A, T.rx z.1 ∈ c.red.wall g ∧ T.by' z.2 ∈ c.blue.U := by
    intro z hz
    have h := c.incident z (c.mask_subset (sub hz))
    exact ⟨⟨h.1.1, (mem_filter.mp hz).2⟩, h.2.1⟩
  have hw := c.red.wall_dim hne ⟨_, (sites ha.choose ha.choose_spec).1⟩
  refine ⟨RealRank.dim (c.red.wall g) + RealRank.dim c.blue.U, ?_, ?_⟩
  · rw [c.blue.dim_U]; exact (Nat.add_lt_add_right hw _).trans_le (ranks c hr)
  · exact ⟨⟨X,Y,δ,θ,C.hδ,C.hθ,T,c.red.wall g,c.blue.U,
         fun _ hx => c.red_subRoot hx.1,c.blue_subRoot,
         fmt_mono (c.red.wall_format c.formats.1 g hd) (by omega), fmt_mono c.formats.2 (by omega),
         sub.trans c.ends,sites,le_rfl⟩⟩

def blue (hr : RealRank.dim S + RealRank.dim V ≤ r) (hm : max (max (D+1) (F+1)) N ≤ fmt)
    (g : Poly c.blue.h) (hne : g ≠ 0) (hd : g.totalDegree ≤ N) :
    Exit (Prior (NativeRaw11.Mask d e f L) H r) ε i fmt 1 0 (wallMask c.mask.low Prod.snd c.blue.loc g).card := by
  classical
  let A := wallMask c.mask.low Prod.snd c.blue.loc g
  have sub : A ⊆ c.mask.E := fun _ hz => (c.mask.mem_low.mp (mem_filter.mp hz).1).1
  apply lowerExit (sub.trans c.eligible)
  intro ha
  have sites : ∀ z ∈ A, T.rx z.1 ∈ c.red.U ∧ T.by' z.2 ∈ c.blue.wall g := by
    intro z hz
    have h := c.incident z (c.mask_subset (sub hz))
    exact ⟨h.1.1, ⟨h.2.1, (mem_filter.mp hz).2⟩⟩
  have hw := c.blue.wall_dim hne ⟨_, (sites ha.choose ha.choose_spec).2⟩
  refine ⟨RealRank.dim c.red.U + RealRank.dim (c.blue.wall g), ?_, ?_⟩
  · rw [c.red.dim_U]; exact (Nat.add_lt_add_left hw _).trans_le (ranks c hr)
  · exact ⟨⟨X,Y,δ,θ,C.hδ,C.hθ,T,c.red.U,c.blue.wall g,
         c.red_subRoot,fun _ hy => c.blue_subRoot hy.1,
         fmt_mono c.formats.1 (by omega), fmt_mono (c.blue.wall_format c.formats.2 g hd) (by omega),
         sub.trans c.ends,sites,le_rfl⟩⟩

end Erdos1083.NativeDescent11
