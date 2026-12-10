import Submission.LinkFamily
import Submission.LinkScale
import Submission.LinkTransport
/-! An abundant bounded-window bank in an almost regular graph forces a
simultaneous routing of any coherent pattern with the given extremal bound. -/
namespace TurEx
open SimpleGraph

/-- Pin both ends of the bank, keep a clean bipartite link, and apply the
extremal bound on the two small neighborhoods rather than on the whole host. -/
theorem bank_routes (P : Pat) (h K B : ℕ) (hK : 0<K) (hB : 0<B) (x : ℝ)
    (hx : 0≤x) (hx' : x<1) (hc : P.Coherent) (hu : P.Upper x) : ∃ C : ℝ, 0<C ∧
    ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
    Degrees G d K → C*(Fintype.card W : ℝ)^(1/((h:ℝ)+2-x)) < (d:ℝ) →
    ∀ A : Finset (Word W (h+3)), (∀ p ∈ A, p.ok G) → Fintype.card W * d^(h+3) ≤ B*A.card →
    (∀ j, 0<j → j≤h+1 → BoundedSeg A j B) → Nonempty (Routing P h G) := by
  obtain ⟨U,hU,hupper⟩ := hu
  have hL : 0 < Link.loss h B := by dsimp [Link.loss,Link.thinCost]; positivity
  obtain ⟨C,hC,hscale⟩ := Link.threshold h K _ hK hL x U hx hx' hU
  refine ⟨C,hC,?_⟩
  intro W _ _ G _ d hdeg hd A hok hsize hb
  classical
  have hn : 0 < Fintype.card W := Fintype.card_pos
  have hd' : 0 < (d:ℝ) := lt_of_le_of_lt (by positivity) hd
  have hdNat : 0 < d := by exact_mod_cast hd'
  obtain ⟨z,w,c,T,hpaths,hpins,hpaint,hsep,hcount⟩ := Link.extract G d A hok hsize hb
  have hne : T.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hdNat _).trans_le hcount))
  obtain ⟨Q,⟨r⟩,hV,hE⟩ := Link.family_pattern hne hpaths hpins hpaint hsep hdeg
  have hstrict := hscale (Fintype.card W) d (Fintype.card Q.V) T.card hn hV hcount hd
  apply Link.transport hc _ r
  apply hupper Q.V (Link.graph Q)
  apply hstrict.trans_le
  rw [←hE]
  exact_mod_cast Link.edge_bound Q

end TurEx
