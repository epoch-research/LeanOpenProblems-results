import Submission.RawRedrawDefs
import Submission.RawWallGate
import Submission.F96LeafLaw
import Submission.CleanOrdinaryRedraw
import Submission.PhysicalCoarse

/-! # A uniform bound for every ordinary pinned redraw

The only external geometric estimates here are the unary slow-wall gate and the
terminal-packet gate.  Both are applied on honest old stars with their actual
centers.  The orientation of the real labels in each gate is (free,pinned,hidden).
-/
noncomputable section
namespace Erdos104.RawRedraw
open CircleRadChart TransverseCharts Coarse Finset MvPolynomial F96OrdinaryLeaf
open CleanOrdinaryRedraw PhysicalCoarse
open Classical in
attribute [local instance] propDecidable

private theorem genuine_wallStar {E : Type*} {S : Finset E} {a b c q : E → ℂ}
    (G : GenuineOn S a b c q) (e : E) (he : e ∈ S) : wallStar (b e) (a e) (c e) (q e) := by
  obtain ⟨ab, ac, bc⟩ := G.distinct e he
  obtain ⟨qa, qb, qc⟩ := G.bars e he
  exact ⟨⟨ab.symm, bc, ac⟩, (d2_eq_one_iff_dist _ _).mp qb, (d2_eq_one_iff_dist _ _).mp qa,
    (d2_eq_one_iff_dist _ _).mp qc⟩

/-- The low-degree cleanup uses exactly the same ordinary wall estimate, at one
fixed `r`. In particular, it needs neither an alternate assignment nor a second
estimate uniform over all possible redraws. -/
theorem fixedSix_of_wallGate {p : ℕ} (wall : WallGate p) : FixedSixLaw.{0} := by
  apply fixedSixLaw_of_supported
  intro t
  obtain ⟨r₀, h⟩ := wall t 6
  let r := max 1 r₀
  refine ⟨r^p, ?_⟩
  intro E es a b c q n hn ha hb hc G f hf hd hz
  exact (lt_of_not_ge (h r (le_max_right ..) es b a c q n hn hb ha hc G.inj (genuine_wallStar G)
    f hf (hd.trans (Nat.le_mul_of_pos_right 6 (zero_lt_one.trans_le (le_max_left ..)))) hz)).le

/-- Uniformly after choosing the denominator: apply the physical wall to the
actual sublist on the query, **not** to the entire ambient drawing. -/
theorem physicalWalls {p b₀ : ℕ} (wall : WallGate p) (hp : p ≤ b₀) (Jw : ℕ) :
    ∃ R₀ : ℕ, ∀ {E : Type} (es : Finset E) (a b c q : E → ℂ), GenuineOn es a b c q →
      PhysicalWall es a b c b₀ Jw R₀ := by
  obtain ⟨r₀,h⟩ := wall Jw 16
  refine ⟨max 1 r₀, ?_⟩
  intro E es a b c q G r hr k hk S sub ha hb hc f hf hd hz
  have pos : 1 ≤ r := (le_max_left ..).trans hr
  exact lt_of_not_ge (h r ((le_max_right ..).trans hr) S b a c q k
    ((Nat.pow_le_pow_right pos hp).trans hk) hb ha hc (G.inj.mono sub)
    (genuine_wallStar (G.mono sub)) f hf (hd.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))) hz)

/-- This uses a *single* cache for each dictionary. There is no need to transport a
chosen hit set through the type of a further subset. -/
theorem physicalLeaf_of_packet {E : Type*} {es : Finset E} {a b c : E → ℂ} {L d T k₀ : ℕ}
    (pack : PacketTest es b a c L d T k₀) : PhysicalLeaf es a b c (es.image a) L d T k₀ := by
  intro k hk X width
  obtain ⟨hit, _, bill, meet⟩ := pack id a (es.image a) (fun e he ↦ ⟨rfl, mem_image_of_mem a he⟩)
    k hk X width
  refine ⟨hit, bill, ?_⟩
  intro S sub W hb hc hw ha hd cover
  exact meet S sub W hw hb hc (fun e he ↦ ha (mem_image_of_mem a he)) hd cover

/-- The natural density denominator is fixed first. Every scale and cutoff below is
then selected before the finite configurations. Cleaning on `S` first lets us work
with the finite *type* of regular survivors throughout the subsequent global trim.
`4*(2*J)` is the physical denominator; only the tagged sheets incur the extra 256. -/
theorem raw_of_gates (bisect : E104Partition.Bisector) {p : ℕ} (wall : WallGate p)
    (terminal : LeafGate) : RawBound := by
  intro J _
  obtain ⟨m₆,six⟩ := fixedSix_of_wallGate wall (supportHat (2*J))
  obtain ⟨d, gates⟩ := terminal
  obtain ⟨N,T,k₀,leaves⟩ := gates (2*J)
  let b₀ := max 3 p
  let j := 4*(2*J)
  let L := Layout.lastWeight b₀ d (256*j) 2
  obtain ⟨R₀,walls⟩ := physicalWalls wall (le_max_right 3 p) (4*L^3)
  let cap := Layout.cutoff b₀ d (256*j) 2 T R₀ (k₀ L)
  refine ⟨max (max m₆ (sizeHat (2*J))) (max N (cap+1)), ?_⟩
  intro E es a b c q q' gB gC n hn ha hb hc G redraw hd
  have m₁ : max m₆ (sizeHat (2*J)) ≤ n := (le_max_left ..).trans hn
  have m₂ : max N (cap+1) ≤ n := (le_max_right ..).trans hn
  obtain ⟨H,sub,den,good⟩ := clean_dense ((le_max_right ..).trans m₁) hd ha hb hc G redraw
    (six es a b c q n ((le_max_left ..).trans m₁) ha hb hc G)
  let pull {X : Type} (f : E → X) : H → X := fun x ↦ f x.val
  have count (f : E → ℂ) (lim : (es.image f).card ≤ n) : (univ.image (pull f)).card ≤ n := by
    refine (card_le_card (t := es.image f) ?_).trans lim
    exact image_subset_iff.mpr fun e _ ↦ mem_image_of_mem f (sub e.property)
  have gen : GenuineOn univ (pull a) (pull b) (pull c) (pull q) := {
    inj := fun x _ y _ h ↦ Subtype.ext (G.inj (sub x.property) (sub y.property) h)
    distinct := fun e _ ↦ G.distinct e (sub e.property)
    bars := fun e _ ↦ G.bars e (sub e.property) }
  have gold (e : H) := good e e.property
  have den' : n^2 ≤ (2*J)*(univ : Finset H).card := by simpa only [card_univ, Fintype.card_coe] using den
  obtain ⟨S,hS,dense,packet⟩ := leaves univ (pull b) (pull a) (pull c) (pull q) n
    ((le_max_left ..).trans m₂) (count b hb) (count a ha) (count c hc) gen.inj (genuine_wallStar gen) den'
  have ct (f : E → ℂ) (lim : (es.image f).card ≤ n) : (S.image (pull f)).card ≤ n :=
    (card_le_card (image_subset_image hS)).trans (count f lim)
  have gen' := gen.mono hS
  have finalCap : n ≤ cap := regular_cap bisect S (pull a) (pull b) (pull c) (pull q) (pull q') gB gC
    b₀ d j 2 T R₀ (k₀ L) n (le_max_left ..) (fun e ↦ (gold e).1) (fun e ↦ (gold e).2.1)
    (fun e ↦ (gold e).2.2.1) (fun e ↦ (gold e).2.2.2) (ct a ha) (ct b hb) (ct c hc) dense
    gen'.pair (walls S _ _ _ _ gen') (physicalLeaf_of_packet (packet L))
  exact (Nat.not_succ_le_self cap) (((le_max_right ..).trans m₂).trans finalCap)

end Erdos104.RawRedraw
