import Submission.Erdos713.UseClean
import Submission.Erdos713.RouteEstimates
import Submission.Erdos713.CompleteScales
import Submission.Erdos713.GraphRecordsLite

/-! # Sampling private paths from an almost-regular rich support graph -/
namespace Erdos713.BoolNet
open E713 Fine RunKernel PPath Filter SimpleGraph
open scoped Classical BigOperators
noncomputable section

lemma samples_from_graph (F : Pattern) (k : ℕ) (hk : 5 ≤ k) : PathSamples F k := by
  intro a β ha hβ
  obtain ⟨t₀,ht₀,hs⟩ := mean_at_scales.{0,0} k ha hβ
  filter_upwards [eventually_ge_atTop t₀] with t ht
  intro s
  let q := certLen F k t
  let K := 4*s+1
  obtain ⟨η,hη,hθs⟩ := hs t ht s K q
  refine ⟨η,hη,?_⟩
  intro θ hθ hθη
  let J := limJ s θ
  obtain ⟨N,_,hord⟩ := hθs θ hθ hθη J
  refine ⟨N,?_⟩
  intro V W _ _ _ ι D G inc hN Δ C hΔ hC lo hf hw hx dmax dmin cap links
  let h := limH θ Δ
  let near := nearSupport ι G h
  let recs := makeRecords ι D G q links
  let raw := wfun D K Δ recs.pin near k
  have sub : D ≤ G.comap ι := inc
  have mean := hord V W (cleanLaw V W) ι D G sub hN Δ lo hf le_rfl hw hx dmax dmin recs.pin recs.width recs.localize
  have eqM : A D Δ = Wedge.adjM D Δ := by ext x y; rfl
  have bounds := estimates_of_graph ι D G sub (K:=K) hk recs.pin recs.width recs.localize hf hw hx hΔ hC.le dmax (by rw [eqM]; exact cap)
  have fibers := near_bounds ι G hf hw hx
  have hbi : Bi (A D Δ) := eqM ▸ Wedge.adj_bi D dmax hΔ
  have emits' {a b : V} {r : Trace k V} (hh : 0 < raw a b r) := emits D hbi hh
  have gates {a b : V} {r : Trace k V} (hh : 0 < raw a b r) (j : Fin k) (side : Bool) :
      D.Adj (locals r (j,.center)) (locals r (j,.wing side)) := by
    have hj := ((emits' hh).1 j).1
    cases side; exact hj.xu; exact hj.xv
  refine ⟨{pin := recs.pin, near := near, raw := raw, cert := ?_, pinWidth := recs.width, nearWidth := fibers.1,
           dangerWidth := ?_, light := ?_, wired := ?_, gateAdj := fun _ _ _ => gates, nn := bounds.nn, total := bounds.total,
           clean := ?_, hitC := bounds.hitC, hitM := ?_}⟩
  · intro x y hxy
    refine ⟨recs.link x y hxy,fun z hz => ?_⟩
    rcases (LinkConfig.mem_supportList_iff _).mp hz with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact recs.inL x y hxy i
    · exact recs.inR x y hxy i
  · intro x
    have heq : RoleMate.danger near x = dangerRole ι G h x := by ext u; simp [near]
    exact heq ▸ fibers.2 x
  · intro x w hw
    exact Nat.le_of_lt (lt_of_not_ge ((mem_nearSupport ι G h x w).not.mp hw))
  · intro a b r hp
    have hh := emits' hp
    refine ⟨?_,?_,fun j s => inc (gates hp j s), inc hh.2⟩
    · intro j s
      cases s; exact inc ((hh.1 j).1.au); exact inc ((hh.1 j).1.av)
    · intro j s
      cases s; exact inc ((hh.1 j).1.bu); exact inc ((hh.1 j).1.bv)
  · rw [exp_pair]
    exact mean
  · intro a b w ha hb
    convert bounds.hitM a b w ha hb using 1
    · rfl
    · unfold markError atomMark
      ring
end
end Erdos713.BoolNet
