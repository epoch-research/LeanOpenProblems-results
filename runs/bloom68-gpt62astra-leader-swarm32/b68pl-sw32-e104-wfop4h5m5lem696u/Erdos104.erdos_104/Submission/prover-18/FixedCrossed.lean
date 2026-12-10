import Submission.FixedPhysical
import Submission.StaticNoTransverse

/-! # Native transverse law for an ordinary snapshot on the same labels -/
namespace Erdos104.FixedQuota
open Finset FixedSpokes FixedScores PolarScores NativePrefix
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
universe u g i a b c τ
variable {E A B C : Type*} {S:Finset E} {aa:E→A} {bb:E→B} {cc:E→C}
    {q:E→ℝ×ℝ} {pa:A→ℝ×ℝ} {pb:B→ℝ×ℝ} {pc:C→ℝ×ℝ}

/-- The prefix theorem only needs separation on active rosters. Witness each
label by a true mark and apply the corresponding Cartesian color inequality. -/
def cartesianActual (snap:RealMark.Cartesian S aa bb cc q pa pb pc) :
    Actual (ℝ×ℝ) CartesianHit S aa bb cc := by
  classical
  refine ⟨q,pa,pb,pc,snap.qinj,snap.ainj,snap.binj,snap.cinj,?_,?_,?_,snap.units⟩
  · intro m hm n hn; obtain ⟨e,he,rfl⟩ := mem_image.mp hm; obtain ⟨f,hf,rfl⟩ := mem_image.mp hn
    exact (snap.colors e he f hf).1
  · intro m hm n hn; obtain ⟨e,he,rfl⟩ := mem_image.mp hm; obtain ⟨f,hf,rfl⟩ := mem_image.mp hn
    exact (snap.colors e he f hf).2.1
  · intro m hm n hn; obtain ⟨e,he,rfl⟩ := mem_image.mp hm; obtain ⟨f,hf,rfl⟩ := mem_image.mp hn
    exact (snap.colors e he f hf).2.2

variable {ι:Type τ} (r:ι→Fiber.{u,g,i,a,b,c})

theorem crossed_law [∀t,CharZero (Residue (r t).v)] (static:RationalQuota.Static ℝ) {k:ℕ}
    (hk:0<k) (rows:∀t,(r t).P.At (r t).v k) (ph:Placements r) :
    Law r (fun t=>(r t).P.Crossed (r t).v) := by
  intro j
  obtain ⟨N,H⟩ := NativePrefix.static_sparse.{u,g,i,a,b,c} static k j hk
  refine ⟨N,fun t M sub n hn hw cr=>?_⟩
  obtain ⟨q,pa,pb,pc,snap⟩ := (ph t).mono sub
  obtain ⟨bc,ca,ba,-⟩ := rows t
  letI : CharZero (PrefixGeometry.K (r t).v) := (inferInstance : CharZero (Residue (r t).v))
  exact H (r t).v M (r t).P.a (r t).P.b (r t).P.c (cap_reverse (cap_restrict ba sub))
    (cap_reverse (cap_restrict ca sub)) (cap_restrict bc sub) (cartesianActual snap) cr n hn
    (by simpa only [Row.w,width,max_left_comm,max_comm] using hw)

end
end Erdos104.FixedQuota
