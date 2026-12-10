import Submission.Geo29.Rays32
import Submission.Geo29.Gate32

open Set Filter Topology Complex
namespace Rays32

/-- Derive the local no-interface hypothesis used in sign coherence, from one
actual planar two-color chart on the unit shell. -/
theorem gate_of_closures {Oa Ob : Set ℂ} (ha : IsOpen Oa) (hb : IsOpen Ob)
    (ia : ∀x∈Oa, ∀y∈Oa, dist x y≠1) (ib : ∀x∈Ob, ∀y∈Ob, dist x y≠1)
    {p : ℂ} {u : ℝ} (hu : p+wheel u∈interior (closure Oa∪closure Ob)) :
    ∀ᶠ z in 𝓝 p, z∉(closure Oa∩closure Ob)∩interior (closure Oa∪closure Ob) := by
  let D := (closure Oa∩closure Ob)∩interior (closure Oa∪closure Ob)
  have h : p∉closure D := by
    intro hp
    apply Gate32.closed_dyad_exclusion Oa Ob ha hb ia ib hp hu
    simp [dist_eq_norm,norm_wheel]
  exact Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds h) (fun _ hz hh => hz (subset_closure hh))

/-- Input adapter accepting the main regular closed hues and `Safe`, `Sweep`
hypotheses of the two-band obstruction. -/
theorem sign_coherence_regular {Ka Kb Kc Kd : Set ℂ} {A B : Set ℝ} {p : ℂ}
    (ra : Ka=closure (interior Ka)) (rb : Kb=closure (interior Kb))
    (cc : IsClosed Kc) (cd : IsClosed Kd) (na : NoEdge Ka) (nb : NoEdge Kb)
    (sa : Sweep Ka) (sb : Sweep Kb) (sc : Sweep Kc) (sd : Sweep Kd)
    (hA : IsOpen A) (ha : A.Nonempty) (hB : IsOpen B)
    (hLA : ∀u∈A,p+wheel u∈(Ka∩Kb) ∩ interior (Ka∪Kb)) (hLB : ∀v∈B,p+wheel v∈Kc∩Kd)
    (h0 : p∈ interior ((Ka∪Kb)∪(Kc∪Kd))) :
    ∃ s : ℝ→ℝ, (∀v∈B, s v=1 ∨ s v= -1) ∧
    ∀u∈A,∀v∈B,∀w∈B,0 ≤ (s v*Real.sin ((v-u)*Real.pi/3))*(s w*Real.sin ((w-u)*Real.pi/3)) := by
  refine sign_coherence (ra ▸ isClosed_closure) (rb ▸ isClosed_closure) cc cd na nb sa sb sc sd hA ha hB hLA hLB h0 ?_
  obtain ⟨u,hu⟩ := ha
  have e := gate_of_closures isOpen_interior isOpen_interior
    (fun x hx y hy => na x hx y (interior_subset hy))
    (fun x hx y hy => nb x hx y (interior_subset hy)) (u:=u) (p:=p) (by rw [←ra,←rb]; exact (hLA u hu).2)
  simpa only [←ra,←rb] using e

end Rays32
#print axioms Rays32.sign_coherence_regular
