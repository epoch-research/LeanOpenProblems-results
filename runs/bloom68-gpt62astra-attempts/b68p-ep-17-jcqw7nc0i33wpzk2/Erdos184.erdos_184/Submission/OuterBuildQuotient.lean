import Submission.OuterBuildEdges
import Submission.OuterBuildVertices

/-!
# Contract the surviving real edges

The projection on vertices need not be injective, but its action on the
remaining *edges* is injective: at a given exterior vertex each class has at
most one residual port. The inverse on this image is the real-edge lift.
-/

namespace EG184.OuterBuild
noncomputable section
variable (g : Region)

def project (e : Edge) := e.map (key g)

def quotientEdges := (actual g).image (project g)

@[simp] theorem project_ed (a b : ℕ) : project g (ed a b) = ed (key g a) (key g b) := rfl

theorem project_outside {a b : ℕ} (ha : a ∉ g.W) (hb : b ∉ g.W) : project g (ed a b) = ed a b := by
  rw [project_ed, key_outside g ha, key_outside g hb]

theorem project_exception {a b : ℕ} (ha : a ∈ g.T) (hb : b ∈ g.X) : project g (ed a b) = ed a b := by
  rw [project_ed, key_exception g ha, key_outside g (outside_info g hb).2.1]

theorem project_class {U : Finset ℕ} (hU : U ∈ g.us) {a b : ℕ} (ha : a ∈ U) (hb : b ∈ g.X) :
    project g (ed a b) = ed (proxy U) b := by
  rw [project_ed, key_class g hU ha, key_outside g (outside_info g hb).2.1]

theorem keys_ne {a b : ℕ} (he : ed a b ∈ actual g) : key g a ≠ key g b := by
  obtain ⟨hF, hn⟩ := Finset.mem_sdiff.mp (actual_sub_outer g he)
  intro h
  rcases same_key g ((g.valid _ hF).2 _ (Sym2.mem_mk_left ..)) h with hab | ⟨U, hU, ha, hb⟩
  · exact (g.valid _ hF).1 (Sym2.mk_isDiag_iff.mpr hab)
  · exact hn ((mem_inner g).mpr ⟨hF, (Finset.mem_sdiff.mp (g.cls.class_sub hU ha)).1,
      (Finset.mem_sdiff.mp (g.cls.class_sub hU hb)).1⟩)

private theorem eq_end {a b c d : ℕ} (he : ed a b ∈ actual g) (hf : ed c d ∈ actual g)
    (ha : key g a = key g c) (hb : key g b = key g d) : a = c := by
  rcases same_key g ((g.valid _ (actual_sub g he)).2 _ (Sym2.mem_mk_left ..)) ha with h | ⟨U,hU,ha,hc⟩
  · exact h
  · obtain ⟨hbX, hr⟩ := (actual_class_iff g hU ha).mp he
    obtain ⟨hdX, hs⟩ := (actual_class_iff g hU hc).mp hf
    rw [key_outside g (outside_info g hbX).2.1, key_outside g (outside_info g hdX).2.1] at hb
    rw [hb] at hr
    exact Option.some.inj (hr.symm.trans hs)

private theorem swap_actual {a b : ℕ} (he : ed a b ∈ actual g) : ed b a ∈ actual g := by
  rwa [show ed b a = ed a b from Sym2.eq_swap]

private theorem eq_edge {a b c d : ℕ} (he : ed a b ∈ actual g) (hf : ed c d ∈ actual g)
    (ha : key g a = key g c) (hb : key g b = key g d) : ed a b = ed c d :=
  congrArg₂ ed (eq_end g he hf ha hb) (eq_end g (swap_actual g he) (swap_actual g hf) hb ha)

theorem project_inj : Set.InjOn (project g) (actual g) := by
  intro e
  induction e using Sym2.ind with | _ a b =>
    intro he f
    induction f using Sym2.ind with | _ c d =>
      intro hf h
      rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact eq_edge g he hf ha hb
      · exact (eq_edge g he (swap_actual g hf) ha hb).trans Sym2.eq_swap

theorem quotient_valid : Valid (vertices g) (quotientEdges g) := by
  intro f hf
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
  induction e using Sym2.ind with | _ a b =>
    refine ⟨fun h => keys_ne g he (Sym2.mk_isDiag_iff.mp h), ?_⟩
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hv
    exact key_mem g ((g.valid _ (actual_sub g he)).2 _ hx)

/-- The unique real preimage on the quotient edge set. -/
def lift : Edge → Edge := Function.invFunOn (project g) (actual g)

theorem lift_project {e : Edge} (he : e ∈ actual g) : lift g (project g e) = e :=
  (project_inj g).leftInvOn_invFunOn he

theorem lift_spec {f : Edge} (hf : f ∈ quotientEdges g) : lift g f ∈ actual g ∧ project g (lift g f) = f :=
  Function.invFunOn_pos (Finset.mem_image.mp hf)

/-- Invert the vertex map just on the two ends of the real lift. -/
def port (v : ℕ) (f : Edge) : ℕ := Function.invFunOn (key g) (lift g f : Set ℕ) v

theorem port_spec {f : Edge} (hf : f ∈ quotientEdges g) {v : ℕ} (hv : v ∈ f) :
    port g v f ∈ lift g f ∧ key g (port g v f) = v := by
  have hv' : v ∈ project g (lift g f) := by rwa [(lift_spec g hf).2]
  exact Function.invFunOn_pos (Sym2.mem_map.mp hv')

theorem port_mem {f : Edge} (hf : f ∈ quotientEdges g) {v : ℕ} (hv : v ∈ f) : port g v f ∈ fiber g v := by
  have h := mem_fiber_key g (port g v f)
  rwa [(port_spec g hf hv).2] at h

theorem lift_ed {u v : ℕ} (hf : ed u v ∈ quotientEdges g) :
    lift g (ed u v) = ed (port g u (ed u v)) (port g v (ed u v)) := by
  obtain ⟨hu, hku⟩ := port_spec g hf (Sym2.mem_mk_left ..)
  obtain ⟨hv, hkv⟩ := port_spec g hf (Sym2.mem_mk_right ..)
  apply (Sym2.mem_and_mem_iff _).mp ⟨hu,hv⟩
  intro h
  apply (quotient_valid g _ hf).1
  exact Sym2.mk_isDiag_iff.mpr (hku.symm.trans ((congrArg (key g) h).trans hkv))

theorem map_lift : (quotientEdges g).val.map (lift g) = (actual g).val := by
  rw [quotientEdges, Finset.image_val_of_injOn (project_inj g), Multiset.map_map]
  exact (Multiset.map_congr (g := id) rfl (fun _ he => lift_project g he)).trans (Multiset.map_id _)

/-- For a fixed real port `w`, one possible quotient edge per actual exterior
neighbor of `w`. In particular the contraction does not increase this load. -/
theorem quotient_load {U : Finset ℕ} (hU : U ∈ g.us) {w : ℕ} (hw : w ∈ U) :
    ((quotientEdges g).filter fun e => w ∈ lift g e).card ≤ g.D := by
  calc
    _ ≤ ((N g.F g.X w).image fun b => project g (ed w b)).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨he, hw'⟩ := Finset.mem_filter.mp he
      obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hw'
      obtain ⟨ha, hp⟩ := lift_spec g he
      change lift g e = ed w b at hb
      rw [hb] at ha hp
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨((actual_class_iff g hU hw).mp ha).1,
        actual_sub g ha⟩, hp⟩
    _ ≤ (N g.F g.X w).card := Finset.card_image_le
    _ ≤ g.D := g.cls.degree U hU w hw

/-- The simple child graph together with its real-edge incidence data. -/
def quotientData : QuotientData g where
  V := vertices g
  E := quotientEdges g
  valid := quotient_valid g
  fiber := fiber g
  fiber_form _ := fiber_form g
  fiber_disjoint _ hv _ hw := fiber_disjoint g hv hw
  port := port g
  port_mem _ hf _ := port_mem g hf
  lift := lift g
  lift_eq _ _ := lift_ed g
  lift_nondiag _ hf := (g.valid _ (actual_sub g (lift_spec g hf).1)).1
  load _ hU _ := quotient_load g hU

end
end EG184.OuterBuild
