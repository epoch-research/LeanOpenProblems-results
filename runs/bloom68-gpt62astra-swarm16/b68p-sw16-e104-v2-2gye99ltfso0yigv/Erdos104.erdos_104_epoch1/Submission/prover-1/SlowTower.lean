import Submission.CapturedReal
import Submission.PencilPinReadout
import Submission.FFSlowQuota

/-! First slow-hit supply on a captured tower and its fixed two-observation pencil.
Both the function-field height and the threshold are fixed as the ordinate grows. -/

namespace Erdos104.SlowTower
open Filter CapturedReal FFPool Pencil StarSupport SlowStarTally MvPolynomial
open scoped Erdos104.Gaussian

variable {ι : Type*} (u : Ultrafilter ι)
variable {F : IntermediateField ℚ (Germ (u : Filter ι) ℝ)} (p : CommonLine F) {κ L a : ℝ} {b N : ℕ}

/-- Same actual finite diagram, but using the site subtype to read the uniform
support bound. No reindexing or multiplicity hypothesis is needed at this step. -/
def slots (d : CapturedDiagram F) (e : d.centers) (j : Fin 3) : d.sites :=
  ⟨d.slot e j,d.site_mem e j⟩

def drawing (d : CapturedDiagram F) : Drawing F d.sites d.centers (slots u d) where
  site := Subtype.val
  center := Subtype.val
  injSite := Subtype.val_injective
  injCenter := Subtype.val_injective
  diffSlots e := fun _ _ h => d.distinct e (congrArg Subtype.val h)
  unit e j := d.bars e j

/-- Labels are *actual centers*: the slow role can vary with the edge. -/
noncomputable def slowEdges (d : CapturedDiagram F) (H : ℕ) : Finset d.centers :=
  open Classical in Finset.univ.filter (fun e => ∃ j : Fin 3, bounded p.C H (p.site (d.slot e j)))

lemma mem_slowEdges {d : CapturedDiagram F} {e : d.centers} {H : ℕ} :
    e ∈ slowEdges u p d H ↔ ∃ j : Fin 3, bounded p.C H (p.site (d.slot e j)) := by
  classical simp [slowEdges]

set_option maxHeartbeats 1200000 in
/-- Numeric supply at one ordinate. The certificate is chosen once by `first_slow`. -/
theorem quota_at (S : RawTower F κ L a b N)
    (c : PoolCertificate p.first.toRingHom (p.site ∘ S.pin) p.C) (hκ : 0 < κ) (hN : 0 < N)
    (hroom : 2*2304*2*⌈L/κ⌉₊ ≤ N) (m : ℕ) {M : ℕ}
    (hs : OneRole ℝ (2*N^3) (S.diagram m).sites.card M)
    (hcost : 72*⌈L/κ⌉₊^2*M ≤ (S.diagram m).sites.card^2) :
    (S.diagram m).sites.card^2 ≤ 24*⌈L/κ⌉₊^2*(slowEdges u p (S.diagram m) c.H).card := by
  classical
  let d := S.diagram m
  let : IsAlgClosed p.C := p.closedConstants
  have h1 : ∀ v ∈ d.sites, S.minDegree m ≤ (incident Finset.univ d.support v).card := by
    intro v hv
    have hr : incident Finset.univ d.support v = d.starsAt v := by ext e; simp [CapturedDiagram.starsAt]
    rw [hr]; exact S.minDegree_le m v hv
  have h2 : ∀ v ∈ d.sites, ∀ w ∈ d.sites, v ≠ w → (commonEdges Finset.univ d.support v w).card ≤ 2 := by
    intro v _ w _ hvw
    have hr : commonEdges Finset.univ d.support v w = d.starsAt v ∩ d.starsAt w := by
      ext e; simp [CapturedDiagram.starsAt]
    rw [hr]; exact d.pair_cap hvw
  have hr := oneRole_germ u hs
  have h3 := p.card_first_hits (by simpa only [Fintype.card_coe] using hr) (drawing u d) c.poly c.ne_zero c.degree_le
  have h4 : (hits Finset.univ d.support (fun v => eval ![p.first (p.site v).1, p.first (p.site v).2] c.poly = 0)).card ≤ 3*M := by
    apply (Finset.card_le_card ?_).trans h3
    intro e he
    obtain ⟨_,v,hv,hh⟩ := mem_hits.mp he
    obtain ⟨j,rfl⟩ := d.mem_support.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hh⟩
  have hh := c.slow_hits (Vs := d.sites) (Es := Finset.univ) (supp := d.support) (a := S.pin) (C := 2) (D := ⌈L/κ⌉₊) (n := d.sites.card) (d := S.minDegree m) p.site (fun e : d.centers => p.site e.val)
    (fun e _ v hv => by obtain ⟨j,rfl⟩ := d.mem_support.mp hv; exact p.unit_bars _ _ (d.bars _ _))
    (fun _ => rfl) (fun v _ => (p.equal_split_heights (p.splitSite v)).le)
    (fun e _ => d.support_sub e) (fun e _ => by rw [d.card_support]; decide) h1 (S.pin_mem m) h2
    le_rfl (S.size_le_ratio hκ m) hN hroom (by
      calc _ ≤ 12*2*⌈L/κ⌉₊^2*(3*M) := Nat.mul_le_mul_left _ h4
           _ = _ := by ring
           _ ≤ _ := hcost)
  refine hh.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro e he
  obtain ⟨_,v,hv,hh⟩ := mem_hits.mp he
  obtain ⟨j,rfl⟩ := d.mem_support.mp hv
  exact (mem_slowEdges u p).mpr ⟨j,hh⟩

/-- A uniform one-role `o(n²)` estimate in the real plane gives an actual
density of first-slow edges on every sufficiently late ordinate of one captured
tower. No choices of field, observation, or height threshold depend on the
ordinate; the sizes of the diagrams can be unbounded. -/
theorem first_slow (S : RawTower F κ L a b N) (hκ : 0 < κ) (ha : 0 < a) (hN : 0 < N)
    (hroom : 2*2304*2*⌈L/κ⌉₊ ≤ N)
    (sparse : ∀ d C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, C*M ≤ n^2 ∧ OneRole ℝ d n M) :
    ∃ H : ℕ, ∀ᶠ m : ℕ in atTop,
      (S.diagram m).sites.card^2 ≤ 24*⌈L/κ⌉₊^2 * (slowEdges u p (S.diagram m) H).card := by
  let : IsAlgClosed p.C := p.closedConstants
  obtain ⟨hx,hy⟩ := p.pin_projections S.pin
  obtain ⟨c⟩ := certificate p.functionField p.first.toRingHom (p.site ∘ S.pin) hx hy
  refine ⟨c.H,?_⟩
  filter_upwards [(S.sites_unbounded ha).eventually (sparse (2*N^3) (72*⌈L/κ⌉₊^2))] with m hm
  obtain ⟨M,hM,hs⟩ := hm
  exact quota_at u p S c hκ hN hroom m hs hM

end Erdos104.SlowTower

#print axioms Erdos104.SlowTower.first_slow
