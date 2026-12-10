import Submission.PacketGraphWall104
import Submission.PacketDichotomy104

/-! # Uniform concentration on actual sites, from true matching packets

The finite packet and algebraic inverse are both applied to the same edge set.
The field inverse counts packet pairs in one fixed slot; charge them to ORIGINAL
distinct sites via `Graph.site_separation`, not just to endpoint labels.
-/
namespace Erdos104.TwinRich31
open CleanTwin TruePackets Filter Function
open PacketInput (EuInc)
open PacketDichotomy (Rich)
set_option linter.style.openClassical false
open scoped Classical
noncomputable section

/-- If each edge names a distinct original mark, preserving the label at the
chosen slot, the number of supported marks is at least the number of supported
edges. No lower bound on the marked degree of a single label is necessary. -/
private theorem charge {α β γ : Type*} (E : Finset α) (S : Finset β) (r : ↥E → β)
    (hr : Function.Injective r) (hmem : ∀ e, r e ∈ S) (x : α → γ) (p : β → γ)
    (hlabel : ∀ e : ↥E, p (r e) = x e.val) (hit : γ → Prop) :
    (E.filter (fun e => hit (x e))).card ≤ (S.filter (fun v => hit (p v))).card := by
  classical
  let T := E.filter fun e => hit (x e)
  let toE (e : ↥T) : ↥E := ⟨e.val,(Finset.mem_filter.mp e.property).1⟩
  have hinj : Function.Injective toE := fun _ _ h => Subtype.ext (congrArg (fun e : ↥E => e.val) h)
  have hc : T.attach.card ≤ (S.filter fun v => hit (p v)).card := by
    refine Finset.card_le_card_of_injOn (r ∘ toE) ?_ (hr.comp hinj).injOn
    intro e _
    exact Finset.mem_filter.mpr ⟨hmem _, (hlabel (toE e)).symm ▸ (Finset.mem_filter.mp e.property).2⟩
  simpa [T] using hc

/-- The actual fixed-slot witness is injective in the packet edge. -/
private theorem rich_from_edges {m : Marks} {S : Finset Plane} (g : Graph m S) (t : Fin 9)
    {N d k : ℕ} {x : Tuple × Tuple → Plane} {p : Plane → Plane}
    (h : ∀ (e) (he : e ∈ g.edges), p ((g.witness he).site t) = x e)
    (rich : Rich N d k g.edges x) : Rich N d k S p := by
  obtain ⟨P,hP,hd,hN⟩ := rich
  let r (e : ↥g.edges) := (g.witness e.property).site t
  have inj : Injective r := fun e f eq => Subtype.ext (g.site_separation e.2 f.2 t t eq).1
  refine ⟨P,hP,hd,hN.trans (Nat.mul_le_mul_left d ?_)⟩
  exact charge g.edges S r inj (fun e => (g.witness e.property).mem t) x p
    (fun e => h _ e.property) (fun u => MvPolynomial.eval ![u 0,u 1] P = 0)

/-- Fixed ambient label types (actual endpoint tuples) make the f563 bound
uniform not just in the number of sites, but also in their coordinates. -/
theorem inverse_on_subset (D : ℕ) :
    ∃ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (m : Marks) (S : Finset Plane), S ⊆ m.sites →
      (m.sites.image m.a).card ≤ n ∧ (m.sites.image m.b).card ≤ n ∧ (m.sites.image m.c).card ≤ n →
      (∀ q ∈ m.sites, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) → (∀ q ∈ S, ¬m.Bad q) →
      n^2 ≤ D*S.card → Rich (n^2) L L S m.a ∨ Rich (n^2) L L S m.b := by
  obtain ⟨L,hL⟩ := PacketDichotomy.nine_slots_uniform Tuple Tuple (densityCost D)
  refine ⟨L,?_⟩
  filter_upwards [eventually_ge_atTop (scale D),eventually_gt_atTop 0] with n hn hn0
  intro m S hS budget proper clean dense
  obtain ⟨g,hr,hc,hw⟩ := dense_unconditional m S hS hn budget proper clean dense
  have inc (e : Tuple × Tuple) (he : e ∈ g.edges) : ∃ q c, EuInc e.1 e.2 q c := by
    let w := g.witness he
    refine ⟨w.site,w.hub,{ injQ := w.site.injective, neAB := w.endpoints_ne,
                           neAC := fun i => (w.proper i).1, neBC := fun i => (w.proper i).2,
                           left_unit := ?_, right_unit := ?_, hub_unit := ?_ }⟩
    · exact fun i => (dist_comm ..).trans (w.units i).1
    · exact fun i => (dist_comm ..).trans (w.units i).2.1
    · exact fun i => (w.units i).2.2.1
  rcases hL (n^2) g.rows g.cols g.edges id id (pow_pos hn0 _) ((Nat.mul_le_mul hr hc).trans_eq (sq n).symm)
      g.inside hw inc (fun _ he => (g.witness he).shifts) with ⟨t,ht⟩ | ⟨t,ht⟩
  · exact Or.inl (rich_from_edges g t (fun _ he => (g.witness he).source t) ht)
  · exact Or.inr (rich_from_edges g t (fun _ he => (g.witness he).target t) ht)

/-- The whole original marking (no preliminary pruning). -/
theorem inverse (D : ℕ) :
    ∃ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : Marks,
      (m.sites.image m.a).card ≤ n ∧ (m.sites.image m.b).card ≤ n ∧ (m.sites.image m.c).card ≤ n →
      (∀ q ∈ m.sites, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) → (∀ q ∈ m.sites, ¬m.Bad q) →
      n^2 ≤ D*m.sites.card → Rich (n^2) L L m.sites m.a ∨ Rich (n^2) L L m.sites m.b := by
  obtain ⟨L,hL⟩ := inverse_on_subset D
  exact ⟨L,hL.mono fun _ h m => h m m.sites (by rfl)⟩

end
end Erdos104.TwinRich31
