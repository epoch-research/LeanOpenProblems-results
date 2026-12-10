import Submission.E713.PRVSample
import Submission.E713.PrismRepair

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Complete the partial matching on *indices*: for a fixed product `g`,
two separated input rows near the same output are impossible. Extending the
injection to a permutation lets us compare two matchings without ever
conditioning on whether their target indices are typical. -/
noncomputable section
open Filter Topology Erdos713Partial.Prism.Repair
open scoped Classical
namespace Erdos713Partial.Prism.PRV
variable {X : Type} [Fintype X]

abbrev dist (g k : Equiv.Perm X) := (Repair.hamming X).d g k

def deficit (t : Table X) (x : X) := rate (fun a ↦ ¬t.dom x a)

lemma separation (t : Table X) {x y : X} (ne : x ≠ y) :
    1 - (deficit t x + deficit t y) ≤ dist (t.tr x) (t.tr y) := by
  let : Nonempty X := ⟨x⟩
  have hb : rate (fun a ↦ t.tr x a = t.tr y a) ≤ deficit t x + deficit t y := by
    apply le_trans (rate_mono (q := fun a ↦ ¬t.dom x a ∨ ¬t.dom y a) ?_) (rate_or_le _ _)
    intro a eq; by_contra! hh; apply ne
    exact (t.tr a).injective ((t.comm hh.1).symm.trans (eq.trans (t.comm hh.2)))
  rw [dist,hamming_d,rate_not]; linarith

private lemma permutation_for (t : Table X) (g : Equiv.Perm X) (f : X → X) (ε : ℝ) :
    ∃ σ : Equiv.Perm X, ∀ x, deficit t x ≤ 1/8 → ε < 1/8 → dist (g*t.tr x) (t.tr (f x)) ≤ ε → σ x = f x := by
  let A x := deficit t x ≤ 1/8 ∧ ε < 1/8 ∧ dist (g*t.tr x) (t.tr (f x)) ≤ ε
  have inj : Function.Injective (fun x : Subtype A ↦ f x.val) := by
    intro a b eq; apply Subtype.ext; by_contra ne
    have ha := a.property; have hb := b.property
    dsimp only [A] at ha hb
    have ht := (hamming X).tri (g*t.tr a) (t.tr (f a)) (g*t.tr b)
    rw [(hamming X).left, (hamming X).symm (t.tr (f a)) (g*t.tr b)] at ht
    change f a.val = f b.val at eq
    rw [← eq] at hb
    have sep := separation t ne
    unfold dist at *; linarith [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.2]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val _ Subtype.val_injective inj
  exact ⟨σ,fun x hx he hd ↦ hσ ⟨x,hx,he,hd⟩⟩

/-- Uniformly over a random parameter, nearly matching each random input
can be realized by a parameter-dependent permutation of the whole carrier. -/
lemma complete_matches {hs : Hosts} (h : Covered hs) {Q : ℕ → Type} [∀ i, Finite (Q i)]
    (g : ∀ i, Q i → Equiv.Perm (V hs i)) (f : ∀ i, Q i → V hs i → V hs i)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (good : UA (fun i (p : Q i × V hs i) ↦ dist (g i p.1 * (h.t i).tr p.2) ((h.t i).tr (f i p.1 p.2)) ≤ ε i)) :
    ∃ σ : ∀ i, Q i → Equiv.Perm (V hs i), UA (fun i (p : Q i × V hs i) ↦
      dist (g i p.1 * (h.t i).tr p.2) ((h.t i).tr (σ i p.1 p.2)) ≤ ε i) := by
  choose σ hσ using fun i q ↦ permutation_for (h.t i) (g i q) (f i q) (ε i)
  obtain ⟨η,_,hη,hrow⟩ := h.cover.fubini
  refine ⟨σ,(good.and (hrow.prod_snd (Y := Q))).mono_eventually ?_⟩
  filter_upwards [he.eventually_lt_const (by norm_num : (0:ℝ) < 1/8),
    hη.eventually_lt_const (by norm_num : (0:ℝ) < 1/8)] with i hi hη'
  intro p hp; rw [hσ i p.1 p.2 (hp.2.trans hη'.le) hi hp.1]; exact hp.1

end Erdos713Partial.Prism.PRV
