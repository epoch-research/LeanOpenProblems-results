import Submission.D713PackExtractRegular
import Submission.D713PackExtractMax
import Submission.D713DeckDefs

/-! Convert a dense capped family into a regular deck. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Extract
open Finset Function SimpleGraph Filter
open scoped Classical
noncomputable section

def scale (n : ℕ) : ℝ := n * Real.sqrt n

theorem pow_scale (n : ℕ) : (n:ℝ)^(3/2:ℝ) = scale n := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num), Real.rpow_one,← Real.sqrt_eq_rpow]; rfl

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by unfold scale; positivity

/-- Constants in the fraction retained depend only on the fixed role set and
on the required density, not on the order or the host. -/
theorem subfamily (R : Type*) [Fintype R] {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type} [Fintype V] (P : Finset (R → V)),
      (∀ f ∈ P, Injective f) → δ * scale (Fintype.card V) ≤ P.card →
      ∃ Q ⊆ P, c * scale (Fintype.card V) ≤ Q.card ∧
        (∀ f ∈ Q, ∀ g ∈ Q, ∀ i j, f i = g j → i = j) ∧
        ∀ x : V, (through Q x).Nonempty → c * Real.sqrt (Fintype.card V) ≤ (through Q x).card := by
  let F : ℕ := 2^(Fintype.card R * Fintype.card R)
  let c := δ / (2*(F:ℝ))
  have hp : 0 < (F:ℝ) := by dsimp [F]; positivity
  have hc : 0 < c := div_pos hδ (by positivity)
  refine ⟨c,hc,?_⟩; intro V inst P inj mass
  obtain ⟨T,hT,hsize,hsort⟩ := partitize P inj
  have hsize' : (P.card:ℝ) ≤ F * (T.card:ℝ) := by exact_mod_cast hsize
  have hf : 2*c*F = δ := by dsimp [c]; field_simp
  let n := Fintype.card V
  have hTsize : 2*c*scale n ≤ T.card := by
    apply le_of_mul_le_mul_left (a := (F:ℝ)) _ hp
    calc _ = δ * scale n := by rw [← hf]; ring
         _ ≤ _ := mass.trans hsize'
  obtain ⟨Q,hQ,hnum,deg⟩ := prune T (d := c * Real.sqrt n) (by positivity)
  refine ⟨Q,hQ.trans hT,?_,fun f hf g hg ↦ hsort f (hQ hf) g (hQ hg),deg⟩
  change (T.card:ℝ) - n*(c*Real.sqrt n) ≤ Q.card at hnum
  change c * scale n ≤ Q.card
  dsimp only [scale] at hTsize ⊢; linarith only [hTsize,hnum]

theorem through_mono {R V : Type*} [Fintype R] {Q P : Finset (R → V)} (h : Q ⊆ P) (x : V) :
    through Q x ⊆ through P x := filter_subset_filter _ h

def capacity (n : ℕ) := ⌈Real.sqrt n⌉₊

theorem capped_small (nd : NoDeck) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), (Gadget.H len).Free G → ∀ P,
      Capped (bookCount kk) G (capacity n) P → (P.card:ℝ) ≤ δ * scale n := by
  obtain ⟨c,hc,extract⟩ := subfamily Role hδ
  filter_upwards [nd c 2 hc (by norm_num), eventually_gt_atTop (0:ℕ)] with n hnd hn
  intro G free P cap
  by_contra! many
  obtain ⟨Q,hQ,mass,sort,low⟩ := extract P cap.inj (by simpa only [Fintype.card_fin] using many.le)
  let D : Deck G := {
    books := Q
    inj := fun f hf ↦ cap.inj _ (hQ hf)
    legal := fun f hf ↦ cap.legal _ (hQ hf)
    sorted := sort
    apart := by
      intro f hf g hg i j h e e'; by_contra ne
      apply Finset.disjoint_left.mp (cap.sep f (hQ hf) g (hQ hg) ne) (mem_used (f := f) h)
      rw [e,e']; exact mem_used h }
  apply free (hnd G D ⟨?_,?_⟩)
  · rw [pow_scale]; exact mass
  · intro x hx
    refine ⟨low x hx,?_⟩
    have hx' := (card_le_card (through_mono hQ x)).trans (cap.cap x)
    have hle : ((through Q x).card:ℝ) ≤ capacity n := by exact_mod_cast hx'
    have hrad : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    simp only [Fintype.card_fin]
    change ((through Q x).card:ℝ) ≤ 2 * Real.sqrt n
    unfold capacity at hle; linarith only [hle,(Nat.ceil_lt_add_one (Real.sqrt_nonneg (n:ℝ))),hrad]

end
end D713.Pack.Extract
