import Submission.Z.Near
import Submission.Z.Lift
import Submission.Z.Domin
import Submission.Z.Cap
import Submission.Z.Focus
import Submission.Z.Start

/-! Order calculus for the limiting counts; it suffices to compare bounded,
bounded-support expressions on individual lines. -/
noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

-- Integration restricted to liftable tests.
def Sum (f : Line z → ℝ) (w : ℝ) : Prop :=
  ∃ g : Cost, Localized z g ∧ (∀ l : Line z, l.val g = f l) ∧ massL z g = w

def Pop (z : Lens Y C F) (s : ℕ → Finset V) : Prop := Many z s ∧
  ∃ H, ∀ᶠ i in z.U, s i ⊆ (z.atI i).zone H

def Thick (P : Line z → Prop) : Prop := ∃ s, Pop z s ∧ ∀ l : Line z, (∀ᶠ i in z.U, l.seq i ∈ s i) → P l

namespace Sum
variable {f g : Line z → ℝ} {v w : ℝ}
lemma mono (hf : Sum f v) (hg : Sum g w) (h : ∀ l, f l ≤ g l) : v ≤ w := by
  obtain ⟨_,h₁,p,rfl⟩ := hf
  obtain ⟨_,h₂,q,rfl⟩ := hg
  exact massL_le h₁ h₂ fun l => (p l).trans_le ((h l).trans_eq (q l).symm)

lemma add (hf : Sum f v) (hg : Sum g w) : Sum (fun l => f l + g l) (v+w) := by
  obtain ⟨f',h₁,p,rfl⟩ := hf
  obtain ⟨g',h₂,q,rfl⟩ := hg
  exact ⟨f'+g', h₁.add h₂,fun l => (val_add l h₁ h₂).trans (congrArg₂ (·+·) (p l) (q l)),
    massL_add h₁ h₂⟩

lemma mul (c : ℝ) (hf : Sum f v) : Sum (fun l => c * f l) (c*v) := by
  obtain ⟨f',h₁,p,rfl⟩ := hf
  exact ⟨c • f', h₁.mul c,fun l => (val_mul l c h₁).trans (congrArg (c*·) (p l)),massL_mul c h₁⟩

lemma eq (hf : Sum f v) (hg : Sum g w) (h : ∀ l, f l = g l) : v = w :=
  le_antisymm (hf.mono hg fun l => (h l).le) (hg.mono hf fun l => (h l).ge)

lemma cong (hf : Sum f v) (h : ∀ l, f l = g l) : Sum g v := funext h ▸ hf

lemma zero : Sum (fun _ : Line z => 0) 0 := by
  have h : Localized z 0 := ⟨1,one_pos,by simp⟩
  refine ⟨0,h,fun l => tendsto_nhds_unique (h.val l) tendsto_const_nhds,
    tendsto_nhds_unique h.tend ?_⟩
  unfold tot; simp

lemma pos (hf : Sum f v) (h : ∀ l, 0 ≤ f l) : 0 ≤ v := mono zero hf h
end Sum

lemma Pop.witness {s} (h : Pop z s) : ∃ l : Line z, ∀ᶠ i in z.U, l.seq i ∈ s i := by
  obtain ⟨h,H,g⟩ := h; exact pick_line g h

namespace Thick
variable {P Q : Line z → Prop}
lemma witness (h : Thick P) : ∃ l, P l := by
  obtain ⟨_,hp,hq⟩ := h; exact hp.witness.imp hq

lemma mono (h : Thick P) (f : ∀ l, P l → Q l) : Thick Q := by
  obtain ⟨s,hp,hq⟩ := h; exact ⟨s,hp,fun l hl => f l (hq l hl)⟩

lemma weight (h : Thick P) : ∃ f : Line z → ℝ, ∃ v : ℝ, 0 < v ∧ Sum f v ∧
    ∀ l, f l = 0 ∨ f l = 1 ∧ P l := by
  classical
  obtain ⟨s,⟨⟨δ,hδ,g⟩,H,hH⟩,hP⟩ := h
  let f : Cost := fun i l => if l ∈ s i then 1 else 0
  have hf : Localized z f := by
    refine ⟨max H 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
    filter_upwards [hH] with i hi l hl
    by_cases h : l ∈ s i
    · simp only [f,if_pos h, abs_one]
      exact ⟨le_max_right _ _,fun _ => (View.mem_zone.mp (hi h)).2.trans (le_max_left _ _)⟩
    · simp [f,h,le_max_of_le_right zero_le_one]
  refine ⟨fun l => l.val f,massL z f,hδ.trans_le <| ge_of_tendsto hf.tend ?_,
    ⟨f,hf,fun _ => rfl,rfl⟩,fun l => ?_⟩
  · filter_upwards [g,hH] with i hi hs
    have hsub : s i ⊆ (z.atI i).L := fun _ hl => (View.mem_zone.mp (hs hl)).1
    rw [tot,le_div_iff₀ (by unfold k; positivity)]
    rw [show ∑ l ∈ (z.atI i).L, f i l = ∑ l ∈ s i, f i l from
      (Finset.sum_subset hsub (fun l _ hl => if_neg hl)).symm]
    simpa [f, Finset.sum_ite_mem] using hi
  · by_cases hl : ∀ᶠ i in z.U, l.seq i ∈ s i
    · exact .inr ⟨tendsto_nhds_unique (hf.val l) (tendsto_const_nhds.congr' (hl.mono fun _ h =>
        (if_pos h).symm)),hP l hl⟩
    exact .inl (tendsto_nhds_unique (hf.val l) (tendsto_const_nhds.congr'
      ((Ultrafilter.eventually_not.mpr hl).mono fun _ h => (if_neg h).symm)))
end Thick

lemma Sum.strict {f g : Line z → ℝ} {v w : ℝ} (hf : Sum f v) (hg : Sum g w) (h : ∀ l, f l ≤ g l)
    {ε : ℝ} (he : 0 < ε) (h' : Thick fun l => f l + ε ≤ g l) : v < w := by
  obtain ⟨p,a,ha,hp,hp'⟩ := h'.weight
  apply (lt_add_of_pos_right v (mul_pos he ha)).trans_le
  apply (hf.add (hp.mul ε)).mono hg
  intro l
  rcases hp' l with hl|⟨hl,h1⟩
  · simpa [hl] using h l
  · simpa [hl] using h1
end Erdos104.Z
