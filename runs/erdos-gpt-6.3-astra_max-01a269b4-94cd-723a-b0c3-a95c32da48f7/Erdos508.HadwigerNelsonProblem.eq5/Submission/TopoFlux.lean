import Submission.TopoCut
import Submission.TopoGrid

/-!
# Local flux for a labelled cover

An edge weight is antisymmetric, and locally constant at each point where the
corresponding two sets meet. A cutoff is locally constant along the triple set.
We sum cutoff times curl over the mesh. Only eventual vanishing is used: no
convergence, or even boundedness, is required of the integer-valued sums.
-/

noncomputable section
open Set Filter Topology
namespace HN.Topo

/-- The cover with a fixed, arbitrary choice of color at each point. -/
structure Lab where
  S : Cover
  closed : ∀ i, IsClosed (S i)
  tag : ℂ → C
  colored : ∀ x, x ∈ S (tag x)
  thin : IsTotallyDisconnected (triple S)

abbrev Weights := ℂ → C → C → ℤ

namespace Lab
variable (D : Lab)

/-- Closedness and finiteness keep all nearby colors among those of `x`. -/
lemma stay (x : ℂ) : ∀ᶠ z in 𝓝 x, ∀ i, z ∈ D.S i → x ∈ D.S i := by
  rw [eventually_all]
  intro i
  by_cases hx : x ∈ D.S i
  · exact Eventually.of_forall fun _ _ ↦ hx
  · filter_upwards [(D.closed i).isOpen_compl.mem_nhds hx] with _ hz h using (hz h).elim

lemma closed_triple : IsClosed (triple D.S) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [D.stay x] with z hz
  rintro ⟨i, j, k, h₁, h₂, h₃, hi, hj, hk⟩
  exact hx ⟨i, j, k, h₁, h₂, h₃, hz i hi, hz j hj, hz k hk⟩

def T : Set ℂ := square ∩ triple D.S

lemma compact_T : IsCompact D.T := compact_square.inter_right D.closed_triple

structure Valid (w : Weights) : Prop where
  skew : ∀ x i j, w x i j = -w x j i
  steady : ∀ x ∈ square, ∀ i j, x ∈ D.S i → x ∈ D.S j → Steady (fun z ↦ w z i j) x

/-- Exactness is tested on pairs of colors active at `x`. -/
def Gradient (w : Weights) (x : ℂ) (p : C → ℤ) : Prop :=
  ∀ i j, x ∈ D.S i → x ∈ D.S j → w x i j = p j - p i

variable {D} {w u : Weights} {x : ℂ} {p : C → ℤ}

lemma Valid.sub (hw : D.Valid w) (hu : D.Valid u) : D.Valid (w - u) := by
  constructor
  · intro z i j
    simp only [Pi.sub_apply]
    rw [hw.skew z i j, hu.skew z i j]
    ring
  · intro z hz i j hi hj
    exact (hw.steady z hz i j hi hj).sub (hu.steady z hz i j hi hj)

lemma Valid.stay (hw : D.Valid w) (hx : x ∈ square) :
    ∀ᶠ z in 𝓝 x, ∀ i j, x ∈ D.S i → x ∈ D.S j → w z i j = w x i j := by
  simp only [eventually_all]
  intro i j hi hj
  exact hw.steady x hx i j hi hj

lemma Valid.stay_on (hw : D.Valid w) (hx : x ∈ square) :
    ∀ᶠ z in 𝓝 x, ∀ i j, z ∈ D.S i → z ∈ D.S j → w z i j = w x i j := by
  filter_upwards [D.stay x, hw.stay hx] with z hz h i j hi hj using h i j (hz i hi) (hz j hj)

lemma Valid.gradient_near (hw : D.Valid w) (hx : x ∈ square) (hg : D.Gradient w x p) :
    ∀ᶠ z in 𝓝 x, D.Gradient w z p := by
  filter_upwards [D.stay x, hw.stay_on hx] with z hz h i j hi hj
  exact (h i j hi hj).trans (hg i j (hz i hi) (hz j hj))

lemma Valid.diag (hw : D.Valid w) (x : ℂ) (i : C) : w x i i = 0 := by
  linarith only [hw.skew x i i]

/-- Off the triple set any antisymmetric edge weight is already a gradient. -/
lemma Valid.gradient_of_pair (hw : D.Valid w) (h : x ∉ triple D.S) :
    ∃ p, D.Gradient w x p := by
  refine ⟨w x (D.tag x), ?_⟩
  intro i j hi hj
  by_cases hij : i = j
  · subst j; rw [hw.diag, sub_self]
  by_cases hxi : D.tag x = i
  · rw [hxi, hw.diag, sub_zero]
  by_cases hxj : D.tag x = j
  · rw [hxj, hw.diag, zero_sub, hw.skew x i j]
  exact (h ⟨D.tag x, i, j, hxi, hij, hxj, D.colored x, hi, hj⟩).elim

variable (D) in
def edge (w : Weights) (a b : ℂ) : ℤ := w a (D.tag a) (D.tag b)

lemma Valid.local_edge (hw : D.Valid w) (hx : x ∈ square) (hg : D.Gradient w x p) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, D.edge w a b = p (D.tag b) - p (D.tag a) := by
  let U := {z | x ∈ D.S (D.tag z) ∧
    ∀ i j, x ∈ D.S i → x ∈ D.S j → w z i j = w x i j}
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [D.stay x, hw.stay hx] with z hz h using ⟨hz _ (D.colored z), h⟩
  · intro a ha b hb
    exact (ha.2 _ _ ha.1 hb.1).trans (hg _ _ ha.1 hb.1)

variable (D)

/-- `f` may be arbitrary away from the triple set. -/
def Cut (f : ℂ → ℤ) : Prop := ∀ x ∈ D.T, Steady f x

/-- Only this part of the support matters for the flux. -/
def spot (f : ℂ → ℤ) : Set ℂ := {x | x ∈ D.T ∧ f x ≠ 0}

def flux (w : Weights) (f : ℂ → ℤ) : ℕ → ℤ :=
  tally fun a b c d ↦ f a * curl (D.edge w) a b c d

def Vanishes (w : Weights) (f : ℂ → ℤ) : Prop := ∀ᶠ n in atTop, D.flux w f n = 0

lemma flux_sub_cut (w : Weights) (f g : ℂ → ℤ) (n : ℕ) :
    D.flux w (f - g) n = D.flux w f n - D.flux w g n := by
  unfold flux
  rw [← tally_sub]
  simp only [Pi.sub_apply, sub_mul]

lemma flux_sub_weight (w u : Weights) (f : ℂ → ℤ) (n : ℕ) :
    D.flux (w - u) f n = D.flux w f n - D.flux u f n := by
  unfold flux
  rw [← tally_sub]
  apply congrArg (fun F ↦ tally F n)
  funext a b c d
  simp only [edge, curl, Pi.sub_apply]
  ring

variable {D} {f g : ℂ → ℤ}

lemma Cut.mul (hf : D.Cut f) (hg : D.Cut g) : D.Cut (f * g) :=
  fun x hx ↦ (hf x hx).mul (hg x hx)

lemma Cut.sub (hf : D.Cut f) (hg : D.Cut g) : D.Cut (f - g) :=
  fun x hx ↦ (hf x hx).sub (hg x hx)

lemma Cut.compact_spot (hf : D.Cut f) : IsCompact (D.spot f) := by
  refine D.compact_T.of_isClosed_subset ?_ (fun _ hx ↦ hx.1)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases h : x ∈ D.T
  · filter_upwards [hf x h] with z hz h' using hx ⟨h, hz ▸ h'.2⟩
  · filter_upwards [D.compact_T.isClosed.isOpen_compl.mem_nhds h] with _ hz h' using hz h'.1

lemma Vanishes.of_sub_cut (h : D.Vanishes w (f - g)) (hg : D.Vanishes w g) :
    D.Vanishes w f := by
  filter_upwards [h, hg] with n hn hn'
  rwa [flux_sub_cut, hn', sub_zero] at hn

lemma Vanishes.of_sub_weight (h : D.Vanishes (w - u) f) (hu : D.Vanishes u f) :
    D.Vanishes w f := by
  filter_upwards [h, hu] with n hn hn'
  rwa [flux_sub_weight, hn', sub_zero] at hn

/-- If the weight is locally a gradient at each relevant triple point, each
individual summand eventually vanishes. -/
lemma Valid.vanish_gradient (hw : D.Valid w) (hf : D.Cut f)
    (h : ∀ x ∈ D.spot f, ∃ p, D.Gradient w x p) : D.Vanishes w f := by
  suffices H : ∀ᶠ n in atTop, D.flux w f n = tally (fun _ _ _ _ ↦ 0) n by
    simpa [Vanishes, show ∀ n, tally (fun _ _ _ _ ↦ 0) n = 0 by simp [tally]] using H
  apply tally_congr_local
  intro x hx
  by_cases hz : x ∈ D.T ∧ f x = 0
  · refine ⟨{z | f z = f x}, hf x hz.1, ?_⟩
    intro a ha b _ c _ d _
    rw [show f a = f x from ha, hz.2, zero_mul]
  have hg : ∃ p, D.Gradient w x p := by
    by_cases ht : x ∈ triple D.S
    · exact h x ⟨⟨hx, ht⟩, fun he ↦ hz ⟨⟨hx, ht⟩, he⟩⟩
    · exact hw.gradient_of_pair ht
  obtain ⟨p, hp⟩ := hg
  obtain ⟨U, hU, hu⟩ := hw.local_edge hx hp
  refine ⟨U, hU, ?_⟩
  intro a ha b hb c hc d hd
  rw [curl, hu b hb d hd, hu a ha c hc, hu a ha b hb, hu c hc d hd]
  ring

/-- Discrete integration by parts. It suffices to have a *single* potential
where the cutoff can change. Subtract its gradient, then move the cutoff onto
the edges. The resulting cochain has zero boundary sum. -/
lemma Valid.vanish_jump (hw : D.Valid w) (hb : ∀ x ∉ inside, f x = 0)
    (p : C → ℤ) (h : ∀ x ∈ square, ¬ Steady f x → D.Gradient w x p) : D.Vanishes w f := by
  let e := fun a b ↦ f a * (D.edge w a b - (p (D.tag b) - p (D.tag a)))
  have he : ∀ᶠ n in atTop, tally (curl e) n = 0 := by
    apply stokes_zero
    intro a ha b
    simp only [e, hb a ha, zero_mul]
  suffices H : ∀ᶠ n in atTop, D.flux w f n = tally (curl e) n by
    filter_upwards [H, he] with _ hn hn' using hn.trans hn'
  apply tally_congr_local
  intro x hx
  by_cases hs : Steady f x
  · refine ⟨{z | f z = f x}, hs, ?_⟩
    intro a ha b hb c hc d _
    simp only [curl, e, show f a = f x from ha, show f b = f x from hb,
      show f c = f x from hc]
    ring
  obtain ⟨U, hU, hu⟩ := hw.local_edge hx (h x hx hs)
  refine ⟨U, hU, ?_⟩
  intro a ha b hb c hc d hd
  simp only [curl, e, hu b hb d hd, hu a ha c hc, hu a ha b hb, hu c hc d hd]
  ring

end Lab
end HN.Topo
