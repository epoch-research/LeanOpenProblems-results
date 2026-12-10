import Submission.Replica17.Grid.Topo16API

/-! # Localization of the total mesh current

A regular face has zero curl. Group the remaining curls by site, then test each
entry of a site's current on its edge-specific mask instead of its site mask.
The cut and the outer boundary conditions make all exposed edge terms vanish.
-/

namespace Topo16

open Finset Topo16Grid

section FaceCurrents

variable {V : Type*} [Fintype V] {Q safe : Set ℂ} {G : ℂ → SimpleGraph V} {δ : ℝ}
    (mesh : Mesh V Q safe G δ)

/-- All four sides of this face have support in the same acyclic chart. -/
private theorem curl_zero_in_chart {r s : ℕ} (hr : r < mesh.N) (hs : s < mesh.N)
    {y : ℂ} (hy : (G y).IsAcyclic)
    (hchart : ∀ z ∈ Q, z ∈ Metric.ball (mesh.base r s) δ → G z ≤ G y) :
    curl mesh.H mesh.W r s = 0 := by
  apply ClosedFlow_zero_of_acyclic hy (mesh.closed r hr s hs)
  intro a b hn
  have liftEdge {z : ℂ} (hz : z ∈ Q) (he : (G z).Adj a b) (hd : dist (mesh.base r s) z < δ) :
      (G y).Adj a b := hchart z hz (Metric.mem_ball'.2 hd) he
  by_cases hb : mesh.H r s a b = 0
  case neg =>
    obtain ⟨z, hz, he, hd, _⟩ := mesh.nearH r hr s hs.le a b hb
    exact liftEdge hz he hd
  by_cases ht : mesh.H r (s + 1) a b = 0
  case neg =>
    obtain ⟨z, hz, he, _, hd⟩ := mesh.nearH r hr (s + 1) hs a b ht
    exact liftEdge hz he (by simpa using hd)
  by_cases hl : mesh.W r s a b = 0
  case neg =>
    obtain ⟨z, hz, he, hd, _⟩ := mesh.nearW r hr.le s hs a b hl
    exact liftEdge hz he hd
  by_cases hright : mesh.W (r + 1) s a b = 0
  case neg =>
    obtain ⟨z, hz, he, _, hd⟩ := mesh.nearW (r + 1) hr s hs a b hright
    exact liftEdge hz he (by simpa using hd)
  simp [curl, hb, ht, hl, hright] at hn

/-- The closed current obtained by summing the curls of the selected faces. -/
private noncomputable def maskedCharge (S : Set ℂ) : Curr V := by
  classical
  exact total mesh.N fun r s ↦ if mesh.base r s ∈ S then curl mesh.H mesh.W r s else 0

private theorem maskedCharge_closed (S : Set ℂ) : ClosedFlow (maskedCharge mesh S) := by
  classical
  unfold maskedCharge total
  apply ClosedFlow.sum
  intro r hr
  apply ClosedFlow.sum
  intro s hs
  dsimp only
  split
  · exact mesh.closed r (mem_range.mp hr) s (mem_range.mp hs)
  · exact ClosedFlow.zero

/-- Scalar cancellation for a mask across which the ordered edge cannot occur. -/
private theorem maskedCharge_entry_zero {S : Set ℂ} {a b : V}
    (hball : ∀ x ∈ S, Metric.closedBall x δ ⊆ safe)
    (hcut : ∀ x ∈ S, ∀ y, y ∉ S → ∀ z ∈ Q, (G z).Adj a b →
      dist x z ≤ δ → dist y z ≤ δ → False) :
    maskedCharge mesh S a b = 0 := by
  classical
  let onMask (x : ℂ) : Bool := decide (x ∈ S)
  have boundary {x : ℂ} (hout : ∃ z ∉ safe, dist x z ≤ δ) : onMask x ≠ true := by
    intro hm
    obtain ⟨z, hz, hd⟩ := hout
    exact hz (hball x (of_decide_eq_true hm) (Metric.mem_closedBall'.2 hd))
  have agree {x y z : ℂ} (hz : z ∈ Q) (he : (G z).Adj a b)
      (hxz : dist x z < δ) (hyz : dist y z < δ) : onMask x = onMask y := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [onMask, hx, hy]
    · exact (hcut x hx y hy z hz he hxz.le hyz.le).elim
    · exact (hcut y hy x hx z hz he hyz.le hxz.le).elim
    · simp [onMask, hx, hy]
  let h (r s : ℕ) := mesh.H r s a b
  let v (r s : ℕ) := mesh.W r s a b
  calc
    maskedCharge mesh S a b = total mesh.N
        (fun r s ↦ if onMask (mesh.base r s) then curl h v r s else 0) := by
      simp only [maskedCharge, total, Finset.sum_apply, ite_apply, Pi.zero_apply,
        curl, Pi.add_apply, Pi.sub_apply, h, v, onMask, decide_eq_true_eq]
    _ = 0 := by
      apply weighted_cancel
      · intro r hr hm
        exact (boundary (mesh.out_bottom r hr) hm).elim
      · intro r hr hm
        exact (boundary (mesh.out_top r hr) hm).elim
      · intro s hs hm
        exact (boundary (mesh.out_left s hs) hm).elim
      · intro s hs hm
        exact (boundary (mesh.out_right s hs) hm).elim
      · intro r hr s hs hdiff
        by_contra hne
        obtain ⟨z, hz, he, d₁, d₀⟩ := mesh.nearH r hr (s + 1) hs.le a b hne
        exact hdiff (agree hz he (by simpa using d₀) d₁)
      · intro s hs r hr hdiff
        by_contra hne
        obtain ⟨z, hz, he, d₁, d₀⟩ := mesh.nearW (r + 1) hr.le s hs a b hne
        exact hdiff (agree hz he (by simpa using d₀) d₁)

end FaceCurrents

/-- A mesh with nonzero total curl, regular away from separated sites and cut
on every non-arm edge, forces a non-acyclic arm link at one of those sites. -/
theorem charge {V I : Type*} [Fintype V] [Fintype I] {Q safe : Set ℂ}
    {G : ℂ → SimpleGraph V} {δ : ℝ} (mesh : Mesh V Q safe G δ)
    (p : I → ℂ) (W : I → Set ℂ) (M : I → V → V → Set ℂ)
    (inside : ∀ i, p i ∈ Q) (wm : ∀ i a b, W i ⊆ M i a b)
    (sep : ∀ i j, i ≠ j → ∀ a b, Disjoint (M i a b) (W j))
    (safeMask : ∀ i a b, ∀ x ∈ M i a b, Metric.closedBall x δ ⊆ safe)
    (cut : ∀ i a b, ¬ (armLink Q G (p i)).Adj a b → ∀ x ∈ M i a b,
      ∀ y, y ∉ M i a b → ∀ z ∈ Q, (G z).Adj a b → dist x z ≤ δ → dist y z ≤ δ → False)
    (reg : ∀ x ∈ Q, (∀ i, x ∉ W i) → ∃ y ∈ Q, (G y).IsAcyclic ∧
      ∀ z ∈ Q, z ∈ Metric.ball x δ → G z ≤ G y) :
    ∃ y ∈ Q, ¬ (armLink Q G y).IsAcyclic := by
  classical
  have off (r : ℕ) (hr : r < mesh.N) (s : ℕ) (hs : s < mesh.N)
      (hout : ∀ i, mesh.base r s ∉ W i) : curl mesh.H mesh.W r s = 0 := by
    obtain ⟨y, _, hy, hchart⟩ := reg _ (mesh.mem r hr s hs) hout
    exact curl_zero_in_chart mesh hr hs hy hchart
  -- Nonzero total current gives a vertex even when `V` is not assumed inhabited.
  obtain ⟨v, _⟩ := Function.ne_iff.mp mesh.total_ne
  have exclusive {i j : I} (hij : i ≠ j) : Disjoint (W i) (W j) :=
    (sep i j hij v v).mono_left (wm i v v)
  let piece (i : I) (r s : ℕ) : Curr V :=
    if mesh.base r s ∈ W i then curl mesh.H mesh.W r s else 0
  have splitFace (r : ℕ) (hr : r < mesh.N) (s : ℕ) (hs : s < mesh.N) :
      curl mesh.H mesh.W r s = ∑ i, piece i r s := by
    by_cases h : ∃ i, mesh.base r s ∈ W i
    · obtain ⟨i, hi⟩ := h
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp [piece, hi]
      · intro j _ hji
        have hj := Set.disjoint_left.mp (exclusive hji.symm) hi
        simp [piece, hj]
    · have hout : ∀ i, mesh.base r s ∉ W i := fun i hi ↦ h ⟨i, hi⟩
      simp [piece, hout, off r hr s hs hout]
  have partition : total mesh.N (curl mesh.H mesh.W) = ∑ i, maskedCharge mesh (W i) := calc
    _ = total mesh.N (fun r s ↦ ∑ i, piece i r s) := total_congr splitFace
    _ = ∑ r ∈ range mesh.N, ∑ i, ∑ s ∈ range mesh.N, piece i r s :=
      sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := sum_comm
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (partition ▸ mesh.total_ne)
  refine ⟨p i, inside i, fun ha ↦ hi (ClosedFlow_zero_of_acyclic ha (maskedCharge_closed mesh (W i)) ?_)⟩
  intro a b hn
  by_contra hab
  -- Enlarging this site's mask only adds regular faces, whose curls are zero.
  have replaceMask : maskedCharge mesh (W i) = maskedCharge mesh (M i a b) := by
    apply total_congr
    intro r hr s hs
    by_cases hw : mesh.base r s ∈ W i
    · simp [hw, wm i a b hw]
    by_cases hm : mesh.base r s ∈ M i a b
    · have hout : ∀ j, mesh.base r s ∉ W j := by
        intro j
        by_cases hij : i = j
        · exact hij ▸ hw
        · exact Set.disjoint_left.mp (sep i j hij a b) hm
      simp [off r hr s hs hout]
    · simp [hw, hm]
  rw [replaceMask] at hn
  exact hn (maskedCharge_entry_zero mesh (safeMask i a b) (cut i a b hab))

end Topo16
