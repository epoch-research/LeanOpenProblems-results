import Submission.Construction.PBase

namespace PP.PL
open Finset

@[simp] theorem has_spine (T : Page) (i : ℕ) : .spine i ∈ T.links ↔ T.lo ≤ i ∧ i<T.hi-1 := by simp [Page.links]
@[simp] theorem has_arm (T : Page) (i j : ℕ) : .arm i j ∈ T.links ↔ i∈T.hubs ∧ j < T.m i := by simp [Page.links]
@[simp] theorem has_hub (T : Page) (i : ℕ) : .hub i ∈ T.vertices ↔ i∈T.hubs := by simp [Page.vertices,Page.roots,Page.interiors]
@[simp] theorem has_direct (T : Page) (i : ℕ) : .direct i ∈ T.vertices ↔ i∈T.hubs := by simp [Page.vertices,Page.roots,Page.interiors]
@[simp] theorem has_tip (T : Page) (i j : ℕ) : .tip i j ∈ T.vertices ↔ i∈T.hubs ∧ j < T.m i := by simp [Page.vertices,Page.roots,Page.interiors]
@[simp] theorem has_mid (T : Page) (l : Link) (s : ℕ) : .mid l s ∈ T.vertices ↔ l∈T.links ∧ 1 ≤ s ∧ s<T.k := by simp [Page.vertices,Page.roots,Page.interiors, and_assoc]

theorem page_at_pos {T : Page} {l : Link} (hl : l∈T.links) {s : ℕ} (hs : s≤T.k) : l.atPos T.k s ∈ T.vertices := by
  cases l with
  | spine i =>
    obtain ⟨h₁,h₂⟩ := (has_spine ..).mp hl
    unfold Link.atPos; split_ifs <;> simp [Page.hubs,h₁,hl] <;> omega
  | arm i j =>
    obtain ⟨h₁,h₂⟩ := (has_arm ..).mp hl
    unfold Link.atPos; split_ifs <;> simp [h₁,h₂,hl] <;> omega

theorem edge_ends {T : Page} {e : Pos×Pos} (he : e∈T.edges) : e.1∈T.vertices ∧ e.2∈T.vertices := by
  rcases mem_union.mp he with he|he
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp he; simp [hi]
  · obtain ⟨l,hl,hh⟩ := mem_biUnion.mp he; obtain ⟨s,hs,rfl⟩ := mem_image.mp hh
    exact ⟨page_at_pos hl (mem_range.mp hs).le,page_at_pos hl (mem_range.mp hs)⟩

theorem at_inj (l : Link) {k s j : ℕ} (hs : s ≤ k) (hj : j ≤ k) (he : l.atPos k s=l.atPos k j) : s=j := by
  unfold Link.atPos at he; split_ifs at he <;> cases l <;> simp_all <;> omega

@[simp] theorem at_zero (l : Link) (k : ℕ) : l.atPos k 0=l.start := by simp [Link.atPos]
@[simp] theorem at_last (l : Link) {k : ℕ} (hk : 0<k) : l.atPos k k=l.stop := by simp [Link.atPos,Nat.ne_of_gt hk]

end PP.PL
