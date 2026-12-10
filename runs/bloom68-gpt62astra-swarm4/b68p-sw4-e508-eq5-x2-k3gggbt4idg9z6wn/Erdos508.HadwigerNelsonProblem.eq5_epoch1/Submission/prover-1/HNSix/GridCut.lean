import Submission.HNSix.GridGeometry

/-! Localization of the perimeter chain, first to closed blocks and then to their
actual owners. The second sum matters: the center map need not be injective. -/
namespace HNSix.Degree.Grid
open Set Metric Topology Blocks
open scoped Classical
noncomputable section

abbrev liftCluster {I : Type*} (K : I → Set Domain) (i : I) : Set ℂ := Subtype.val '' K i

/-- The portions of the two-scale mesh output used by the parity argument. -/
structure Cut (n : ℕ) (I B : Type*) (K : I → Set Domain) (hue : I → H) (W : ℂ → H → H → Prop) where
  hn : 0 < n
  label : Vertex n → I
  mem_label : ∀ u, point hn u ∈ K (label u)
  A : B → Set Domain
  closed : ∀ b, IsClosed (A b)
  separate : Pairwise fun b c => Disjoint (A b) (A c)
  owner : B → Domain
  near : ∀ b z, z ∈ A b → dist z.val (owner b).val < 1
  incident : ∀ b i, (A b ∩ K i).Nonempty → owner b ∈ K i
  two : ∀ k, (box n k ∩ exterior A).Nonempty → (hits K (box n k)).ncard ≤ 2
  front : ∀ b k, (box n k ∩ frontier (A b)).Nonempty →
    ∀ i ∈ hits K (box n k), ∀ j ∈ hits K (box n k), ¬ W (owner b).val (hue i) (hue j)

/-- Sum of an arbitrary selection of chains. -/
def part {B I : Type*} [Fintype B] (P : B → Prop) (c : B → I → I → Bit) (i j : I) : Bit :=
  ∑ b, if P b then c b i j else 0

section Part
variable {B I : Type*} [Fintype B] {P : B → Prop} {c : B → I → I → Bit}

theorem part_ne {i j} (hn : part P c i j ≠ 0) : ∃ b, P b ∧ c b i j ≠ 0 := by
  by_contra! h
  apply hn (Finset.sum_eq_zero ?_)
  intro b _; by_cases hp : P b <;> simp [hp,h]

theorem part_symm (hs : ∀ b i j, c b i j = c b j i) (i j : I) : part P c i j = part P c j i := by
  simp only [part,hs _ i j]

theorem part_diag (hd : ∀ b i, c b i i = 0) (i : I) : part P c i i = 0 := by simp [part, hd]

theorem part_row [Fintype I] (hr : ∀ b i, ∑ j, c b i j = 0) (i : I) : ∑ j, part P c i j = 0 := by
  unfold part; rw [Finset.sum_comm]; apply Finset.sum_eq_zero
  intro b _; by_cases hp : P b <;> simp [hp,hr]

end Part

namespace Cut
variable {I B : Type*} {K : I → Set Domain} {n : ℕ} {hue : I → H} {W : ℂ → H → H → Prop}
variable (g : Cut n I B K hue W)

abbrev active (b : B) (k : Cell n) := box n k ⊆ interior (g.A b)

def block (b : B) := part (g.active b) (chain g.label)
def raw [Fintype B] (x : ℂ) := part (fun b => (g.owner b).val = x) g.block
noncomputable def marks [Fintype B] := Finset.univ.image (fun b => (g.owner b).val)

theorem corner_hit (k : Cell n) (u : Vertex n) (hu : Corner k u) : g.label u ∈ hits K (box n k) :=
  ⟨point g.hn u,corner_mem g.hn hu,g.mem_label u⟩

theorem active_unique {b c : B} {k : Cell n} (hb : g.active b k) (hc : g.active c k) : b = c := by
  by_contra h
  obtain ⟨z,hz⟩ := box_nonempty g.hn k
  exact disjoint_left.mp (g.separate h) (interior_subset (hb hz)) (interior_subset (hc hz))

theorem block_incident {b : B} {i j : I} (hn : g.block b i j ≠ 0) : g.owner b ∈ K i ∧ g.owner b ∈ K j := by
  obtain ⟨k,ha,hk⟩ := part_ne hn
  obtain ⟨hi,hj⟩ := chain_support (g.corner_hit k) hk
  have inc (t : I) (ht : t ∈ hits K (box n k)) : g.owner b ∈ K t := by
    obtain ⟨z,hz,hzt⟩ := ht
    exact g.incident b t ⟨z,interior_subset (ha hz),hzt⟩
  exact ⟨inc _ hi,inc _ hj⟩

theorem raw_incident [Fintype B] {x : ℂ} {i j : I} (hn : g.raw x i j ≠ 0) :
    x ∈ liftCluster K i ∧ x ∈ liftCluster K j := by
  obtain ⟨b,hb,hn'⟩ := part_ne hn
  have h := g.block_incident hn'
  exact ⟨⟨_,h.1,hb⟩,⟨_,h.2,hb⟩⟩

/-- The total over *distinct* marks includes precisely one copy of every block. -/
theorem sum_owners [Fintype B] (i j : I) : ∑ x ∈ g.marks, g.raw x i j = ∑ b, g.block b i j := by
  classical
  unfold raw part
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have hb : (g.owner b).val ∈ g.marks := Finset.mem_image_of_mem _ (Finset.mem_univ b)
  simp [hb]

/-- A nonzero cell is in exactly one block interior; discarded exterior cells have zero chain. -/
theorem sum_raw [Fintype I] [Fintype B] (i j : I) :
    ∑ x ∈ g.marks, g.raw x i j = ∑ k, chain g.label k i j := by
  rw [g.sum_owners]; unfold block part; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rcases box_cases g.hn g.closed g.separate k with ⟨b,hb⟩ | he
  · rw [Finset.sum_eq_single b]
    · exact if_pos hb
    · intro c _ hcb; exact if_neg (fun hc => hcb (g.active_unique hc hb))
    · simp
  · have hz := chain_eq_zero_of_two (g.corner_hit k) (g.two k he) i j
    simp [hz]

/-- If a masked cell value on each side can be read off from the side itself,
the sum of all masked perimeters is its masked outer boundary. -/
private theorem mask_rim {n} (P : Cell n → Prop) (E M : Vertex n → Vertex n → Bit)
    (he : ∀ k u v, Corner k u → Corner k v → M u v = if P k then E u v else 0) :
    ∑ k, (if P k then rim (hor id E) (ver id E) k else 0) = border (hor id M) (ver id M) := by
  rw [← sum_rim]
  apply Finset.sum_congr rfl
  intro k _
  simp only [rim,hor,ver,id_eq]
  rw [he k _ _ ⟨.inl rfl,.inl rfl⟩ ⟨.inr rfl,.inl rfl⟩,
    he k _ _ ⟨.inl rfl,.inr rfl⟩ ⟨.inr rfl,.inr rfl⟩,
    he k _ _ ⟨.inl rfl,.inl rfl⟩ ⟨.inl rfl,.inr rfl⟩,
    he k _ _ ⟨.inr rfl,.inl rfl⟩ ⟨.inr rfl,.inr rfl⟩]
  by_cases h : P k <;> simp [h]

/-- For a weak test pair, the masked value can be read at the first grid endpoint.
Indeed a cell containing that interior endpoint but not wholly interior hits the
relative frontier, where both endpoint labels are tested (in either order). -/
theorem block_noWeak {b : B} (hc : (g.owner b).val ∈ Core 1) {i j : I}
    (hw : W (g.owner b).val (hue i) (hue j)) : g.block b i j = 0 := by
  let E := fun u v : Vertex n => edge (g.label u) (g.label v) i j
  let M := fun u v : Vertex n => if point g.hn u ∈ interior (g.A b) then E u v else 0
  have side (k : Cell n) (u v : Vertex n) (hu : Corner k u) (hv : Corner k v) :
      M u v = if g.active b k then E u v else 0 := by
    have huc := corner_mem g.hn hu
    by_cases hact : g.active b k
    · simp [M,hact,hact huc]
    by_cases h₀ : point g.hn u ∈ interior (g.A b)
    · simp only [M,h₀,if_true,if_neg hact]
      by_contra he
      have fr := meets_frontier (box_preconnected k) ⟨_,huc,h₀⟩ hact
      have f := g.front b k fr
      rcases edge_support he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact f _ (g.corner_hit k u hu) _ (g.corner_hit k v hv) hw
      · exact f _ (g.corner_hit k v hv) _ (g.corner_hit k u hu) hw
    · simp [M,h₀,hact]
  calc g.block b i j = border (hor id M) (ver id M) := mask_rim (g.active b) E M side
    _ = 0 := by
      apply border_zero
      intro u v hu _
      apply if_neg
      intro h
      have hnear := g.near b _ (interior_subset h)
      rw [dist_comm] at hnear
      exact (border_far g.hn hc hu).not_gt hnear

theorem raw_noWeak [Fintype B] {x : ℂ} (hc : x ∈ Core 1) {i j : I} (hn : g.raw x i j ≠ 0) :
    ¬ W x (hue i) (hue j) := by
  obtain ⟨b,rfl,hb⟩ := part_ne hn
  exact fun hw => hb (g.block_noWeak hc hw)

/-- Summing at a fixed pair tests the outer boundary at the delta function for that pair. -/
theorem cancel [Fintype I] [Fintype B] (p : I → ℂ)
    (hp : ∀ i, ∀ z ∈ liftCluster K i, dist (p i) z ≤ (0.578 : ℝ))
    {x : ℂ} (hx : x ∈ g.marks) (hc : x ∈ Core 4) {i j : I} (hn : g.raw x i j ≠ 0) :
    ∃ y ∈ g.marks, y ≠ x ∧ g.raw y i j ≠ 0 := by
  classical
  have hi := (g.raw_incident hn).1
  have miss (u : Vertex n) (hu : OnBorder u) : g.label u ≠ i := by
    intro eq
    have hmem : (point g.hn u).val ∈ liftCluster K i := ⟨_,eq ▸ g.mem_label u,rfl⟩
    have hfar := border_far g.hn hc hu
    have ht := dist_triangle x (p i) (point g.hn u).val
    rw [dist_comm x (p i)] at ht
    linarith [hp i x hi,hp i _ hmem]
  have hz : ∑ y ∈ g.marks, g.raw y i j = 0 := by
    rw [g.sum_raw]; simp only [chain]; rw [sum_rim]
    apply border_zero (fun u v => edge (g.label u) (g.label v) i j)
    intro u v hu hv
    by_contra he
    rcases edge_support he with h|h
    · exact miss u hu h.1.symm
    · exact miss v hv h.1.symm
  by_contra! hh
  exact hn ((Finset.sum_eq_single_of_mem x hx hh).symm.trans hz)

end Cut
end
end HNSix.Degree.Grid
