import Submission.Route

namespace EP713
open Finset
open scoped Classical
variable {V : Type} {d : Finset V → ℝ} {G : SimpleGraph V} {L M : V} {k : ℕ} {r : Route V}
    {f : V → V} {c : ℕ → V} {x y : V}

namespace Route

@[simp] lemma mem_positions {v : V} : v ∈ r.positions k ↔ ∃ i, i ≤ k ∧ r.p i = v := by
  simp only [positions, mem_image, mem_range, Nat.lt_succ_iff]

@[simp] lemma mem_colors {v : V} : v ∈ r.colors k ↔ ∃ i, i < k ∧ r.c i = v := by
  simp only [colors, mem_image, mem_range]

@[simp] lemma mem_boxes {v : V} : v ∈ r.boxes k ↔ ∃ i, i < k ∧ r.t i = v := by
  simp only [boxes, mem_image, mem_range]

lemma mem_body {v : V} : v ∈ r.body k ↔ (∃ i, i ≤ k ∧ r.p i = v) ∨ (∃ i, i < k ∧ r.t i = v) := by
  simp only [body, mem_union, mem_positions, mem_boxes]

lemma p_mem (r : Route V) {i : ℕ} (h : i ≤ k) : r.p i ∈ r.body k := by
  exact mem_body.mpr (.inl ⟨i, h, rfl⟩)

lemma t_mem (r : Route V) {i : ℕ} (h : i < k) : r.t i ∈ r.body k := by
  exact mem_body.mpr (.inr ⟨i, h, rfl⟩)

lemma c_mem (r : Route V) {i : ℕ} (h : i < k) : r.c i ∈ r.colors k := by
  exact mem_colors.mpr ⟨i, h, rfl⟩

lemma boundary_sub (r : Route V) (k : ℕ) : r.boundary k ⊆ r.support k := by
  intro v hv
  simp only [boundary, mem_insert] at hv
  rcases hv with rfl | rfl | hv
  · exact mem_union_left _ (r.p_mem (Nat.zero_le k))
  · exact mem_union_left _ (r.p_mem le_rfl)
  · exact mem_union_right _ hv

lemma Neat.disj (h : r.Neat G L M k) : Disjoint (r.body k) (r.colors k) := by
  refine disjoint_left.mpr ?_
  intro v hv hc
  obtain ⟨j, hj, rfl⟩ := mem_colors.mp hc
  rcases mem_body.mp hv with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
  · exact h.pc i j hi hj e
  · exact h.tc i j hi hj e

lemma map_colors (r : Route V) (k : ℕ) (f : V → V) : (r.map f).colors k = (r.colors k).image f := by
  simp only [colors, map, image_image, Function.comp_def]

lemma map_body (r : Route V) (k : ℕ) (f : V → V) : (r.map f).body k = (r.body k).image f := by
  simp only [body, positions, boxes, map, image_union, image_image, Function.comp_def]

lemma map_boundary (r : Route V) (k : ℕ) (f : V → V) : (r.map f).boundary k = (r.boundary k).image f := by
  simp only [boundary, map_colors, image_insert]
  rfl

lemma map_support (r : Route V) (k : ℕ) (f : V → V) : (r.map f).support k = (r.support k).image f := by
  simp only [support, map_body, map_colors, image_union]

lemma Neat.map (h : r.Neat G L M k) (hf : Replica G d f) (hL : f L = L) (hM : f M = M) :
    (r.map f).Neat G L M k := by
  constructor
  · intro i hi
    have e : f (carrier L M i) = carrier L M i := by
      unfold carrier
      split <;> assumption
    rw [← e]
    exact hf.adj (h.on_car i hi)
  · exact fun i hi => hf.adj (h.left i hi)
  · exact fun i hi => hf.adj (h.right i hi)
  · exact fun i hi => hf.adj (h.center i hi)
  · exact fun i j hi hj e => h.pp i j hi hj (hf.inj e)
  · exact fun i j hi hj e => h.tt i j hi hj (hf.inj e)
  · exact fun i j hi hj e => h.cc i j hi hj (hf.inj e)
  · exact fun i j hi hj => hf.inj.ne (h.pt i j hi hj)
  · exact fun i j hi hj => hf.inj.ne (h.pc i j hi hj)
  · exact fun i j hi hj => hf.inj.ne (h.tc i j hi hj)
  · rw [map_support]
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨hl, hm⟩ := h.avoid w hw
    simpa only [hL, hM] using And.intro (hf.inj.ne hl) (hf.inj.ne hm)

lemma Live.map (h : r.Live d k) (hf : Replica G d f) : (r.map f).Live d k := by
  have lift_lt {A B : Finset V} (hlt : d A < d B) : d (A.image f) < d (B.image f) := by
    rwa [hf.dim, hf.dim]
  have endpoint (u : V) (hu : ∀ v ∈ r.body k, v ≠ u → d {u} < d {v,u}) :
      ∀ w ∈ (r.map f).body k, w ≠ f u → d {f u} < d {w,f u} := by
    rw [map_body]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    intro hne
    have hvu : v ≠ u := fun e => hne (congrArg f e)
    simpa only [image_singleton, image_insert] using lift_lt (hu v hv hvu)
  refine ⟨?_, ?_, endpoint _ h.start, endpoint _ h.finish⟩
  · rw [map_colors]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    simpa only [image_singleton] using (h.colors v hv).trans_eq (hf.dim {v}).symm
  · rw [map_body, map_colors]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    simpa only [image_insert] using lift_lt (h.body v hv)

lemma Live.p_pos (h : r.Live d k) (D : IsDim d) {i : ℕ} (hi : i ≤ k) : 0 < d {r.p i} := by
  linarith only [h.body _ (r.p_mem hi), D.add1 (r.p i) (r.colors k)]

end Route

lemma Link.map (h : Link G d L M k c x y) (hf : Replica G d f) (hL : f L = L) (hM : f M = M)
    (hc : ∀ v ∈ (range k).image c, f v = v) : Link G d L M k c (f x) (f y) := by
  obtain ⟨r, hn, hl, hx, hy, hcol⟩ := h
  refine ⟨r.map f, hn.map hf hL hM, hl.map hf, congrArg f hx, congrArg f hy, ?_⟩
  intro i hi
  change f (r.c i) = c i
  rw [hcol i hi]
  exact hc _ (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)

end EP713
