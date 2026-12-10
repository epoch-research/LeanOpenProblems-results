import Submission.EG.Rows

/-! Greedy edge coloring and the unordered label bins of each matching. -/

namespace EG.SparseRows

/-- The canonical key of a (possibly reversed) segment. -/
def key (e : Edge) := edge e.1 e.2

def verts (e : Edge) : Finset ℕ := {e.1, e.2}

theorem key_eq {e : Edge} (h : e.1 ≤ e.2) : key e = e := by
  simp [key, edge, min_eq_left h, max_eq_right h]

theorem verts_key (e : Edge) : verts (key e) = verts e := by
  rcases le_total e.1 e.2 with h | h
  · rw [key_eq h]
  · simp [verts, key, edge, min_eq_right h, max_eq_left h, Finset.pair_comm]

/-- An edge incident to `v` has a key of the form `edge v u` for an actual neighbor `u`. -/
theorem incident {D : Finset ℕ} {J : Edges} (hJ : On D J) {e : Edge} (he : e ∈ J)
    {v : ℕ} (hv : v ∈ verts e) : ∃ u ∈ nbr D J v, edge v u = e := by
  obtain ⟨hx, hy, hlt⟩ := hJ e he
  have hkey : edge e.1 e.2 = e := key_eq hlt.le
  simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨e.2, Finset.mem_filter.mpr ⟨hy, by rwa [hkey]⟩, hkey⟩
  · rw [edge_comm] at hkey
    exact ⟨e.1, Finset.mem_filter.mpr ⟨hx, by rwa [hkey]⟩, hkey⟩

/-- Two edges of the same color cannot meet unless they are the same edge. -/
private def Proper (K : Edges) (c : Edge → ℕ) :=
  ∀ a ∈ K, ∀ b ∈ K, c a = c b → ∀ v ∈ verts a, v ∈ verts b → a = b

private theorem color_sub {D : Finset ℕ} {J K : Edges} {d : ℕ} (hJ : On D J)
    (hd : ∀ x ∈ D, (nbr D J x).card ≤ d) (hK : K ⊆ J) :
    ∃ c : Edge → ℕ, (∀ e ∈ K, c e < 2*d+1) ∧ Proper K c := by
  induction K using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp [Proper]⟩
  | insert a K ha ih =>
    have haJ := hK (Finset.mem_insert_self a K)
    have hsub : K ⊆ J := Finset.subset_insert .. |>.trans hK
    obtain ⟨c, hc, hproper⟩ := ih hsub
    let used (v : ℕ) := (nbr D J v).image fun w => c (edge v w)
    have hsize (v : ℕ) (hv : v ∈ D) : (used v).card ≤ d := Finset.card_image_le.trans (hd v hv)
    have hroom : (used a.1 ∪ used a.2).card < (Finset.range (2*d+1)).card := by
      rw [Finset.card_range]
      have h := (Finset.card_union_le _ _).trans
        (Nat.add_le_add (hsize _ (hJ a haJ).1) (hsize _ (hJ a haJ).2.1))
      omega
    obtain ⟨z, hz, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hroom
    have avoid (b : Edge) (hb : b ∈ K) (v : ℕ) (hv : v ∈ verts a) (hw : v ∈ verts b) : c b ≠ z := by
      obtain ⟨w, hw', he⟩ := incident hJ (hsub hb) hw
      have hused : c b ∈ used v := Finset.mem_image.mpr ⟨w, hw', congrArg c he⟩
      intro hez
      rw [hez] at hused
      apply hfree
      simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_union_left _ hused
      · exact Finset.mem_union_right _ hused
    refine ⟨fun b => if b = a then z else c b, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | h
      · simpa using Finset.mem_range.mp hz
      · have hn : b ≠ a := fun he => ha (he ▸ h)
        simpa only [if_neg hn] using hc b h
    · intro b hb e he hbe v hv hw
      by_cases hb' : b = a <;> by_cases he' : e = a
      · exact hb'.trans he'.symm
      · subst b
        have heK := (Finset.mem_insert.mp he).resolve_left he'
        exact False.elim (avoid e heK v hv hw (by simpa [he'] using hbe.symm))
      · subst e
        have hbK := (Finset.mem_insert.mp hb).resolve_left hb'
        exact False.elim (avoid b hbK v hw hv (by simpa [hb'] using hbe))
      · exact hproper b ((Finset.mem_insert.mp hb).resolve_left hb') e
          ((Finset.mem_insert.mp he).resolve_left he') (by simpa [hb', he'] using hbe) v hv hw

/-- Within one bin the edges form a matching, all with the same unordered label pair. -/
structure Bin (D : Finset ℕ) (f : ℕ → ℕ) (i j : ℕ) (K : Edges) : Prop where
  onD : On D K
  matching : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (verts a) (verts b)
  labels : ∀ e ∈ K, edge (f e.1) (f e.2) = (i, j)

theorem Bin.mono {D f i j K A} (h : Bin D f i j K) (hA : A ⊆ K) : Bin D f i j A where
  onD e he := h.onD e (hA he)
  matching a ha b hb := h.matching a (hA ha) b (hA hb)
  labels e he := h.labels e (hA he)

abbrev Tag := ℕ × ℕ × ℕ

def palette (d t : ℕ) : Finset Tag := Finset.range (2*d+1) ×ˢ (Finset.range t ×ˢ Finset.range t)

theorem palette_card (d t : ℕ) : (palette d t).card = (2*d+1)*(t*t) := by simp [palette]

theorem label_bins {D : Finset ℕ} {J : Edges} {d t : ℕ} {f : ℕ → ℕ} (hJ : On D J)
    (hd : ∀ x ∈ D, (nbr D J x).card ≤ d) (hf : ∀ x ∈ D, f x < t) :
    ∃ tag : Edge → Tag, (∀ e ∈ J, tag e ∈ palette d t) ∧
      ∀ k : Tag, Bin D f k.2.1 k.2.2 (J.filter fun e => tag e = k) := by
  obtain ⟨c, hc, hp⟩ := color_sub hJ hd (Finset.Subset.refl J)
  let tag (e : Edge) : Tag := (c e, edge (f e.1) (f e.2))
  refine ⟨tag, ?_, ?_⟩
  · intro e he
    have hx := hf _ (hJ e he).1
    have hy := hf _ (hJ e he).2.1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hc e he), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((min_le_left ..).trans_lt hx), Finset.mem_range.mpr (max_lt hx hy)⟩⟩
  · intro k
    constructor
    · exact fun e he => hJ e (Finset.mem_filter.mp he).1
    · intro a ha b hb hn
      obtain ⟨haJ, hka⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbJ, hkb⟩ := Finset.mem_filter.mp hb
      exact Finset.disjoint_left.mpr fun v hv hw => hn (hp a haJ b hbJ
        (congrArg Prod.fst (hka.trans hkb.symm)) v hv hw)
    · intro e he
      exact congrArg Prod.snd (Finset.mem_filter.mp he).2

/-- Counting by the first endpoint suffices; no factor of two is needed later. -/
theorem edge_bound {D : Finset ℕ} {J : Edges} {d : ℕ} (hJ : On D J)
    (hd : ∀ x ∈ D, (nbr D J x).card ≤ d) : J.card ≤ D.card * d := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := D) (fun e he => (hJ e he).1)]
  apply Finset.sum_le_card_nsmul
  intro v hv
  refine le_trans (Finset.card_le_card_of_injOn Prod.snd (t := nbr D J v) ?_ ?_) (hd _ hv)
  · intro e he
    obtain ⟨heJ, rfl⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(hJ e heJ).2.1, by change key e ∈ J; rwa [key_eq (hJ e heJ).2.2.le]⟩
  · intro a ha b hb hab
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab

end EG.SparseRows
