import Submission.OuterData
import Submission.TripleFramesBatches

/-! # Vertex-disjoint small batches of exterior triples in each class -/

namespace EG184.TripleData

variable {g : Region} (P : TripleData g)

/-- The first port identifies the unique class of both ports. -/
theorem frame_part {t : Trip} (ht : t ∈ P.tr) :
    g.part t.x ∈ g.us ∧ t.x ∈ g.part t.x ∧ t.y ∈ g.part t.x := by
  obtain ⟨U, hu, hx, hy⟩ := (P.ports t ht).2.2
  rw [g.part_eq hu hx]; exact ⟨hu,hx,hy⟩

/-- The three incidences of a triple are not interchangeable: only its middle is outside. -/
private theorem whereabouts {t : Trip} (ht : t ∈ P.tr) : t.x ∈ g.W ∧ t.y ∈ g.W ∧ t.b ∉ g.W := by
  obtain ⟨hu,hx,hy⟩ := P.frame_part ht
  exact ⟨(Finset.mem_sdiff.mp (g.cls.class_sub hu hx)).1, (Finset.mem_sdiff.mp (g.cls.class_sub hu hy)).1,
    fun h => (Finset.mem_sdiff.mp (P.ports t ht).2.1).2 (Finset.mem_union_left _ h)⟩

theorem verts_nodup {t : Trip} (ht : t ∈ P.tr) : t.verts.Nodup := by
  obtain ⟨hx,hy,hb⟩ := P.whereabouts ht
  have hn := (P.ports t ht).1
  simp only [Trip.verts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, not_false_eq_true, and_true]
  grind

/-- Triples indexed by the class of their first port; these are fibers of a function. -/
noncomputable def classTr (U : Finset ℕ) := P.tr.filter fun t => g.part t.x = U

theorem classTr_spec {U : Finset ℕ} {t : Trip} (ht : t ∈ P.classTr U) :
    t ∈ P.tr ∧ t.x ∈ U ∧ t.y ∈ U := by
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp ht
  exact ⟨hm, he ▸ (P.frame_part hm).2⟩

private abbrev uses (w : ℕ) (t : Trip) := w = t.x ∨ w = t.y

/-- A class contains at most `|U| * D` triples, by charging just the first port. -/
theorem classTr_card (U : Finset ℕ) : (P.classTr U).card ≤ g.D * U.card := by
  apply Finset.card_le_mul_card_image_of_maps_to (f := Trip.x) (fun _ ht => (P.classTr_spec ht).2.1)
  intro w _
  refine (Finset.card_le_card ?_).trans (P.load w)
  intro t ht
  obtain ⟨htU, hw⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨(P.classTr_spec htU).1, Or.inl hw.symm⟩

/-- Even counting the triple itself, only the two port fibers and the one center
fiber can conflict. Cross port/center coincidences are impossible. -/
theorem conflict_bound {U : Finset ℕ} (hu : U ∈ g.us) {t : Trip} (ht : t ∈ P.classTr U) :
    open scoped Classical in
    ((P.classTr U).filter fun r => ¬ t.verts.Disjoint r.verts).card ≤ 2*g.D + U.card := by
  classical
  let A := P.tr.filter (uses t.x)
  let B := P.tr.filter (uses t.y)
  let C := P.tr.filter fun r => r.b = t.b ∧ r.x ∈ U
  have sub : (P.classTr U).filter (fun r => ¬ t.verts.Disjoint r.verts) ⊆ A ∪ B ∪ C := by
    intro r hr
    obtain ⟨hrU, hnd⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr', hrx, _⟩ := P.classTr_spec hrU
    by_contra h
    have hx : ¬ uses t.x r := fun e => h (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hr', e⟩)))
    have hy : ¬ uses t.y r := fun e => h (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hr', e⟩)))
    have hc : r.b ≠ t.b := fun e => h (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr', e, hrx⟩))
    obtain ⟨hxw, hyw, hb⟩ := P.whereabouts (P.classTr_spec ht).1
    obtain ⟨hrxw, hryw, hrb⟩ := P.whereabouts hr'
    apply hnd
    unfold uses at hx hy
    simp only [Trip.verts, List.disjoint_cons_left, List.mem_cons, List.not_mem_nil, or_false,
      List.disjoint_nil_left, and_true]
    grind
  calc _ ≤ (A ∪ B ∪ C).card := Finset.card_le_card sub
       _ ≤ A.card + B.card + C.card := (Finset.card_union_le ..).trans
         (Nat.add_le_add_right (Finset.card_union_le ..) _)
       _ ≤ _ := by
         have hx : A.card ≤ g.D := P.load t.x
         have hy : B.card ≤ g.D := P.load t.y
         have hb : C.card ≤ U.card := P.center U hu t.b
         omega

set_option exponentiation.threshold 10000 in
private theorem capacity_pos (g : Region) : 0 < g.D := by
  have hp : 0 < g.p := lt_of_lt_of_le (by decide) g.hp
  have h : g.p^16 ≤ g.p^10000 := Nat.pow_le_pow_right hp (by decide)
  exact Nat.div_pos (h.trans g.core.p_upper) (pow_pos hp _)

private theorem capacity_le {U : Finset ℕ} (hu : U ∈ g.us) : g.D ≤ U.card := by
  have hp : 0 < g.p := lt_of_lt_of_le (by decide) g.hp
  exact (Nat.div_le_div_left (Nat.pow_le_pow_right hp (by decide : 7 ≤ 16)) (pow_pos hp _)).trans
    (g.cls.class_size hu)

/-- Nonempty fibers of the returned label function are the batches of class `U`. -/
theorem class_batches {U : Finset ℕ} (hu : U ∈ g.us) :
    ∃ c : Trip → Fin (2*g.D + U.card + 1) × ℕ,
      ((P.classTr U).image c).card ≤ 5*U.card ∧
      (∀ z, ((P.classTr U).filter fun t => c t = z).card ≤ g.D) ∧
      ∀ a ∈ P.classTr U, ∀ b ∈ P.classTr U, a ≠ b → c a = c b → a.verts.Disjoint b.verts := by
  classical
  let R (a b : Trip) := ¬ a.verts.Disjoint b.verts
  obtain ⟨c, hcount, hcap, hp⟩ := Batching.bounded_batches (P.classTr U) R (by intro a b h hn; exact h hn.symm)
    (fun _ ht => P.conflict_bound hu ht) (capacity_pos g)
  refine ⟨c, ?_, hcap, fun a ha b hb hn he => not_not.mp (hp a ha b hb hn he)⟩
  have hd := capacity_le hu
  have h0 := capacity_pos g
  have hdiv := Nat.div_le_of_le_mul (P.classTr_card U)
  omega

end EG184.TripleData
