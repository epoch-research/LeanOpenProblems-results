import Submission.EG.CutDefs

/-! # Cutting a finite partial permutation into paths

A vertex of the partial permutation will stand for a right-to-left edge.
An increasing rank on the retained links rules out closed components. -/
namespace EG184.Local
open Finset
variable {U V : Type*}

/-- Join two nonempty vertex lists, inserting the link between them. -/
def join (s t : Track U) : Track U := ⟨s.src, s.rest ++ t.vs⟩

@[simp] theorem vs_join (s t : Track U) : (join s t).vs = s.vs ++ t.vs := rfl

theorem arcs_join (s t : Track U) : (join s t).arcs = s.arcs ++ (s.dst,t.src) :: t.arcs := by
  obtain ⟨a,L⟩ := s
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    change (a,b) :: (join ⟨b,L⟩ t).arcs = (a,b) :: _
    rw [ih]; simp only [Track.dst, List.getLastD_cons]; rfl

theorem chain_iff (t : Track U) (R : U → U → Prop) :
    t.vs.IsChain R ↔ ∀ z ∈ t.arcs, R z.1 z.2 := by
  obtain ⟨a,L⟩ := t
  induction L generalizing a with
  | nil => simp [Track.vs, Track.arcs]
  | cons b L ih =>
    change (a :: b :: L).IsChain R ↔ ∀ z ∈ (a,b) :: (Track.mk b L).arcs, _
    rw [List.isChain_cons_cons, List.forall_mem_cons, ← ih]; rfl

private theorem mem_prev_or_first (t : Track U) (b : U) (h : b ∈ t.vs) :
    b = t.src ∨ ∃ a, (a,b) ∈ t.arcs := by
  obtain ⟨a,L⟩ := t
  induction L generalizing a with
  | nil => exact Or.inl (List.mem_singleton.mp h)
  | cons c L ih =>
    rcases List.mem_cons.mp h with he | hm
    · exact Or.inl he
    rcases ih c hm with he | ⟨u,hu⟩
    · subst b; exact Or.inr ⟨a,List.mem_cons_self ..⟩
    · exact Or.inr ⟨u,List.mem_cons_of_mem _ hu⟩

private theorem mem_next_or_last (t : Track U) (b : U) (h : b ∈ t.vs) :
    b = t.dst ∨ ∃ a, (b,a) ∈ t.arcs := by
  obtain ⟨a,L⟩ := t
  induction L generalizing a with
  | nil => exact Or.inl (List.mem_singleton.mp h)
  | cons c L ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst b; exact Or.inr ⟨c,List.mem_cons_self ..⟩
    rcases ih c hm with he | ⟨u,hu⟩
    · exact Or.inl (by simpa only [Track.dst, List.getLastD_cons] using he)
    · exact Or.inr ⟨u,List.mem_cons_of_mem _ hu⟩

private theorem rank_ends (t : Track U) (r : U → ℕ)
    (h : ∀ e ∈ t.arcs, r e.1 < r e.2) : r t.src ≤ r t.dst := by
  obtain ⟨a,L⟩ := t
  induction L generalizing a with
  | nil => exact le_rfl
  | cons b L ih =>
    simpa only [Track.dst, List.getLastD_cons] using (h (a,b) (List.mem_cons_self ..)).le.trans
      (ih b fun e he => h e (List.mem_cons_of_mem _ he))

def units (F : Multiset (Track U)) := F.bind fun t => (t.vs : Multiset U)

/-- Every retained arrow occurs as one link, every unit occurs exactly once. -/
theorem split_perm [Fintype U] (σ : Equiv.Perm U) (r : U → ℕ) (S : Finset U)
    (hr : ∀ b ∈ S, r b < r (σ b)) :
    ∃ F : Multiset (Track U), units F = univ.val ∧
      arcsOf F = S.val.map (fun b => (b, σ b)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨univ.val.map (fun b => Track.mk b []), ?_, ?_⟩
    · simp [units, Track.vs, Multiset.bind_map]
      exact (Multiset.bind_singleton univ.val id).trans (Multiset.map_id _)
    · simp [arcsOf, Track.arcs, Track.vs, Multiset.bind_map]
  | @insert b S hb ih =>
    obtain ⟨F,hF,hA⟩ := ih (fun i hi => hr i (mem_insert_of_mem hi))
    have cover (i : U) : ∃ t ∈ F, i ∈ t.vs := by
      apply (Multiset.mem_bind (s := F) (f := fun t => (t.vs : Multiset U))).mp
      change i ∈ units F; rw [hF]; exact mem_univ _
    have memA {t : Track U} (ht : t ∈ F) {e : U × U} (he : e ∈ t.arcs) : e.1 ∈ S ∧ σ e.1 = e.2 := by
      have he' : e ∈ arcsOf F := Multiset.mem_bind.mpr ⟨t,ht,he⟩
      rw [hA] at he'
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp he'
      exact ⟨hi,rfl⟩
    obtain ⟨s,hs,hbs⟩ := cover b
    obtain ⟨t,ht,hbt⟩ := cover (σ b)
    have hlast : b = s.dst := (mem_next_or_last _ _ hbs).resolve_right (by
      rintro ⟨a,ha⟩; exact hb (memA hs ha).1)
    have hfirst : σ b = t.src := (mem_prev_or_first _ _ hbt).resolve_right (by
      rintro ⟨a,ha⟩; have h := memA ht ha; exact hb (σ.injective h.2 ▸ h.1))
    have hne : t ≠ s := by
      rintro rfl
      have hle := rank_ends t r fun e he => by
        obtain ⟨hi,hσ⟩ := memA ht he
        rw [← hσ]; exact hr _ (mem_insert_of_mem hi)
      exact (hr b (mem_insert_self ..)).not_ge (hfirst ▸ hlast ▸ hle)
    obtain ⟨F',hF'⟩ := Multiset.exists_cons_of_mem hs
    rw [hF', Multiset.mem_cons] at ht
    obtain ⟨F'',hF''⟩ := Multiset.exists_cons_of_mem (ht.resolve_left hne)
    refine ⟨join s t ::ₘ F'', ?_, ?_⟩
    · simpa only [hF', hF'', units, Multiset.cons_bind, vs_join, ← Multiset.coe_add,
        add_assoc] using hF
    · rw [hF', hF''] at hA
      simp only [arcsOf, Multiset.cons_bind] at hA ⊢
      rw [arcs_join, insert_val_of_notMem hb, Multiset.map_cons, ← hA, ← hlast, ← hfirst]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons, add_assoc]

/-- Read each unit as one edge. Adjacent units are joined by a connector. -/
def expand (R L : U → V) (t : Track U) : Track V :=
  ⟨R t.src, L t.src :: t.rest.flatMap fun b => [R b,L b]⟩

@[simp] theorem vs_expand (R L : U → V) (t : Track U) :
    (expand R L t).vs = t.vs.flatMap (fun b => [R b,L b]) := rfl

@[simp] theorem dst_expand (R L : U → V) (t : Track U) : (expand R L t).dst = L t.dst := by
  obtain ⟨b,T⟩ := t
  induction T generalizing b with
  | nil => rfl
  | cons c T ih => simpa only [expand, Track.dst, List.flatMap_cons, List.cons_append, List.nil_append, List.getLastD_cons] using ih c

theorem arcs_expand (R L : U → V) (t : Track U) : ((expand R L t).arcs : Multiset (V×V)) =
    (t.vs : Multiset U).map (fun b => (R b,L b)) +
    (t.arcs : Multiset (U×U)).map (fun e => (L e.1,R e.2)) := by
  obtain ⟨b,T⟩ := t
  induction T generalizing b with
  | nil => rfl
  | cons c T ih =>
    change (R b,L b) ::ₘ (L b,R c) ::ₘ ((expand R L ⟨c,T⟩).arcs : Multiset _) =
      ((b ::ₘ ((Track.mk c T).vs : Multiset U)).map _) + (((b,c) ::ₘ ((Track.mk c T).arcs : Multiset _)).map _)
    rw [ih]; simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]; apply Multiset.cons_swap

theorem assets_expand (R L : U → V) (F : Multiset (Track U)) :
    arcsOf (F.map (expand R L)) = (units F).map (fun b => (R b,L b)) +
      (arcsOf F).map (fun e => (L e.1,R e.2)) := by
  simp only [arcsOf, Multiset.bind_map, arcs_expand, Multiset.bind_add, units, Multiset.map_bind]

end EG184.Local
