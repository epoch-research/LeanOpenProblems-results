import Submission.EG184.Pure184Tiles

/-! Conflict coloring by ordered part-pair, or by the one normal part of a fork. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Pure184

variable {A K V : Type*}

/-- Greedy conflict coloring, with a different palette size in each fiber. -/
theorem fiber_color (T : Finset A) (key : A → K) (bound : K → ℕ) (s : A → Finset V)
    (enough : ∀ a ∈ T, (T.filter (fun b ↦ key b = key a ∧ ¬Disjoint (s a) (s b))).card < bound (key a)) :
    ∃ col : A → ℕ, (∀ a ∈ T, col a < bound (key a)) ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → key a = key b → col a = col b → Disjoint (s a) (s b) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    have less (t) := (Finset.card_le_card (Finset.filter_subset_filter (fun b ↦ key b = key t ∧ ¬Disjoint (s t) (s b))
      (Finset.subset_insert a T)))
    obtain ⟨col,hc,sep⟩ := ih (fun t ht ↦ (less t).trans_lt (enough t (Finset.mem_insert_of_mem ht)))
    let conflict := T.filter fun b ↦ key b = key a ∧ ¬Disjoint (s a) (s b)
    have hlt : (conflict.image col).card < (Finset.range (bound (key a))).card := by
      rw [Finset.card_range]; exact Finset.card_image_le.trans_lt ((less a).trans_lt (enough a (Finset.mem_insert_self ..)))
    obtain ⟨c,hc',hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update col a c,?_,?_⟩
    · intro b hb; rcases Finset.mem_insert.mp hb with rfl|h
      · simpa using Finset.mem_range.mp hc'
      · simpa only [Function.update_of_ne (ne_of_mem_of_not_mem h ha)] using hc b h
    have newsep (b) (hb : b ∈ T) (hk : key a = key b) (hcol : c = col b) : Disjoint (s a) (s b) := by
      by_contra hbad
      exact hn (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hk.symm,hbad⟩,hcol.symm⟩)
    intro b hb d hd hne hk hcol
    rcases Finset.mem_insert.mp hb with rfl|hbT <;> rcases Finset.mem_insert.mp hd with rfl|hdT
    · exact (hne rfl).elim
    · exact newsep _ hdT hk (by simpa only [Function.update_self,Function.update_of_ne hne.symm] using hcol)
    · exact (newsep _ hbT hk.symm (by simpa only [Function.update_self,Function.update_of_ne hne] using hcol.symm)).symm
    · apply sep b hbT d hdT hne hk
      simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hbT ha),Function.update_of_ne (ne_of_mem_of_not_mem hdT ha)] using hcol

/-- A family of nonempty, edge-disjoint subsets of an inventory has size at
most the inventory. Applies also after filtering by a prescribed incidence. -/
theorem card_by_witness {B : Type*} (T : Finset A) (E : Finset B) (s : A → Finset B)
    (sep : (T : Set A).PairwiseDisjoint s) (hit : ∀ a ∈ T, ∃ e ∈ s a, e ∈ E) : T.card ≤ E.card := by
  classical
  choose w hw using fun a : T ↦ hit a a.prop
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
    (fun a : T ↦ (⟨w a,(hw a).2⟩ : E)) (by
      intro a b he
      by_contra hn
      have hd := sep a.prop b.prop (fun eq ↦ hn (Subtype.ext eq))
      have e : w a = w b := congrArg Subtype.val he
      exact Finset.disjoint_left.mp hd (hw a).1 (e.symm ▸ (hw b).1))

variable [Fintype V] {g : ℕ}
noncomputable def hot (F : SimpleGraph V) (r : ℕ) := Finset.univ.filter (r < F.degree ·)

theorem hot_count (F : SimpleGraph V) (r : ℕ) : (hot F r).card*r ≤ 2*F.edgeFinset.card := by
  classical
  calc _ = ∑ _ ∈ hot F r, r := by simp
       _ ≤ ∑ v ∈ hot F r, F.degree v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2.le
       _ ≤ ∑ v, F.degree v := Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
       _ = _ := F.sum_degrees_eq_twice_card_edges

noncomputable def palette (f : V → Fin g) (r : ℕ) : (Fin g × Fin g) ⊕ Fin g → ℕ
  | .inl _ => 2*r+1
  | .inr c => 2*r+(Finset.univ.filter (f · = c)).card+1

theorem card_palette (f : V → Fin g) (r : ℕ) :
    Fintype.card (Σ k, Fin (palette f r k)) = g^2*(2*r+1)+g*(2*r+1)+Fintype.card V := by
  classical
  have h : (∑ c : Fin g, (Finset.univ.filter (f · = c)).card) = Fintype.card V :=
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := f) (by simp)).symm
  rw [Fintype.card_sigma]
  simp_rw [show ∀ k, Fintype.card (Fin (palette f r k)) = palette f r k from fun k ↦ Fintype.card_fin ..]
  rw [Fintype.sum_sum_type]; simp only [palette]
  simp [Finset.sum_add_distrib,h,pow_two]; ring

/-- The number of disjoint classes for forks sums to `O(g*r+n)`, even when a
single hot center has very large degree. -/
theorem color_tiles (F : SimpleGraph V) (f : V → Fin g) (r : ℕ) (T : Finset (Tile V))
    (good : ∀ t ∈ T, t.Good f (hot F r)) (sep : (T : Set (Tile V)).PairwiseDisjoint Tile.edges)
    (sub : T.biUnion Tile.edges ⊆ F.edgeFinset) :
    ∃ col : T → (Σ k, Fin (palette f r k)), (∀ t, (col t).1 = t.val.key f) ∧
      ∀ a b : T, a ≠ b → col a = col b → Disjoint a.val.verts b.val.verts := by
  classical
  let atV (v : V) := T.filter fun t ↦ v ∈ t.verts
  have deg (v : V) : (atV v).card ≤ F.degree v := by
    rw [←F.card_incidenceFinset_eq_degree]
    apply card_by_witness _ _ Tile.edges (sep.subset (Finset.filter_subset ..))
    intro t ht
    obtain ⟨e,he,hev⟩ := t.incident (Finset.mem_filter.mp ht).2
    exact ⟨e,he,(F.mem_incidenceFinset ..).mpr ⟨mem_edgeFinset.mp (sub (Finset.mem_biUnion.mpr
      ⟨t,(Finset.mem_filter.mp ht).1,he⟩)),hev⟩⟩
  let centers (h : V) (c : Fin g) := T.filter fun t ↦ ∃ x y, t = .fork x h y ∧ f x = c
  have centerBound (h : V) (c : Fin g) : (centers h c).card ≤ (Finset.univ.filter (f · = c)).card := by
    let pick : Tile V → V | .edge x _ | .fork x _ _ => x
    apply Finset.card_le_card_of_injOn pick
    · intro t ht; obtain ⟨x,y,rfl,e⟩ := (Finset.mem_filter.mp ht).2; simp [pick,e]
    · intro t ht u hu eq
      obtain ⟨x,y,rfl,e⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨x',y',rfl,e'⟩ := (Finset.mem_filter.mp hu).2
      change x = x' at eq; subst x'
      by_contra ne
      exact Finset.disjoint_left.mp (sep (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hu).1 ne)
        (show s(x,h) ∈ (Tile.fork x h y).edges by simp [Tile.edges]) (by simp [Tile.edges])
  have normal (v : V) (hv : v ∉ hot F r) : (atV v).card ≤ r :=
    (deg v).trans (by simpa [hot] using hv)
  have enough (t) (ht : t ∈ T) : (T.filter (fun u ↦ u.key f = t.key f ∧ ¬ Disjoint t.verts u.verts)).card < palette f r (t.key f) := by
    cases t with
    | edge x y =>
      obtain ⟨_,hx,hy⟩ := good _ ht
      have inc : T.filter (fun u ↦ u.key f = (Tile.edge x y).key f ∧ ¬ Disjoint (Tile.edge x y).verts u.verts) ⊆ atV x ∪ atV y := by
        intro u hFilt; obtain ⟨hu,_,hd⟩ := Finset.mem_filter.mp hFilt
        obtain ⟨v,hv,hv'⟩ := Finset.not_disjoint_iff.mp hd
        simp only [Tile.verts,Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,hv'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,hv'⟩)
      have h := (Finset.card_le_card inc).trans ((Finset.card_union_le ..).trans (Nat.add_le_add (normal x hx) (normal y hy)))
      change _ < 2*r+1; omega
    | fork x h y =>
      obtain ⟨_,hx,hy,hh,_⟩ := good _ ht
      have inc : T.filter (fun u ↦ u.key f = (Tile.fork x h y).key f ∧ ¬ Disjoint (Tile.fork x h y).verts u.verts) ⊆
          (atV x ∪ atV y) ∪ centers h (f x) := by
        intro u hFilt; obtain ⟨hu,hk,hd⟩ := Finset.mem_filter.mp hFilt
        obtain ⟨v,hv,hv'⟩ := Finset.not_disjoint_iff.mp hd
        simp only [Tile.verts,Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl|rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,hv'⟩))
        · apply Finset.mem_union_right _; apply Finset.mem_filter.mpr ⟨hu,?_⟩
          cases u with
          | edge => simp [Tile.key] at hk
          | fork a b d =>
            obtain ⟨_,ha,hd',_,_⟩ := good _ hu
            simp only [Tile.verts,Finset.mem_insert,Finset.mem_singleton] at hv'
            have eq : v = b := (hv'.resolve_left (fun e ↦ ha (e ▸ hh))).resolve_right (fun e ↦ hd' (e ▸ hh))
            subst b; exact ⟨a,d,rfl,Sum.inr.inj hk⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,hv'⟩))
      have h1 := (Finset.card_union_le ..).trans (Nat.add_le_add (normal x hx) (normal y hy))
      have h2 := (Finset.card_le_card inc).trans ((Finset.card_union_le ..).trans (Nat.add_le_add h1 (centerBound h (f x))))
      change _ < 2*r+_+1; omega
  obtain ⟨col,hc,hs⟩ := fiber_color T (Tile.key f) (palette f r) Tile.verts (by
    intro t ht; convert enough t ht using 1; congr 1; ext; simp)
  refine ⟨fun t ↦ ⟨t.val.key f, col t.val, hc t t.prop⟩,fun _ ↦ rfl,?_⟩
  intro a b ne eq
  exact hs a a.prop b b.prop (fun h ↦ ne (Subtype.ext h)) (congrArg Sigma.fst eq)
    (congrArg (fun z : Σ k, Fin (palette f r k) ↦ z.2.val) eq)

end EG184Work.Pure184
