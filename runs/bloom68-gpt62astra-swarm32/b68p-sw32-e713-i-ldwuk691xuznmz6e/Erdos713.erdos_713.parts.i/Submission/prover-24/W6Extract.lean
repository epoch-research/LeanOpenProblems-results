import Submission.W6Adapter
import Submission.WClosed
import Submission.WPattern

/-! Convert closed-terminal models to the bundled interface. -/
namespace Erdos713.W6Table
open Function
variable {U V X Y D : Type*} {R : U → V → Prop} {t : Finset (X × Y × D)}
lemma model_point_injective {m} (f : Frame R t) (A : Fin m → Arrangement t)
    (hA : Pairwise fun i j ↦ (A i).Separated (A j)) (hopen : ∀ i, (A i).term₁ ≠ (A i).term₂) :
    Injective (modelOfSeq f A hA).point := by
  intro p q h
  obtain e | ⟨r, i, j, h', rfl, rfl⟩ := (modelOfSeq f A hA).onlyEnds p q h
  · exact e
  rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    have hh := f.pt.injective h <;>
    change prD (X:=X) (Y:=Y) (D:=D) _ = prD _ at hh <;>
    apply False.elim <;> apply hopen r
  · exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hh))
  · exact (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hh))).symm

def Model.toPack {m} {I : Pt m → Ln m → Prop} (m₀ : Model m R)
    (hI : ∀ p l, I p l → CoreInc p l) : WClosed.Pack I R where
  point := m₀.point
  line := m₀.line
  onlyEnds := by
    intro p q e
    obtain h | ⟨r,i,j,h,rfl,rfl⟩ := m₀.onlyEnds p q e
    · exact Or.inl h
    · apply Or.inr; use r
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
  map_inc p l h := m₀.map_inc p l (hI p l h)
theorem pattern_coreInc {m : ℕ} (p : Pt m) (l : Ln m) (h : WPattern.Inc p l) : CoreInc p l := by
  rcases p with u | ⟨r, i⟩ <;> rcases l with a | ⟨s, j⟩
  · trivial
  · suffices ¬ WPattern.baseInc 0 (Fin.natAdd 3 j) from this h.1
    fin_cases j <;> decide
  · suffices WPattern.baseInc i.succ (a.castAdd 6) → a = axIdx i from this h.1
    fin_cases i <;> fin_cases a <;> decide
  · by_cases e : r = s
    · refine ⟨e, ?_⟩
      suffices WPattern.baseInc i.succ (Fin.natAdd 3 j) →
          i = firstPt j ∨ i = secondPt j ∨ i = thirdPt j from this h.1
      fin_cases i <;> fin_cases j <;> decide
    · exact (e h.2).elim


/-- The concrete bundle lift can now consume a table directly. -/
theorem closed_pack_of_list {m : ℕ} (f : Frame R t) (P : List (Arrangement t))
    (h : P.length = m) (hs : P.Pairwise Arrangement.Separated) :
    Nonempty (WClosed.Pack (@WPattern.Inc m) R) :=
  (model_of_list f P h hs).map (fun z ↦ z.toPack pattern_coreInc)

theorem open_copy_of_list {m : ℕ} (f : Frame R t) (P : List (Arrangement t))
    (h : P.length = m) (hs : P.Pairwise Arrangement.Separated)
    (ho : ∀ a ∈ P, a.term₁ ≠ a.term₂) :
    ∃ (p : WPattern.Point m ↪ U) (l : WPattern.Line m ↪ V),
      ∀ i j, WPattern.Inc i j → R (p i) (l j) := by
  subst m
  have hs' : Pairwise fun i j ↦ (P.get i).Separated (P.get j) := by
    intro i j hne; rcases lt_or_gt_of_ne hne with h|h
    · exact List.pairwise_iff_get.mp hs i j h
    · obtain ⟨h1,h2,h3⟩ := List.pairwise_iff_get.mp hs j i h
      exact ⟨h1.symm, h2.symm,h3.symm⟩
  let g := modelOfSeq f P.get hs'
  refine ⟨⟨g.point, model_point_injective f P.get hs' fun i ↦ ho _ (P.get_mem _)⟩,
    g.line, fun i j h ↦ g.map_inc i j (pattern_coreInc _ _ h)⟩

open Finset SimpleGraph TripartiteFromTriangles
open scoped Classical
variable [Fintype X] [Fintype Y] [Fintype D]

/-- Direct local input for the rough frame lemma. -/
theorem closed_pack_of_dense {t : Finset (X × Y × D)} [ExplicitDisjoint t]
    (f : Frame R t) (ε : ℝ) (hn : 4 < triangleRemovalBound ε * size X Y D)
    (m : ℕ) (ht : ε * (size X Y D : ℝ)^2 + ((m*10*size X Y D:ℕ) : ℝ) ≤ #t) :
    Nonempty (WClosed.Pack (@WPattern.Inc m) R) := by
  obtain ⟨P,hL,hS⟩ := exists_pack ε hn m t ht
  exact closed_pack_of_list f P hL hS

/-- Removing the finitely many coordinates appearing in a patch costs O(N) table entries. -/
lemma restrict_loss {t : Finset (X × Y × D)} [ExplicitDisjoint t] (a : Arrangement t) :
    #t ≤ #(restrictTable t a.rows a.cols a.dirs) + 10 * size X Y D := by
  classical
  refine (loss t a.rows a.cols a.dirs).trans ?_
  have h1 : #a.rows ≤ 3 := by simpa [Arrangement.rows] using card_image_le (s := univ) (f := a.row)
  have h2 : #a.cols ≤ 3 := by simpa [Arrangement.cols] using card_image_le (s := univ) (f := a.col)
  have h3 : #a.dirs ≤ 4 := by
    have h := card_insert_le a.dir₁ {a.dir₂, a.term₁,a.term₂}; have h' := card_insert_le a.dir₂ {a.term₁,a.term₂}; have h'' := card_insert_le a.term₁ {a.term₂}; simp only [card_singleton] at h''; unfold Arrangement.dirs; omega
  calc
    _ ≤ _ + 3 * size X Y D + 3 * size X Y D + 4 * size X Y D := by gcongr <;> unfold size <;> omega
    _ = _ := by omega

private theorem separate_restrict (a : Arrangement t)
    (b : Arrangement (restrictTable t a.rows a.cols a.dirs)) : a.Separated b := by
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  · intro x hx hxx
    obtain ⟨y,d,hd⟩ := b.row_used hxx
    exact (mem_filter.mp hd).2.1 hx
  · intro y hy hyy
    obtain ⟨x,d,hd⟩ := b.col_used hyy
    exact (mem_filter.mp hd).2.2.1 hy
  · intro d hd hdd
    obtain ⟨x,y,h⟩ := b.dir_used hdd
    exact (mem_filter.mp h).2.2.2 hd

/-- Open-patch packing versus negligible deletion, without any lower density assumption. -/
theorem open_pack_or_delete (m : ℕ) (t : Finset (X × Y × D)) [ExplicitDisjoint t] :
    (∃ P : List (Arrangement t), P.length = m ∧ P.Pairwise Arrangement.Separated ∧
       ∀ a ∈ P, a.term₁ ≠ a.term₂) ∨
    ∃ u ⊆ t, #t ≤ #u + m*10*size X Y D ∧ ∀ a : Arrangement u, a.term₁ = a.term₂ := by
  classical
  induction m generalizing t with
  | zero => exact Or.inl ⟨[],rfl,.nil,by simp⟩
  | succ m ih =>
    by_cases h : ∃ a : Arrangement t, a.term₁ ≠ a.term₂
    · obtain ⟨a,ha⟩ := h
      let u := restrictTable t a.rows a.cols a.dirs
      have hus : u ⊆ t := filter_subset ..
      let _ := ExplicitDisjoint_mono hus
      obtain ⟨P,hlen,hpair,hopen⟩ | ⟨v,hv,hb,hclean⟩ := ih u
      · let lift : Arrangement u → Arrangement t := fun b ↦ b.mono hus
        refine Or.inl ⟨a :: P.map lift, by simp [hlen], List.pairwise_cons.mpr ⟨?_,?_⟩,?_⟩
        · intro c hc; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
          exact separate_restrict a b
        · rw [List.pairwise_map]; exact hpair
        · intro c hc
          rcases List.mem_cons.mp hc with rfl|hc
          · exact ha
          · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc; exact hopen b hb
      · refine Or.inr ⟨v, hv.trans hus, ?_, hclean⟩
        have b := restrict_loss a
        change #t ≤ #u + 10 * size X Y D at b
        calc
          #t ≤ (#v + m*10*size X Y D) + 10*size X Y D := b.trans (by gcongr)
          _ = #v + (m+1)*10*size X Y D := by ring
    · exact Or.inr ⟨t,Subset.rfl, Nat.le_add_right .., not_exists_not.mp h⟩

/-- If open shared-frame W6 cannot be hosted, delete few entries to make
all properly-labelled and geometrically distinct two-swaps close. -/
theorem delete_of_noHosted {t : Finset (X × Y × D)} [ExplicitDisjoint t]
    (f : Frame R t) (m : ℕ)
    (hno : ¬ ∃ (p : WPattern.Point m ↪ U) (l : WPattern.Line m ↪ V),
      ∀ i j, WPattern.Inc i j → R (p i) (l j)) :
    ∃ u ⊆ t, #t ≤ #u + m*10*size X Y D ∧ ∀ a : Arrangement u, a.term₁ = a.term₂ := by
  rcases open_pack_or_delete m t with ⟨P,hL,hS,hO⟩|h
  · exact (hno (open_copy_of_list f P hL hS hO)).elim
  · exact h

end Erdos713.W6Table
#print axioms Erdos713.W6Table.closed_pack_of_dense
#print axioms Erdos713.W6Table.delete_of_noHosted
