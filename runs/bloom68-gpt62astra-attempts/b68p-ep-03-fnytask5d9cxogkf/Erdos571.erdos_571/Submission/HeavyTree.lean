import Submission.HeavyCore

/-! # Planting the second apex, branches, and arms in the terminal-edge core -/

namespace E571.Heavy

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {Y : Finset V} {M : ℕ}

private theorem part_large (J : Core G Y M) (b : Bool) : M ≤ (J.part b).card := by
  obtain ⟨v,hv⟩ := J.ne (!b)
  simpa using (J.thick (!b) v hv).trans (Finset.card_filter_le ..)

/-- Plant abstract nodes in order of decreasing level. A non-root node has one
 previously planted parent. For injectivity, avoid host vertices across *both*
 sides, as well as the externally reserved set. -/
private theorem embed_tree {I : Type} [Fintype I] (J : Core G Y M) (F : Finset V)
    (level : I → ℕ) (side : I → Bool) (parent : I → I)
    (hpar : ∀ t, parent t ≠ t → level t < level (parent t) ∧ side (parent t) = !(side t))
    (hM : F.card + Fintype.card I < M) :
    ∃ g : I ↪ V, (∀ t, g t ∈ J.part (side t) ∧ g t ∉ F) ∧
      ∀ t, parent t ≠ t → G.Adj (g t) (g (parent t)) := by
  classical
  obtain ⟨v₀,_⟩ := J.ne false
  have fill (S : Finset I) : ∃ g : I → V, (∀ t ∈ S, g t ∈ J.part (side t) ∧ g t ∉ F) ∧
      Set.InjOn g S ∧ ∀ t ∈ S, parent t ∈ S → parent t ≠ t → G.Adj (g t) (g (parent t)) := by
    induction S using Finset.strongInductionOn with | _ S ih
    by_cases hne : S.Nonempty
    · obtain ⟨a,ha,hmin⟩ := S.exists_min_image level hne
      let T := S.erase a
      obtain ⟨g,hs,hg,hp⟩ := ih T (Finset.erase_ssubset ha)
      let used := F ∪ T.image g
      have hused : used.card < M := by
        apply lt_of_le_of_lt _ hM
        exact (Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_image_le.trans T.card_le_univ) _)
      let C := if parent a ∈ T then (J.part (side a)).filter (G.Adj (g (parent a))) else J.part (side a)
      have hc : M ≤ C.card := by
        dsimp only [C]; split_ifs with h
        · have hn := (Finset.mem_erase.mp h).1
          simpa only [(hpar a hn).2, Bool.not_not] using J.thick (side (parent a)) _ (hs (parent a) h).1
        · exact part_large J _
      obtain ⟨v,hv,hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card (hused.trans_le hc)
      have hvpart : v ∈ J.part (side a) := by
        dsimp only [C] at hv; split_ifs at hv <;> first | exact (Finset.mem_filter.mp hv).1 | exact hv
      have hvF : v ∉ F := fun hv => hfree (Finset.mem_union_left _ hv)
      have fresh {t} (ht : t ∈ T) : v ≠ g t := fun he => hfree (Finset.mem_union_right _ (he.symm ▸ Finset.mem_image_of_mem g ht))
      refine ⟨Function.update g a v, ?_, ?_, ?_⟩
      · intro t ht
        by_cases he : t = a
        · subst t; simpa using And.intro hvpart hvF
        · simpa only [Function.update_of_ne he] using hs t (Finset.mem_erase.mpr ⟨he,ht⟩)
      · intro t ht u hu he
        by_cases ht' : t = a <;> by_cases hu' : u = a
        · exact ht'.trans hu'.symm
        · subst t
          simp only [Function.update_self, Function.update_of_ne hu'] at he
          exact (fresh (Finset.mem_erase.mpr ⟨hu',hu⟩) he).elim
        · subst u
          simp only [Function.update_self, Function.update_of_ne ht'] at he
          exact (fresh (Finset.mem_erase.mpr ⟨ht',ht⟩) he.symm).elim
        · apply hg (Finset.mem_erase.mpr ⟨ht',ht⟩) (Finset.mem_erase.mpr ⟨hu',hu⟩)
          simpa only [Function.update_of_ne ht', Function.update_of_ne hu'] using he
      · intro t ht hpt hn
        by_cases he : t = a
        · subst t
          have hm : parent a ∈ T := Finset.mem_erase.mpr ⟨hn,hpt⟩
          rw [Function.update_self,Function.update_of_ne hn]
          exact ((Finset.mem_filter.mp (show v ∈ (J.part (side a)).filter (G.Adj (g (parent a))) by simpa [C,hm] using hv)).2).symm
        · have hpa : parent t ≠ a := by
            intro he
            have hl := (hpar t hn).1
            rw [he] at hl
            exact hl.not_ge (hmin t ht)
          rw [Function.update_of_ne he, Function.update_of_ne hpa]
          exact hp t (Finset.mem_erase.mpr ⟨he,ht⟩) (Finset.mem_erase.mpr ⟨hpa,hpt⟩) hn
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨fun _ => v₀,by simp,by simp,by simp⟩
  obtain ⟨g,hs,hg,hp⟩ := fill Finset.univ
  exact ⟨⟨g,fun _ _ he => hg (Finset.mem_univ _) (Finset.mem_univ _) he⟩,
    fun t => hs t (Finset.mem_univ _),fun t => hp t (Finset.mem_univ _) (Finset.mem_univ _)⟩

/-- It is convenient (and harmless for isolates) to plant a child for every
 old vertex; only children indexed by original right vertices will be used. -/
abbrev Node (H : Diagram) (ell : ℕ) := Unit ⊕ (H.V ⊕ H.E × Fin ell)

def root (H : Diagram) (ell : ℕ) : Node H ell := .inl ()
def branch (H : Diagram) (ell : ℕ) (v : H.V) : Node H ell := .inr (.inl v)
def arm (H : Diagram) (ell : ℕ) (e : H.E) (i : Fin ell) : Node H ell := .inr (.inr (e,i))

/-- Walk from the terminal (`i = 0`) back to the branch (`i = ell`). When
 `ell = 0`, the branch itself is the common-rich terminal. -/
def armAt (H : Diagram) (ell : ℕ) (e : H.E) (i : ℕ) : Node H ell :=
  if h : i < ell then arm H ell e ⟨i,h⟩ else branch H ell (H.r e)

@[simp] theorem armAt_end (H : Diagram) (ell : ℕ) (e : H.E) :
    armAt H ell e ell = branch H ell (H.r e) := by simp [armAt]

private def layer : ℕ → Bool
  | 0 => false
  | n+1 => !(layer n)

/-- The entire right-hand tree has private labeled arm vertices, including one
 arm per *edge index* (so no simplicity condition on `H` is necessary). -/
theorem plant (H : Diagram) (ell : ℕ) (J : Core G Y M) (F : Finset V)
    (hM : F.card + Fintype.card (Node H ell) < M) :
    ∃ g : Node H ell ↪ V, (∀ n, g n ∉ F) ∧
      (∀ v, G.Adj (g (root H ell)) (g (branch H ell v))) ∧
      (∀ e i, i < ell → G.Adj (g (armAt H ell e i)) (g (armAt H ell e (i+1)))) ∧
      ∀ e, g (armAt H ell e 0) ∈ Y := by
  let level : Node H ell → ℕ := Sum.elim (fun _ => ell+1) (Sum.elim (fun _ => ell) fun t => t.2.val)
  let up : Node H ell → Node H ell := Sum.elim (fun _ => root H ell)
    (Sum.elim (fun _ => root H ell) (fun t => armAt H ell t.1 (t.2.val+1)))
  have hlev (e : H.E) (i : ℕ) (hi : i ≤ ell) : level (armAt H ell e i) = i := by
    by_cases h : i < ell
    · simp [armAt,h,level,arm]
    · simp [armAt,level,branch,show ell = i by omega]
  have hpar (t) (hn : up t ≠ t) : level t < level (up t) ∧ layer (level (up t)) = !(layer (level t)) := by
    rcases t with ⟨⟩ | (v | ⟨e,i⟩)
    · exact (hn rfl).elim
    · exact ⟨Nat.lt_succ_self _,rfl⟩
    · change i.val < level (armAt H ell e (i.val+1)) ∧ layer (level (armAt H ell e (i.val+1))) = !(layer i.val)
      rw [hlev _ _ i.isLt]; exact ⟨Nat.lt_succ_self _,rfl⟩
  obtain ⟨g,hg,hadj⟩ := embed_tree J F level (fun n => layer (level n)) up hpar hM
  refine ⟨g,fun n => (hg n).2,fun v => (hadj (branch H ell v) (by simp [up,branch,root])).symm, ?_, ?_⟩
  · intro e i hi
    have he : up (armAt H ell e i) = armAt H ell e (i+1) := by simp [up,armAt,hi,arm]
    rw [← he]
    apply hadj
    intro h
    have hh := congrArg level h
    rw [he, hlev _ _ hi, hlev _ _ hi.le] at hh
    omega
  · intro e
    apply J.terminal
    simpa only [hlev e 0 (Nat.zero_le ell), layer] using (hg (armAt H ell e 0)).1

end E571.Heavy
