import Submission.E101.Field.PeriodsCrop
import Submission.E101.Field.PeriodsTests

/-! # Borel single-component crops and their translated tests

Find the first parent color carrying at least `1/(rankBound+1)` of the
*one* passing core. No equivariance of this finite selection is needed.
In the translated lab the reference name and path for every wire may
change. Transfer rank using the single-component span isomorphism.
-/
namespace E101.Periods.Crop
open Process CodeGraph Module MeasureTheory Finset
noncomputable section
variable {gap B θ : ℝ} {K : Subfield ℝ}

private theorem measurable_parent : Measurable parent := measurable_id.prodMk measurable_const

theorem measurable_read (i : Flag) : Measurable fun x => read x i :=
  (measurable_at_label C measurable_C i.1 i.2).comp measurable_parent

theorem measurable_color (p : Cell) : Measurable fun x => color x p :=
  (measurable_at_label ref measurable_ref p 0).comp measurable_parent

def fiber (n : ℕ) (x : Code) (c : Flag) : Finset Cell :=
  (Core.crop gap B θ n x).filter fun p => color x p = c

theorem measurable_fiber (n : ℕ) (c : Flag) : Measurable (fun x => fiber (gap := gap) (B := B) (θ := θ) n x c) := by
  apply measurable_finset_iff.mpr; intro p; simp only [fiber,mem_filter]
  exact ((measurable_finset_iff.mp (Core.measurable_crop gap B θ n)) p).and ((measurable_color p).eq_const c)

private theorem exists_heavy (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ) (n : ℕ) (x : Code) : ∃ k : ℕ,
    (Core.crop gap B θ n x).card ≤ (Core.rankBound gap B θ + 1)*(fiber (gap := gap) (B := B) (θ := θ) n x (flagRank.symm k)).card := by
  classical
  let s := Core.crop gap B θ n x
  let t := s.image (color x)
  let F := fiber (gap := gap) (B := B) (θ := θ) n x
  by_cases h : s.Nonempty
  · obtain ⟨c,_,hm⟩ := t.exists_max_image (fun a => (F a).card) (h.image _)
    refine ⟨flagRank c,?_⟩; rw [flagRank.symm_apply_apply]
    calc
      s.card = ∑ a ∈ t, (F a).card := card_eq_sum_card_fiberwise fun p hp => mem_image_of_mem _ hp
      _ ≤ ∑ _a ∈ t, (F c).card := sum_le_sum hm
      _ = t.card * (F c).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((color_count hg hB hθ n x).trans (Nat.le_succ _))
  · exact ⟨0,by change s.card ≤ _; simp [not_nonempty_iff_eq_empty.mp h]⟩

variable (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ)

def heavy (n : ℕ) (x : Code) : Flag := flagRank.symm (Nat.find (exists_heavy hg hB hθ n x))

def selected (n : ℕ) (x : Code) : Finset Cell := fiber (gap := gap) (B := B) (θ := θ) n x (heavy hg hB hθ n x)

theorem selected_size (n : ℕ) (x : Code) : (Core.crop gap B θ n x).card ≤
    (Core.rankBound gap B θ + 1)*(selected hg hB hθ n x).card := Nat.find_spec (exists_heavy hg hB hθ n x)

theorem selected_sub (n : ℕ) (x : Code) : selected hg hB hθ n x ⊆ Core.crop gap B θ n x := filter_subset ..

theorem measurable_heavy (n : ℕ) : Measurable (heavy hg hB hθ n) := by
  apply (measurable_of_countable flagRank.symm).comp
  apply measurable_find (exists_heavy hg hB hθ n); intro k
  exact measurableSet_le ((measurable_of_countable Finset.card).comp (Core.measurable_crop ..))
    (measurable_const.mul ((measurable_of_countable Finset.card).comp (measurable_fiber n (flagRank.symm k))))

theorem measurable_selected (n : ℕ) : Measurable (selected hg hB hθ n) := by
  apply measurable_finset_iff.mpr; intro p; simp only [selected,fiber,mem_filter]
  exact ((measurable_finset_iff.mp (Core.measurable_crop ..)) p).and ((measurable_color p).eq (measurable_heavy hg hB hθ n))

abbrev Test := (m : ℕ) × (Fin m → Flag)
def cells (q : Test) := List.ofFn fun i => (q.2 i).1

def Good (K : Subfield ℝ) (r : ℕ) (q : Test) (x : Code) : Prop :=
  (∀ i j, ref (parent x) (repOf x (q.2 i)) = ref (parent x) (repOf x (q.2 j))) ∧ Spanned K r (read x ∘ q.2)

theorem measurable_good [Countable K] (r : ℕ) (q : Test) : Measurable (Good K r q) := by
  have m (i : Flag) : Measurable fun x => ref (parent x) (repOf x i) :=
    (measurable_at_label ref measurable_ref i.1 i.2).comp measurable_parent
  exact (Measurable.forall fun i => .forall fun j => (m (q.2 i)).eq (m (q.2 j))).and
    (measurable_spanned r (fun j => measurable_read (q.2 j)))

private theorem connected_of_ref {z : Base} {i j : Flag} (e : ref z i = ref z j) : Connected (edges z) i j :=
  ((root_connected _ _ i).symm (rowEdges_symm _)).trans (show Connected (edges z) (ref z i) j by rw [e]; exact root_connected ..)

theorem translated {x : Code} (V : Valid gap x) (hc : ClosedIn K (edges (parent x)) x.vel)
    (n : ℕ) (g : Cell) (q : Test) (hl : ∀ p ∈ cells q, g+p ∈ selected hg hB hθ n x) :
    Good K (Core.rankBound gap B θ) q (Code.shift g x) := by
  let z := parent x
  let z' := reroot g z
  let l (j : Fin q.1) := repOf z'.1 (q.2 j)
  let v (j : Fin q.1) := Code.moveFlag g (q.2 j)
  have hs (j) : (v j).1 ∈ selected hg hB hθ n x := hl _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  have hcrop (j) := selected_sub hg hB hθ n x (hs j)
  have hlive (j) := (Core.mem_liveRows.mp (Core.crop_sub hθ.le n x (hcrop j))).2
  have hold (j) : old g x (l j) = repOf x (v j) := old_label V.nameLaw g _ _ (hlive j)
  have href (j) : ref z (old g x (l j)) = heavy hg hB hθ n x := by
    rw [hold,ref_role V hg (hlive j) (v j).2]; exact (mem_filter.mp (hs j)).2
  have hconn (i j) : Connected (edges z') (l i) (l j) :=
    (old_connected_iff (z := z) V.nameLaw g ⟨l i,(V.nameLaw.shift g).isRep_repOf (hlive i)⟩
      ⟨l j,(V.nameLaw.shift g).isRep_repOf (hlive j)⟩).1 (connected_of_ref ((href i).trans (href j).symm))
  refine ⟨fun i j => root_eq_of_connected _ (rowEdges_symm _) (hconn i j),(spanned_iff ..).2 ⟨Module.Finite.span_of_finite _ (Set.finite_range _),?_⟩⟩
  cases isEmpty_or_nonempty (Fin q.1) with
  | inl h => unfold NameSpan; rw [Set.range_eq_empty,Submodule.span_empty,finrank_bot]; exact Nat.zero_le _
  | inr h =>
    let a := l h.some
    have he := map_nameSpan (z := z) V hg hc g a l (fun j => hconn h.some j)
    change finrank K (NameSpan K (C z' ∘ l)) ≤ _
    rw [← he,LinearEquiv.finrank_map_eq]
    change finrank K (NameSpan K (fun j => C z (old g x (l j)))) ≤ _
    have eqn : (fun j => C z (old g x (l j))) = read x ∘ v := funext fun j => congrArg (C z) (hold j)
    rw [eqn]; exact finite_list V hg hc hB hθ v hcrop

end
end E101.Periods.Crop
