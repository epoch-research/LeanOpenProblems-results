import Submission.SeamProbability

/-! Tail bound for distant-stage incidence graphs via matching and star witnesses. -/
open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators unitInterval
noncomputable section
namespace Erdos66.Seam
variable {V E : Type*}

def witnesses (s : E → Finset V) (q : Finset E) (L : ℕ) : Set (V→Bool) :=
  {ω | ∃ f : Fin L → E, (∀ i, f i ∈ q) ∧ Pairwise (fun i j ↦ Disjoint (s (f i)) (s (f j))) ∧
    ∀ i, ω ∈ hit (s (f i))}

theorem witnesses_upper (p : V → unitInterval) (s : E → Finset V) (q : Finset E) (L : ℕ) :
    (law p).real (witnesses s q L) ≤ (mass p s q)^L := by
  classical
  let ts := Fintype.piFinset fun _ : Fin L ↦ q
  let cs := ts.filter (fun f ↦ Pairwise (fun i j ↦ Disjoint (s (f i)) (s (f j))))
  let U := fun f : Fin L → E ↦ univ.biUnion (fun i ↦ s (f i))
  have hsub : witnesses s q L ⊆ ⋃ f ∈ cs, hit (U f) := by
    rintro ω ⟨f,hf,hd,hx⟩
    refine Set.mem_iUnion₂.mpr ⟨f, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hf,hd⟩, ?_⟩
    rw [mem_hit]; intro v hv
    obtain ⟨i,_,hvi⟩ := mem_biUnion.mp hv
    exact mem_hit.mp (hx i) _ hvi
  have hprob (f) (hf : f ∈ cs) : (law p).real (hit (U f)) = ∏ i, ∏ v ∈ s (f i), (p v : ℝ) := by
    rw [prob_hit]; exact prod_biUnion fun _ _ _ _ h ↦ (mem_filter.mp hf).2 h
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top (law p) _)
    _ ≤ ∑ f ∈ cs, (law p).real (hit (U f)) := measureReal_biUnion_finset_le ..
    _ = ∑ f ∈ cs, ∏ i, ∏ v ∈ s (f i), (p v : ℝ) := sum_congr rfl hprob
    _ ≤ ∑ f ∈ ts, ∏ i, ∏ v ∈ s (f i), (p v : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f _ _ ↦
        prod_nonneg fun i _ ↦ prod_nonneg fun v _ ↦ (p v).2.1
    _ = _ := by rw [show ts = Fintype.piFinset (fun _ : Fin L ↦ q) from rfl,
                      Finset.sum_prod_piFinset q (fun (_ : Fin L) i ↦ ∏ v ∈ s i, (p v : ℝ))]; simp [mass]

private theorem exists_inj_fin (q : Finset E) (L : ℕ) (h : L ≤ q.card) :
    ∃ f : Fin L → E, Function.Injective f ∧ ∀ i, f i ∈ q := by
  let g : Fin L → (q : Type _) := fun i ↦ q.equivFin.symm (Fin.castLE h i)
  exact ⟨fun i ↦ (g i : E), Subtype.val_injective.comp
    (q.equivFin.symm.injective.comp (Fin.castLE_injective h)), fun i ↦ (g i).2⟩

theorem witnesses_of_many [DecidableEq V] (s : E → Finset V) (q r : Finset E) (D L : ℕ)
    (ω : V→Bool) (hr : r ⊆ q) (hω : ∀ e ∈ r, ω ∈ hit (s e))
    (hend : ∀ e ∈ r, (s e).card ≤ 2) (hdeg : ∀ v, (r.filter (fun e ↦ v ∈ s e)).card ≤ D)
    (hl : (2*D+1)*L ≤ r.card) : ω ∈ witnesses s q L := by
  classical
  obtain ⟨c,hc,hmat⟩ := incidence_coloring s r D hend hdeg
  let u := fun k ↦ r.filter (fun e ↦ c e = k)
  have hs : (∑ k ∈ range (2*D+1), (u k).card) = r.card := by
    simpa [u] using Finset.sum_fiberwise_of_maps_to (s:=r) (t:=range (2*D+1)) (g:=c)
      (fun i hi ↦ mem_range.mpr (hc i hi)) (fun _ ↦ (1 : ℕ))
  have hlex : ∃ k ∈ range (2*D+1), L ≤ (u k).card := by
    by_contra! hno
    have hlt := Finset.sum_lt_sum_of_nonempty (s := range (2*D+1)) (f:=fun k ↦ (u k).card)
      (g:=fun _ ↦ L) (by simp) hno
    rw [hs] at hlt; simp at hlt; exact hlt.not_ge hl
  obtain ⟨k,_,hk⟩ := hlex
  obtain ⟨f,hinj,hf⟩ := exists_inj_fin (u k) L hk
  have hfr (i) : f i ∈ r := (mem_filter.mp (hf i)).1
  exact ⟨f, fun i ↦ hr (hfr i), fun i j h ↦ hmat k (hf i) (hf j) (hinj.ne h), fun i ↦ hω _ (hfr i)⟩

theorem neighbor_upper [DecidableEq V] (p : V → I) (q : Finset V) (K : ℕ) :
    (law p).real {ω | K ≤ (q.filter (fun v ↦ ω v = true)).card} ≤ (∑ v ∈ q, (p v : ℝ))^K := by
  classical
  let s := fun v : V ↦ ({v} : Finset V)
  have hsub : {ω : V→Bool | K ≤ (q.filter (fun v ↦ ω v = true)).card} ⊆ witnesses s q K := by
    intro ω hω
    obtain ⟨f, hf, ht⟩ := exists_inj_fin _ _ hω
    exact ⟨f, fun i ↦ (mem_filter.mp (ht i)).1, fun _ _ h ↦ by simpa [s] using hf.ne h,
      fun i ↦ by simpa [s] using (mem_filter.mp (ht i)).2⟩
  exact (measureReal_mono hsub (measure_ne_top (law p) _)).trans
    (by simpa [s,mass] using witnesses_upper p s q K)

def kept (s : E → Finset V) (q : Finset E) (ω : V→Bool) : Finset E :=
  open Classical in q.filter fun e ↦ ω ∈ hit (s e)
@[simp] theorem mem_kept {s : E → Finset V} {q : Finset E} {ω : V→Bool} {e : E} :
    e ∈ kept s q ω ↔ e ∈ q ∧ ω ∈ hit (s e) := by classical simp [kept]

theorem cnt_eq_card_kept (s : E → Finset V) (q : Finset E) (ω : V→Bool) :
    cnt q (hit ∘ s) ω = ((kept s q ω).card : ℝ) := by
  classical
  simp only [cnt_apply, kept, Finset.card_filter, Function.comp_apply, Set.indicator_apply, Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]

section Directed
variable [DecidableEq V]
def endsOf (l r : E → V) (e : E) : Finset V := {l e,r e}
def nbrs (l r : E → V) (q : Finset E) (v : V) : Finset V :=
  (q.filter (fun e ↦ l e = v)).image r ∪ (q.filter (fun e ↦ r e = v)).image l
def parallelCount (l r : E → V) (q : Finset E) (a b : V) : ℕ :=
  (q.filter (fun e ↦ l e = a ∧ r e = b)).card

theorem kept_degree (l r : E → V) (q : Finset E) (ω : V→Bool) (v : V) (W : ℕ)
    (hW : ∀ a b, parallelCount l r q a b ≤ W) :
    ((kept (endsOf l r) q ω).filter (fun e ↦ v ∈ endsOf l r e)).card ≤
      (2*W)*((nbrs l r q v).filter (fun w ↦ ω w = true)).card := by
  classical
  let A := (nbrs l r q v).filter (fun w ↦ ω w = true)
  let P := fun a b ↦ q.filter (fun e ↦ l e = a ∧ r e = b)
  have hs : (kept (endsOf l r) q ω).filter (fun e ↦ v ∈ endsOf l r e) ⊆
      A.biUnion (fun w ↦ P v w ∪ P w v) := by
    intro e he
    obtain ⟨hkept,hv⟩ := Finset.mem_filter.mp he
    obtain ⟨heq,hsel⟩ := mem_kept.mp hkept
    have hvl : v = l e ∨ v = r e := by simpa [endsOf] using hv
    rcases hvl with h | h
    · subst v
      refine Finset.mem_biUnion.mpr ⟨r e,mem_filter.mpr ⟨?_,?_⟩,Finset.mem_union_left _ (mem_filter.mpr ⟨heq,rfl,rfl⟩)⟩
      · exact Finset.mem_union_left _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨heq,rfl⟩,rfl⟩)
      · exact mem_hit.mp hsel _ (by simp [endsOf])
    · subst v
      refine Finset.mem_biUnion.mpr ⟨l e,mem_filter.mpr ⟨?_,?_⟩,Finset.mem_union_right _ (mem_filter.mpr ⟨heq,rfl,rfl⟩)⟩
      · exact Finset.mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨heq,rfl⟩,rfl⟩)
      · exact mem_hit.mp hsel _ (by simp [endsOf])
  calc
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ ∑ w ∈ A, (P v w ∪ P w v).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ A, (W+W) := sum_le_sum fun w _ ↦ (Finset.card_union_le ..).trans (Nat.add_le_add (hW v w) (hW w v))
    _ = _ := by rw [sum_const, nsmul_eq_mul]; change A.card*(W+W) = (2*W)*A.card; ring

theorem remote_upper (p : V → I) (l r : E → V) (q : Finset E) (W K L : ℕ)
    (hW : ∀ a b, parallelCount l r q a b ≤ W) :
    (law p).real {ω | ((2*(2*W*K)+1)*L) ≤ (kept (endsOf l r) q ω).card} ≤
      (mass p (endsOf l r) q)^L + ∑ v ∈ q.biUnion (endsOf l r),
        (∑ w ∈ nbrs l r q v, (p w : ℝ))^K := by
  classical
  let s := endsOf l r
  let B := q.biUnion s
  let S := fun v ↦ {ω : V→Bool | K ≤ ((nbrs l r q v).filter (fun w ↦ ω w = true)).card}
  let X := {ω : V→Bool | ((2*(2*W*K)+1)*L) ≤ (kept s q ω).card}
  have hsub : X ⊆ witnesses s q L ∪ ⋃ v ∈ B, S v := by
    intro ω hx
    by_cases hstar : ω ∈ ⋃ v ∈ B, S v
    · exact Or.inr hstar
    left
    apply witnesses_of_many s q (kept s q ω) (2*W*K) L ω (fun _ he ↦ (mem_kept.mp he).1)
      (fun _ he ↦ (mem_kept.mp he).2) (fun e _ ↦ ?_) (fun v ↦ ?_) hx
    · dsimp [s, endsOf]; exact card_insert_le .. |>.trans (by simp)
    · by_cases hv : v ∈ B
      · have hn : ω ∉ S v := fun h ↦ hstar (Set.mem_iUnion₂.mpr ⟨_,hv,h⟩)
        change ¬ K ≤ ((nbrs l r q v).filter (fun w ↦ ω w = true)).card at hn
        exact (kept_degree l r q ω v W hW).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (lt_of_not_ge hn)))
      · have hz : (kept s q ω).filter (fun e ↦ v ∈ s e) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨he,hve⟩ := mem_filter.mp he
          exact hv (mem_biUnion.mpr ⟨e,(mem_kept.mp he).1,hve⟩)
        rw [hz]; simp
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top (law p) _)
    _ ≤ _ := measureReal_union_le ..
    _ ≤ (mass p s q)^L + ∑ v ∈ B, (law p).real (S v) :=
      add_le_add (witnesses_upper p s q L) (measureReal_biUnion_finset_le ..)
    _ ≤ _ := add_le_add_right (sum_le_sum fun v _ ↦ neighbor_upper p (nbrs l r q v) K) _
end Directed
end Erdos66.Seam
