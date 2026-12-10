import Submission.NonFano.NFFrameEnumerate

/-! Passing from clean bases to actual Fano frames. The contradiction in
`forced` uses a copy on **one** label set in the ordinary simple graph. -/
namespace NonFano.Geo.FrameCount
open Finset SimpleGraph

abbrev bi (a : Fin 4) : Fin 7 := a.castAdd 3
abbrev di (t : Fin 3) : Fin 7 := t.natAdd 4
abbrev si (s : Fin 6) : Fin 8 := s.castAdd 2
abbrev fi (k : Fin 2) : Fin 8 := k.natAdd 6
/-- The two joins required by the shortened pattern are XY and XZ. -/
def partner : Fin 2 → Fin 3 := ![1,2]

private lemma point_cases : ∀ i : Fin 7, (∃ a, bi a = i) ∨ (∃ t, di t = i) := by decide
private lemma line_cases : ∀ j : Fin 8, (∃ s, si s = j) ∨ (∃ k, fi k = j) := by decide
private lemma seven_cases : ∀ j : Fin 7, (∃ s : Fin 6, s.castSucc = j) ∨ j = Fin.last 6 := by decide
private lemma partner_ne : ∀ k, 0 ≠ partner k := by decide
private lemma row_bs : ∀ a s, bi a ∈ row (si s) → OnBase a s := by decide
private lemma row_ds : ∀ t s, di t ∈ row (si s) → OnDiag t s := by decide
private lemma row_bf : ∀ a k, bi a ∉ row (fi k) := by decide
private lemma row_df : ∀ t k, di t ∈ row (fi k) → t = 0 ∨ t = partner k := by decide
private lemma row_has_point : ∀ j : Fin 8, ∃ i, i ∈ row j := by decide
private lemma fano_side_row : ∀ i (s : Fin 6), i ∈ fanoRow s.castSucc → i ∈ row (si s) := by decide
private lemma fano_last_row : ∀ i, i ∈ fanoRow (Fin.last 6) → ∃ t, di t = i := by decide

variable {V : Type*} (G : SimpleGraph V) (q : Base V)

noncomputable def pts : Fin 7 → V := Fin.append q (diag G q)
noncomputable def far (k : Fin 2) : V := pick G (diag G q 0) (diag G q (partner k))
noncomputable def eight : Fin 8 → V := Fin.append (side G q) (far G q)
noncomputable def seven : Fin 7 → V := Fin.snoc (side G q) (far G q 0)

@[simp] lemma pts_base (a) : pts G q (bi a) = q a := Fin.append_left ..
@[simp] lemma pts_diag (t) : pts G q (di t) = diag G q t := Fin.append_right ..
@[simp] lemma eight_side (s) : eight G q (si s) = side G q s := Fin.append_left ..
@[simp] lemma eight_far (k) : eight G q (fi k) = far G q k := Fin.append_right ..
@[simp] lemma seven_side (s : Fin 6) : seven G q s.castSucc = side G q s := Fin.snoc_castSucc ..
@[simp] lemma seven_far : seven G q (Fin.last 6) = far G q 0 := Fin.snoc_last ..

variable {G q}
namespace Clean

lemma pts_safe (h : Clean G q) {i j} (hne : i ≠ j) : Safe G (pts G q i) (pts G q j) := by
  rcases point_cases i with ⟨a,rfl⟩ | ⟨t,rfl⟩ <;> rcases point_cases j with ⟨b,rfl⟩ | ⟨u,rfl⟩
  · simpa only [pts_base] using h.base a b (fun e => hne (congrArg bi e))
  · simpa only [pts_base,pts_diag] using h.mix a u
  · simpa only [pts_base,pts_diag] using (h.mix b t).symm
  · simpa only [pts_diag] using h.diags t u (fun e => hne (congrArg di e))

lemma pts_inj (h : Clean G q) : Function.Injective (pts G q) := by
  intro i j e; by_contra hne; exact (h.pts_safe hne).1.1 e
lemma pts_not_adj (h : Clean G q) (i j) : ¬ G.Adj (pts G q i) (pts G q j) := by
  rcases eq_or_ne i j with rfl | hne
  · exact G.irrefl
  · exact (h.pts_safe hne).2
lemma side_inj (h : Clean G q) : Function.Injective (side G q) := by
  intro i j e; by_contra hne; exact (h.sides i j hne).1.1 e

/-- A diagonal point cannot lie on any side except its two defining sides:
the unique meet with a defining side would identify it with a base. -/
lemma diag_only (h : Clean G q) {t s} (e : G.Adj (diag G q t) (side G q s)) : OnDiag t s := by
  by_contra hn
  obtain ⟨r,a,htr,hrs,har,has⟩ := shared_end t s hn
  exact (h.mix a t).1.1 ((h.sides r s hrs).1.eq
    ⟨(base_on h.base har).symm,(base_on h.base has).symm⟩ ⟨(diag_on h.sides htr).symm,e.symm⟩)

lemma far_spec (h : Clean G q) (k) : G.Adj (diag G q 0) (far G q k) ∧
    G.Adj (diag G q (partner k)) (far G q k) := pick_spec (h.diags _ _ (partner_ne k)).1
lemma far_ne_side (h : Clean G q) (k s) : far G q k ≠ side G q s := by
  intro e; obtain ⟨hx,hy⟩ := h.far_spec k; rw [e] at hx hy
  exact partner_ne k (pencils_disjoint _ _ s (h.diag_only hx) (h.diag_only hy))

lemma eight_inj (h : Clean G q) (hne : far G q 0 ≠ far G q 1) : Function.Injective (eight G q) := by
  apply Fin.append_injective_iff.mpr
  refine ⟨h.side_inj,?_,fun s k => (h.far_ne_side k s).symm⟩
  intro i j e
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne e).elim
  · exact (hne e.symm).elim
  · rfl

lemma seven_inj (h : Clean G q) : Function.Injective (seven G q) := by
  apply Fin.snoc_injective_of_injective h.side_inj
  rintro ⟨s,hs⟩; exact h.far_ne_side 0 s hs.symm

lemma incident (h : Clean G q) (i j) (hij : i ∈ row j) : G.Adj (pts G q i) (eight G q j) := by
  rcases line_cases j with ⟨s,rfl⟩ | ⟨k,rfl⟩ <;> rcases point_cases i with ⟨a,rfl⟩ | ⟨t,rfl⟩
  · rw [pts_base,eight_side]; exact base_on h.base (row_bs a s hij)
  · rw [pts_diag,eight_side]; exact diag_on h.sides (row_ds t s hij)
  · exact (row_bf a k hij).elim
  · rw [pts_diag,eight_far]; rcases row_df t k hij with rfl | rfl
    · exact (h.far_spec k).1
    · exact (h.far_spec k).2

/-- A point/line collision would give an edge between two of the named
points (possibly a loop). The `Safe` tests and looplessness rule these out. -/
lemma points_ne_lines (h : Clean G q) (i j) : pts G q i ≠ eight G q j := by
  intro e
  obtain ⟨a,ha⟩ := row_has_point j
  exact h.pts_not_adj a i (e ▸ h.incident a j ha)

theorem forced (h : Clean G q) (hf : pattern.Free G) : far G q 0 = far G q 1 := by
  by_contra hne
  apply hf
  refine ⟨⟨⟨Sum.elim (pts G q) (eight G q), ?_⟩, ?_⟩⟩
  · intro a b e
    cases a with
    | inl p => cases b with
      | inl u => exact False.elim e
      | inr l => exact h.incident p l e
    | inr l => cases b with
      | inl p => exact (h.incident p l e).symm
      | inr v => exact False.elim e
  · exact Sum.elim_injective.mpr ⟨h.pts_inj,h.eight_inj hne,h.points_ne_lines⟩

theorem good (h : Clean G q) (hf : pattern.Free G) : Good G (pts G q) (seven G q) := by
  refine ⟨h.pts_inj,h.seven_inj,?_,fun {_ _} hne => (h.pts_safe hne).1,?_⟩
  · intro i j hij
    rcases seven_cases j with ⟨s,rfl⟩ | rfl
    · simpa only [seven_side,eight_side] using h.incident i (si s) (fano_side_row i s hij)
    · obtain ⟨t,rfl⟩ := fano_last_row i hij
      rw [pts_diag,seven_far]
      fin_cases t
      · exact (h.far_spec 0).1
      · exact (h.far_spec 0).2
      · rw [h.forced hf]; exact (h.far_spec 1).2
  · intro s t hne; simpa only [seven_side] using (h.sides s t hne).1

end Clean

/-- The first four point roles give a left inverse to the frame construction. -/
lemma clean_le_frames [Fintype V] (hf : pattern.Free G) : count (Clean G) ≤ frames G := by
  classical
  unfold count frames
  apply card_le_card_of_injOn (fun q : Base V => (pts G q,seven G q))
  · intro q hq; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2.good hf⟩
  · intro q _ q' _ e; funext a
    simpa only [pts_base] using congrArg (fun v : (Fin 7 → V) × (Fin 7 → V) => v.1 (bi a)) e

end NonFano.Geo.FrameCount
