import Submission.RankFiniteWiring3
import Submission.PrimaryGeo12

/-! Actual finite sheared-web charts for the stationary ordinal law. Four real affine
site pairs come from the original cap. The signed torus pointer follows the *immediate*
source neighbor and has the actual integral rank displacement (not just its residue). -/
namespace Erdos101.WebCharts3
open HereditaryCut RankFiniteWiring3 RankLaw27 StationaryLimit27 JumpClock27 PrimaryMarks27
open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Web := ShearedWeb12.Web
abbrev ax (i : Fin 4) (j : Fin 2) : K := (i,j)
abbrev fwd (i : Fin 4) : D := (i,false)
abbrev bwd (i : Fin 4) : D := (i,true)

private theorem uniq (W : Web) (i : Fin 4) (e f : W.M) (h : On (W.label i e) f) :
    W.label i f = W.label i e := by
  have hm : W.label i e ∈ W.S.filter (ShearedWeb12.On f) :=
    Finset.mem_filter.mpr ⟨W.sub i (W.label_mem i e), h⟩
  rw [W.chosen_all f] at hm
  obtain ⟨j,_,heq⟩ := Finset.mem_image.mp hm
  rcases lt_trichotomy i j with lt|eq|lt
  · exact False.elim ((W.ordered e f lt).ne (congrArg Prod.fst heq.symm))
  · exact eq ▸ heq
  · exact False.elim ((W.ordered f e lt).ne (congrArg Prod.fst heq))

private theorem site_uniq (W : Web) (i : Fin 4) (e : L) (he : e ∈ W.M) (f : L) (hf : f ∈ W.M)
    (hon : On (W.src.row i e) f) : W.src.row i f = W.src.row i e := by
  let e' : W.M := ⟨e,he⟩
  let f' : W.M := ⟨f,hf⟩
  change On (W.src.row i e') f' at hon
  change W.src.row i f' = W.src.row i e'
  rw [W.src_row] at hon
  simpa only [W.src_row] using uniq W i e' f' hon

def chart (W : Web) (n : ℕ) := mkChart n (W.part 0) (W.part 2) W.M W.src.row

theorem bounds (W : Web) {n : ℕ} (hn : W.S.card ≤ n) :
    Set.InjOn (Links.cell n (W.part 0) (W.part 2)) W.M ∧
    (∀ i : D, ∑ z, value ((chart W n).edge z i) ≤ 4 * Fintype.card (Torus n)) ∧
    ∀ i : D, Nat.card {z // (chart W n).hot z = 1 ∧ (chart W n).edge z i = none} ≤ 2*n := by
  apply padded_bounds W.S _ _ hn (W.sub 0) (W.sub 2) W.M (W.sep 0 2 (by decide))
    (fun e he => ⟨W.hit e he 0, W.hit e he 2⟩)
  intro i e he; let u : W.M := ⟨e,he⟩
  change W.src.row i u ∈ W.S ∧ On (W.src.row i u) u
  rw [W.src_row]; exact ⟨W.sub i (W.label_mem i u), W.label_on i u⟩

lemma count_hot (W : Web) {n : ℕ} (hn : W.S.card ≤ n) :
    Nat.card {z // (chart W n).hot z = 1} = W.M.card := hot_count _ (bounds W hn).1

lemma cell_pos (W : Web) (n : ℕ) (e : W.M) :
    Links.cell n (W.part 0) (W.part 2) e = Board12.wrap n (W.pos e) := cell_eq_quotient ..

lemma off_pos (W : Web) (e f : W.M) :
    Links.offset (W.part 0) (W.part 2) e f = W.pos f-W.pos e := rfl

lemma active (W : Web) {n : ℕ} (r : Torus n) (x : Rank) :
    (chart W n).hot (r+quotient n x) = 1 ↔ ∃ e : W.M, Board12.Location W n r x e := by
  rw [chart, hot_iff]
  constructor
  · rintro ⟨e,he,hl⟩; exact ⟨⟨e,he⟩, (cell_pos W n ⟨e,he⟩).symm.trans hl⟩
  · rintro ⟨e,hl⟩; exact ⟨e,e.prop,(cell_pos W n e).trans hl⟩

lemma raw_eq (W : Web) {n : ℕ} (hn : W.S.card ≤ n) {r : Torus n} {x : Rank} {e : W.M}
    (hl : Board12.Location W n r x e) (i : Fin 4) (k : Fin 2) :
    (chart W n).raw (r+quotient n x) (ax i k) = PrimaryGeo12.coord (W.label i e) k := by
  rw [← (show Links.cell n (W.part 0) (W.part 2) e = r + quotient n x from (cell_pos W n e).trans hl)]
  change (mkChart ..).raw _ _ = _
  rw [raw_at_cell _ (bounds W hn).1 e.prop, W.src_row]; rfl

lemma fields (W : Web) {n : ℕ} (hn : W.S.card ≤ n) {r : Torus n} {i : D} {a : Rank}
    (h : (chart W n).edge r i = some a) :
    (chart W n).hot (r+quotient n a)=1 ∧ (chart W n).edge (r+quotient n a) (flip i)=some (-a) ∧
      ∀ k : K, i.1=k.1 → (chart W n).raw r k=(chart W n).raw (r+quotient n a) k :=
  edge_fields W.src.row (bounds W hn).1 (site_uniq W) r i a h

/-- The immediate-in-slope-order assertion of the f315 positive (next) pointer. -/
private lemma next_order {M : Finset L} {p : P} {e f : L} (h : Links.next M p e = some f) :
    e.1 < f.1 ∧ ∀ g ∈ M, On p g → e.1 < g.1 → f.1 ≤ g.1 := by
  classical
  unfold Links.next at h; split_ifs at h with he hi
  let i := Links.pos he.1 he.2
  have hs : Links.timeAt M p i = e.1 := congrArg Prod.fst (Links.pos_spec he.1 he.2)
  have ht : Links.timeAt M p (i.val+1) = f.1 := congrArg Prod.fst (Option.some_inj.mp h)
  rw [← hs,← ht]
  refine ⟨Links.time_lt (Nat.lt_succ_self _) hi, ?_⟩
  intro g hg hp hg'
  let j := Links.pos hg hp
  have hj : Links.timeAt M p j = g.1 := congrArg Prod.fst (Links.pos_spec hg hp)
  rw [← hj] at hg' ⊢
  exact Links.time_mono M p (Nat.succ_le_iff.mpr (lt_of_not_ge fun hh => hg'.not_ge (Links.time_mono M p hh)))

private lemma immediate_of_next (W : Web) {i : Fin 4} {e f : W.M} (hrow : W.label i e=W.label i f)
    (h : Links.next W.M (W.label i e) e=some f.val) : W.Immediate i e f := by
  obtain ⟨hs,hg⟩ := next_order h
  exact ⟨hrow,hs,fun g hr hh => hg g g.prop (hr ▸ W.label_on i g) hh⟩

lemma step (W : Web) {n : ℕ} (hn : W.S.card ≤ n) {r : Torus n} {x a : Rank} {e : W.M}
    (hl : Board12.Location W n r x e) (i : Fin 4) (b : Bool)
    (h : (chart W n).edge (r+quotient n x) (i,b)=some a) :
    ∃ f : W.M, W.pos f - W.pos e = a ∧ (if b then W.Immediate i f e else W.Immediate i e f) := by
  have hinj := (bounds W hn).1
  obtain ⟨e',f',he',hf',hrow,hdisp,hh,_⟩ := step_reads (W.src.row i) hinj (site_uniq W i) h
  have he0 := (Links.read_spec hinj).mpr ⟨e.prop,(cell_pos W n e).trans hl⟩
  have he : e'=e.val := Option.some_inj.mp (he'.symm.trans he0)
  subst e'
  let f : W.M := ⟨f',((Links.read_spec hinj).mp hf').1⟩
  change W.src.row i f = W.src.row i e at hrow
  rw [W.src_row, W.src_row] at hrow
  rw [W.src_row] at hh
  refine ⟨f,(off_pos W e f).symm.trans hdisp, ?_⟩
  cases b
  · exact immediate_of_next W hrow.symm hh
  · exact immediate_of_next W hrow (by rw [hrow]; exact Links.reciprocal.mpr hh)

end
end Erdos101.WebCharts3
