import Submission.Proof713.LatinExtract713.Net
import Submission.Proof713.Latin713.Basic
import Submission.Proof713.Binary713

/-! # From a clean three-pencil net to a partial Latin table

A defect in the flip rule gives a split-Fano copy on fifteen *ordinary host
vertices*. After excluding this defect, relabel each pencil independently and
pad to the required side length. -/

namespace Erdos713.LatinExtract
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} {D : ℕ} [Fintype V] {G : SimpleGraph V}

private theorem corner_eq (N : CleanNet G D) {i j : Fin 3} (hij : i ≠ j)
    {p q : ↥N.corners} (hi : N.tag i p = N.tag i q) (hj : N.tag j p = N.tag j q) : p = q :=
  N.latin i j hij (Prod.ext hi hj)

/-- Equal symbols on one diagonal force equal symbols on the other: otherwise
assign the split-Fano points to the three directions and the four corners, and
its lines to the hub and the seven distinct tags shown below. -/
private theorem tag_flip (N : CleanNet G D) (hfree : Binary.D.Free G)
    (a b c e : ↥N.corners)
    (hr : N.tag 0 a = N.tag 0 b) (hr' : N.tag 0 c = N.tag 0 e)
    (hc : N.tag 1 a = N.tag 1 c) (hc' : N.tag 1 b = N.tag 1 e)
    (hs : N.tag 2 a = N.tag 2 e) : N.tag 2 b = N.tag 2 c := by
  classical
  by_cases rn : N.tag 0 a = N.tag 0 c
  · have ac := corner_eq N (by decide : (0 : Fin 3) ≠ 1) rn hc
    have be := corner_eq N (by decide : (0 : Fin 3) ≠ 1) (hr.symm.trans (rn.trans hr')) hc'
    simpa only [← ac, be] using hs.symm
  by_cases cn : N.tag 1 a = N.tag 1 b
  · have ab := corner_eq N (by decide : (0 : Fin 3) ≠ 1) hr cn
    have ce := corner_eq N (by decide : (0 : Fin 3) ≠ 1) hr' (hc.symm.trans (cn.trans hc'))
    simpa only [← ab, ce] using hs
  by_contra sn
  -- Distinct rows and columns separate the four corners. The Latin condition
  -- separates their shared diagonal symbol from both off-diagonal symbols.
  have ab : a ≠ b := fun h ↦ cn (congrArg _ h)
  have ac : a ≠ c := fun h ↦ rn (congrArg _ h)
  have ae : a ≠ e := by rintro rfl; exact rn hr'.symm
  have bc : b ≠ c := by rintro rfl; exact rn hr
  have be : b ≠ e := by rintro rfl; exact rn (hr.trans hr'.symm)
  have ce : c ≠ e := by rintro rfl; exact cn (hc.trans hc'.symm)
  have sab : N.tag 2 a ≠ N.tag 2 b := fun h ↦ ab (corner_eq N (by decide) hr h)
  have sac : N.tag 2 a ≠ N.tag 2 c := fun h ↦ ac (corner_eq N (by decide) hc h)
  -- Cross-class disjointness must hold in V itself, not just between roles.
  have dh (i) : N.dir i ≠ N.hub := (N.incident i).ne
  have dc (i) (p : ↥N.corners) : N.dir i ≠ p.val := (N.corner_dir _ p.2 i).symm
  have dt (i j) (p) : N.dir i ≠ N.tag j p := ((N.pencil_spec j _).1 (N.tag_mem j p)).2.2 i |>.symm
  have ch (p : ↥N.corners) : p.val ≠ N.hub := N.corner_hub _ p.2
  have ct (p q : ↥N.corners) (i) : p.val ≠ N.tag i q :=
    fun h ↦ N.corner_pencil _ p.2 i (h ▸ N.tag_mem i q)
  have ht (i) (p) : N.hub ≠ N.tag i p := ((N.pencil_spec i _).1 (N.tag_mem i p)).2.1.symm
  have tt (i j) (h : i ≠ j) (p q) : N.tag i p ≠ N.tag j q := fun eq ↦
    disjoint_left.mp (N.pencil_disjoint i j h) (N.tag_mem i p) (eq ▸ N.tag_mem j q)
  let labels : List V := [N.dir 0, N.dir 1, N.dir 2, a.val, b.val, c.val, e.val,
    N.hub, N.tag 0 a, N.tag 0 c, N.tag 1 a, N.tag 1 b, N.tag 2 a, N.tag 2 b, N.tag 2 c]
  have hinj : labels.Nodup := by
    simp (disch := decide) [labels, N.dir_inj.eq_iff, dh, dc, dt, ch, ct, ht, tt,
      rn, cn, sn, ab, ac, ae, bc, be, ce, sab, sac]
  let f (z : Fin 7 ⊕ Fin 8) : V := labels.get (finSumFinEquiv (m := 7) (n := 8) z)
  have adjD (i) (p) : G.Adj (N.dir i) (N.tag i p) := ((N.pencil_spec i _).1 (N.tag_mem i p)).1
  have adjC (i) (p : ↥N.corners) : G.Adj p.val (N.tag i p) := Twins.mem_cn.mp (by
    rw [N.tag_unique i p]; exact mem_singleton_self _) |>.2
  have adjC' (i) (p q : ↥N.corners) (h : N.tag i q = N.tag i p) : G.Adj p.val (N.tag i q) :=
    h.symm ▸ adjC i p
  have flag (p : Fin 7) (l : Fin 8) (h : p ∈ Binary.table l) : G.Adj (f (.inl p)) (f (.inr l)) := by
    fin_cases l <;> simp [Binary.table] at h
    all_goals rcases h with rfl | rfl | rfl <;> first
      | exact N.incident _
      | exact adjD _ _
      | exact adjC _ _
      | exact adjC' _ _ _ hr
      | exact adjC' _ _ _ hr'
      | exact adjC' _ _ _ hc
      | exact adjC' _ _ _ hc'
      | exact adjC' _ _ _ hs
  apply hfree
  refine ⟨⟨⟨f, ?_⟩, hinj.injective_get.comp finSumFinEquiv.injective⟩⟩
  rintro (p|l) (q|k) h
  · exact h.elim
  · exact flag p k h
  · exact (flag q l h).symm
  · exact h.elim

/-- Tabulate finite triples with injective pair projections and the flip rule.
The domain of a row is the column image of its fiber of points. -/
private theorem table_of_points {P X : Type*} [Fintype P] [Fintype X] (t : Fin 3 → P → X)
    (pair : ∀ {i j : Fin 3}, i ≠ j → ∀ {p q}, t i p = t i q → t j p = t j q → p = q)
    (flip : ∀ a b c e, t 0 a = t 0 b → t 0 c = t 0 e → t 1 a = t 1 c → t 1 b = t 1 e →
      t 2 a = t 2 e → t 2 b = t 2 c) :
    ∃ T : Latin.Table X, (∑ i, (T.dom i).card) = Fintype.card P := by
  classical
  let row (i : X) : Finset P := univ.filter (fun p ↦ t 0 p = i)
  let dom (i : X) : Finset X := (row i).image (t 1)
  have get (i x : X) (h : x ∈ dom i) : ∃ p, t 0 p = i ∧ t 1 p = x := by
    obtain ⟨p, hp, hpx⟩ := mem_image.mp h
    exact ⟨p, (mem_filter.mp hp).2, hpx⟩
  -- The row index itself is a valid filler for a hole, even when X can be empty.
  let entry (i x : X) : X := if h : x ∈ dom i then t 2 (get i x h).choose else i
  have cell {i x : X} (h : x ∈ dom i) : ∃ p, t 0 p = i ∧ t 1 p = x ∧ t 2 p = entry i x := by
    refine ⟨_, (get i x h).choose_spec.1, (get i x h).choose_spec.2, ?_⟩
    simp only [entry, dif_pos h]
  refine ⟨{ dom := dom, entry := entry, rowInj := ?_, colInj := ?_, flip := ?_ }, ?_⟩
  · intro i x y hx hy he
    obtain ⟨p, pr, pc, ps⟩ := cell hx
    obtain ⟨q, qr, qc, qs⟩ := cell hy
    have eq := pair (by decide : (0 : Fin 3) ≠ 2) (pr.trans qr.symm) (ps.trans (he.trans qs.symm))
    exact pc.symm.trans ((congrArg (t 1) eq).trans qc)
  · intro i j x hi hj he
    obtain ⟨p, pr, pc, ps⟩ := cell hi
    obtain ⟨q, qr, qc, qs⟩ := cell hj
    have eq := pair (by decide : (1 : Fin 3) ≠ 2) (pc.trans qc.symm) (ps.trans (he.trans qs.symm))
    exact pr.symm.trans ((congrArg (t 0) eq).trans qr)
  · intro i j x y hix hiy hjx hjy he
    obtain ⟨a, ar, ac, asy⟩ := cell hix
    obtain ⟨b, br, bc, bs⟩ := cell hiy
    obtain ⟨c, cr, cc, cs⟩ := cell hjx
    obtain ⟨e, er, ec, es⟩ := cell hjy
    exact bs.symm.trans ((flip a b c e (ar.trans br.symm) (cr.trans er.symm) (ac.trans cc.symm)
      (bc.trans ec.symm) (asy.trans (he.trans es.symm))).trans cs)
  · calc
      (∑ i, (dom i).card) = ∑ i, (row i).card := by
        apply sum_congr rfl
        intro i _
        exact card_image_iff.mpr fun _ hp _ hq h ↦ pair (by decide : (0 : Fin 3) ≠ 1)
          ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
      _ = Fintype.card P := by
        simpa [row] using sum_card_fiberwise_eq_card_filter (univ : Finset P) (univ : Finset X) (t 0)

/-- A split-Fano-free clean net yields a padded partial Latin table, with
exactly one filled cell per corner. No positivity assumption on `D` is needed. -/
theorem cleanNet_table (N : CleanNet G D) (hfree : Binary.D.Free G) :
    ∃ T : Latin.Table (Fin D), (∑ i, (T.dom i).card) = N.corners.card := by
  classical
  let enc (i : Fin 3) : ↥(N.pencil i) ↪ Fin D := Classical.choice <|
    Function.Embedding.nonempty_of_card_le (by simpa using N.pencil_cap i)
  let t (i : Fin 3) (p : ↥N.corners) : Fin D := enc i ⟨N.tag i p, N.tag_mem i p⟩
  have eqTag (i) (p q) : t i p = t i q ↔ N.tag i p = N.tag i q := by
    simp only [t, (enc i).injective.eq_iff, Subtype.mk.injEq]
  rw [← Fintype.card_coe N.corners]
  apply table_of_points t
  · intro i j hij p q hi hj
    exact corner_eq N hij ((eqTag ..).1 hi) ((eqTag ..).1 hj)
  · simpa only [eqTag] using tag_flip N hfree

end Erdos713.LatinExtract
