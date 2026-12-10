import Submission.Stretch

namespace T571

open Finset
open scoped Sym2

/-- A position on a fixed route can be read back from the vertex. The two old
endpoints are distinct because their colours differ. -/
private theorem pos_index_inj {D : Diagram} {m : ℕ} {e : D.E} {i j : ℕ}
    (eq : pos D m e i = pos D m e j) (hi : i ≤ m+1) (hj : j ≤ m+1) : i = j := by
  classical
  let index : SV D m → ℕ
    | .inl (.inl v) => if v = D.src e then 0 else m+1
    | .inl (.inr (_, k)) => k.val+1
    | .inr _ => 0
  have readback (k : ℕ) (hk : k ≤ m+1) : index (pos D m e k) = k := by
    cases k with
    | zero => simp [pos, old, index]
    | succ k =>
      by_cases h : k < m
      · simp [pos, h, mid, index]
      · have he : D.dst e ≠ D.src e := fun he ↦ D.proper e (congrArg D.col he.symm)
        have hkm : k = m := by omega
        simp [pos, old, index, he, hkm]
  exact (readback i hi).symm.trans ((congrArg index eq).trans (readback j hj))

private theorem pos_ne_anc (D : Diagram) (m : ℕ) (e : D.E) (k : ℕ) (c : Bool) :
    pos D m e k ≠ anc D m c := by
  cases k with
  | zero => simp [pos, old, anc]
  | succ k => by_cases hk : k < m <;> simp [pos, hk, mid, old, anc]

private theorem edge_of_mid_eq_pos {D : Diagram} {m : ℕ} {e f : D.E} {r : Fin m} {k : ℕ}
    (eq : mid D m e r = pos D m f k) : e = f := by
  cases k with
  | zero => simp [pos, mid, old] at eq
  | succ k =>
    by_cases hk : k < m
    · simp only [pos, dif_pos hk, mid, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at eq
      exact eq.1
    · simp [pos, hk, mid, old] at eq

/-- For positive stretch length, every segment has an endpoint private to its route. -/
private theorem mid_on_segment (D : Diagram) {m : ℕ} (hm : 0 < m) (e : D.E) (i : Fin (m+1)) :
    ∃ r : Fin m, mid D m e r ∈ s(pos D m e i.val, pos D m e (i.val+1)) := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => exact ⟨⟨0, hm⟩, Sym2.mem_iff.mpr (.inr (by simp [pos, hm]))⟩
  | succ i =>
    have hi' : i < m := by omega
    exact ⟨⟨i, hi'⟩, Sym2.mem_iff.mpr (.inl (by simp [pos, hi']))⟩

private theorem segment_inj (D : Diagram) (m : ℕ) (h : D.Simple) {e f : D.E} {i j : Fin (m+1)}
    (eq : s(pos D m e i.val, pos D m e (i.val+1)) = s(pos D m f j.val, pos D m f (j.val+1))) :
    (e, i) = (f, j) := by
  have hef : e = f := by
    cases m with
    | zero =>
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      apply h
      simpa [hi, hj, Sym2.eq_iff, pos, old] using eq
    | succ m =>
      obtain ⟨r, hr⟩ := mid_on_segment D (Nat.succ_pos m) e i
      rw [eq] at hr
      exact (Sym2.mem_iff.mp hr).elim edge_of_mid_eq_pos edge_of_mid_eq_pos
  subst f
  apply congrArg (Prod.mk e)
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  rcases Sym2.eq_iff.mp eq with ⟨hl, _⟩ | ⟨hl, hr⟩
  · exact pos_index_inj hl (by omega) (by omega)
  · have h₁ := pos_index_inj hl (by omega) (by omega)
    have h₂ := pos_index_inj hr (by omega) (by omega)
    omega

/-- The route segments and the anchor spokes have distinct unordered endpoint pairs. -/
theorem stretch_simple (D : Diagram) (m : ℕ) (h : D.Simple) : (stretch D m).Simple := by
  change Function.Injective (fun e : SE D m ↦ s(stretchSrc D m e, stretchDst D m e))
  rintro (⟨e, i⟩ | v) (⟨f, j⟩ | w) eq
  · exact congrArg Sum.inl (segment_inj D m h eq)
  · simp [stretchSrc, stretchDst, pos_ne_anc] at eq
  · have eq' := eq.symm
    simp [stretchSrc, stretchDst, pos_ne_anc] at eq'
  · rcases Sym2.eq_iff.mp eq with ⟨hl, _⟩ | ⟨hl, _⟩
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inl.inj hl))
    · cases hl

private theorem disjoint_disjSums {α β : Type*} {s s' : Finset α} {t t' : Finset β}
    (hs : Disjoint s s') (ht : Disjoint t t') : Disjoint (s.disjSum t) (s'.disjSum t') := by
  rw [disjoint_left] at hs ht ⊢
  rintro (x | y) hx hy
  · exact hs (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
  · exact ht (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hy)

/-- Both anchors become roots. Each packet takes the interiors and segments of
its labelled edges, and the spokes of its old packet vertices. -/
theorem stretch_packets (D : ℕ → Diagram) (m : ℕ) {a b : ℕ} (h : Packets D a b) :
    Packets (fun t ↦ stretch (D t) m) (a + m*b) (a + (m+1)*b) := by
  classical
  obtain ⟨r, hr⟩ := h
  refine ⟨r+2, fun t ↦ ?_⟩
  obtain ⟨R, S, L, hR, hS, hL, hRS, hSS, hLL, hend⟩ := hr t
  let R' : Finset (SV (D t) m) := (R.disjSum ∅).disjSum univ
  let S' (i : Fin t) : Finset (SV (D t) m) :=
    ((S i).disjSum ((L i) ×ˢ (univ : Finset (Fin m)))).disjSum ∅
  let L' (i : Fin t) : Finset (SE (D t) m) :=
    ((L i) ×ˢ (univ : Finset (Fin (m+1)))).disjSum (S i)
  dsimp only [stretch]
  refine ⟨R', S', L', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [R'] using Nat.add_le_add_right hR 2
  · intro i
    simp [S', hS, hL, Nat.mul_comm]
  · intro i
    simp [L', hL, hS, Nat.mul_comm, Nat.add_comm]
  · intro i
    exact disjoint_disjSums (disjoint_disjSums (hRS i) (by simp)) (by simp)
  · intro i j hij
    exact disjoint_disjSums (disjoint_disjSums (hSS hij) (disjoint_product.mpr (.inl (hLL hij))))
      (by simp)
  · intro i j hij
    exact disjoint_disjSums (disjoint_product.mpr (.inl (hLL hij))) (hSS hij)
  · intro i
    -- Use the same union on the stretched vertices as in `Packets`.
    let : DecidableEq (SV (D t) m) := Classical.decEq _
    have hold {v : (D t).V} (hv : v ∈ R ∪ S i) : old (D t) m v ∈ R' ∪ S' i := by
      simpa only [mem_union, old, R', S', inl_mem_disjSum] using hv
    have hpos {e : (D t).E} (he : e ∈ L i) (k : ℕ) : pos (D t) m e k ∈ R' ∪ S' i := by
      obtain ⟨hs, hd⟩ := hend i e he
      cases k with
      | zero => exact hold hs
      | succ k =>
        by_cases hk : k < m
        · rw [pos, dif_pos hk]
          apply mem_union_right
          simpa only [S', mid, inl_mem_disjSum, inr_mem_disjSum, mem_product, mem_univ, and_true]
            using he
        · simpa only [pos, dif_neg hk] using hold hd
    rintro (⟨e, j⟩ | v) he
    · have he' : e ∈ L i := (mem_product.mp (inl_mem_disjSum.mp he)).1
      exact ⟨hpos he' j.val, hpos he' (j.val+1)⟩
    · have hv : v ∈ S i := inr_mem_disjSum.mp he
      exact ⟨hold (mem_union_right _ hv), mem_union_left _ (inr_mem_disjSum.mpr (mem_univ _))⟩

end T571
