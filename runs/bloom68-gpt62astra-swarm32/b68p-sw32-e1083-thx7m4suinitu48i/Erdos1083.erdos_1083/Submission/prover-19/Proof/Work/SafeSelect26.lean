import Submission.Proof.Work.SafeGeometry26

/-! # Heavy clean endpoint selection on actual parent edges

`uniform_selection` fixes the loss and the format before the node. The two full
query masks are billed on original pairs; neither the covers nor the endpoint
maps need to be injective. Only queries represented in `Selection.R` must drop
rank.
-/
namespace Erdos1083.Safe26

open Finset MvPolynomial GermPartition6 RealRank PolarForest32 PolarClaims5
noncomputable section

variable {a b nx ny D hx hy : ℕ} {A ε : ℝ} {F : Family a b} {i : F.ι}

/-- A heavy restriction of counted edges to one clean piece on each shore. -/
structure Selection (s : Node F i nx ny D A ε hx hy) (B O : ℕ) where
  U : Set (Pt nx)
  V : Set (Pt ny)
  subU : U ⊆ s.Sx
  subV : V ⊆ s.Sy
  fmtU : Format U O
  fmtV : Format V O
  cleanU : PolyClean D U
  cleanV : PolyClean D V
  E' : Finset (F.Pair i)
  subE : E' ⊆ s.E
  ends : ∀ z ∈ E', s.scene.x z.1 ∈ U ∧ s.scene.y z.2 ∈ V
  nonempty : E'.Nonempty
  B_pos : 0 < B
  heavy : s.E.card ≤ B * E'.card

private theorem heavy_cover {α β : Type*} {S : Finset α} {T : Finset β}
    (K : β → Finset α) (hne : S.Nonempty) (hc : ∀ z ∈ S, ∃ k ∈ T, z ∈ K k) :
    ∃ k ∈ T, S.card ≤ T.card * (K k).card := by
  classical
  obtain ⟨z, hz⟩ := hne
  obtain ⟨k, hk, _⟩ := hc z hz
  obtain ⟨k, hk, hm⟩ := T.exists_max_image (fun j => (K j).card) ⟨k, hk⟩
  refine ⟨k, hk, ?_⟩
  calc
    S.card ≤ (T.biUnion K).card := card_le_card fun z hz => mem_biUnion.mpr (hc z hz)
    _ ≤ ∑ j ∈ T, (K j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ T, (K k).card := sum_le_sum hm
    _ = _ := by simp

/-- Both bounds precede the family and the node. The loss is the product of
positive (padded) one-shore cover bounds; the format is their unpadded maximum. -/
theorem uniform_selection (nx ny D d : ℕ) : ∃ B O : ℕ, 0 < B ∧
    ∀ {a b : ℕ} {F : Family a b} {i : F.ι} {A ε : ℝ} {hx hy : ℕ}
      (s : Node F i nx ny D A ε hx hy), s.fmt ≤ d → s.E = ∅ ∨ Nonempty (Selection s B O) := by
  classical
  obtain ⟨Ox, coverX⟩ := uniform_polynomial_cover (Fin nx) d D
  obtain ⟨Oy, coverY⟩ := uniform_polynomial_cover (Fin ny) d D
  have hB : 0 < (Ox+1)*(Oy+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨(Ox+1)*(Oy+1), max Ox Oy, hB, ?_⟩
  intro a b F i A ε hx hy s hd
  rcases s.E.eq_empty_or_nonempty with he | hn
  · exact Or.inl he
  obtain ⟨Tx, hTx, cx, fx⟩ := coverX s.Sx (s.fx.mono hd)
  obtain ⟨Ty, hTy, cy, fy⟩ := coverY s.Sy (s.fy.mono hd)
  let K (k : Set (Pt nx) × Set (Pt ny)) :=
    s.E.filter fun z => s.scene.x z.1 ∈ k.1 ∧ s.scene.y z.2 ∈ k.2
  have cover (z) (hz : z ∈ s.E) : ∃ k ∈ Tx ×ˢ Ty, z ∈ K k := by
    obtain ⟨U, hU, hu⟩ := (cx _).mp (s.ends z hz).1
    obtain ⟨V, hV, hv⟩ := (cy _).mp (s.ends z hz).2
    exact ⟨(U,V), mem_product.mpr ⟨hU,hV⟩, mem_filter.mpr ⟨hz,hu,hv⟩⟩
  obtain ⟨⟨U,V⟩, huv, hmass⟩ := heavy_cover K hn cover
  obtain ⟨hU,hV⟩ := mem_product.mp huv
  have hc : (Tx ×ˢ Ty).card ≤ (Ox+1)*(Oy+1) := by
    rw [card_product]
    exact Nat.mul_le_mul (hTx.trans (Nat.le_succ _)) (hTy.trans (Nat.le_succ _))
  refine Or.inr ⟨{
    U := U, V := V
    subU := fun x h => (cx x).mpr ⟨U,hU,h⟩
    subV := fun y h => (cy y).mpr ⟨V,hV,h⟩
    fmtU := Format.mono (fx U hU).1 (le_max_left ..)
    fmtV := Format.mono (fy V hV).1 (le_max_right ..)
    cleanU := (fx U hU).2, cleanV := (fy V hV).2
    E' := K (U,V), subE := filter_subset ..
    ends := fun _ h => (mem_filter.mp h).2
    nonempty := ?_, B_pos := hB
    heavy := hmass.trans (Nat.mul_le_mul_right _ hc) }⟩
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.mul_zero] at hmass
  exact (not_le_of_gt (card_pos.mpr hn)) hmass

namespace Selection
variable {B O : ℕ} {s : Node F i nx ny D A ε hx hy} (q : Selection s B O)

open Classical in
/-- All selected edges with a right-hand query identically zero on `U`. -/
def fullX : Finset (F.Pair i) := q.E'.filter fun z => ZeroOn q.U (s.scene.px z.2)

open Classical in
/-- All selected edges with a left-hand query identically zero on `V`. -/
def fullY : Finset (F.Pair i) := q.E'.filter fun z => ZeroOn q.V (s.scene.py z.1)

open Classical in
/-- An edge whose queries are both full is charged only once. -/
def debit : Finset (F.Pair i) := q.fullX ∪ q.fullY

open Classical in
/-- The two proper tests must hold simultaneously on the same remaining edge. -/
def R : Finset (F.Pair i) := q.E' \ q.debit

theorem mem_fullX {z : F.Pair i} : z ∈ q.fullX ↔ z ∈ q.E' ∧ ZeroOn q.U (s.scene.px z.2) :=
  by classical exact mem_filter

theorem mem_fullY {z : F.Pair i} : z ∈ q.fullY ↔ z ∈ q.E' ∧ ZeroOn q.V (s.scene.py z.1) :=
  by classical exact mem_filter

theorem mem_R {z : F.Pair i} : z ∈ q.R ↔ z ∈ q.E' ∧
    ¬ ZeroOn q.U (s.scene.px z.2) ∧ ¬ ZeroOn q.V (s.scene.py z.1) := by
  classical
  simp only [R, mem_sdiff, debit, mem_union, q.mem_fullX, q.mem_fullY]
  tauto

theorem debit_sub_E' : q.debit ⊆ q.E' := by
  classical exact union_subset (filter_subset ..) (filter_subset ..)

theorem debit_sub : q.debit ⊆ s.E := q.debit_sub_E'.trans q.subE

theorem R_sub : q.R ⊆ s.E := fun _ hz => q.subE (q.mem_R.mp hz).1

/-- Apply each rectangle rule only to its full mask, not to their union. -/
theorem debit_bill : (q.debit.card : ℝ) ≤ (2*A) * price a b (F.R i) ε := by
  classical
  have hE := q.subE.trans s.sub
  have hX := s.scene.rectX q.fullX ((filter_subset ..).trans hE) (fun p hp t ht =>
    (q.mem_fullX.mp ht).2 _ (q.ends p (q.mem_fullX.mp hp).1).1)
  have hY := s.scene.rectY q.fullY ((filter_subset ..).trans hE) (fun p hp t ht =>
    (q.mem_fullY.mp hp).2 _ (q.ends t (q.mem_fullY.mp ht).1).2)
  calc
    (q.debit.card : ℝ) ≤ q.fullX.card + (q.fullY.card : ℝ) := by
      exact_mod_cast card_union_le q.fullX q.fullY
    _ ≤ _ := by linarith only [hX, hY]

/-- Exact accounting: even overlap of the two full masks does not lose edges. -/
theorem split_card : q.E'.card = q.debit.card + q.R.card := by
  classical
  rw [add_comm]
  exact (card_sdiff_add_card_eq_card q.debit_sub_E').symm

/-- Real, not truncated natural-number, division by the uniform loss. -/
theorem retained : (s.E.card : ℝ) / B ≤ q.debit.card + (q.R.card : ℝ) := by
  have hp : (0 : ℝ) < B := by exact_mod_cast q.B_pos
  have hm : (s.E.card : ℝ) ≤ (B : ℝ) * q.E'.card := by exact_mod_cast q.heavy
  calc
    (s.E.card : ℝ) / B ≤ q.E'.card := (div_le_iff₀ hp).2 (by simpa only [mul_comm] using hm)
    _ = _ := by exact_mod_cast q.split_card

/-- Both evaluations and both non-fullness assertions refer to the same original pair. -/
theorem proper (z : F.Pair i) (hz : z ∈ q.R) :
    s.scene.x z.1 ∈ q.U ∧ s.scene.y z.2 ∈ q.V ∧
    eval (s.scene.x z.1) (s.scene.px z.2) = 0 ∧ eval (s.scene.y z.2) (s.scene.py z.1) = 0 ∧
    ¬ ZeroOn q.U (s.scene.px z.2) ∧ ¬ ZeroOn q.V (s.scene.py z.1) := by
  obtain ⟨hE, hX, hY⟩ := q.mem_R.mp hz
  have hs := s.sub (q.subE hE)
  exact ⟨(q.ends z hE).1, (q.ends z hE).2, s.scene.hitX z hs, s.scene.hitY z hs, hX, hY⟩

private theorem trace_lt_of_proper_hit {n : ℕ} {U : Set (Pt n)} {p : Poly n} {u : Pt n}
    (hU : PolyClean D U) (hp : p.totalDegree ≤ D) (hn : ¬ ZeroOn U p)
    (hu : u ∈ U) (hz : eval u p = 0) : dim {x | x ∈ U ∧ eval x p = 0} < dim U := by
  classical
  by_cases h0 : dim U = 0
  · exfalso
    apply ((hU p hp).resolve_left hn) ∅ (by simp [h0])
    have he : project ((↑) : (∅ : Finset (Fin n)) → Fin n) {x | x ∈ U ∧ eval x p = 0} = Set.univ :=
      Set.eq_univ_of_forall fun _ => ⟨u, ⟨hu,hz⟩, Subsingleton.elim _ _⟩
    simp [OpenProjection, he]
  · exact (hU.test_or_drop (Nat.pos_of_ne_zero h0) hp).resolve_left hn

/-- The bound controls the whole real trace for a query occurring on a remaining edge. -/
theorem rankX (z : F.Pair i) (hz : z ∈ q.R) :
    dim {u | u ∈ q.U ∧ eval u (s.scene.px z.2) = 0} < dim q.U := by
  obtain ⟨hu, _, h0, _, hn, _⟩ := q.proper z hz
  exact trace_lt_of_proper_hit q.cleanU (s.scene.degX z (s.sub (q.R_sub hz))) hn hu h0

theorem rankY (z : F.Pair i) (hz : z ∈ q.R) :
    dim {v | v ∈ q.V ∧ eval v (s.scene.py z.1) = 0} < dim q.V := by
  obtain ⟨_, hv, _, h0, _, hn⟩ := q.proper z hz
  exact trace_lt_of_proper_hit q.cleanV (s.scene.degY z (s.sub (q.R_sub hz))) hn hv h0

theorem capX (y : F.Right i) (hy : ∃ z ∈ q.R, z.2 = y) :
    dim {u | u ∈ q.U ∧ eval u (s.scene.px y) = 0} ≤ dim q.U - 1 := by
  obtain ⟨z,hz,rfl⟩ := hy
  exact Nat.le_pred_of_lt (q.rankX z hz)

theorem capY (x : F.Left i) (hx : ∃ z ∈ q.R, z.1 = x) :
    dim {v | v ∈ q.V ∧ eval v (s.scene.py x) = 0} ≤ dim q.V - 1 := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact Nat.le_pred_of_lt (q.rankY z hz)

theorem R_empty (h : dim q.U = 0 ∨ dim q.V = 0) : q.R = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  rcases h with h | h
  · have hd := q.rankX z hz
    omega
  · have hd := q.rankY z hz
    omega

end Selection
end
end Erdos1083.Safe26
