import Submission.Compiler713.PinCounting

/-! # Counting macroscopic non-robust fibres by disjoint terminal pairs

A failure of `Robust` provides its own `K`-label obstruction, with no loss in
the cutoff. All ordered pairs of different corners surviving that obstruction
fail to be open. At high first-corner degree we count witnesses. Importantly,
the second terminal is uniquely recoverable from the first on a matching;
there is **no codegree bound required on the corner diagonal**. -/
open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Macro
noncomputable section
variable {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def common (h p : V) : Finset V := G.neighborFinset h ∩ G.neighborFinset p

def codeg (h p : V) : ℕ := (common G h p).card

@[simp] theorem mem_common {h p r : V} : r ∈ common G h p ↔ G.Adj h r ∧ G.Adj p r := by
  simp [common]

/-- Delete the failure cover and keep all surviving corners. -/
theorem corners_of_not_robust {h p : V} {u K m : ℕ} (large : m ≤ codeg G h p)
    (fail : ¬Robust G u K h p) :
    ∃ S : Finset V, S ⊆ common G h p ∧ m-K ≤ S.card ∧
      ∀ r ∈ S, ∀ s ∈ S, ¬OpenKernel G u K h p r s := by
  classical
  unfold Robust at fail
  push Not at fail
  obtain ⟨F,hF,block⟩ := fail
  let S := common G h p \ F
  refine ⟨S,sdiff_subset,?_,?_⟩
  · exact (Nat.sub_le_sub_left hF _).trans
      ((Nat.sub_le_sub_right large _).trans (Finset.le_card_sdiff F (common G h p)))
  · intro r hr s hs op
    obtain ⟨f,h1,h2,_,_,outside⟩ := op.2 F hF (mem_sdiff.mp hr).2 (mem_sdiff.mp hs).2
    obtain ⟨i,hi⟩ := block f h1 h2
    exact (outside i).1 hi

private abbrev Entry (V : Type*) := (V × V) × (V × V)

/-- Squares in a terminal matching whose first corner has small degree.
Fix that corner r, then h. There are <A choices for h and at most Δ for s;
the matching determines p. -/
private theorem low_degree_count (M : Finset (V × V)) (sep : Pin.Separated M)
    (T : Finset (Entry V)) (A Δ : ℕ) (hΔ : ∀ x, G.degree x ≤ Δ)
    (labels : ∀ z ∈ T, z.1 ∈ M ∧ G.Adj z.1.1 z.2.1 ∧ G.Adj z.1.1 z.2.2 ∧ G.degree z.2.1 < A) :
    T.card ≤ Fintype.card V * A * Δ := by
  classical
  let U := (univ : Finset V).filter (fun r => G.degree r < A)
  have h := Pin.distribute_const T U (fun z => z.2.1) (A*Δ)
    (fun z hz => mem_filter.mpr ⟨mem_univ _, (labels z hz).2.2.2⟩)
  have bound (r : V) (hr : r∈U) : (T.filter (fun z => z.2.1=r)).card ≤ A*Δ := by
    let Q := T.filter (fun z => z.2.1=r)
    calc Q.card ≤ (G.neighborFinset r).card * Δ := by
           apply Pin.distribute_const Q (G.neighborFinset r) (fun z => z.1.1) Δ
           · intro z hz
             obtain ⟨ht,he⟩ := mem_filter.mp hz
             exact (G.mem_neighborFinset ..).mpr (he ▸ (labels z ht).2.1.symm)
           · intro x _
             calc (Q.filter (fun z => z.1.1=x)).card ≤ (G.neighborFinset x).card := by
                    apply card_le_card_of_injOn (fun z => z.2.2)
                    · intro z hz
                      obtain ⟨hq,he⟩ := mem_filter.mp hz
                      exact (G.mem_neighborFinset ..).mpr (he ▸ (labels z (mem_filter.mp hq).1).2.2.1)
                    · intro z hz z' hz' he
                      obtain ⟨hq,hx⟩ := mem_filter.mp hz
                      obtain ⟨hq',hx'⟩ := mem_filter.mp hz'
                      obtain ⟨hzT,hrz⟩ := mem_filter.mp hq
                      obtain ⟨hzT',hrz'⟩ := mem_filter.mp hq'
                      exact Prod.ext (sep.fst (labels z hzT).1 (labels z' hzT').1 (hx.trans hx'.symm))
                        (Prod.ext (hrz.trans hrz'.symm) he)
                  _ ≤ _ := (G.card_neighborFinset_eq_degree _).le.trans (hΔ _)
         _ ≤ _ := by rw [G.card_neighborFinset_eq_degree]; exact Nat.mul_le_mul_right _ (mem_filter.mp hr).2.le
  exact (h bound).trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (A*Δ) U.card_le_univ)

/-- Graph-independent accounting at the bad-path interface. Each non-open
high-degree kernel gives `b` members of `B` with key `(h,(r,s))`. The key is
injective across squares of the matching. -/
theorem matching_count (u K m A b Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (B : Finset E) (key : E → V × (V × V))
    (many : ∀ h p r s, h ≠ p → r ≠ s → r ∈ common G h p → s ∈ common G h p →
      ¬OpenKernel G u K h p r s → A ≤ G.degree r → b ≤ (B.filter (fun e => key e=(h,r,s))).card)
    (M : Finset (V × V)) (sep : Pin.Separated M)
    (hM : ∀ z ∈ M, z.1 ≠ z.2 ∧ m ≤ codeg G z.1 z.2 ∧ ¬Robust G u K z.1 z.2) :
    b * M.card * (m-K) * (m-K-1) ≤ b * Fintype.card V * A * Δ + B.card := by
  classical
  choose! C hC hcard hopen using fun z hz => corners_of_not_robust G (hM z hz).2.1 (hM z hz).2.2
  let T : Finset (Entry V) := Pin.tagged M (fun z => (C z).offDiag)
  have ht (z : Entry V) (hz : z∈T) : z.1∈M ∧ z.2.1∈C z.1 ∧ z.2.2∈C z.1 ∧ z.2.1≠z.2.2 := by
    simpa [T,mem_offDiag] using hz
  have tot : M.card * ((m-K)*(m-K-1)) ≤ T.card := by
    rw [show T.card = ∑ z∈M, (C z).offDiag.card from Pin.card_tagged ..]
    change M.card • ((m-K)*(m-K-1)) ≤ _
    apply Finset.card_nsmul_le_sum
    intro z hz
    rw [offDiag_card]
    exact (Nat.mul_le_mul (hcard z hz) (Nat.sub_le_sub_right (hcard z hz) 1)).trans_eq (by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one])
  let L := T.filter (fun z => G.degree z.2.1 < A)
  let H := T.filter (fun z => A ≤ G.degree z.2.1)
  have lC : L.card ≤ Fintype.card V * A * Δ := by
    apply low_degree_count G M sep _ A Δ hΔ
    intro z hz
    obtain ⟨htT, hlo⟩ := mem_filter.mp hz
    obtain ⟨hm,hr,hs,_⟩ := ht z htT
    exact ⟨hm, ((mem_common G).mp (hC z.1 hm hr)).1, ((mem_common G).mp (hC z.1 hm hs)).1, hlo⟩
  let proj (z : Entry V) := (z.1.1,z.2)
  have hiC : H.card * b ≤ B.card := by
    apply Pin.multiply_le_of_fibres H B proj key b
    · intro z hz z' hz' he
      change (z.1.1,z.2) = (z'.1.1,z'.2) at he
      obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj he
      exact Prod.ext (sep.fst (ht z (mem_filter.mp hz).1).1 (ht z' (mem_filter.mp hz').1).1 eq₁) eq₂
    · intro z hz
      obtain ⟨htT,hhi⟩ := mem_filter.mp hz
      obtain ⟨hm,hr,hs,diff⟩ := ht z htT
      simpa [proj] using many z.1.1 z.1.2 z.2.1 z.2.2 (hM _ hm).1 diff (hC _ hm hr) (hC _ hm hs)
        (hopen _ hm _ hr _ hs) hhi
  have part : T.card ≤ L.card + H.card := Pin.sub_union_bound T L H (fun z hz => by
    rcases lt_or_ge (G.degree z.2.1) A with h|h
    · exact Or.inl (mem_filter.mpr ⟨hz,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hz,h⟩))
  calc b*M.card*(m-K)*(m-K-1) = (M.card*((m-K)*(m-K-1)))*b := by ring
       _ ≤ (L.card+H.card)*b := Nat.mul_le_mul_right b (tot.trans part)
       _ ≤ (Fintype.card V*A*Δ)*b+B.card := by
         rw [Nat.add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_right _ lC) hiC
       _ = _ := by ring

/-- A maximal matching's endpoint set covers every nonrobust ordered pair
above threshold. The factor of two comes only from taking both endpoints. -/
theorem cover_count (u K m A b Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (B : Finset E) (key : E → V × (V × V))
    (many : ∀ h p r s, h ≠ p → r ≠ s → r ∈ common G h p → s ∈ common G h p →
      ¬OpenKernel G u K h p r s → A ≤ G.degree r → b ≤ (B.filter (fun e => key e=(h,r,s))).card) :
    ∃ Z : Finset V, b*Z.card*(m-K)*(m-K-1) ≤ 2*(b*Fintype.card V*A*Δ+B.card) ∧
      ∀ h p, h ∉ Z → p ∉ Z → h ≠ p → m ≤ codeg G h p → Robust G u K h p := by
  classical
  let S := (univ : Finset (V × V)).filter (fun z => z.1 ≠ z.2 ∧ m ≤ codeg G z.1 z.2 ∧ ¬Robust G u K z.1 z.2)
  obtain ⟨M,hM,sep,hit⟩ := Pin.exists_packing_cover S
  have hm := matching_count G u K m A b Δ hΔ B key many M sep (fun z hz => (mem_filter.mp (hM hz)).2)
  refine ⟨Pin.endsOf M,?_,?_⟩
  · calc b*(Pin.endsOf M).card*(m-K)*(m-K-1) ≤ b*(2*M.card)*(m-K)*(m-K-1) := by gcongr; exact Pin.card_endsOf _
         _ = 2*(b*M.card*(m-K)*(m-K-1)) := by ring
         _ ≤ _ := Nat.mul_le_mul_left 2 hm
  · intro h p hh hp hd hc
    by_contra hf
    obtain ⟨v,hv,hvz⟩ := hit (h,p) (mem_filter.mpr ⟨mem_univ _,hd,hc,hf⟩)
    rcases Pin.mem_ends.mp hv with e|e
    · exact hh (by simpa [e] using hvz)
    · exact hp (by simpa [e] using hvz)

end
end Compiler713.Macro
