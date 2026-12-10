import Submission.Budget12

/-! All sampled radii can be chosen among a source of positive-density
local witnesses given merely *frequently* at large radii in that one
sample. A later arbitrarily sparse cofinal subsequence is therefore safe. -/
namespace Erdos101.Exhaust12
open Filter Finset
open scoped Classical
variable {E L J : Type*} {A:E→Finset L}

namespace DenseWindows
variable [DecidableEq L] (W:DenseWindows A)

def reindex (g:ℝ→ℝ) (hg:∀R,R≤g R) : DenseWindows A where
  sites R := W.sites (g R)
  marks R := W.marks (g R)
  inside R := W.inside (g R)
  beta := W.beta
  eta := W.eta
  pos := W.pos
  eta_pos := W.eta_pos
  exhaust l := (tendsto_atTop_mono hg tendsto_id).eventually (W.exhaust l)
  min_degree := (tendsto_atTop_mono hg tendsto_id).eventually W.min_degree
  grows := ((tendsto_atTop_mono hg tendsto_id).eventually W.grows).mono fun R h l hl=>
    (mul_le_mul_of_nonneg_left (hg R) W.eta_pos.le).trans (h l hl)

theorem sample_on {G:ℝ→Prop} (often : ∃ᶠ R in atTop,G R) : ∃ S:Sample W,∀n,G (S.radius n) := by
  have get (R:ℝ) := (often.and_eventually (eventually_ge_atTop R)).exists
  choose g h using get
  obtain ⟨S⟩ := (W.reindex g (fun R=>(h R).2)).sample
  exact ⟨⟨g ∘ S.radius,S.level,S.bound,S.level_lower,(tendsto_atTop_mono (fun R=>(h R).2) tendsto_id).comp S.grows,
    S.order,S.minDegree⟩,fun n=>(h _).1⟩
end DenseWindows

noncomputable def included (B:Finset J) (notes:J→Finset E) (T:Finset E) := B.filter (fun j=>notes j⊆T)

theorem count_miss (B:Finset J) (notes:J→Finset E) (O T:Finset E) (m:ℕ)
    (src:∀j∈B,notes j⊆O) (use:∀e∈O,(B.filter fun j=>e∈notes j).card ≤ m) :
    B.card ≤ (included B notes T).card + m*(O \ T).card := by
  let dead := B \ included B notes T
  let witnesses e := B.filter fun j=>e∈notes j
  have sub : dead ⊆ (O \ T).biUnion witnesses := by
    intro j hj; obtain ⟨jB,no⟩ := Finset.mem_sdiff.mp hj
    have nm : ¬notes j⊆T := fun q=>no (Finset.mem_filter.mpr ⟨jB,q⟩)
    obtain ⟨e,he,hn⟩ := Finset.not_subset.mp nm
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_sdiff.mpr ⟨src _ jB he,hn⟩,Finset.mem_filter.mpr ⟨jB,he⟩⟩
  have hd : dead.card ≤ m*(O \ T).card := calc
    _ ≤ ((O \ T).biUnion witnesses).card := Finset.card_le_card sub
    _ ≤ ∑e∈O \ T,(witnesses e).card := Finset.card_biUnion_le
    _ ≤ ∑_e∈O \ T,m := Finset.sum_le_sum (fun e h=>use e (Finset.mem_sdiff.mp h).1)
    _ = _ := by simp [mul_comm]
  have hh : included B notes T⊆B := Finset.filter_subset _ _
  simp only [dead,Finset.card_sdiff_of_subset hh] at hd
  omega

/-- Input windows are the actual unfiltered hosts, and one-hot stencil
witnesses are initially needed only at a cofinal set of radii. Deleted
marks are charged with *their actual bounded motif reuse* rather than
assuming a thinning of positive-density plots remains frequent. -/
theorem keep_motifs {O:ℝ→Finset E} {V:ℝ→Finset L} {a b C:ℝ} {wid:ℕ}
    (scl:Seed.Ordinal.ScaleInputs A O V a b C wid) (F:ℝ→Finset J) (notes:ℝ→J→Finset E)
    (m:ℕ) {β:ℝ} (hβ:0<β)
    (mass : ∃ᶠ R in atTop, β*R^2≤(F R).card ∧ (∀j∈F R,notes R j⊆O R) ∧
       ∀e∈O R,((F R).filter fun j=>e∈notes R j).card ≤ m) :
    ∃ (W:DenseWindows A) (S:Sample W) (c:ℝ), 0<c ∧
      (∀R,W.sites R⊆V R ∧ W.marks R=induced A (O R) (W.sites R)) ∧
      ∀n, let R:=S.radius n
          let B:=included (F R) (notes R) (W.marks R)
          c*(W.sites R).card^2 ≤ B.card ∧ (∀j∈B,notes R j⊆W.marks R) ∧
             ∀e∈W.marks R,(B.filter fun j=>e∈notes R j).card ≤ m := by
  let δ : ℝ := (β/2)/(m+1)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have eq : δ*((m:ℝ)+1)=β/2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨W,old,small⟩ := scale_loss A δ hδ O V scl.a_pos scl.b_pos scl.C_pos scl.size scl.escape scl.cap scl.pair scl.support
  let c := β/2 / C^2
  have hc : 0<c := by dsimp [c]; exact div_pos (half_pos hβ) (sq_pos_of_pos scl.C_pos)
  have hC : c*C^2=β/2 := div_mul_cancel₀ _ (sq_pos_of_pos scl.C_pos).ne'
  have rich := (mass.and_eventually ((small.and scl.size).and (eventually_ge_atTop 0)))
  obtain ⟨S,good⟩ := W.sample_on rich
  refine ⟨W,S,c,hc,old,?_⟩
  intro n; let R:=S.radius n
  obtain ⟨⟨hm,src,huse⟩,⟨hsmall,hsize⟩,hR⟩ := good n
  let T:=W.marks R
  let B:=included (F R) (notes R) T
  have cnt : ((F R).card:ℝ) ≤ B.card + (m:ℝ)*((O R) \ T).card := by
    exact_mod_cast count_miss _ _ _ T m src huse
  have rv : ((W.sites R).card:ℝ) ≤ C*R := (show ((W.sites R).card:ℝ) ≤ (V R).card by exact_mod_cast Finset.card_le_card (old R).1).trans hsize
  have rv' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) rv 2) hc.le
  have clip : c*((W.sites R).card:ℝ)^2 ≤ β/2*R^2 := by
    rw [mul_pow,←mul_assoc,hC] at rv'; exact rv'
  have loss : (m:ℝ)*((O R) \ T).card ≤ β/2*R^2 := calc
    _ ≤ m*(δ*R^2) := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
    _ ≤ β/2*R^2 := by nlinarith only [congrArg (· * R^2) eq, mul_nonneg hδ.le (sq_nonneg R)]
  refine ⟨clip.trans (by linarith only [hm,cnt,loss]), ?_,?_⟩
  · exact fun j hj=>(Finset.mem_filter.mp hj).2
  · intro e he
    have incl : (B.filter fun j=>e∈notes R j) ⊆ (F R).filter (fun j=>e∈notes R j) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    rw [(old _).2] at he
    exact (Finset.card_le_card incl).trans (huse _ (Finset.mem_filter.mp he).1)

end Erdos101.Exhaust12
