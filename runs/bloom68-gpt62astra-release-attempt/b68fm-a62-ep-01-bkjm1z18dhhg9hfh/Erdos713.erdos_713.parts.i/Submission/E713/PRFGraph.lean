import Submission.E713.PRFFlags
import Submission.E713.PRFLine

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Reverse the flag count: two witnesses recover the line, so a failed global
test on a good pair must cost at least one failed neighborhood reflection. -/
open SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PRF

variable {V K : Type} [Fintype V] [AddCommGroup K] (G : SimpleGraph V) (t : Table V)
    (cl : Closed G t) (keep : Set V) (f : V → K) (g : K) (inj : Set.InjOn f keep)

include cl inj in
private theorem missing_witness {p : V × V} (hp : Affine t keep f g p)
    (bad : ¬Allowed g (f p.1, f p.2)) :
    ∃ w ∈ G.commonNeighbors p.1 p.2, ¬HasRef G keep f w p := by
  by_contra! hall
  have hcc := cl.cc hp.1
  rw [Nat.card_eq_fintype_card] at hcc
  obtain ⟨u,v,huv⟩ := Fintype.one_lt_card_iff.mp
    (by omega : 1 < Fintype.card (G.commonNeighbors p.1 p.2))
  obtain ⟨r,hur,hrk,hrf⟩ := hall u.val u.property
  obtain ⟨s,hvs,hsk,hsf⟩ := hall v.val v.property
  have hrs := inj hrk hsk (hrf.trans hsf.symm)
  subst s
  have hr := G.mem_commonNeighbors.mpr ⟨hur,hvs⟩
  rw [cl.back hp.1 u.property v.property (fun he ↦ huv (Subtype.ext he))] at hr
  apply bad
  apply allowed_of_mem
  rw [← hrf]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr ⊢
  rcases hr with hx | hy | hz
  · exact Or.inl (congrArg f hx)
  · exact Or.inr (Or.inl (congrArg f hy))
  · exact Or.inr (Or.inr ((congrArg f hz).trans hp.2.2.2.2))

include cl inj in
private theorem bad_pairs_le_flags :
    let E := Affine t keep f g
    num (fun p : V × V ↦ E p ∧ ¬Allowed g (f p.1,f p.2)) ≤
      ∑ w, flagCount G w (fun p ↦ E p ∧ ¬HasRef G keep f w p) := by
  let E := Affine t keep f g
  let bad (p : V × V) := E p ∧ ¬Allowed g (f p.1,f p.2)
  change num bad ≤ _
  rw [num_eq_sum bad, sum_flagCount G (fun w p ↦ E p ∧ ¬HasRef G keep f w p)]
  apply Finset.sum_le_sum
  intro p _
  by_cases hb : bad p
  · rw [if_pos hb]
    obtain ⟨w,hw,hm⟩ := missing_witness G t cl keep f g inj hb.1 hb.2
    let W (w : V) := (E p ∧ ¬HasRef G keep f w p) ∧ G.Adj w p.1 ∧ G.Adj w p.2
    have : Nonempty (Subtype W) := ⟨⟨w,⟨hb.1,hm⟩,(G.mem_commonNeighbors.mp hw).1.symm,
      (G.mem_commonNeighbors.mp hw).2.symm⟩⟩
    exact Nat.card_pos (α := Subtype W)
  · simp [hb]

include cl inj in
/-- A finite bound already in first-moment units. Its normalized lower bound
on the mass of `Allowed g` tends to one (since `37 - 24 * 3 / 2 = 1`). -/
theorem incidence_bound [Finite K] :
    37 * (num (Affine t keep f g) : ℝ) ≤ (num (Allowed g) : ℝ) +
      24 * Real.sqrt (3 * (Nat.card V : ℝ)) * G.edgeFinset.card := by
  let E := Affine t keep f g
  let φ (p : V × V) := (f p.1, f p.2)
  let F (w : V) := flagCount G w E
  let B (w : V) := flagCount G w (fun p ↦ E p ∧ ¬HasRef G keep f w p)
  let q := Real.sqrt (3 * (Nat.card V : ℝ))
  have hF : ∑ w, F w = 3 * num E := sum_good_flags G t cl E (fun p he ↦ he.1)
  have hB : num (fun p ↦ E p ∧ ¬Allowed g (φ p)) ≤ ∑ w, B w :=
    bad_pairs_le_flags G t cl keep f g inj
  have hsplit : num E ≤ num (Allowed g) + ∑ w, B w := by
    have hi : Set.InjOn φ {p | E p} := by
      intro a ha b hb he
      exact Prod.ext (inj ha.2.1 hb.2.1 (congrArg Prod.fst he))
        (inj ha.2.2.1 hb.2.2.1 (congrArg Prod.snd he))
    have h₀ := num_and_preimage_le_of_injOn φ E (Allowed g) hi
    let ok (p : V × V) := E p ∧ Allowed g (φ p)
    let fail (p : V × V) := E p ∧ ¬Allowed g (φ p)
    have hs : num E ≤ num (fun p ↦ ok p ∨ fail p) := num_mono (fun p hp ↦ by
      by_cases ha : Allowed g (φ p)
      · exact Or.inl ⟨hp,ha⟩
      · exact Or.inr ⟨hp,ha⟩)
    exact hs.trans ((num_or_le ok fail).trans (Nat.add_le_add h₀ hB))
  have hl (w : V) : (B w : ℝ) ≤ 12*(q*G.degree w - F w) := flag_charge G t cl keep f g w
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun w _ ↦ hl w)
  rw [← Nat.cast_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, ← Nat.cast_sum, hF] at ht
  push_cast at ht
  have hs : (num E : ℝ) ≤ (num (Allowed g) : ℝ) + ((∑ w, B w : ℕ) : ℝ) := by exact_mod_cast hsplit
  change 37 * (num E : ℝ) ≤ (num (Allowed g) : ℝ) + 24*q*G.edgeFinset.card
  rw [Nat.cast_sum] at hs
  linarith only [hs, ht]

end Erdos713Partial.Prism.PRF
