import Submission.EG.PaletteMatching

/-! The two marginal laws used in the reservoir draw: vertices in a list and
edges in a fixed matching. The ground coordinates are exactly the vertices of
`V`, not an ambient interval of vertex labels. -/
namespace EG.Palette
noncomputable section
open Finset Color

abbrev Paint (V : Vs) := V → Fin 5

def sample (V : Vs) (A : Finset (Fin 5)) (c : Paint V) : Vs :=
  V.filter fun x => extendColor V c 4 x ∈ A

theorem sample_sub (V : Vs) (A : Finset (Fin 5)) (c : Paint V) : sample V A c ⊆ V := filter_subset ..

@[simp] theorem mem_sample (V : Vs) (A : Finset (Fin 5)) (c : Paint V) (v : V) :
    v.val ∈ sample V A c ↔ c v ∈ A := by simp [sample,v.property]

theorem sample_disjoint (V : Vs) (c : Paint V) {A D : Finset (Fin 5)} (h : Disjoint A D) :
    Disjoint (sample V A c) (sample V D c) := disjoint_left.mpr fun _ ha hd =>
  disjoint_left.mp h (mem_filter.mp ha).2 (mem_filter.mp hd).2

theorem count_sample (V S : Vs) (A : Finset (Fin 5)) (c : Paint V) :
    paletteCount (S.subtype (· ∈ V)) A c = (S ∩ sample V A c).card := by
  classical
  have he : (S ∩ sample V A c).subtype (· ∈ V) = (S.subtype (· ∈ V)).filter (fun x => c x ∈ A) := by
    ext x; simp
  calc
    _ = ((S.subtype (· ∈ V)).filter (fun x => c x ∈ A)).card := by
      apply congrArg card; ext; simp
    _ = _ := by rw [← he,card_subtype,filter_eq_self.mpr (inter_subset_right.trans (sample_sub ..))]

theorem prob_small_list (V S : Vs) (hs : S ⊆ V) (A : Finset (Fin 5)) :
    prob (fun c : Paint V => 10*(S ∩ sample V A c).card < A.card*S.card) ≤
      Real.exp (-(A.card : ℝ)*S.card/40) := by
  have h := (chernoff_palette (S.subtype (· ∈ V)) A).lower_half
  simp only [count_sample,card_subtype,filter_eq_self.mpr hs,rate,Fintype.card_fin] at h
  refine (prob_mono (Q := fun c : Paint V => ((S ∩ sample V A c).card : ℝ) ≤
    S.card*((A.card : ℝ)/5)/2) (fun c hc => ?_)).trans (h.trans_eq (congrArg Real.exp (by ring)))
  have hh : (10 : ℝ)*(S ∩ sample V A c).card < A.card*S.card := by exact_mod_cast hc
  linarith only [hh]

/-- A fixed matching with pairs crossing `X` survives at the squared marginal
rate. The two sides and coordinate injectivity imply disjoint endpoint supports. -/
theorem prob_small_matching {V X : Vs} {E : Ed} {M : Pairs} (hx : X ⊆ V)
    (h : Witness V X E M) (A : Finset (Fin 5)) (hA : A.card = 2) :
    prob (fun c : Paint V => 20*(retained M (sample V A c)).card < M.card) ≤
      Real.exp (-(M.card : ℝ)/50) := by
  classical
  let x (i : M) : V := ⟨i.val.1,hx (h.edge i i.property).1⟩
  let y (i : M) : V := ⟨i.val.2,(mem_sdiff.mp (h.edge i i.property).2.1).1⟩
  have hxy (i j : M) : x i ≠ y j := by
    intro he
    have he' : i.val.1 = j.val.2 := congrArg Subtype.val he
    exact (mem_sdiff.mp (h.edge j j.property).2.1).2 (he' ▸ (h.edge i i.property).1)
  have hdis : (↑(univ : Finset M) : Set M).PairwiseDisjoint (fun i => ({x i, y i} : Finset V)) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun v hi hj => ?_
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with hl | hr
    · exact hij (Subtype.ext (h.left i.property j.property (congrArg Subtype.val hl)))
    · exact hxy i j hr
    · exact hxy j i hl.symm
    · exact hij (Subtype.ext (h.right i.property j.property (congrArg Subtype.val hr)))
  have heq (c : Paint V) : hits univ (fun i c => c (x i) ∈ A ∧ c (y i) ∈ A) c =
      (retained M (sample V A c)).card := by
    let P (i : ℕ × ℕ) (c : Paint V) := i.1 ∈ sample V A c ∧ i.2 ∈ sample V A c
    calc
      _ = hits univ (fun i : M => P i.val) c := by
        apply congrArg card; ext i
        simp only [mem_filter,mem_univ,true_and]
        change _ ↔ (x i).val ∈ sample V A c ∧ (y i).val ∈ sample V A c
        rw [mem_sample,mem_sample]
      _ = hits M P c := hits_subtype M P c
      _ = _ := hits_eq_card_filter ..
  have hc := (chernoff_matching univ x y A (fun i _ => hxy i i) hdis).lower_half
  simp only [heq,card_univ,Fintype.card_coe,rate,hA,Fintype.card_fin,Nat.cast_ofNat] at hc
  refine (prob_mono (Q := fun c : Paint V => ((retained M (sample V A c)).card : ℝ) ≤
    M.card*((2:ℝ)/5)^2/2) (fun c hbad => ?_)).trans (hc.trans_eq (congrArg Real.exp (by ring)))
  have hh : 20*((retained M (sample V A c)).card : ℝ) < M.card := by exact_mod_cast hbad
  linarith [Nat.cast_nonneg (α := ℝ) M.card]

end
end EG.Palette
