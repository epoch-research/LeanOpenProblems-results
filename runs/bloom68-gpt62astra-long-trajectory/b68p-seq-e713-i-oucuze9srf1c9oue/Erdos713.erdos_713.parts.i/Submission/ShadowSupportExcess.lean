import Submission.ShadowSupportBasic

/-! Charge *one endpoint pair*, not all pairs of paths. In a square-free
host a repeated three-path entry either has ends with a common neighbor,
or extends a hexagon-supported pair by a single edge. -/
namespace Shadow713.Support
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem repeated_ends (hsq : SquareFree G) {a b : V} (hp : 1 < P3 G a b) :
    (∃ i, G.Adj a i ∧ G.Adj b i) ∨ ∃ c, HexPair G a c ∧ G.Adj c b := by
  classical
  obtain ⟨⟨i,j⟩,hp,⟨u,v⟩,hq,hne⟩ := one_lt_card.mp hp
  have ep : Path3 G a i j b := (mem_filter.mp hp).2
  have eq : Path3 G a u v b := (mem_filter.mp hq).2
  obtain ⟨ai,ij,jb,ab,aj,ib⟩ := ep
  obtain ⟨au,uv,vb,_,av,ub⟩ := eq
  by_cases hc : ∃ i, G.Adj a i ∧ G.Adj b i
  · exact Or.inl hc
  have hiu : i ≠ u := by
    rintro rfl; exact hne (Prod.ext rfl (hsq ib ij jb.symm uv vb.symm))
  have hjv : j ≠ v := by
    rintro rfl; exact hne (Prod.ext (hsq aj ai ij.symm au uv.symm) rfl)
  have hiv : i ≠ v := fun e ↦ hc ⟨i,ai,e ▸ vb.symm⟩
  have huj : u ≠ j := fun e ↦ hc ⟨u,au,e ▸ jb.symm⟩
  exact Or.inr ⟨j,⟨u,v,b,i,⟨au,uv,vb,jb.symm,aj,av,ab,ub,huj,hjv.symm⟩,
    ai,ij.symm,hiu,hiv,ib⟩,jb⟩

open Classical in
def hexFrom (G : SimpleGraph V) (a : V) := univ.filter fun c ↦ HexPair G a c

theorem sum_hexFrom : ∑ a, (hexFrom G a).card = (hexPairs G).card := by
  simp only [hexFrom,hexPairs,card_filter,Fintype.sum_prod_type]

open Classical in
private theorem repeat_card (hsq : SquareFree G) {d : ℕ} (hd : ∀ v, deg G v ≤ d) (a : V) :
    (univ.filter fun b ↦ 1 < P3 G a b).card ≤ d^2 + (hexFrom G a).card*d := by
  let A := (nb G a).biUnion (nb G)
  let B := (hexFrom G a).biUnion (nb G)
  calc
    _ ≤ (A ∪ B).card := by
      apply card_le_card; intro b hb; rcases repeated_ends hsq (mem_filter.mp hb).2 with ⟨i,hi,hb⟩|⟨c,hc,hb⟩
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_nb.mpr hi,mem_nb.mpr hb.symm⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩,mem_nb.mpr hb⟩)
    _ ≤ _ := (card_union_le ..).trans (add_le_add ((card_biUnion_le_card_mul _ _ d fun x _ ↦ hd x).trans
        (by rw [card_nb,sq]; gcongr; exact hd a)) (card_biUnion_le_card_mul _ _ d fun x _ ↦ hd x))

/-- A uniform finite excess bound for any cutoff `s`. -/
theorem excess_le (hsq : SquareFree G) {d : ℕ} (hd : ∀ v, deg G v ≤ d) (s : ℕ) :
    excess3 G ≤ tail3 G s + s*(Fintype.card V*d^2 + (hexPairs G).card*d) := by
  classical
  have per (a b : V) : P3 G a b - 1 ≤ (if s < P3 G a b then P3 G a b else 0) +
      s*(if 1 < P3 G a b then 1 else 0) := by split_ifs <;> simp_all <;> omega
  have h := sum_le_sum (s := univ) fun a _ ↦ sum_le_sum (s := univ) fun b _ ↦ per a b
  simp only [sum_add_distrib,← mul_sum, sum_boole] at h
  refine h.trans (add_le_add (le_refl (tail3 G s)) (Nat.mul_le_mul_left s ?_))
  calc
    _ ≤ ∑ a, (d^2 + (hexFrom G a).card*d) := sum_le_sum fun a _ ↦ repeat_card hsq hd a
    _ = _ := by simp [sum_add_distrib,← sum_mul,sum_hexFrom]

end
end Shadow713.Support
