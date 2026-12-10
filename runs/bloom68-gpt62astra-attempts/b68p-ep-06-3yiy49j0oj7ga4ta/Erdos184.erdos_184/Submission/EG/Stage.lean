import Submission.EG.AssemblyDefs
import Submission.EG.Sample
import Submission.EG.Region

/-! # Staging a dense graph

Sample a sparse reservoir on the working region. Keep just the high-degree
exceptional vertices as hubs; the other exceptional vertices can join the
bounded-degree boundary without changing the reservoir or its colouring.
-/
namespace EG

namespace Stage

private lemma mem_induced {E : Edges ℕ} {U : Finset ℕ} {x y : ℕ} :
    s(x,y) ∈ induced E U ↔ s(x,y) ∈ E ∧ x ∈ U ∧ y ∈ U := by simp [induced]

private lemma on_sub_induced {E F : Edges ℕ} {S U : Finset ℕ}
    (hon : On E S) (hF : F ⊆ induced E U) : On F U := by
  intro x y he
  obtain ⟨hE, hx, hy⟩ := mem_induced.mp (hF he)
  exact ⟨hx, hy, (hon x y hE).2.2⟩

/-- Inducing on `U` does not change any of the cuts used for expansion on `U`. -/
private lemma expands_induced {E : Edges ℕ} {U : Finset ℕ} {g : ℝ}
    (hex : Expands E U g) : Expands (induced E U) U g := by
  intro A hA
  have hcut : cut (induced E U) A (U \ A) = cut E A (U \ A) := by
    apply Finset.sum_congr rfl
    intro x hx
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro y hy
    simp only [mem_induced, hA hx, (Finset.mem_sdiff.mp hy).1, and_self, and_true]
  rw [hcut]
  exact hex A hA

/-- Peel off the exterior, then the boundary, then the reservoir. In particular
no edge from a retained hub into `U` is lost from the local graph `I`. -/
private lemma partition_edges {S U H : Finset ℕ} {E R : Edges ℕ}
    (hon : On E S) (hH : H ⊆ S \ U) (hR : R ⊆ induced E U) :
    ∃ I G O : Edges ℕ, On I (U ∪ H) ∧ NoCross I H H ∧
      (∀ z ∈ H, adjIn I z U = adjIn E z U) ∧ Between G U ((S \ U) \ H) ∧
      G ⊆ E ∧ On O (S \ U) ∧ R ∪ I ∪ G ∪ O = E ∧ Disjoint R I ∧
      Disjoint (R ∪ I) G ∧ Disjoint (R ∪ I ∪ G) O := by
  let O := induced E (S \ U)
  let D := E \ O
  let P := induced D (U ∪ H)
  let I := P \ R
  let G := D \ P
  have hDE : D ⊆ E := Finset.sdiff_subset
  have hPD : P ⊆ D := Finset.inter_subset_left
  have hIP : I ⊆ P := Finset.sdiff_subset
  have memD {x y : ℕ} : s(x,y) ∈ D ↔ s(x,y) ∈ E ∧ (x ∈ U ∨ y ∈ U) := by
    have h := hon x y
    simp only [D, O, Finset.mem_sdiff, mem_induced]
    tauto
  have hRP : R ⊆ P := by
    intro e
    induction e using Sym2.ind with | _ x y =>
      intro he
      obtain ⟨hE, hx, hy⟩ := mem_induced.mp (hR he)
      exact mem_induced.mpr ⟨memD.mpr ⟨hE, Or.inl hx⟩,
        Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
  have hRI : R ∪ I = P := Finset.union_sdiff_of_subset hRP
  have hRIG : R ∪ I ∪ G = D := by rw [hRI]; exact Finset.union_sdiff_of_subset hPD
  have honD : On D S := fun x y he => hon x y (hDE he)
  refine ⟨I, G, O, on_sub_induced honD hIP, ?_, ?_, ?_, Finset.sdiff_subset.trans hDE,
    on_sub_induced hon (Finset.Subset.rfl : O ⊆ O), ?_, Finset.disjoint_sdiff, ?_, ?_⟩
  · intro x hx y hy he
    exact (memD.mp (hPD (hIP he))).2.elim
      (Finset.mem_sdiff.mp (hH hx)).2 (Finset.mem_sdiff.mp (hH hy)).2
  · intro z hz
    apply Finset.filter_congr
    intro y hy
    constructor
    · exact fun he => hDE (hPD (hIP he))
    · intro he
      apply Finset.mem_sdiff.mpr
      exact ⟨mem_induced.mpr ⟨memD.mpr ⟨he, Or.inr hy⟩, Finset.mem_union_right _ hz,
          Finset.mem_union_left _ hy⟩,
        fun hr => (Finset.mem_sdiff.mp (hH hz)).2 (mem_induced.mp (hR hr)).2.1⟩
  · intro x y hg
    obtain ⟨hd, hp⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨he, htouch⟩ := memD.mp hd
    obtain ⟨hx, hy, _⟩ := hon x y he
    have hnot : ¬ (x ∈ U ∪ H ∧ y ∈ U ∪ H) := fun h => hp (mem_induced.mpr ⟨hd, h⟩)
    simp only [Finset.mem_union] at hnot
    simp only [Finset.mem_sdiff]
    tauto
  · rw [hRIG]; exact Finset.sdiff_union_of_subset (Finset.inter_subset_left : O ⊆ E)
  · rw [hRI]; exact Finset.disjoint_sdiff
  · rw [hRIG]; exact Finset.sdiff_disjoint

/-- On the region side, the original exceptional set costs at most its size
in additional neighbors. On the exterior side, any exceptional vertex now in
`Z` has small degree by the rule for retaining hubs. -/
private lemma boundary_degree {N : ℕ} {S U K Z : Finset ℕ} {E G : Edges ℕ}
    (reg : RegionWithHubs N S E U K) (hZ : Z ⊆ S \ U) (hG : G ⊆ E)
    (between : Between G U Z)
    (low : ∀ z ∈ Z, z ∈ K → ((adjIn E z U).card : ℝ) ≤ pw N 995) :
    MaxDeg G (U ∪ Z) (2 * pw N 995) := by
  have notU {z} (hz : z ∈ Z) : z ∉ U := (Finset.mem_sdiff.mp (hZ hz)).2
  have ordinary {z} (hz : z ∈ Z) (hk : z ∉ K) : z ∈ S \ (U ∪ K) :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hZ hz)).1,
      fun h => (Finset.mem_union.mp h).elim (notU hz) hk⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hxU | hxZ
  · have sub : adjIn G x (U ∪ Z) ⊆ adjIn E x (S \ (U ∪ K)) ∪ K := by
      intro y hy
      have he := (Finset.mem_filter.mp hy).2
      have hz : y ∈ Z := (between x y he).elim And.right (fun h => (notU h.1 hxU).elim)
      by_cases hk : y ∈ K
      · exact Finset.mem_union_right _ hk
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ordinary hz hk, hG he⟩)
    calc
      _ ≤ ((adjIn E x (S \ (U ∪ K))).card : ℝ) + K.card := by
        exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le ..)
      _ ≤ _ := by rw [two_mul]; exact add_le_add (reg.interior_to_outer x hxU) reg.hubs_size
  · have sub : adjIn G x (U ∪ Z) ⊆ adjIn E x U := by
      intro y hy
      have he := (Finset.mem_filter.mp hy).2
      have hu : y ∈ U := (between x y he).elim (fun h => (notU hxZ h.1).elim) And.right
      exact Finset.mem_filter.mpr ⟨hu, hG he⟩
    have hb : ((adjIn E x U).card : ℝ) ≤ pw N 995 := by
      by_cases hk : x ∈ K
      · exact low x hxZ hk
      · exact reg.outer_to_interior x (ordinary hxZ hk)
    have h0 : 0 ≤ pw N 995 := Real.rpow_nonneg N.cast_nonneg _
    exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (by linarith only [hb, h0])

end Stage

open Filter

/-- A sufficiently large dense graph admits a sparse, routable reservoir and
an edge partition into local, bounded-boundary, and exterior work. -/
theorem stage_dense : ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (E : Edges ℕ),
    S.card = N → On E S → (N : ℝ)^(2-eps) < (E.card : ℝ) →
    ∃ U H Z col R I G O, Staged N 640000 S E U H Z col R I G O := by
  classical
  filter_upwards [dense_region_with_hubs, sample_expander_of_card_le, colored_router_with_hubs,
    eventually_ge_atTop (1 : ℕ)] with N region sample router hN
  intro S E hcard hon hdense
  obtain ⟨U, K, reg⟩ := region S E hcard hon hdense
  have hUN : U.card ≤ N := (Finset.card_le_card reg.interior_subset).trans_eq hcard
  have hKN : K.card ≤ N := (Finset.card_le_card (reg.hubs_subset.trans Finset.sdiff_subset)).trans_eq hcard
  obtain ⟨R, hR, hex, hsparse⟩ := sample U (induced E U) hUN (Stage.expands_induced reg.expands)
  obtain ⟨col, hroute, hbal⟩ := router U R K E hUN hex hKN
  let H := K.filter fun z => pw N 400 ≤ ((adjIn E z U).card : ℝ)
  let Z := (S \ U) \ H
  have hHK : H ⊆ K := Finset.filter_subset ..
  have hH : H ⊆ S \ U := hHK.trans reg.hubs_subset
  have hZ : Z ⊆ S \ U := Finset.sdiff_subset
  have mono {a b : ℕ} (hab : a ≤ b) : pw N a ≤ pw N b :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1 : ℝ) ≤ N)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by norm_num))
  have hKU : (K.card : ℝ) ≤ U.card :=
    reg.hubs_size.trans ((mono (by decide : 995 ≤ 998)).trans reg.interior_size)
  have low (z : ℕ) (hz : z ∈ Z) (hk : z ∈ K) : ((adjIn E z U).card : ℝ) ≤ pw N 995 := by
    have hlt : ((adjIn E z U).card : ℝ) < pw N 400 := lt_of_not_ge
      (fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hk, h⟩))
    exact hlt.le.trans (mono (by decide))
  obtain ⟨I, G, O, honI, hno, hadj, hbetween, hGE, honO, hcover, hd1, hd2, hd3⟩ :=
    Stage.partition_edges hon hH hR
  refine ⟨U, H, Z, col, R, I, G, O, {
    Usub := reg.interior_subset
    large := reg.interior_size
    Hsub := hH
    Hsmall := (Finset.card_le_card hHK).trans (Nat.cast_le.mp hKU)
    Zsub := hZ
    reservoir := Stage.on_sub_induced hon hR
    router := hroute
    sparse := hsparse
    inside := honI
    nocross := hno
    high := ?_
    balanced := ?_
    boundary := hbetween
    bounded := Stage.boundary_degree reg hZ hGE hbetween low
    outside := honO
    union_eq := hcover
    dj1 := hd1
    dj2 := hd2
    dj3 := hd3 }⟩
  · intro z hz
    rw [hadj z hz]
    exact (Finset.mem_filter.mp hz).2
  · intro z hz
    rw [hadj z hz]
    apply hbal z (hHK hz)
    rw [show (N : ℝ)^(4/10 : ℝ) = pw N 400 by norm_num [pw]]
    exact (Finset.mem_filter.mp hz).2

end EG
