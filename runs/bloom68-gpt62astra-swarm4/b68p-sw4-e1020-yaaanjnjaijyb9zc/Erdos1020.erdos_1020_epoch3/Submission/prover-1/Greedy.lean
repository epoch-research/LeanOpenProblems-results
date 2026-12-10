import FormalConjecturesUtil

/-!
# A large-ground-set case of the Erdős matching conjecture

If `F` has more edges than the union of `s` stars, delete a highest degree vertex `v`.
Induction supplies `s` disjoint edges avoiding `v`. Unless they can be extended, their union
`C` covers all of `F`, whence `|F| ≤ |C|·deg(v)` and `deg(v) ≤ |C|·binom(n−2,r−2)`.
For large `n`, these inequalities contradict the assumed edge count.
-/
namespace Erdos1020.Greedy
open Finset

private lemma choose_grow_bounds (a d r : ℕ) :
    a.choose (r + 1) + d * a.choose r ≤ (a + d).choose (r + 1) ∧
      (a + d).choose (r + 1) ≤ a.choose (r + 1) + d * (a + d - 1).choose r := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ]
    have h₁ := Nat.choose_le_choose r (show a ≤ a + d by omega)
    have h₂ := Nat.choose_le_choose r (show a + d - 1 ≤ a + d by omega)
    rw [Nat.add_sub_cancel]
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.2, Nat.mul_le_mul_left d h₂]

/-- A sufficient size for a union of stars to be at least the square-codegree bound. -/
private lemma square_bound_le_star {r n s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hn : s + 1 ≤ n)
    (hbig : (r - 1) * ((r * r + 1) * s) ≤ n - 1) :
    (s * r) * ((s * r) * (n - 2).choose (r - 2)) ≤ n.choose r - (n - s).choose r := by
  have hnr : n - 2 + 1 = n - 1 := by omega
  have hrr : r - 2 + 1 = r - 1 := by omega
  have ratio := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
  rw [hnr, hrr] at ratio
  have hm : ((r * r + 1) * s) * (n - 2).choose (r - 2) ≤ (n - 1).choose (r - 1) := by
    apply Nat.le_of_mul_le_mul_left (c := r - 1) _ (by omega)
    calc
      _ = ((r - 1) * ((r * r + 1) * s)) * (n - 2).choose (r - 2) := by ring
      _ ≤ (n - 1) * (n - 2).choose (r - 2) := Nat.mul_le_mul_right _ hbig
      _ = _ := by rw [ratio, Nat.mul_comm]
  have hau := (choose_grow_bounds (n - s) (s - 1) (r - 2)).2
  rw [hrr, show n - s + (s - 1) = n - 1 by omega, show n - 1 - 1 = n - 2 by omega] at hau
  have hbl := (choose_grow_bounds (n - s) s (r - 1)).1
  rw [show r - 1 + 1 = r by omega, Nat.sub_add_cancel (show s ≤ n by omega)] at hbl
  have hm' : s * r * r * (n - 2).choose (r - 2) ≤ (n - s).choose (r - 1) := by
    nlinarith [Nat.mul_le_mul_right ((n - 2).choose (r - 2)) (Nat.sub_le s 1)]
  have hx := Nat.mul_le_mul_left s hm'
  have hy : (s*r)*((s*r)*(n-2).choose (r-2)) ≤ s * (n-s).choose (r-1) := by
    convert! hx using 1; ring
  omega

variable {α : Type*} [DecidableEq α]

private def through (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.filter (x ∈ ·)

private lemma cover_bound {F : Finset (Finset α)} {C : Finset α} {D : ℕ}
    (hc : ∀ e ∈ F, ∃ x ∈ C, x ∈ e) (hD : ∀ x ∈ C, (through F x).card ≤ D) :
    F.card ≤ C.card * D := by
  have hsub : F ⊆ C.biUnion (through F) := by
    intro e he
    obtain ⟨x,hx,hxe⟩ := hc e he
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨he,hxe⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul C (through F) D hD)

private lemma degree_bound {F : Finset (Finset α)} {V : Finset α} {r : ℕ}
    (hF : F ⊆ V.powersetCard r) (hr : 1 ≤ r) {v : α} (hv : v ∈ V) :
    (through F v).card ≤ (V.card - 1).choose (r - 1) := by
  have h := Finset.card_filter_powersetCard_subset {v} V r (by simpa) (by simpa)
  have H : through F v ⊆ (V.powersetCard r).filter ({v} ⊆ ·) := by
    intro e he
    have hhe := mem_filter.mp he
    exact mem_filter.mpr ⟨hF hhe.1, singleton_subset_iff.mpr hhe.2⟩
  simpa only [h, card_singleton] using card_le_card H

private lemma codegree_bound {F : Finset (Finset α)} {V : Finset α} {r : ℕ}
    (hF : F ⊆ V.powersetCard r) (hr : 2 ≤ r) {v x : α} (hv : v ∈ V) (hx : x ∈ V)
    (hne : v ≠ x) : (through (through F v) x).card ≤ (V.card - 2).choose (r - 2) := by
  have hc : ({v,x} : Finset α).card = 2 := by simp [hne]
  have h := Finset.card_filter_powersetCard_subset {v,x} V r (insert_subset hv (singleton_subset_iff.mpr hx)) (by simpa [hc])
  have H : through (through F v) x ⊆ (V.powersetCard r).filter ({v,x} ⊆ ·) := by
    intro e he
    obtain ⟨hev,hx'⟩ := mem_filter.mp he
    obtain ⟨heF,hv'⟩ := mem_filter.mp hev
    exact mem_filter.mpr ⟨hF heF, insert_subset hv' (singleton_subset_iff.mpr hx')⟩
  simpa only [h, hc] using card_le_card H

/-- The degree argument yields the large-`n` case of the matching upper bound. -/
theorem exists_matching_of_large {r : ℕ} (hr : 2 ≤ r) (s : ℕ)
    {F : Finset (Finset α)} {V : Finset α} (hF : F ⊆ V.powersetCard r)
    (hn : ((r - 1) * (r * r + 1) + 1) * s + 1 ≤ V.card)
    (hsize : V.card.choose r - (V.card - s).choose r < F.card) :
    ∃ M ⊆ F, M.card = s + 1 ∧ (M : Set (Finset α)).PairwiseDisjoint id := by
  classical
  induction s generalizing V F with
  | zero =>
    obtain ⟨e,he⟩ := card_pos.mp (by simpa using hsize : 0 < F.card)
    exact ⟨{e},by simpa,by simp,by simp⟩
  | succ s ih =>
    obtain ⟨v, hvV, hdmax⟩ := V.exists_max_image (fun x ↦ (through F x).card)
      (card_pos.mp (by omega))
    let F' := F.filter (v ∉ ·)
    have hvcard := card_erase_of_mem hvV
    have hF' : F' ⊆ (V.erase v).powersetCard r := by
      intro e he
      obtain ⟨heF,hev⟩ := mem_filter.mp he
      obtain ⟨heV,hrec⟩ := mem_powersetCard.mp (hF heF)
      exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨heV,hev⟩,hrec⟩
    have hns : s + 2 ≤ V.card := by
      have h1 : 1 ≤ ((r-1)*(r*r+1)+1) := by omega
      have h2 := Nat.mul_le_mul_right (s+1) h1
      simp only [one_mul] at h2
      omega
    have hndel : ((r - 1)*(r*r+1)+1)*s+1 ≤ (V.erase v).card := by
      rw [hvcard]; rw [Nat.mul_succ] at hn; omega
    have hdeg := degree_bound hF (by omega) hvV
    have hpartition : (through F v).card + F'.card = F.card :=
      card_filter_add_card_filter_not _
    have heC : ((V.card - 1).choose (r-1) + (V.card - 1).choose r) = V.card.choose r := by
      simpa only [show (V.card - 1).succ = V.card by omega, show (r - 1).succ = r by omega] using
        (Nat.choose_succ_succ (V.card - 1) (r-1)).symm
    have hF'size : (V.erase v).card.choose r - ((V.erase v).card-s).choose r < F'.card := by
      rw [hvcard, show V.card - 1 - s = V.card - (s+1) by omega]
      have hu := Nat.choose_le_choose r (show V.card - (s+1) ≤ V.card - 1 by omega)
      omega
    obtain ⟨M,hMs,hMc,hMd⟩ := ih hF' hndel hF'size
    let C := M.biUnion id
    have hcV : C ⊆ V.erase v := by
      intro x hx
      obtain ⟨e,he,hex⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (hF' (hMs he))).1 hex
    have hcc : C.card ≤ (s+1)*r := by
      rw [← hMc]; exact card_biUnion_le_card_mul M id r (fun e he ↦
        (mem_powersetCard.mp (hF' (hMs he))).2.le)
    have hMF : M ⊆ F := fun e he ↦ (mem_filter.mp (hMs he)).1
    have hexc : ∃ e ∈ F, Disjoint e C := by
      by_contra! hall
      have hcov {e : Finset α} (he : e ∈ F) : ∃ x ∈ C, x ∈ e := by
        obtain ⟨x,hxe,hxc⟩ := not_disjoint_iff.mp (hall e he)
        exact ⟨x,hxc,hxe⟩
      have hdmax' : ∀ x ∈ C, (through F x).card ≤ (through F v).card :=
        fun x hx ↦ hdmax x ((erase_subset v V) (hcV hx))
      have hvdeg := cover_bound (F := through F v) (C := C)
        (D := (V.card - 2).choose (r-2))
        (fun e he ↦ hcov (mem_filter.mp he).1) (fun x hx ↦ codegree_bound hF hr hvV
          ((mem_erase.mp (hcV hx)).2) (mem_erase.mp (hcV hx)).1.symm)
      have hfdeg := cover_bound (fun e he ↦ hcov he) hdmax'
      have hu : F.card ≤ ((s+1)*r) * (((s+1)*r)*(V.card-2).choose (r-2)) := by
        calc F.card ≤ C.card * (through F v).card := hfdeg
             _ ≤ C.card * (C.card * _) := Nat.mul_le_mul_left _ hvdeg
             _ ≤ _ := by gcongr
      have hn' : (r-1)*((r*r+1)*(s+1)) ≤ V.card - 1 := by
        rw [Nat.add_mul, one_mul] at hn; rw [← mul_assoc]; omega
      have hh := square_bound_le_star hr (s:=s+1) (n:=V.card) (by omega) (by omega) hn'
      omega
    obtain ⟨e,heF,heD⟩ := hexc
    have heM : e ∉ M := by
      intro he
      obtain ⟨x,hx⟩ := card_pos.mp (by rw [(mem_powersetCard.mp (hF heF)).2]; omega : 0 < e.card)
      exact disjoint_left.mp heD hx (mem_biUnion.mpr ⟨e,he,hx⟩)
    refine ⟨insert e M,insert_subset heF hMF,by rw [card_insert_of_notMem heM,hMc],?_⟩
    rw [coe_insert]
    exact hMd.insert (fun m hm _ ↦ heD.mono_right (fun x hx ↦ mem_biUnion.mpr ⟨m,hm,hx⟩))

/-- The upper bound for the `Set` representation of an admissible uniform family. -/
theorem set_family_large {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hn : ((r - 1) * (r * r + 1) + 1) * (k-1) + 1 ≤ n)
    {E : Set (Set (Fin n))} (hu : ∀ e ∈ E, e.ncard = r)
    (hno : ¬∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ n.choose r - (n - k + 1).choose r := by
  classical
  let F : Finset (Finset (Fin n)) := univ.filter (fun S ↦ (S : Set (Fin n)) ∈ E)
  have hFmem (S : Finset (Fin n)) : S ∈ F ↔ (S : Set (Fin n)) ∈ E := by simp [F]
  have hEq : ((↑) : Finset (Fin n) → Set (Fin n)) '' (F : Set (Finset (Fin n))) = E := by
    ext e
    constructor
    · rintro ⟨S,hS,rfl⟩; exact (hFmem S).mp hS
    · intro he
      exact ⟨e.toFinset,(hFmem _).mpr (by simpa),Set.coe_toFinset _⟩
  have hcard : F.card = E.ncard := by
    rw [← hEq, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  by_contra! hbig
  have hFsub : F ⊆ (univ : Finset (Fin n)).powersetCard r := by
    intro S hS
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    simpa using hu _ ((hFmem S).mp hS)
  have hsize : (univ : Finset (Fin n)).card.choose r -
      ((univ : Finset (Fin n)).card - (k - 1)).choose r < F.card := by
    simpa [hcard,show n - (k - 1) = n - k + 1 by omega] using hbig
  obtain ⟨M,hM,hMc,hMd⟩ := exists_matching_of_large hr (k-1) hFsub (by simpa using hn) hsize
  refine hno ⟨(↑) '' (M : Set (Finset (Fin n))),?_,?_,?_⟩
  · rintro _ ⟨S,hS,rfl⟩; exact (hFmem S).mp (hM hS)
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hMc]; omega
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hne
    apply Finset.disjoint_coe.mpr
    exact hMd ha hb (fun h ↦ hne (congrArg _ h))

end Erdos1020.Greedy
