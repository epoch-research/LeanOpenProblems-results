import FormalConjecturesUtil

/-! # Selecting a heavy pivot and common endpoints -/

open Finset Fintype
namespace Erdos571.HeavyPivot

open scoped Classical
noncomputable section

theorem common_set {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    (D N E h : ℕ) (hD : 0 < D) (hN : 0 < N) (_hE : 0 < E)
    (hs : 4*E*h ≤ D) (hA : #A ≤ D) (hB : #B ≤ N)
    (hdense : D*N ≤ E * ∑ b ∈ B, #(A.filter fun a ↦ R a b)) :
    ∃ S ⊆ A, #S = h ∧ ∃ Z ⊆ B, N ≤ 2*E*(4*E)^h*#Z ∧
      ∀ a ∈ S, ∀ b ∈ Z, R a b := by
  classical
  let deg (b : β) := #(A.filter fun a ↦ R a b)
  let good (b : β) := D ≤ 2 * E * deg b
  let B' := B.filter good
  have hsum : 2 * E * ∑ b ∈ B, deg b ≤ 2 * E * D * #B' + D * N := by
    have hs' (b : β) (hb : b ∈ B) : 2*E * deg b ≤ (if good b then 2*E*D else 0) + D := by
      by_cases hg : good b
      · rw [if_pos hg]
        exact (Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans hA)).trans
          (Nat.le_add_right _ _)
      · rw [if_neg hg, zero_add]
        exact Nat.le_of_lt (lt_of_not_ge (show ¬ D ≤ 2*E*deg b from hg))
    calc
      _ = ∑ b ∈ B, 2*E*deg b := Finset.mul_sum _ _ _
      _ ≤ ∑ b ∈ B, ((if good b then 2*E*D else 0) + D) := Finset.sum_le_sum hs'
      _ = 2*E*D*#B' + D*#B := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [B', Nat.mul_comm]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _
  have hgood : N ≤ 2 * E * #B' := by
    apply Nat.le_of_mul_le_mul_left (c := D) ?_ hD
    change D*N ≤ E*∑ b ∈ B, deg b at hdense
    nlinarith only [hsum,hdense]
  have choose (i : ℕ) (hi : i ≤ h) : ∃ S ⊆ A, #S = i ∧ ∃ Z ⊆ B',
      N ≤ 2*E*(4*E)^i*#Z ∧ ∀ a ∈ S, ∀ b ∈ Z, R a b := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, by simp, B', by rfl, by simpa, by simp⟩
    | succ i ih =>
      obtain ⟨S, hSA, hsi, Z, hZ, hnZ, hall⟩ := ih (by omega)
      let A' := A \ S
      have hdeg (b) (hb : b ∈ Z) : D ≤ 4*E*#(A'.filter fun a ↦ R a b) := by
        have hg : D ≤ 2*E*deg b := (mem_filter.mp (hZ hb)).2
        have sub : A.filter (fun a ↦ R a b) ⊆ S ∪ A'.filter (fun a ↦ R a b) := by
          intro a ha
          by_cases has : a ∈ S
          · exact mem_union_left _ has
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp ha).1,has⟩,(mem_filter.mp ha).2⟩)
        have hd : deg b ≤ i + #(A'.filter fun a ↦ R a b) :=
          (card_le_card sub).trans ((card_union_le ..).trans_eq (congrArg (· + _) hsi))
        have hsi' : 4*E*i ≤ D := (Nat.mul_le_mul_left _ (by omega : i ≤ h)).trans hs
        nlinarith only [hg, hsi', Nat.mul_le_mul_left (4*E) hd]
      have hZne : Z.Nonempty := by
        by_contra! he
        simp [he] at hnZ
        omega
      have hA'ne : A'.Nonempty := by
        obtain ⟨b,hb⟩ := hZne
        have := hdeg b hb
        by_contra! he
        simp [he] at this
        omega
      have swap : (∑ b ∈ Z, #(A'.filter fun a ↦ R a b)) =
          ∑ a ∈ A', #(Z.filter fun b ↦ R a b) := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have havg : ∑ _a ∈ A', #Z ≤ ∑ a ∈ A', 4*E*#(Z.filter fun b ↦ R a b) := by
        calc
          _ = #A' * #Z := by simp
          _ ≤ D * #Z := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hA)
          _ = ∑ _b ∈ Z, D := by simp [Nat.mul_comm]
          _ ≤ ∑ b ∈ Z, 4*E*#(A'.filter fun a ↦ R a b) := Finset.sum_le_sum hdeg
          _ = _ := by simp only [← Finset.mul_sum, swap]
      obtain ⟨a,ha,hZa⟩ := Finset.exists_le_of_sum_le hA'ne havg
      obtain ⟨haA, haS⟩ := mem_sdiff.mp ha
      refine ⟨insert a S, insert_subset haA hSA, by rw [card_insert_of_notMem haS, hsi],
        Z.filter (fun b ↦ R a b), (filter_subset ..).trans hZ, ?_, ?_⟩
      · exact hnZ.trans <| (Nat.mul_le_mul_left _ hZa).trans_eq (by ring)
      · intro a' ha' b hb
        rcases mem_insert.mp ha' with rfl|ha'
        · exact (mem_filter.mp hb).2
        · exact hall _ ha' _ (mem_filter.mp hb).1
  obtain ⟨S,hSA,hsx,Z,hZ,hnZ,hsZ⟩ := choose h le_rfl
  exact ⟨S,hSA,hsx,Z,hZ.trans (Finset.filter_subset ..),hnZ,hsZ⟩

theorem exists_rich_pivot {V I : Type*} [Fintype V] [Nonempty V]
    (P : Finset I) (pivot start last : I → V) (left right : V → Finset V)
    (R : V → V → Prop) (D N C L h : ℕ) (hD : 0 < D) (hN : 0 < N)
    (hC : 0 < C) (hL : 0 < L) (hd : 4*(C*L)*h ≤ D)
    (hleft : ∀ x, #(left x) ≤ D) (hright : ∀ x, #(right x) ≤ N)
    (hmem : ∀ i ∈ P, start i ∈ left (pivot i) ∧ last i ∈ right (pivot i) ∧ R (start i) (last i))
    (fib : ∀ x a b, #(P.filter fun i ↦ pivot i = x ∧ start i = a ∧ last i = b) ≤ L)
    (hmany : Fintype.card V * (D*N) ≤ C * #P) :
    ∃ x, ∃ S ⊆ left x, #S = h ∧ ∃ Z ⊆ right x, N ≤ 2*(C*L)*(4*(C*L))^h*#Z ∧
      ∀ a ∈ S, ∀ b ∈ Z, R a b := by
  classical
  have part : (∑ x : V, #(P.filter fun i ↦ pivot i = x)) = #P := by
    simpa using sum_card_fiberwise_eq_card_filter P (univ : Finset V) pivot
  have havg : (∑ _x : V, D*N) ≤ ∑ x : V, C * #(P.filter fun i ↦ pivot i = x) := by
    simpa [← Finset.mul_sum, part] using hmany
  obtain ⟨x, -,hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty havg
  let Px := P.filter fun i ↦ pivot i = x
  let E := ((left x) ×ˢ (right x)).filter fun e ↦ R e.1 e.2
  let endpoints (i : I) := (start i,last i)
  have hm (i : I) (hi : i ∈ Px) : endpoints i ∈ E := by
    obtain ⟨hp,hpx⟩ := mem_filter.mp hi
    obtain ⟨ha,hb,hr⟩ := hmem i hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hpx ▸ ha,hpx ▸ hb⟩,hr⟩
  have hsum : (∑ e ∈ E, #(Px.filter fun i ↦ endpoints i = e)) = #Px := by
    simp only [sum_card_fiberwise_eq_card_filter, filter_true_of_mem hm]
  have hf (e) (_ : e ∈ E) : #(Px.filter fun i ↦ endpoints i = e) ≤ L := by
    apply le_trans (card_le_card ?_) (fib x e.1 e.2)
    intro i hi
    obtain ⟨hp,hie⟩ := mem_filter.mp hi
    obtain ⟨hp,hpx⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,hpx,congrArg Prod.fst hie,congrArg Prod.snd hie⟩
  have hcap : #Px ≤ #E*L := by
    rw [←hsum]
    simpa using Finset.sum_le_sum hf
  have hE : #E = ∑ b ∈ right x, #((left x).filter fun a ↦ R a b) := by
    simp only [E, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_comm
  refine ⟨x, common_set _ _ R D N (C*L) h hD hN (by positivity) hd (hleft _) (hright _) ?_⟩
  calc
    D*N ≤ C*#Px := hx
    _ ≤ C*(#E*L) := Nat.mul_le_mul_left _ hcap
    _ = _ := by rw [hE]; ring

end
end Erdos571.HeavyPivot
