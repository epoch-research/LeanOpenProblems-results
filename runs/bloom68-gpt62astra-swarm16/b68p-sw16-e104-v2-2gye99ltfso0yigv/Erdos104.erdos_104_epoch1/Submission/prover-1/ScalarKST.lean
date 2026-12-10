import Mathlib
namespace Erdos104.ScalarKST
open Finset
private theorem many {α : Type*} (s : Finset α) (w : α → ℕ) {n m k : ℕ}
    (hm : 0 < m) (hs : s.card ≤ n) (hw : ∀ a ∈ s, w a ≤ m)
    (hd : n*m ≤ k * ∑ a ∈ s,w a) :
    ∃ G ⊆ s, n ≤ 2*k*G.card ∧ ∀a∈G, m ≤ 2*k*w a := by
  classical
  let G := s.filter fun a => m ≤ 2*k*w a
  refine ⟨G,filter_subset ..,?_,fun a ha => (mem_filter.mp ha).2⟩
  have h : 2*k*∑a∈s,w a ≤ m*s.card + 2*k*m*G.card := calc
    _ = ∑a∈s,2*k*w a := mul_sum ..
    _ ≤ ∑a∈s,(m + (if m ≤ 2*k*w a then 2*k*m else 0)) := by
      apply sum_le_sum
      intro a ha
      split_ifs with e
      · exact (Nat.mul_le_mul_left _ (hw a ha)).trans (Nat.le_add_left ..)
      · omega
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter (fun a => m ≤ 2*k*w a) (fun _ => 2*k*m)]
      simp [G,Nat.mul_comm]
  apply Nat.le_of_mul_le_mul_right (c := m) _ hm
  nlinarith only [h,hd,Nat.mul_le_mul_left m hs]
theorem rectangle {A B : Type*} (X : Finset A) (Y : Finset B) (E : Finset (A×B))
    {J n t : ℕ} (hJ : 0 < J) (ht : 0 < t) (hX : X.card ≤ n) (hY : Y.card ≤ n)
    (hE : E ⊆ X ×ˢ Y) (hd : n^2 ≤ J*E.card)
    (hn : (4*J*(t+1))^(t+2) ≤ n) :
    ∃ S ⊆ X, ∃ T ⊆ Y, S.card=t ∧ T.card=t ∧ S ×ˢ T ⊆ E := by
  classical
  let w := 4*J*(t+1)
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hjw : 2*J ≤ w := by dsimp [w]; nlinarith only [hJ, ht, Nat.zero_le (J*t)]
  have hw2 : w^2 ≤ w^(t+2) := Nat.pow_le_pow_right hw0 (by omega)
  have hnpos : 0<n := lt_of_lt_of_le (pow_pos hw0 _) hn
  let rel (a : A) (b : B) := (a,b) ∈ E
  let row (a : A) := Y.bipartiteAbove rel a
  have hd' : n*n ≤ J*∑a∈X,(row a).card := by
    have heq : E = (X ×ˢ Y).filter fun ab => ab ∈ E := by ext z; rw [mem_filter]; exact ⟨fun h => ⟨hE h,h⟩,And.right⟩
    have : ∑a∈X,(row a).card = E.card := by
      simp only [row,bipartiteAbove, Finset.card_filter]
      calc
        _ = ((X ×ˢ Y).filter fun ab => ab ∈ E).card := by rw [card_filter, Finset.sum_product]
        _ = _ := congrArg _ heq.symm
    rwa [this,←pow_two]
  obtain ⟨G,hGX,hG,hdeg⟩ := many X (fun a => (row a).card) hnpos hX
    (fun a _ => (card_filter_le ..).trans hY) hd'
  obtain ⟨Z,hZG,hZ⟩ := exists_subset_card_eq (s := G) (n := w)
    (Nat.le_of_mul_le_mul_left (calc 2*J*w ≤ w*w := Nat.mul_le_mul_right _ hjw
                                     _ = w^2 := (pow_two _).symm
                                     _ ≤ _ := hw2.trans (hn.trans hG)) (by positivity))
  let col (b : B) := Z.bipartiteBelow rel b
  have hh : n*Z.card ≤ 2*J*∑b∈Y,(col b).card := calc
    _ = ∑_a∈Z,n := by simp [mul_comm]
    _ ≤ ∑a∈Z,2*J*(row a).card := sum_le_sum fun a ha => hdeg a (hZG ha)
    _ = _ := by rw [←mul_sum]; exact congrArg _ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel)
  obtain ⟨H,hHY,hH,hcol⟩ := many Y (fun b => (col b).card) (hZ ▸ hw0) hY (fun b _ => card_filter_le ..) hh
  have hsel (b : H) : t ≤ (col b).card := by
    have h := hcol b.val b.property
    rw [hZ] at h
    exact Nat.le_of_mul_le_mul_left (calc 4*J*t ≤ w := Nat.mul_le_mul_left _ (Nat.le_succ _)
                                          _ ≤ 4*J*(col b).card := by linarith only [h]) (by positivity)
  choose! f hf hfsize using fun b : H => exists_subset_card_eq (hsel b)
  let idx := Z.powersetCard t
  have him (b : H) : f b ∈ idx := mem_powersetCard.mpr ⟨(hf b).trans (filter_subset ..),hfsize b⟩
  have hmass : H.card = ∑s∈idx, ((univ : Finset H).filter fun b => f b=s).card := by
    simpa using card_eq_sum_card_fiberwise (f := f) (t := idx) (s := (univ : Finset H)) (fun b _ => him b)
  have hidx : idx.card ≤ w^t := by simpa [idx,hZ] using Nat.choose_le_pow Z.card t
  have hex : ∃ s ∈ idx, t ≤ ((univ : Finset H).filter fun b => f b = s).card := by
    by_contra! h
    have hHpos : 0 < H.card := by nlinarith only [hH,hnpos,hJ]
    have hidxpos : idx.Nonempty := by obtain ⟨b,hb⟩ := card_pos.mp hHpos; exact ⟨_,him ⟨b,hb⟩⟩
    have : H.card < idx.card*t := by
      rw [hmass]; calc
        _ < ∑_s ∈ idx, t := sum_lt_sum_of_nonempty hidxpos h
        _ = _ := by simp
    have hhigh := hH.trans_lt (Nat.mul_lt_mul_of_pos_left this (by positivity))
    have hw' : 2*(2*J)*t ≤ w^2 := by
      have : 4*J*t ≤ w := Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hh' : w ≤ w^2 := by simpa only [pow_one] using Nat.pow_le_pow_right hw0 (by decide : 1 ≤ 2)
      simpa only [←mul_assoc,show 2*2=4 by decide] using this.trans hh'
    have h' : 2*(2*J)*(idx.card*t) ≤ w^(t+2) := by
      rw [pow_add]; calc
        _ = idx.card * (2*(2*J)*t) := by ring
        _ ≤ _ := Nat.mul_le_mul hidx hw'
    exact (Nat.lt_irrefl _) (hhigh.trans_le (h'.trans hn))
  obtain ⟨s,hs,hfib⟩ := hex
  obtain ⟨T,hT,hTcard⟩ := exists_subset_card_eq hfib
  let V := T.map (Function.Embedding.subtype (·∈H))
  have hc := mem_powersetCard.mp hs
  refine ⟨s,hc.1.trans (hZG.trans hGX),V,?_,hc.2,by simpa [V] using hTcard,?_⟩
  · intro b hb; obtain ⟨z,_,rfl⟩ := mem_map.mp hb; exact hHY z.property
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hb
    have ez := (mem_filter.mp (hT hz)).2
    exact (mem_bipartiteBelow rel).mp (hf z (ez ▸ ha)) |>.2
end Erdos104.ScalarKST
