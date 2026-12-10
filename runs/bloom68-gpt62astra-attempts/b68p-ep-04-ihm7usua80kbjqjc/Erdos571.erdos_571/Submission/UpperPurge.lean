import Submission.UpperHeavy

/-! In a model-free host, purge heavy subpaths in successive lengths. At each pass
all offsets are charged by a union bound, and at least half the guaranteed density
survives. All thresholds are independent of the host. -/
namespace E571
open Finset StringPath Heavy

open scoped Classical in
private theorem purge_step {V : Type} [Fintype V] {G : SimpleGraph V} {L j d K g F T : ℕ}
    (hj : j ≤ L) (hD : 0 < K*d) (hdeg : ∀ v, G.degree v ≤ K*d)
    (P : Finset (StringPath V L)) (hp : ∀ p ∈ P, Edges G p)
    (hpack : Packed P (j-1) g) (hsize : Fintype.card V * d^L ≤ T * P.card)
    (few : ∀ a (h : a+j ≤ L), 2*(L+1)*T*K^(L-j) * (heavy (parts P a j h) F).card ≤ Fintype.card V * d^j) :
    ∃ P' ⊆ P, Fintype.card V * d^L ≤ (2*T)*P'.card ∧ Packed P' j (max g F) := by
  let bad (i : Fin (L+1)) := if h : i.val+j ≤ L then P.filter (fun p => piece p i.val j h ∈ heavy (parts P i.val j h) F) else ∅
  have hbound (i : Fin (L+1)) : 2*(L+1)*T*(bad i).card ≤ Fintype.card V * d^L := by
    by_cases hi : i.val+j ≤ L
    · let H := heavy (parts P i.val j hi) F
      have he (p) (hp : p ∈ bad i) : p ∈ P ∧ piece p i.val j hi ∈ H := mem_filter.1 (by simpa only [bad,dif_pos hi] using hp)
      have hc : (bad i).card ≤ (K*d)^(L-j) * H.card := by
        apply card_le_mul_card_image_of_maps_to (f := fun p => piece p i.val j hi) (fun p h => (he p h).2)
        intro q _; apply count_piece _ (fun p h => hp p (he p (mem_filter.1 h).1).1) hD hdeg i.val j hi q
        intro p h; exact (mem_filter.1 h).2
      calc _ ≤ 2*(L+1)*T*((K*d)^(L-j)*H.card) := Nat.mul_le_mul_left _ hc
           _ = (2*(L+1)*T*K^(L-j)*H.card)*d^(L-j) := by rw [mul_pow]; ring
           _ ≤ (Fintype.card V * d^j)*d^(L-j) := Nat.mul_le_mul_right _ (few i.val hi)
           _ = Fintype.card V * d^L := by rw [Nat.mul_assoc,←pow_add, Nat.add_sub_of_le hj]
    · simp [bad,hi]
  let dirty := univ.biUnion bad
  have hs : 2*T*dirty.card ≤ Fintype.card V * d^L := by
    apply Nat.le_of_mul_le_mul_left (c := L+1) _ (by omega)
    calc _ ≤ (L+1)*(2*T)* ∑ i, (bad i).card := by rw [Nat.mul_assoc (L+1) (2*T)]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_biUnion_le (s := univ) (t := bad)))
         _ = ∑ i, 2*(L+1)*T*(bad i).card := by rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
         _ ≤ ∑ _i : Fin (L+1), Fintype.card V * d^L := sum_le_sum (fun i _ => hbound i)
         _ = _ := by simp
  let clean := P \ dirty
  have hclean : clean ⊆ P := sdiff_subset
  refine ⟨clean,hclean,?_,?_⟩
  · have h' : P.card ≤ clean.card + dirty.card := card_le_card_sdiff_add_card
    have ha := Nat.mul_le_mul_left T h'
    nlinarith only [ha,hsize,hs]
  · intro a t ht hle e; by_cases heq : t = j
    · subst t; by_cases h : (between (parts P a j ht) e).card ≤ F
      · exact (card_le_card (between_subset (parts_subset hclean a j ht) e)).trans (h.trans (Nat.le_max_right ..))
      have hem : between (parts clean a j ht) e = ∅ := eq_empty_iff_forall_notMem.2 (by
        intro p hp; obtain ⟨hh,he⟩ := mem_filter.1 hp
        obtain ⟨q,hq,rfl⟩ := mem_image.1 hh
        let i : Fin (L+1) := ⟨a,by omega⟩
        have hbad : q ∈ bad i := by
          rw [show bad i = _ from dif_pos ht]; apply mem_filter.2 ⟨hclean hq,?_⟩
          exact mem_filter.2 ⟨mem_image_of_mem _ (hclean hq), by rw [he]; exact not_le.1 h⟩
        exact (mem_sdiff.1 hq).2 (mem_biUnion.2 ⟨i,mem_univ _,hbad⟩))
      simp [hem]
    · exact (packed_mono hclean hpack a t ht (by omega) e).trans (Nat.le_max_left ..)

open scoped Classical in
/-- A positive uniform density of simple length-`l+3` paths with bounded endpoint
multiplicities for every piece up to length `k+1`. -/
theorem many_packed (S : Shape) (l K : ℕ) (hK : 0 < K) (k : ℕ) (hk : k ≤ l) :
    ∃ T g d₀ : ℕ, 0 < T ∧ 0 < g ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      0 < Fintype.card V → d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → ¬ Model S l G →
      ∃ P : Finset (StringPath V (l+3)), Fintype.card V * d^(l+3) ≤ T*P.card ∧
        (∀ p ∈ P, Edges G p ∧ Function.Injective p) ∧ Packed P (k+1) g := by
  let L := l+3
  induction k with
  | zero =>
    refine ⟨2^L,1,2*L,by positivity,by decide, ?_⟩
    intro V _ G d _ hd hdeg _
    let P := univ.filter (fun p : StringPath V L => Edges G p ∧ Function.Injective p)
    refine ⟨P, ?_,fun _ hp => (mem_filter.1 hp).2, packed_one _⟩
    have hcount : Fintype.card V * (d-L)^L ≤ P.card := count_simple L (d-L) (fun v => by have := (hdeg v).1; omega)
    calc Fintype.card V * d^L ≤ Fintype.card V * (2*(d-L))^L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) L)
         _ = 2^L * (Fintype.card V*(d-L)^L) := by rw [mul_pow]; ring
         _ ≤ _ := Nat.mul_le_mul_left _ hcount
  | succ k ih =>
    obtain ⟨T,g,d₁,hT,hg,ih⟩ := ih (by omega)
    let j := k+2
    let T' := 2*(L+1)*T*K^(L-j)
    obtain ⟨F,d₂,hF,hheavy⟩ := heavy_forces S l j K T' g (by dsimp [j]; omega) (by dsimp [j]; omega) hK (by dsimp [T']; positivity) hg
    refine ⟨2*T,max g F,max d₁ (max 1 d₂),by positivity,by omega, ?_⟩
    intro V _ G d hn hd hdeg hm
    obtain ⟨P,hsize,hp,hpack⟩ := ih G d hn (by omega) hdeg hm
    have hpack' : Packed P (j-1) g := hpack
    have hD : 0 < K*d := Nat.mul_pos hK (by omega)
    obtain ⟨P',hs,hdens,hg'⟩ := purge_step (show j ≤ l+3 by dsimp [j]; omega) hD (fun v => (hdeg v).2) P
      (fun p h => (hp p h).1) hpack' hsize (F := F) (by
        intro a ha; apply le_of_lt; apply lt_of_not_ge; intro he
        apply hm (hheavy G d hn (by omega) (fun v => (hdeg v).2) (parts P a j ha) ?_ (packed_part hpack' a j ha) he)
        intro p h; obtain ⟨q,hq,rfl⟩ := mem_image.1 h; exact ⟨edges_piece (hp _ hq).1 a j ha,piece_injective (hp _ hq).2 a j ha⟩)
    exact ⟨P',hdens,fun p h => hp p (hs h),hg'⟩

end E571
