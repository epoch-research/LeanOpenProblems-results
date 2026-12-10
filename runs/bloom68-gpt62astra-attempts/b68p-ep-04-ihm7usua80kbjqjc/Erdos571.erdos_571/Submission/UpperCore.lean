import Submission.PathCount

/-! Iterated large neighborhoods: a bounded-avoidance substitute for explicit trees. -/
namespace E571
open Finset StringPath
variable {V : Type} [Fintype V]

open scoped Classical in
noncomputable def layers (G : SimpleGraph V) (Y : Finset V) (B : ℕ) : ℕ → Finset V
  | 0 => Y
  | n+1 => univ.filter (fun v => B < ((G.neighborFinset v) ∩ layers G Y B n).card)

open scoped Classical in
theorem layer_step {G : SimpleGraph V} {Y Z : Finset V} {B n : ℕ} {v : V}
    (hv : v ∈ layers G Y B (n+1)) (hz : Z.card ≤ B) :
    ∃ w ∈ layers G Y B n, G.Adj v w ∧ w ∉ Z := by
  obtain ⟨w,hw,hz⟩ := exists_mem_notMem_of_card_lt_card (hz.trans_lt (mem_filter.1 hv).2)
  exact ⟨w,(mem_inter.1 hw).2,(G.mem_neighborFinset _ _).1 (mem_inter.1 hw).1,hz⟩

open scoped Classical in
theorem layer_drop {G : SimpleGraph V} {Y Z : Finset V} {B m n : ℕ} {v : V}
    (hv : v ∈ layers G Y B n) (h : m ≤ n) (hz : Z.card ≤ B) (h0 : m = n → v ∉ Z) :
    ∃ w ∈ layers G Y B m, w ∉ Z := by
  induction n generalizing v with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨v,hv,h0 rfl⟩
  | succ n ih =>
    by_cases he : m = n+1
    · subst m; exact ⟨v,hv,h0 rfl⟩
    obtain ⟨w,hw,-,hwd⟩ := layer_step hv hz
    exact ih hw (by omega) (fun _ => hwd)

open scoped Classical in
/-- If the start is outside the `h`th layer, paths from it to the bottom must use a
thin step. There are at most `h * B * D^(h-1)` such paths, division-free version. -/
theorem count_outside_layer {G : SimpleGraph V} (Y : Finset V) (B D : ℕ) (hD : 0 < D)
    (hdeg : ∀ v, G.degree v ≤ D) (n : ℕ) (x : V) (hx : x ∉ layers G Y B n)
    (P : Finset (StringPath V n)) (hP : ∀ p ∈ P, Edges G p ∧ first p = x ∧ last p ∈ Y) :
    P.card * D ≤ n * B * D^n := by
  induction n generalizing x with
  | zero =>
    have hem : P = ∅ := eq_empty_iff_forall_notMem.2 (fun p hp => hx ((hP p hp).2.1 ▸ (hP p hp).2.2))
    simp [hem]
  | succ n ih =>
    let next (p : StringPath V (n+1)) := p (0 : Fin (n+1)).succ
    let N := G.neighborFinset x
    let L := layers G Y B n
    have hn p (hp : p ∈ P) : next p ∈ N := by
      apply (G.mem_neighborFinset _ _).2; rw [← (hP p hp).2.1]; exact (hP p hp).1 0
    let s := P.filter (fun p => next p ∈ L)
    let t := P.filter (fun p => next p ∉ L)
    let fiber (u : Finset (StringPath V (n+1))) b := u.filter (fun p => next p = b)
    let tail (p : StringPath V (n+1)) := piece p 1 n (by omega)
    have hf u (hu : u ⊆ P) b : (fiber u b).card = ((fiber u b).image tail).card := by
      symm; apply card_image_of_injOn; intro p hp q hq eq
      have eq₀ := ((hP _ (hu (mem_filter.1 hp).1)).2.1).trans ((hP _ (hu (mem_filter.1 hq).1)).2.1).symm
      funext i; exact Fin.cases eq₀ (fun j => by simpa [tail,piece,Nat.add_comm,Fin.succ] using congrFun eq j) i
    have htail u (hu : u ⊆ P) b q (hq : q ∈ (fiber u b).image tail) : Edges G q ∧ first q = b ∧ last q ∈ Y := by
      obtain ⟨p,hp,rfl⟩ := mem_image.1 hq; obtain ⟨hm,he⟩ := mem_filter.1 hp
      have hh := hP p (hu hm)
      exact ⟨edges_piece hh.1 1 n (by omega), he, by simpa [tail, last, piece, Nat.add_comm,Fin.last] using hh.2.2⟩
    have hs : s.card ≤ D^n * B := by
      have hB : (N ∩ L).card ≤ B := by simpa [layers,N,L] using hx
      refine (card_le_mul_card_image_of_maps_to (f := next) (s := s) (t := N ∩ L)
        (fun p hp => mem_inter.2 ⟨hn p (mem_filter.1 hp).1,(mem_filter.1 hp).2⟩) (D^n) ?_).trans
          (Nat.mul_le_mul_left _ hB)
      intro b _; change (fiber s b).card ≤ _; rw [hf s (filter_subset ..)]
      let u := (fiber s b).image tail
      have hu := htail s (filter_subset ..) b
      have := count_piece u (fun p hp => (hu p hp).1) hD hdeg 0 0 (by omega) (fun _ => b) (by
        intro p hp; funext i; have : i.val = 0 := by omega
        simpa [piece,this,first] using (hu p hp).2.1)
      simpa using this
    have ht : t.card * D ≤ D * (n * B * D^n) := by
      have heq := card_eq_sum_card_fiberwise (s := t) (t := N) (f := next) (fun p hp => hn p (mem_filter.1 hp).1)
      rw [heq, sum_mul]
      refine (sum_le_sum (g := fun _ => n * B * D^n) ?_).trans ?_
      · intro b hb; change (fiber t b).card * D ≤ _; rw [hf t (filter_subset ..)]
        by_cases h : b ∈ L
        · have hem : fiber t b = ∅ := eq_empty_iff_forall_notMem.2 (by
            intro p hp; obtain ⟨hm,eq⟩ := mem_filter.1 hp; exact (mem_filter.1 hm).2 (eq ▸ h))
          simp [hem]
        · exact ih b h _ (htail t (filter_subset ..) b)
      · simpa [N] using Nat.mul_le_mul_right (n*B*D^n) (hdeg x)
    have heq : s.card + t.card = P.card := card_filter_add_card_filter_not ..
    rw [← heq, Nat.add_mul]; have hs' := Nat.mul_le_mul_right D hs
    calc _ ≤ D^n * B * D + D * (n*B*D^n) := Nat.add_le_add hs' ht
         _ = _ := by rw [pow_succ]; ring

end E571
