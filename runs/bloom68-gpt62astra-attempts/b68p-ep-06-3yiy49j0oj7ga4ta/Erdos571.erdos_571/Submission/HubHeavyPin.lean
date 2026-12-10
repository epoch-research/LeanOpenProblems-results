import Submission.HubHeavyPaths
import Submission.HubHeavyReach

/-! Pin the second vertex and count distinct heavy endpoint pairs. From the
spare row, count actual penultimate vertices in the original graph. -/
namespace Hub.Heavy
open Finset SimpleGraph

open scoped Classical in
private theorem card_le_group {α β : Type*} (P : Finset α) (T : Finset β) (f : α → β)
    (L : ℕ) (hm : ∀ p ∈ P, f p ∈ T) (hb : ∀ t ∈ T, (P.filter fun p => f p = t).card ≤ L) :
    P.card ≤ T.card * L := by
  classical
  rw [card_eq_sum_card_fiberwise (f := f) (t := T) hm]
  exact T.sum_le_card_nsmul _ _ hb

open scoped Classical in
private theorem find_pin {α V : Type*} [Fintype V] (P : Finset α) (f : α → V) (b C : ℕ)
    (large : Fintype.card V * b < C * P.card) : ∃ w, b < C*(P.filter fun p => f p = w).card := by
  classical
  by_contra! h
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun w _ => h w)
  rw [← mul_sum, ← card_eq_sum_card_fiberwise (s := P) (t := univ) (f := f)
    (fun _ _ => mem_univ _)] at hsum
  exact large.not_ge (by simpa using hsum)

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Classical in
noncomputable def partners (F : Family V) (j M : ℕ) (w z : V) :=
  (G.neighborFinset w).filter fun x => M < (fiber F j x z).card

@[simp] theorem mem_partners {F : Family V} {j M : ℕ} {w z x : V} :
    x ∈ partners G F j M w z ↔ G.Adj w x ∧ M < (fiber F j x z).card := by
  classical simp [partners]

/-- The pinned path count divided only by the *suffix* bound, in integer
multiplicative form. `partners` may also retain heavy pairs not seen at the pin. -/
theorem abundant_pinned {F : Family V} (hv : Valid F G) (hh : Hered F)
    {n L M C Δ : ℕ} (hn : 0 < n) (hb : Bounded F (n+1) L)
    (large : Fintype.card V * Δ^(n+1) < C * (bad F (n+1) M).card) :
    ∃ w : V, Δ*Δ^n < ((C+1)*(L+1)) * ∑ z ∈ reach G n w, (partners G F (n+1) M w z).card := by
  classical
  obtain ⟨w,hw⟩ := find_pin (bad F (n+1) M) second (Δ^(n+1)) C large
  let P := (bad F (n+1) M).filter fun p => second p = w
  let Z := reach G n w
  let N := partners G F (n+1) M w
  let last (p : Seq V (n+1)) := p (Fin.last _)
  have hmaps (p) (hp : p ∈ P) : last p ∈ Z ∧ p 0 ∈ N (last p) := by
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨hf,hb'⟩ := mem_bad.mp hm
    have walk := (hv _ _ hf).2
    let q : Seq V n := fun i => p i.succ
    have hq := walk_mem_reach G q (fun i => walk i.succ)
    change last p ∈ reach G n (second p) at hq
    rw [he] at hq
    refine ⟨hq,(mem_partners G).mpr ⟨?_,hb'⟩⟩
    exact he ▸ (walk 0).symm
  have hcount : P.card ≤ (∑ z ∈ Z, (N z).card)*L := calc
    _ = ∑ z ∈ Z, (P.filter fun p => last p = z).card :=
      card_eq_sum_card_fiberwise (fun p hp => (hmaps p hp).1)
    _ ≤ ∑ z ∈ Z, (N z).card * L := by
      apply sum_le_sum
      intro z _
      apply card_le_group _ _ (fun p => p 0) L
      · intro p hp
        obtain ⟨hm,hz⟩ := mem_filter.mp hp
        exact hz ▸ (hmaps p hm).2
      · intro x _
        apply second_card hh hn hb _ x w z
        intro p hp
        obtain ⟨hm,hx⟩ := mem_filter.mp hp
        obtain ⟨hm,hz⟩ := mem_filter.mp hm
        obtain ⟨hm,hy⟩ := mem_filter.mp hm
        exact ⟨(mem_bad.mp hm).1,hx,hy,hz⟩
    _ = _ := (sum_mul ..).symm
  refine ⟨w,?_⟩
  rw [pow_succ'] at hw
  change Δ*Δ^n < C*P.card at hw
  calc
    _ < C*P.card := hw
    _ ≤ C*((∑ z ∈ Z, (N z).card)*L) := Nat.mul_le_mul_left C hcount
    _ = (C*L)*(∑ z ∈ Z, (N z).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : C ≤ C+1) (by omega : L ≤ L+1))

/-- Each original path from the spare row gives an actual last edge with its
penultimate vertex in an exact reachability layer. Each such edge accounts
for at most `L` paths, because the prefix is a proper subpath. -/
theorem last_neighbors {F : Family V} (hv : Valid F G) (hh : Hered F)
    {n L : ℕ} (hn : 0 < n) (hb : Bounded F (n+1) L) (x z : V) :
    (fiber F (n+1) x z).card ≤ ((reach G n x).bipartiteBelow G.Adj z).card * L := by
  classical
  apply card_le_group _ _ penult L
  · intro p hp
    obtain ⟨hf,hx,hz⟩ := mem_fiber.mp hp
    have hw := (hv _ _ hf).2
    let q : Seq V n := fun i => p i.castSucc
    have hr := walk_mem_reach G q (fun i => hw i.castSucc)
    change penult p ∈ reach G n (p 0) at hr
    exact (mem_bipartiteBelow _).mpr ⟨hx ▸ hr,hz ▸ hw (Fin.last n)⟩
  · intro u _
    apply penult_card hh hn hb _ x u z
    intro p hp
    obtain ⟨hm,hu⟩ := mem_filter.mp hp
    obtain ⟨hf,hx,hz⟩ := mem_fiber.mp hm
    exact ⟨hf,hx,hu,hz⟩

end Hub.Heavy
