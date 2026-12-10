import Submission.BroomCount
import Submission.BroomDef

/-! # Extracting a broom from many rooted tails

Choose all the centers before choosing any arms. Reserve the root, the centers,
and all positive-position vertices of arms already chosen. Only positive
positions of the next arm need to avoid this set, so its prescribed center can
still serve as its start.
-/

namespace E571.BroomGrow

open Finset BroomCount

/-- A finite greedy choice with pairwise disjoint supports. At every stage the
number of reserved vertices is at most `F.card + Fintype.card E * i`. -/
private theorem greedy {E P V : Type*} [Fintype E] (p₀ : P) (i : ℕ) (F : Finset V)
    (OK : E → P → Prop) (verts : P → Finset V) (size : ∀ p, (verts p).card ≤ i)
    (fresh : ∀ e (U : Finset V), U.card ≤ F.card + Fintype.card E * i →
      ∃ p, OK e p ∧ Disjoint (verts p) U) :
    ∃ f : E → P, (∀ e, OK e (f e) ∧ Disjoint (verts (f e)) F) ∧
      ∀ e e', e ≠ e' → Disjoint (verts (f e)) (verts (f e')) := by
  classical
  suffices aux : ∀ T : Finset E, ∃ f : E → P,
      (∀ e ∈ T, OK e (f e) ∧ Disjoint (verts (f e)) F) ∧
      ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → Disjoint (verts (f e)) (verts (f e')) by
    simpa using aux univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => p₀, by simp⟩
  | @insert e T he ih =>
    obtain ⟨f, hf, hsep⟩ := ih
    let U := F ∪ T.biUnion (fun a => verts (f a))
    have hU : U.card ≤ F.card + Fintype.card E * i := by
      calc
        _ ≤ _ := card_union_le ..
        _ ≤ F.card + T.card * i := Nat.add_le_add_left
          (card_biUnion_le_card_mul _ _ _ fun a _ => size (f a)) _
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ T.card_le_univ) _
    obtain ⟨p, hp, hpu⟩ := fresh e U hU
    obtain ⟨hpF, hT⟩ := disjoint_union_right.mp hpu
    have hnew := (disjoint_biUnion_right ..).mp hT
    let g := Function.update f e p
    refine ⟨g, ?_, ?_⟩
    · intro a ha
      by_cases hae : a = e
      · subst a; simpa [g] using And.intro hp hpF
      · simpa [g, hae] using hf a (mem_of_mem_insert_of_ne ha hae)
    · intro a ha b hb hab
      by_cases hae : a = e
      · subst a
        simpa [g, Ne.symm hab] using hnew b (mem_of_mem_insert_of_ne hb (Ne.symm hab))
      by_cases hbe : b = e
      · subst b
        simpa [g, hae] using (hnew a (mem_of_mem_insert_of_ne ha hae)).symm
      simpa [g, hae, hbe] using
        hsep a (mem_of_mem_insert_of_ne ha hae) b (mem_of_mem_insert_of_ne hb hbe) hab

variable {V : Type*} {i : ℕ}

private noncomputable def positive (p : PFrame V i) : Finset V := by
  classical exact univ.image fun d : Fin i => p d.succ

private theorem mem_positive (p : PFrame V i) (d : Fin i) : p d.succ ∈ positive p := by
  classical exact mem_image_of_mem _ (mem_univ d)

private theorem card_positive (p : PFrame V i) : (positive p).card ≤ i := by
  classical simpa [positive] using (card_image_le (s := univ) (f := fun d : Fin i => p d.succ))

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem fresh_path {D B : ℕ} (deg : ∀ v, G.degree v ≤ D) {x : V} {Y Z : Finset V}
    (h : i * B * D^(i-1) < (good G i x Y Z).card) (U : Finset V) (hU : U.card ≤ B) :
    ∃ p ∈ good G i x Y Z, Disjoint (positive p) U := by
  classical
  have hlt : (blocked G i x U).card < (good G i x Y Z).card := calc
    _ ≤ i * U.card * D^(i-1) := card_blocked_le deg ..
    _ ≤ i * B * D^(i-1) := by gcongr
    _ < _ := h
  obtain ⟨p, hp, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨p, hp, disjoint_left.mpr ?_⟩
  intro v hv hvU
  obtain ⟨d, _, rfl⟩ := mem_image.mp hv
  exact hn (mem_blocked.mpr ⟨(mem_good.mp hp).1, d, hvU⟩)

/-- Light neighbors have few paths *per neighbor*, while the heavy ones have
at most `D^i` each. This yields enough distinct heavy neighbors. -/
private theorem centers {D s B : ℕ} (deg : ∀ v, G.degree v ≤ D) {r : V} {Y Z : Finset V}
    (dense : (s + i * B) * D^i < (good G (i+1) r Y Z).card) :
    ∃ c : Fin s ↪ V, ∀ b, G.Adj r (c b) ∧ i * B * D^(i-1) < (good G i (c b) Y Z).card := by
  classical
  let N := G.neighborFinset r
  let u := fun y => (good G i y Y Z).card
  let L := i * B * D^(i-1)
  let H := N.filter fun y => L < u y
  let A := N.filter fun y => ¬ L < u y
  have hA : A.card ≤ D := (card_le_card (filter_subset ..)).trans (by simpa [N] using deg r)
  have bound : (good G (i+1) r Y Z).card ≤ H.card * D^i + D * L := calc
    _ ≤ ∑ y ∈ N, u y := card_good_step ..
    _ = (∑ y ∈ H, u y) + ∑ y ∈ A, u y := (sum_filter_add_sum_filter_not ..).symm
    _ ≤ H.card * D^i + A.card * L := Nat.add_le_add
      (sum_le_card_nsmul _ _ _ fun y _ => card_good_le deg i y Y Z)
      (sum_le_card_nsmul _ _ _ fun y hy => le_of_not_gt (mem_filter.mp hy).2)
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hA) _
  have hL : D * L = (i * B) * D^i := by cases i <;> simp [L, pow_succ]; ring
  have hs : s ≤ H.card := by
    by_contra! hsmall
    have hle := Nat.mul_le_mul_right (D^i) hsmall.le
    rw [hL] at bound
    rw [Nat.add_mul] at dense
    omega
  obtain ⟨c, hc⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin s) (s := H)
    (by simpa using hs)
  refine ⟨c, fun b => ?_⟩
  have h := mem_filter.mp (show c b ∈ H from hc ⟨b, rfl⟩)
  exact ⟨by simpa [N] using h.1, h.2⟩

omit [DecidableRel G.Adj] in
private theorem start_avoids {x : V} {Y Z : Finset V} (h : 0 < (good G i x Y Z).card) :
    x ∉ Z := by
  obtain ⟨p, hp⟩ := card_pos.mp h
  obtain ⟨⟨_, h0⟩, _, hz⟩ := mem_good.mp hp
  exact h0 ▸ hz 0

/-- Sufficient density coefficient for a family of length-`i+1` paths. -/
def demand (s t i : ℕ) : ℕ := s + i * (1 + s + s*t*i)

theorem broom_of_dense {D s t : ℕ} (deg : ∀ v, G.degree v ≤ D) {r : V} {Y Z : Finset V}
    (dense : demand s t i * D^i < (good G (i+1) r Y Z).card) : Nonempty (Broom G s t i Y Z) := by
  classical
  let B := 1 + s + s*t*i
  obtain ⟨c, hc⟩ := centers (B := B) deg dense
  let base := insert r (univ.image c)
  have hbase : base.card ≤ 1 + s := by
    have h₁ := card_insert_le r (univ.image c)
    have h₂ : (univ.image c).card ≤ s := by simpa using (card_image_le (s := univ) (f := c))
    change (insert r (univ.image c)).card ≤ 1 + s
    omega
  let E := Fin s × Fin t
  let OK (e : E) (p : PFrame V i) := p ∈ good G i (c e.1) Y Z
  have fresh (e : E) (U : Finset V) (hU : U.card ≤ base.card + Fintype.card E * i) :
      ∃ p, OK e p ∧ Disjoint (positive p) U := by
    apply fresh_path deg (hc e.1).2
    simp only [E, Fintype.card_prod, Fintype.card_fin] at hU
    dsimp [B]
    omega
  obtain ⟨f, hf, hsep⟩ := greedy (fun _ : Fin (i+1) => r) i base OK positive card_positive fresh
  let tip (v : Fin s × Fin t × Fin i) := f (v.1, v.2.1) v.2.2.succ
  have htip : Function.Injective tip := by
    rintro ⟨b,a,d⟩ ⟨b',a',d'⟩ h
    change f (b,a) d.succ = f (b',a') d'.succ at h
    have he : (b,a) = (b',a') := by
      by_contra hn
      apply disjoint_left.mp (hsep (b,a) (b',a') hn) (mem_positive _ d)
      rw [h]
      exact mem_positive ..
    obtain ⟨hb, ha⟩ := Prod.mk.inj he
    subst b'
    subst a'
    obtain rfl := Fin.succ_injective _ ((mem_good.mp (hf (b,a)).1).1.1.1 h)
    rfl
  have hout (v : Fin s × Fin t × Fin i) : tip v ∉ base :=
    disjoint_left.mp (hf (v.1, v.2.1)).2 (mem_positive _ _)
  have hctip (b : Fin s) (v) : c b ≠ tip v := by
    intro h
    apply hout v
    rw [← h]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ b))
  let node : BroomNode s t i → V := Sum.elim (fun _ => r) (Sum.elim c tip)
  have hinj : Function.Injective node := by
    apply Function.Injective.sumElim
    · intro _ _ _; exact Subsingleton.elim ..
    · exact c.injective.sumElim htip hctip
    · intro _ v
      cases v with
      | inl b => exact (hc b).1.ne
      | inr v =>
        intro h
        apply hout v
        change r = tip v at h
        rw [← h]
        exact mem_insert_self ..
  have pos (b : Fin s) (a : Fin t) (d : Fin (i+1)) : node (broomPos b a d) = f (b,a) d := by
    cases d using Fin.cases with
    | zero => exact (mem_good.mp (hf (b,a)).1).1.2.symm
    | succ d => rfl
  refine ⟨{ node := ⟨node, hinj⟩, avoid := ?_, adj := fun b => (hc b).1,
            along := ?_, leaf_mem := ?_ }⟩
  · rintro (_ | (b | ⟨b,a,d⟩))
    · exact start_avoids (Nat.zero_lt_of_lt dense)
    · exact start_avoids (Nat.zero_lt_of_lt (hc b).2)
    · exact (mem_good.mp (hf (b,a)).1).2.2 d.succ
  · intro b a d
    change G.Adj (node (broomPos b a d.castSucc)) (node (broomPos b a d.succ))
    rw [pos, pos]
    exact (mem_good.mp (hf (b,a)).1).1.1.2 d
  · intro b a
    change node (broomPos b a (Fin.last i)) ∈ Y
    rw [pos]
    exact (mem_good.mp (hf (b,a)).1).2.1

end E571.BroomGrow
