import Submission.RollPacket1

/-! Reversed collisions are controlled by the *same* packet: its right-hand
hues are the left-hand hues of the transposed mode. -/

namespace Erdos66.Roll.Packet
open Finset

lemma complement_inv {p X x : ℕ} (hX : X < p) (hx : x < p) :
    complement p X (complement p X x) = x := by
  symm
  apply (complement_eq_iff hX (Nat.mod_lt _ (by omega)).le hx).2
  rw [Nat.add_comm]
  exact add_complement_mod hX hx.le

variable (M : Model)

lemma swap_root {c i j X Y x : ℕ} (hX : X < M.p c) (h : M.root c i j X Y x) :
    M.root c j i X Y (complement (M.p c) X x) := by
  refine ⟨Nat.mod_lt _ (M.prime_p c).pos, ?_⟩
  rw [complement_inv hX h.1, Nat.add_comm]
  exact h.2

/-- The transposed collision test is the two-root coincidence of the right hue in the packet. -/
theorem collision_swap_iff_roots (c n i j : ℕ) (d e : Fin 2) :
    M.collision c j i (targetX M c n d) (targetY M c n e) ↔
    ∃ a b : roots M c n i j d e, a ≠ b ∧
      (rootTag M c n i j d e a.val).2.1 = (rootTag M c n i j d e b.val).2.1 := by
  have hX : targetX M c n d < M.p c := Nat.mod_lt _ (M.prime_p c).pos
  constructor
  · rintro ⟨a,b,ha,hb,hab,hue⟩
    have eq (x : ℕ) (hx : x < M.p c) : otherX M c n d (otherX M c n d x) = x := complement_inv hX hx
    refine ⟨⟨otherX M c n d a, (mem_roots M).2 (swap_root M hX ha)⟩,
      ⟨otherX M c n d b, (mem_roots M).2 (swap_root M hX hb)⟩, ?_, ?_⟩
    · intro ee
      have h := congrArg (fun x ↦ otherX M c n d x.val) ee
      rw [eq a ha.1, eq b hb.1] at h
      exact hab h
    · apply Fin.ext
      change M.hue c j (otherX M c n d (otherX M c n d a)) = M.hue c j (otherX M c n d (otherX M c n d b))
      rw [eq a ha.1, eq b hb.1]; exact hue
  · rintro ⟨a,b,hab,hue⟩
    have hA := (mem_roots M).1 a.property
    have hB := (mem_roots M).1 b.property
    refine ⟨otherX M c n d a.val, otherX M c n d b.val, swap_root M hX hA, swap_root M hX hB, ?_,
      congrArg Fin.val hue⟩
    intro ee
    have h := congrArg (complement (M.p c) (targetX M c n d)) ee
    unfold otherX at h
    rw [complement_inv hX hA.1, complement_inv hX hB.1] at h
    exact hab (Subtype.ext h)

/-- The kernel and collision profiles need not double their entropy for swapped epochs. -/
theorem collision_swap_iff {c t s q n n' : ℕ} (h : cellSig M c t s q n = cellSig M c t s q n')
    (hn : Small M c n t s q) (hn' : Small M c n' t s q) (r : Fin q) (d e : Fin 2) :
    M.collision c (jLabel M s q n r) (iLabel M t r) (targetX M c n d) (targetY M c n e) ↔
    M.collision c (jLabel M s q n' r) (iLabel M t r) (targetX M c n' d) (targetY M c n' e) := by
  rw [collision_swap_iff_roots, collision_swap_iff_roots]
  obtain ⟨f,hf⟩ := root_match M h hn hn' r d e
  constructor
  · rintro ⟨a,b,hab,ht⟩
    exact ⟨f a,f b,f.injective.ne hab,by rw [← hf a, ← hf b]; exact ht⟩
  · rintro ⟨a,b,hab,ht⟩
    refine ⟨f.symm a, f.symm b, f.symm.injective.ne hab, ?_⟩
    rw [hf, hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ht

/-- Actual label-level bad test, in arbitrary orientation (`D=wall_t∩wall_s`). -/
def Bad (D : Finset ℕ) (n i j : ℕ) : Prop := ∃ c ∈ D, ∃ d e : Fin 2,
  M.collision c i j (targetX M c n d) (targetY M c n e)

theorem bad_iff (t s n a b : ℕ) : M.bad n t s a b ↔
    Bad M (M.wall t ∩ M.wall s) n (M.label t a) (M.label s b) := Iff.rfl

theorem bad_congr {t s q n n' : ℕ} {D : Finset ℕ}
    (h : wallSig M t s q n D = wallSig M t s q n' D)
    (hn : ∀ c ∈ D, Small M c n t s q) (hn' : ∀ c ∈ D, Small M c n' t s q) (r : Fin q) :
    (Bad M D n (iLabel M t r) (jLabel M s q n r) ↔
     Bad M D n' (iLabel M t r) (jLabel M s q n' r)) ∧
    (Bad M D n (jLabel M s q n r) (iLabel M t r) ↔
     Bad M D n' (jLabel M s q n' r) (iLabel M t r)) := by
  have hc (c : ℕ) (hC : c∈D) := congrFun h ⟨c,hC⟩
  constructor <;> unfold Bad <;> apply exists_congr <;> intro c <;> apply and_congr_right <;> intro hC <;>
    apply exists_congr <;> intro d <;> apply exists_congr <;> intro e
  · exact collision_iff M (hc c hC) (hn c hC) (hn' c hC) r d e
  · exact collision_swap_iff M (hc c hC) (hn c hC) (hn' c hC) r d e

end Erdos66.Roll.Packet
