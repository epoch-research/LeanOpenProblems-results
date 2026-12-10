import Submission.TidyColor

/-! From a path system with capped short fibers and many long paths to `Common.Tidy`.
Pinned ends make the two neighbor tags recover the entire path from its middle
piece. A fixed internal vertex splits the path into two capped pieces. -/

namespace E571.TidyProof
open Finset
variable {V : Type} {G : SimpleGraph V}

private theorem list_index {n : ℕ} (p : Word V n) (i : ℕ) (h : i ≤ n) :
    (List.ofFn p)[i]? = some (atPos p i h) := by
  rw [List.getElem?_ofFn, dif_pos (by omega : i < n+1)]
  rfl

open scoped Classical in
/-- The length-`k` interval between the two neighbor tags. Its complement
consists of just the two pinned endpoints. -/
private theorem tag_count (B : System G) {k L : ℕ} (hb : B.Bounded k L)
    (P : Finset (Word V (k+2))) (u v : V) (hp : ∀ p ∈ P, p ∈ B.fiber (k+2) u v) (a b : V) :
    ((P.image List.ofFn).filter fun p ↦ p[1]? = some a ∧ p[k+1]? = some b).card ≤ L := by
  classical
  rw [filter_image]
  apply card_image_le.trans <| le_trans _ (hb k le_rfl a b)
  let mid (p : Word V (k+2)) := piece p 1 k (by omega)
  apply card_le_card_of_injOn mid
  · intro p h
    obtain ⟨hP,ha,hb'⟩ := mem_filter.mp h
    rw [list_index p 1 (by omega)] at ha
    rw [list_index p (k+1) (by omega)] at hb'
    obtain ⟨hB,-⟩ := B.mem_fiber.mp (hp p hP)
    refine B.mem_fiber.mpr ⟨B.sub hB 1 k (by omega),Option.some.inj ha,?_⟩
    simpa only [mid,at_piece,Nat.add_comm 1 k] using Option.some.inj hb'
  · intro p h q h' he
    obtain ⟨-,hpx,hpy⟩ := B.mem_fiber.mp (hp p (mem_filter.mp h).1)
    obtain ⟨-,hqx,hqy⟩ := B.mem_fiber.mp (hp q (mem_filter.mp h').1)
    funext i
    by_cases h₁ : i.val = 0
    · obtain rfl : i = 0 := Fin.ext h₁
      exact hpx.trans hqx.symm
    by_cases h₂ : i.val = k+2
    · obtain rfl : i = Fin.last (k+2) := Fin.ext h₂
      exact hpy.trans hqy.symm
    · exact eq_at_of_piece (a := 1) (j := k) (by omega) he i (by omega) (by have := i.isLt; omega)

open scoped Classical in
private theorem internal_count (B : System G) {k L : ℕ} (hb : B.Bounded k L)
    (P : Finset (Word V (k+2))) (u v : V) (hp : ∀ p ∈ P, p ∈ B.fiber (k+2) u v)
    (i : ℕ) (hi : 2 ≤ i) (hik : i ≤ k) (a : V) :
    ((P.image List.ofFn).filter fun p ↦ p[i]? = some a).card ≤ L*L := by
  classical
  rw [filter_image]
  apply card_image_le.trans
  apply (B.cut_bound (n := k+2) (a := i) (by omega) _ u a v ?_).trans
  · exact Nat.mul_le_mul (hb i hik u a) (hb (k+2-i) (by omega) a v)
  · intro p h
    obtain ⟨hP,ha⟩ := mem_filter.mp h
    rw [list_index p i (by omega)] at ha
    exact ⟨hp p hP,Option.some.inj ha⟩

/-- Color coding and averaging fix both hubs. The factor `card V` in the
initial count cancels one of the two factors spent to pin the endpoints. -/
theorem system_tidy [Fintype V] (B : System G) (k d A L : ℕ) (hm : 0 < Fintype.card V)
    (hb : B.Bounded k L) (hcount : Fintype.card V*d^(k+2) ≤ A*(B.pool (k+2)).card) :
    Tidy G k d (A*(k+3)^(k+3)) (max L (L*L)) := by
  classical
  obtain ⟨c,u,v,P,hsize,hP⟩ := pin_paths (B.pool (k+2)) (fun _ hp ↦ (B.valid hp).2) hm
  have hfix (p) (hp : p ∈ P) : p ∈ B.fiber (k+2) u v := by
    obtain ⟨h,hx,hy,-⟩ := hP p hp
    exact B.mem_fiber.mpr ⟨h,hx,hy⟩
  refine ⟨u,v,fun x ↦ (c x).val,P.image List.ofFn,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ List.ofFn_injective]
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ hm
    exact hcount.trans ((Nat.mul_le_mul_left A hsize).trans_eq (by ring))
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
    obtain ⟨h,hx,hy,hc⟩ := hP p hp
    have hv := B.valid h
    refine ⟨list_path hv.1 hv.2,hx ▸ hy ▸ list_ends p,?_⟩
    intro i hi
    have hi' : i < k+2+1 := by simpa only [List.length_ofFn] using hi
    simpa only [List.getElem_ofFn] using congrArg Fin.val (hc ⟨i,hi'⟩)
  · exact fun a b ↦ (tag_count B hb P u v hfix a b).trans (le_max_left ..)
  · exact fun i hi hik a ↦ (internal_count B hb P u v hfix i hi hik a).trans (le_max_right ..)

end E571.TidyProof
