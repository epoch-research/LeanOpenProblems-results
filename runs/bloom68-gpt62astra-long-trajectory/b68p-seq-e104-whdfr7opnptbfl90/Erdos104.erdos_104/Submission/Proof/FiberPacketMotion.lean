import Submission.Proof.FiberPacketFlower
import Submission.Proof.FiberPacketTemplate

/-! # The moving subtable of seven frames over one role
A *crossing* edge of a moving vertex can have a constant site. There is at
most one such edge per moving vertex; it is not a packet row. In contrast,
a moving site forces BOTH its unfixed endpoints to move. -/
namespace Audit104.FiberPacket
noncomputable section
open Finset
open scoped Classical
variable {V : Role → Type} {E : Type} [∀ r, Fintype (V r)] [Fintype E]
variable {T : Template V E} {c : Role} {p : V c → ℂ}

/-- Selected frames are distinct as entire labeled placements, not just as
indices in a possibly repetitive sample. -/
structure Slice (T : Template V E) (c : Role) (p : V c → ℂ) where
  w : Fin 7 ↪ Frame V E
  mem : ∀ j, w j ∈ T.fiber c p
  flower : Flower (w : Fin 7 → Frame V E) univ

namespace Slice
variable (D : Slice T c p)

theorem proper (j) : T.Proper (D.w j) := (D.mem j).1
theorem fixed (j) (v : V c) : pin (D.w j) c v = p v := congrFun (D.mem j).2 v

def marks := univ.filter fun e : E ↦ siteLabel e ∈ D.flower.petal

@[simp] theorem mem_marks (e : E) : e ∈ D.marks ↔ siteLabel e ∈ D.flower.petal := by simp [marks]

theorem still {l : Label V E} (hl : l ∉ D.flower.petal) (j t) : D.w j l = D.w t l :=
  D.flower.constant l (mem_univ _) hl j t

theorem varies {l : Label V E} (hl : l ∈ D.flower.petal) : Function.Injective (fun j ↦ D.w j l) :=
  fun _ _ eq ↦ D.flower.apart l hl l hl _ _ eq

theorem fixed_not_petal (v : V c) : pinLabel c v ∉ D.flower.petal := fun h ↦
  Fin.zero_ne_one (D.varies h ((D.fixed 0 v).trans (D.fixed 1 v).symm))

private theorem no_seven {x y : ℂ} (ne : x ≠ y) (z : Fin 7 → ℂ) (inj : Function.Injective z)
    (bars : ∀ j, dist (z j) x = 1 ∧ dist (z j) y = 1) : False := by
  have h := CrossPower.two_circle_card_le_two (S := univ.image z) ne (fun u hu ↦ by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu; exact bars j)
  simp [card_image_of_injective _ inj] at h

/-- Two fixed physical pins cannot bound seven different sites. -/
theorem endpoint_moves {e : E} (he : e ∈ D.marks) {r : Role} (ne : r ≠ c) :
    pinLabel r (T.vertex r e) ∈ D.flower.petal := by
  by_contra stillPin
  apply no_seven ((D.proper 0).distinct e |>.ne ne) (fun j ↦ site (D.w j) e) (D.varies ((D.mem_marks e).mp he))
  intro j
  have h (s : Role) (hs : pinLabel s (T.vertex s e) ∉ D.flower.petal) :
      dist (site (D.w j) e) (pin (D.w 0) s (T.vertex s e)) = 1 := by
    have eq : pin (D.w j) s (T.vertex s e) = pin (D.w 0) s (T.vertex s e) := D.still hs j 0
    rw [dist_comm,← eq]; exact (D.proper j).unit e s
  exact ⟨h r stillPin,h c (D.fixed_not_petal _)⟩

/-- At most one constant site can touch a given moving vertex. The proof
uses site injectivity in ONE frame to distinguish the two fixed centers. -/
theorem crossing_le_one {r : Role} {v : V r} (hv : pinLabel r v ∈ D.flower.petal) :
    ((T.star univ r v).filter fun e ↦ e ∉ D.marks).card ≤ 1 := by
  apply card_le_one.mpr; intro e he t ht
  by_contra ne
  apply no_seven ((D.proper 0).sites.ne ne) (fun j ↦ pin (D.w j) r v) (D.varies hv)
  have bar (u : E) (hu : u ∈ (T.star univ r v).filter fun e ↦ e ∉ D.marks) (j) :
      dist (pin (D.w j) r v) (site (D.w 0) u) = 1 := by
    obtain ⟨hstar,hm⟩ := mem_filter.mp hu
    have hu' : T.vertex r u = v := (mem_filter.mp hstar).2
    have eq : site (D.w j) u = site (D.w 0) u := D.still (fun h ↦ hm ((D.mem_marks u).mpr h)) j 0
    rw [← eq,← hu']; exact (D.proper j).unit u r
  exact fun j ↦ ⟨bar e he j,bar t ht j⟩

/-- The current degree survives, minus the possible crossing site. -/
theorem moving_degree {r : Role} {v : V r} (hv : pinLabel r v ∈ D.flower.petal) :
    (T.star univ r v).card ≤ (T.star D.marks r v).card + 1 := by
  have eq := card_filter_add_card_filter_not (s := T.star univ r v) (· ∈ D.marks)
  have eq' : (T.star univ r v).filter (· ∈ D.marks) = T.star D.marks r v := by ext; simp [Template.star,and_comm]
  rw [eq'] at eq; have h := D.crossing_le_one hv; omega

private theorem degree_lower {q : ℝ} (deg : T.MinOff c (q+1)) {r : Role} (ne : r ≠ c) {v : V r}
    (hv : pinLabel r v ∈ D.flower.petal) : q ≤ (T.star D.marks r v).card := by
  have h := D.moving_degree hv
  have h' : ((T.star univ r v).card : ℝ) ≤ (T.star D.marks r v).card + 1 := by exact_mod_cast h
  linarith [deg r ne v]

/-- This argument also handles empty roles and empty templates. If all
sites were still, every free vertex would be still by its degree; a label
of the fixed role is already still even if it has degree zero. -/
theorem nonempty_marks {q : ℝ} (hq : 0 < q) (deg : T.MinOff c (q+1)) : D.marks.Nonempty := by
  by_contra h
  have emp := not_nonempty_iff_eq_empty.mp h
  have none (l : Label V E) : l ∉ D.flower.petal := by
    rcases l with ⟨r,v⟩|e
    · by_cases eq : r = c
      · subst r; exact D.fixed_not_petal _
      intro hv; have lo := D.degree_lower deg eq hv
      rw [emp] at lo; simp [Template.star] at lo; exact hq.not_ge lo
    · intro he; have hm := (D.mem_marks e).mpr he; simp [emp] at hm
  exact Fin.zero_ne_one (D.w.injective (funext fun l ↦ D.still (none l) 0 1))

/-- One moving `a`-star yields distinct `b` labels by pair linearity. Each
of those labels has its own large moving star, and those stars are disjoint. -/
theorem many_marks {q : ℝ} (hq : 0 < q) (deg : T.MinOff c (q+1)) (a b : Role)
    (ac : a ≠ c) (bc : b ≠ c) (ab : a ≠ b) : q^2 ≤ D.marks.card := by
  obtain ⟨e,he⟩ := D.nonempty_marks hq deg
  let S := T.star D.marks a (T.vertex a e)
  let B := D.marks.image (T.vertex b)
  have hs : q ≤ S.card := D.degree_lower deg ac (D.endpoint_moves he ac)
  have hb : S.card ≤ B.card := by
    apply card_le_card_of_injOn (T.vertex b) (fun u hu ↦ mem_image_of_mem _ (mem_filter.mp hu).1)
    intro i hi j hj eq; apply T.pair a b ab
    exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq
  have eq := card_eq_sum_card_image (T.vertex b) D.marks
  change D.marks.card = ∑ v ∈ B, (T.star D.marks b v).card at eq
  have lo := B.card_nsmul_le_sum (fun v ↦ ((T.star D.marks b v).card : ℝ)) q (fun v hv ↦ by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv; exact D.degree_lower deg bc (D.endpoint_moves hu bc))
  rw [nsmul_eq_mul,← Nat.cast_sum,← eq] at lo
  exact (show q^2 ≤ B.card * q by rw [sq]; exact mul_le_mul_of_nonneg_right (hs.trans (Nat.cast_le.mpr hb)) hq.le).trans lo

/-- The packet's whole `rows × positions` map is injective, not just its
restriction to a fixed position. -/
theorem global_sites : Function.Injective (fun u : D.marks × Fin 7 ↦ site (D.w u.2) u.1.val) := by
  rintro ⟨⟨e,he⟩,i⟩ ⟨⟨t,ht⟩,j⟩ eq
  have h := D.flower.apart _ ((D.mem_marks e).mp he) _ ((D.mem_marks t).mp ht) i j eq
  subst j; exact Prod.ext (Subtype.ext ((D.proper i).sites eq)) rfl

end Slice
end
end Audit104.FiberPacket
