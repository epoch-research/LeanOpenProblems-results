import Submission.Near.Geometry
import Submission.Near.Hamilton
import Submission.Near.Start
import Submission.Near.Link

/-!
The packet of a trichromatic face at a label `a` is defined by equality of
signatures: the same (finite) set of nearby tricolored faces using `a`.
This avoids any assumptions on connected components of the actual color sets.
-/

namespace Near508
noncomputable section
open Finset


variable {r : ℝ} {f : ℂ → C} {x y : Face} {a : C}

def sig (f : ℂ → C) (r : ℝ) (a : C) (x : Face) : Family :=
  (region f r x).filter fun y => a ∈ tri f y

@[simp] theorem mem_sig : y ∈ sig f r a x ↔
    (dist (ctr y) (ctr x) < r ∧ (tri f y).card = 3) ∧ a ∈ tri f y := by simp [sig]

theorem close_sig (hr : 100 < r) (hx : (tri f x).card = 3) (ha : a ∈ tri f x)
    (he : sig f r a x = sig f r a y) : x ∈ region f r y := by
  have h : x ∈ sig f r a y := he ▸ mem_sig.mpr ⟨⟨by simpa using (show 0 < r by linarith),hx⟩,ha⟩
  exact (mem_filter.mp h).1

theorem step_bound (x y : Face) : ‖ctr y‖ ≤ dist (ctr y) (ctr x) + ‖ctr x‖ := by
  simpa only [dist_zero_right] using dist_triangle (ctr y) (ctr x) 0

theorem sig_eq (hr : 100 < r) (hf : Avoids f r) (hx : a ∈ tri f x) (hy : a ∈ tri f y)
    (bx : ‖ctr x‖ ≤ 10*r) (by' : ‖ctr y‖ ≤ 10*r) (d : dist (ctr x) (ctr y) ≤ 4) : sig f r a x = sig f r a y := by
  ext z
  simp only [mem_sig]
  constructor
  · rintro ⟨⟨h,hc⟩,ha⟩
    exact ⟨⟨by linarith [gap hr hf ha hx (by linarith [step_bound x z]) (by linarith) (by linarith),dist_triangle (ctr z) (ctr x) (ctr y)],hc⟩,ha⟩
  · rintro ⟨⟨h,hc⟩,ha⟩
    rw [dist_comm] at d
    exact ⟨⟨by linarith [gap hr hf ha hy (by linarith [step_bound y z]) (by linarith) (by linarith),dist_triangle (ctr z) (ctr y) (ctr x)],hc⟩,ha⟩

theorem eval_sig (x : Face) {T : V} (ha : a ∈ T) :
    density f r x T = tally (tri f) (sig f r a x) T := by
  unfold density sig tally
  rw [sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : tri f y = T <;> simp [h,ha]

theorem cut_eq (he : sig f r a x = sig f r a y) :
    cut a (density f r x) = cut a (density f r y) := by
  funext T
  by_cases h : a ∈ T
  · simp only [cut,if_pos h,eval_sig x h,eval_sig y h,he]
  · simp [cut,h]

theorem avoids_compl (hr : 100 < r) (hf : Avoids f r) (bx : ‖ctr x‖ ≤ 10*r) (hy : y ∈ region f r x) :
    density f r x (tri f y)ᶜ = 0 := by
  by_contra h
  obtain ⟨z,hz,he⟩ := tally_hit (t := tri f) (U := region f r x) h
  apply meet_region hr hf x bx hy hz
  rw [he]
  exact disjoint_compl_right

/-- The nonempty fibers of the signature function inside the disk. -/
def packet (f : ℂ → C) (r : ℝ) (a : C) (x : Face) (S : Family) :=
  (sig f r a x).filter fun y => sig f r a y = S

theorem packet_good (hr : 100 < r) (hf : Avoids f r) (bx : ‖ctr x‖ ≤ 5*r) (hx : (tri f x).card = 3)
    (ha : a ∈ tri f x) {S : Family} (hS : S ∈ (sig f r a x).image (sig f r a)) :
    Good (tri f) (density f r) a (packet f r a x S) ∧
    ∀ y ∈ packet f r a x S, packet f r a x S ⊆ region f r y := by
  have hmem : ∀ y ∈ packet f r a x S, (tri f y).card = 3 ∧ a ∈ tri f y := by
    intro y hy
    obtain ⟨⟨_,hc⟩,hy'⟩ := mem_sig.mp (mem_filter.mp hy).1
    exact ⟨hc,hy'⟩
  have he : ∀ y ∈ packet f r a x S, ∀ z ∈ packet f r a x S, sig f r a y = sig f r a z :=
    fun y hy z hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
  have hcl : ∀ y ∈ packet f r a x S, packet f r a x S ⊆ region f r y :=
    fun y hy z hz => close_sig hr (hmem z hz).1 (hmem z hz).2 (he z hz y hy)
  have bound (y) (hy : y ∈ packet f r a x S) : ‖ctr y‖ ≤ 10*r := by
    linarith [step_bound x y, (mem_sig.mp (mem_filter.mp hy).1).1.1]
  refine ⟨⟨hmem, fun y hy => density_circ hr hf (bound _ hy) (hmem y hy).1,
    fun y hy z hz => cut_eq (he y hy z hz),
    fun y hy z hz => avoids_compl hr hf (bound _ hy) (hcl y hy hz), ?_⟩,hcl⟩
  intro b hb h
  have sub : x ∈ S := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hS
    exact mem_sig.mpr ⟨⟨(dist_comm ..).trans_lt (mem_sig.mp hz).1.1,hx⟩,ha⟩
  let w : Face → K := fun z => if sig f r a z = S then h (cut b (density f r z)) else 0
  have hw : ∀ y ∉ window r x, w y = 0 := by
    intro y hy
    apply if_neg
    intro heq
    rw [← heq] at sub
    exact hy (mem_window.mpr ((dist_comm ..).trans_lt (mem_sig.mp sub).1.1))
  have hw' : ∀ y z : Face, ∀ v u : Grid, v ∈ verts y → v ∈ verts z → u ∈ verts y →
      u ∈ verts z → f (pos v) = a → f (pos u) = b → w y = w z := by
    intro y z v u hv hv' hu hu' hva hub
    have dd : dist (ctr y) (ctr z) ≤ 4 := by
      have d := dist_triangle (ctr y) (pos v) (ctr z)
      rw [dist_comm (ctr y) (pos v)] at d
      unfold ctr at *
      linarith [pos_face y hv,pos_face z hv']
    by_cases h₀ : ‖ctr y‖ ≤ 9*r
    · have by' : ‖ctr y‖ ≤ 10*r := by linarith
      have bz : ‖ctr z‖ ≤ 10*r := by linarith [step_bound y z,dist_comm (ctr y) (ctr z)]
      have sa := sig_eq hr hf (a := a) (mem_image.mpr ⟨v,hv,hva⟩) (mem_image.mpr ⟨v,hv',hva⟩) by' bz dd
      have sb := sig_eq hr hf (a := b) (mem_image.mpr ⟨u,hu,hub⟩) (mem_image.mpr ⟨u,hu',hub⟩) by' bz dd
      simp only [w,sa,cut_eq sb]
    · have hz : z ∉ window r x := by
        rw [mem_window]; linarith [step_bound z y,step_bound x z]
      have hy : y ∉ window r x := by rw [mem_window]; linarith [step_bound x y]
      rw [hw y hy,hw z hz]
  have tot := sum_inc (fun v => f (pos v)) a b hb.symm w (window r x) hw hw'
  refine Eq.trans ?_ tot
  unfold packet sig region
  rw [sum_filter,sum_filter,sum_filter]
  apply sum_congr rfl
  intro z _
  simp only [w,tri,sig,region,ite_and]
  grind only

def pieces (f : ℂ → C) (r : ℝ) (a : C) (x : Face) :=
  ((sig f r a x).image (sig f r a)).image (packet f r a x)

private theorem counted (x : Face) {T : V} (ha : a ∈ T) :
    density f r x T = ∑ U ∈ pieces f r a x, tally (tri f) U T := by
  have mem : ∀ S ∈ (sig f r a x).image (sig f r a), (packet f r a x S).Nonempty := by
    intro S hS
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hS
    exact ⟨y, mem_filter.mpr ⟨hy,rfl⟩⟩
  have inj : Set.InjOn (packet f r a x) (↑((sig f r a x).image (sig f r a))) := by
    intro i hi j _ he
    obtain ⟨k,hk⟩ := mem i hi
    have eq := (mem_filter.mp hk).2
    rw [he] at hk
    exact eq.symm.trans (mem_filter.mp hk).2
  unfold pieces
  rw [eval_sig x ha, sum_image inj]
  exact (sum_fiberwise_of_maps_to (g := sig f r a) (s := sig f r a x)
    (t := (sig f r a x).image (sig f r a)) (fun _ hh => mem_image_of_mem _ hh)
    (fun i => if tri f i = T then (1 : K) else 0)).symm

private theorem geometry_system (hr : 100 < r) (hf : Avoids f r) :
    System (tri f) (region f r) (density f r) (fun x => ‖ctr x‖ ≤ 5*r) := by
  refine ⟨fun x bx hx => density_circ hr hf (by linarith) hx, ?_,
    fun _ _ _ _ hy => (mem_region.mp hy).2,
    fun x bx _ _ hy _ hz => meet_region hr hf x (by linarith) hy hz,
    fun _ _ _ => rfl, ?_⟩
  · intro x _ hx
    simpa [mem_region,hx] using (show 0 < r by linarith)
  intro x bx hx a ha
  refine ⟨pieces f r a x,?_,fun _ h => counted x h⟩
  intro U hu
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hu
  exact ⟨fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).1, (packet_good hr hf bx hx ha hS).1⟩

private theorem active_of_ne {t : Face → V} {T : V} {U : Family} (ht : T.card = 3)
    (ha : a ∈ T) (h : tally t U T ≠ 0) : Active a (tally t U) := by
  have hc : (T.erase a).card = 2 := by rw [card_erase_of_mem ha,ht]
  obtain ⟨b,c,hbc,he⟩ := card_eq_two.mp hc
  have hba : b ≠ a := (mem_erase.mp (show b ∈ T.erase a by rw [he];simp)).1
  have hca : c ≠ a := (mem_erase.mp (show c ∈ T.erase a by rw [he];simp)).1
  have heq : T = {a,b,c} := by rw [← he,insert_erase ha]
  exact ⟨b,c,hba,hca,hbc.symm,heq ▸ h⟩

/-- Six colors cannot avoid a nondegenerate interval of distances. Here the
normalization by rescaling has put the lattice mesh at 1. -/
theorem noAvoids (hr : 100 < r) (hf : Avoids f r) : False := by
  have s := geometry_system hr hf
  obtain ⟨x,hx,hbnd⟩ := exists_face hr hf cell_inc
  change ‖ctr x‖ ≤ 4*r at hbnd
  have bx : ‖ctr x‖ ≤ 5*r := by linarith
  have hc : (tri f x)ᶜ.card = 3 := by simp [card_compl,C,hx]
  obtain ⟨i,j,k,hij,_,_,he⟩ := card_eq_three.mp hc
  have hi : i ∉ tri f x := mem_compl.mp (by rw [he];simp)
  have hj : j ∉ tri f x := mem_compl.mp (by rw [he];simp)
  have hb : bd (density f r x) i j ≠ 0 := by rw [s.circ x bx hx i j hij,if_pos ⟨hi,hj⟩]; exact one_ne_zero
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero hb
  split_ifs at hl
  · contradiction
  obtain ⟨y,hy,hy'⟩ := tally_hit (t := tri f) (U := region f r x) hl
  have hm := s.meet x bx hx x (s.self x bx hx) y hy
  rw [disjoint_left] at hm
  push Not at hm
  obtain ⟨a,ha,ha'⟩ := hm
  rw [← hy',counted x ha'] at hl
  obtain ⟨U,hu,hU⟩ := exists_ne_zero_of_sum_ne_zero hl
  have hact := active_of_ne (s.size x bx hx y hy) ha' hU
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hu
  obtain ⟨good,close⟩ := packet_good hr hf bx hx ha hS
  exact noSystem s (fun g => g.regular) good (good.regular hact) close (by
    intro y hy
    linarith [step_bound x y, (mem_sig.mp (mem_filter.mp hy).1).1.1])

end
end Near508
