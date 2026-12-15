import Submission.Cu.Shapes
import Submission.Cu.Sumset
import Submission.Cu.WebRatio

/-! Extract three labels from a web and apply the sumset obstruction. -/
noncomputable section
namespace Erdos104.Cu
namespace Web

variable {K : Type} [Field K] {k A B C : Subfield K} {p a b c u v w : Pt K}

theorem distinct (h : deltaN p a b ≠ 0) : a ≠ b := by
  rintro rfl
  apply h
  unfold deltaN
  ring

theorem next_ne (cell : Cell p a b c) (t : balance p a b c u v w) (hn : vel p a u ≠ 0) :
    vel p b v ≠ 0 := by
  intro e
  exact mul_ne_zero cell.bc hn (t.1.trans (by rw [e, mul_zero]))

/-- The three determinants give the linear relation among the normals. -/
theorem weight_sum (cell : Cell p a b c) (t : balance p a b c u v w) :
    wt p a u + wt p b v + wt p c w = 0 := by
  have coord (x y z : K)
      (e : deltaN p b c * x + deltaN p c a * y + deltaN p a b * z = 0) :
      x / vel p a u + y / vel p b v + z / vel p c w = 0 := by
    rw [← mul_div_mul_left x _ cell.bc, ← mul_div_mul_left y _ cell.ca,
      ← mul_div_mul_left z _ cell.ab, t.1, ← t.2, ← add_div, ← add_div, e, zero_div]
  exact Prod.ext (coord (p.2-a.2) (p.2-b.2) (p.2-c.2) (by unfold deltaN; ring))
    (coord (p.1-a.1) (p.1-b.1) (p.1-c.1) (by unfold deltaN; ring))

variable [CharZero K]

/-- If the normal velocity is determined by the vertex, then the individual
velocity coordinates are algebraic over the center. First pin the vertex; the
commutator then separates the two velocity coordinates. -/
theorem velocity_dep (hi : onC a p) (ha : Arc k a) (hp : ¬ Alg A p.1) (hk : k ≤ A)
    (ma : contained a A) (mu : contained u A) (h : Over k p (vel p a u)) :
    Alg (Adj k {a.1}) u.1 ∧ Alg (Adj k {a.1}) u.2 := by
  obtain ⟨F,hf,fp⟩ := unitDer hp
  have hl : Adj k {a.1} ≤ A :=
    Subfield.closure_le.mpr (Set.union_subset hk (Set.singleton_subset_iff.mpr ma.1))
  have tang (D : Dr K) (hd : kill (Adj k {a.1}) D) : D u.1 + slope p a * D u.2 = 0 := by
    obtain ⟨E,he,e,ep⟩ := pin hl hf fp hd
    have ea : E a.1 = 0 := he _ (Orbit.mem_s rfl)
    have eb := (alg_iff_der _ _).mp ha.dep E he
    have eq := fixed_snd hi ep ea eb
    have ev := h E (fun z hz ↦ he z (Orbit.mem_k hz)) ep eq
    have ds : E (slope p a) = 0 := by
      rw [slope, sq, E.leibniz, map_sub, ep, ea, sub_zero, smul_zero, add_zero]
    simpa only [E.leibniz, map_add, map_sub, ep, ea, ev, ds, sub_zero, smul_zero, add_zero,
      e _ mu.1, e _ mu.2, smul_eq_mul, mul_zero] using (congrArg E (normal hi u)).symm
  have hs := moves_slope hi (hf _ ma.1) (fp.trans_ne one_ne_zero)
  have d := flat tang (fun z hz ↦ hf z (hl hz)) (hf _ mu.1) (hf _ mu.2) hs
  exact ⟨(alg_iff_der _ _).mpr fun D hd ↦ (d D hd).1, (alg_iff_der _ _).mpr fun D hd ↦ (d D hd).2⟩

variable [IsAlgClosed K] [Uncountable K] [IsAlgClosed k] [Countable k]

theorem delta_over (hp : plane k p) (ha : Arc k a) (hb : Arc k b)
    (hi : onC a p) (hj : onC b p) : Over k p (deltaN p a b) := by
  obtain ⟨a₁,a₂,-⟩ := sheet_info hp ha hi
  obtain ⟨b₁,b₂,-⟩ := sheet_info hp hb hj
  intro D hd dp dq
  have he : kill (Adj k {p.1,p.2}) D := Orbit.kills hd (by simp [dp,dq])
  have d {z : K} (hz : Alg (Adj k {p.1,p.2}) z) := (alg_iff_der _ _).mp hz D he
  simp only [deltaN, map_sub, D.leibniz, dp, dq, d a₁, d a₂, d b₁, d b₂,
    sub_zero, smul_zero, add_zero]

/-- Balance puts each normal velocity over both center fields (with the vertex
adjoined), so it descends to the vertex. -/
theorem eligible (hp : plane k p) (cell : Cell p a b c) (W : Web k A B C p a b c)
    (ha : Arc k a) (hb : Arc k b) (hc : Arc k c) (fa : ¬ Alg A p.1)
    (mu : contained u A) (mv : contained v B) (t : balance p a b c u v w) :
    Alg (Adj k {a.1}) u.1 ∧ Alg (Adj k {a.1}) u.2 := by
  apply velocity_dep cell.ia ha fa W.ab.1 W.ma mu
  apply common cell W (local_vel W.ma mu)
  intro D hd dp dq
  have he : kill k D := fun z hz ↦ hd z (W.ab.2.1 hz)
  have bc := delta_over hp hb hc cell.ib cell.ic D he dp dq
  have ca := delta_over hp hc ha cell.ic cell.ia D he dp dq
  have e := congrArg D t.1
  simp only [D.leibniz, bc, ca, local_vel W.mb mv D hd dp dq, add_zero,
    smul_eq_mul, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left cell.bc

end Web

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]

open Web in
theorem no_web {k A B C : Subfield K} [IsAlgClosed k] [Countable k]
    {p a b c : Pt K} (cell : Cell p a b c) (pr : generic k p)
    (sa : ∃ e : K ≃+* K, Preserves e k ∧ swaps e a)
    (sb : ∃ e : K ≃+* K, Preserves e k ∧ swaps e b)
    (sc : ∃ e : K ≃+* K, Preserves e k ∧ swaps e c)
    (hA : Web k A B C p a b c) (hB : Web k B C A p b c a) (hC : Web k C A B p c a b) : False := by
  have cellB := rotate cell
  have cellC := rotate cellB
  have fa := free cell pr hA
  have fb := free cellB pr hB
  have fc := free cellC pr hC
  have hp := vertex_plane cell pr hA fa fb
  have ha : Arc k a := ⟨hA.ga.1, hA.ga.2, center_dep cell hA fa, sa⟩
  have hb : Arc k b := ⟨hB.ga.1, hB.ga.2, center_dep cellB hB fb, sb⟩
  have hc : Arc k c := ⟨hC.ga.1, hC.ga.2, center_dep cellC hC fc, sc⟩
  obtain ⟨u,v,w,mu,mv,mw,t,ne⟩ := variation hA
  have nu := vel_ne cell.ia fa hA.ma mu ne
  have nv := next_ne cell t nu
  have nw := next_ne cellB (cycle t) nv
  obtain ⟨u₁,u₂⟩ := eligible hp cell hA ha hb hc fa mu mv t
  obtain ⟨v₁,v₂⟩ := eligible hp cellB hB hb hc ha fb mv mw (cycle t)
  obtain ⟨w₁,w₂⟩ := eligible hp cellC hC hc ha hb fc mw mu (cycle (cycle t))
  exact no_label hp ⟨a,u,ha,cell.ia,u₁,u₂,nu⟩ ⟨b,v,hb,cell.ib,v₁,v₂,nv⟩
    ⟨c,w,hc,cell.ic,w₁,w₂,nw⟩ (distinct cell.ab) (distinct cell.bc) (distinct cell.ca).symm
    (weight_sum cell t)

end Erdos104.Cu
