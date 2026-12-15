import Submission.H.Axis

noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

/-- On the support of the tent only the charges inside the patch are needed. -/
private lemma weighted_row (w : View a) (v : V) (f b c : Pair → ℝ) (x : ℝ)
    {r ε L H : ℝ} (hr : 0 < r) (he : 0 < ε) (hL : 0 < L)
    (hc : ∀ p ∈ w.P, 1 ≤ c p)
    (hb : ∀ p ∈ w.P, |b p| ≤ L ∧ f p ≤ b p - b (w.page.rows.step p) + ε * c p)
    (hs : ∀ p ∈ row w.P v, tent x r (w.X p) ≠ 0 → p ∈ w.patch H) :
    ∑ p ∈ row w.P v, tent x r (w.X p) * f p ≤
      ε*r * (∑ p ∈ row (w.patch H) v, c p) + 4*r*L := by
  let X := fun y : ℝ => w.r⁻¹ * (y - (w.page.n.p w.e).1)
  have hx : Monotone X := fun _ _ h =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (inv_pos.mpr w.pos).le
  have hsub : row (w.patch H) v ⊆ row w.P v := by
    intro p hp
    obtain ⟨hp,hv⟩ := mem_row.mp hp
    exact mem_row.mpr ⟨(View.mem_patch.mp hp).1,hv⟩
  calc
    _ ≤ ∑ p ∈ row w.P v, tent x r (w.X p) * (ε*c p + b p - b (w.page.rows.step p)) := by
      refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)
      rw [add_sub_assoc, add_comm]
      exact (hb p (mem_row.mp hp).1).2
    _ ≤ (∑ p ∈ row w.P v, tent x r (w.X p) * (ε*c p)) + 4*r*L :=
      row_estimate w.page.rows v (fun p => ε*c p) b X hx x hr hL (fun p hp => (hb p hp).1)
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      rw [← Finset.sum_subset hsub, Finset.mul_sum]
      · refine Finset.sum_le_sum fun p hp => ?_
        have hcp := zero_le_one.trans (hc p (mem_row.mp (hsub hp)).1)
        rw [← mul_assoc, mul_comm ε r]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (max_le hr.le (sub_le_self _ (abs_nonneg _))) he.le) hcp
      · intro p hp hn
        have hz : tent x r (w.X p) = 0 := by_contra fun h => hn (mem_row.mpr ⟨hs p hp h,(mem_row.mp hp).2⟩)
        rw [hz, zero_mul]

theorem cap_le {f : Pay} (hf : Bounded Y.s f) (hc : Capped Y.s C f) (l : Line z) (x r : ℝ) (hr : 0 < r) :
    massL z (ray l x r f) ≤ 0 := by
  obtain ⟨H,hs⟩ := ray_support l x r
  let D := limU z.time (fun i => z.expense H i (l.seq i))
  have ho : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz : Tendsto (fun ε : ℝ => ε*r*D) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (ho.mul_const r).mul_const D
  refine ge_of_tendsto hz ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨L,hL,hb⟩ := hc ε he
  have hlim := ((l.paid H).tend.const_mul (ε*r)).add
    ((tendsto_const_nhds (x := 4*r*L)).div_atTop Y.t.big)
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto (ray_loc l x r hf).tend hlim ?_
  filter_upwards [l.mem,hs,z.charge,Y.t.inherit.eventually hb] with i hl hi hci hbi
  obtain ⟨b,hb'⟩ := hbi
  have h := weighted_row (z.atI i) (l.seq i) (f (parent i)) b (C (parent i)) x hr he hL
    hci hb' (H := H) (fun p hp hn => (hi p hp hn).1)
  unfold tot Lens.expense
  rw [ray_sum l x r f i hl, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

private lemma ray_le {f g : Pay} (hf : Bounded Y.s f) (hg : Bounded Y.s g)
    (hc : Capped Y.s C (f-g)) (l : Line z) (x r : ℝ) (hr : 0 < r) :
    massL z (ray l x r f) ≤ massL z (ray l x r g) := by
  have hb : Bounded Y.s (f-g) := by
    obtain ⟨B,hB,hf'⟩ := hf
    obtain ⟨D,hD,hg'⟩ := hg
    refine ⟨B+D,add_pos hB hD,?_⟩
    filter_upwards [hf',hg'] with i hi hj p hp
    exact (abs_sub _ _).trans (add_le_add (hi p hp) (hj p hp))
  have he : ray l x r f = ray l x r (f-g) + ray l x r g := by
    funext i t
    simp only [ray,Pi.add_apply,Pi.sub_apply]
    split <;> ring
  rw [he, massL_add (ray_loc l x r hb) (ray_loc l x r hg)]
  exact add_le_of_nonpos_left (cap_le hb hc l x r hr)

private lemma ray_cone {f : Pay} (hf : Bounded Y.s f) (l : Line z) (d : Line z → ℝ)
    (hd : ∀ t : Line z, l.role ≠ t.role →
      Tendsto (fun i => f (parent i) (l.pair t i)) z.U (𝓝 (d t))) (x r : ℝ) :
    Z.Sum (Z.cone l x r d) (massL z (ray l x r f)) := by
  refine ⟨ray l x r f,ray_loc l x r hf,fun t => ?_,rfl⟩
  rw [ray_val l t x r hf, Z.cone]
  split_ifs with h
  · rfl
  · exact congrArg _ (hd t h).limUnder_eq

private lemma ray_const {f : Pay} (hf : Bounded Y.s f) (l : Line z) (p : ℝ)
    (hp : ∀ t : Line z, l.role ≠ t.role →
      Tendsto (fun i => f (parent i) (l.pair t i)) z.U (𝓝 p)) (x r : ℝ) (hr : 0 < r) :
    massL z (ray l x r f) = l.θ x r * p := by
  have hm := (l.fund x r hr).mul p
  rw [mul_one, mul_comm p (l.θ x r)] at hm
  refine (ray_cone hf l (fun _ => p) hp x r).eq hm ?_
  intro t
  unfold Z.cone
  split <;> ring

theorem link {l : Line z} {f g : Pay} (h : Predict Y.s C f g) (d : Line z → ℝ)
    (hd : ∀ t : Line z, l.role ≠ t.role →
      Tendsto (fun i => f (parent i) (l.pair t i)) z.U (𝓝 (d t))) : Rate l d (mean l g) := by
  intro x r hr
  have he : massL z (ray l x r f) = massL z (ray l x r g) :=
    le_antisymm (ray_le h.b h.pred h.err.1 l x r hr)
      (ray_le h.pred h.b (by simpa only [neg_sub] using h.err.2) l x r hr)
  rw [← ray_const h.pred l (mean l g) (fun _ ht => (Line.probe ht).near h.pred h.steady) x r hr, ← he]
  exact ray_cone h.b l d hd x r

theorem hit {l : Line z} (hl : l.Active) (x r : ℝ) (hr : 0 < r) :
    τ * l.θ x r ≤ massL z (ray l x r Y.w) := by
  let f : Pay := fun i p => τ * Y.z i p
  have hf : Bounded Y.s f := by
    refine ⟨|τ| + 1,by positivity,Eventually.of_forall fun i p _ => ?_⟩
    unfold f Pulse.z flag
    split <;> simp
    positivity
  have hw : Bounded Y.s Y.w := by
    refine ⟨1,one_pos,Eventually.of_forall fun i p _ => ?_⟩
    unfold Pulse.w flag
    split <;> simp
  have he := ray_const hf l τ (fun _ ht => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Line.probe ht).active.mpr hl] with i hi
    simp [f,Pulse.z,flag,hi]) x r hr
  rw [mul_comm, ← he]
  exact ray_le hf hw z.bank.freq l x r hr

end Erdos104.H
