import Submission.HN.HNTemp.PacketJoint7
import Submission.HN.HNTemp.PacketTests7
import Submission.HN.HNTemp.PacketCenter7

/-! # All metric and selection fields of the normalized endpoint packet
The domain in `packet_of_end` is definitionally `inFrame b (oppositeSums U V)`.
The geometric and sign assumptions are about the actual `Circle` supports, not their
values on exceptional individual vertices.  No lower bound on gap widths is used. -/
namespace Erdos508.Contact
open Set Filter
open scoped Topology
noncomputable section

abbrev step60 : Circle := Circle.exp (Real.pi/3)
abbrev Framed (b : Circle) (U V : Set Circle) : Set ℂ :=
  (fun z : ℂ => (b : ℂ)*z) ⁻¹' {z | ∃ u∈U, ∃ v∈V, u ≠ v ∧ (u:ℂ) ≠ -(v:ℂ) ∧ (u:ℂ)+v=z}

theorem tilt_eq_h : (HN15.tilt : ℂ) = h := by
  rw [HN15.coe_tilt]
  apply Complex.ext <;> norm_num [h, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]

private theorem tilt_ne {z : Circle} : HN15.tilt*z ≠ z ∧ HN15.tilt*z ≠ -z := by
  have hh₁ : HN15.tilt ≠ 1 := by
    intro h₁; have hx := congrArg (fun a : Circle => (a:ℂ).re) h₁
    norm_num [tilt_eq_h,h] at hx
  have hh₂ : HN15.tilt ≠ -1 := by
    intro h₂; have hx := congrArg (fun a : Circle => (a:ℂ).re) h₂
    norm_num [tilt_eq_h,h] at hx
  constructor
  · intro he; apply hh₁; apply mul_right_cancel (b := z); simpa only [one_mul] using he
  · intro he; apply hh₂; apply mul_right_cancel (b := z); simpa only [neg_one_mul] using he

private theorem same_tip_mem {U V : Set Circle} (neg : ∀ z : Circle, z∈U ↔ -z∈V)
    {b x : Circle} (same : (b*x ∈ U ∧ HN15.tilt * (b*x) ∈ U) ∨
      (b*x ∈ V ∧ HN15.tilt * (b*x) ∈ V)) :
    (1-h)*(x:ℂ) ∈ Framed b U V := by
  let u := b*x
  let v := HN15.tilt*u
  have hD : (b:ℂ)*((1-h)*(x:ℂ)) = (u:ℂ)-(v:ℂ) := by
    simp only [u,v,Circle.coe_mul,tilt_eq_h]; ring
  rw [Framed, mem_preimage, hD]
  have hne : u ≠ -v := fun e => tilt_ne.2 (show v = -u by rw [e,neg_neg])
  have hne' : (u:ℂ) ≠ -((-v:Circle):ℂ) := by
    rw [Circle.coe_neg,neg_neg]; intro he; exact tilt_ne.1 ((Circle.ext he).symm)
  rcases same with hs|hs
  · exact ⟨u,hs.1,-v,(neg _).mp hs.2,hne,hne',by simp [sub_eq_add_neg]⟩
  · refine ⟨-v, ?_, u, hs.1, Ne.symm hne, ?_, ?_⟩
    · exact (neg (-v)).mpr (by simpa only [neg_neg] using hs.2)
    · simp only [Circle.coe_neg]; exact fun he => (tilt_ne (z := u)).1 (Circle.ext (neg_inj.mp he))
    · simp [sub_eq_add_neg, add_comm]

private theorem hi_same {U : Set Circle} {b : Circle} (hU : IsOpen U)
    (hb : b ∈ closure U) (hu : b ∉ U) (hh : HN15.tilt*b ∈ U) :
    ∃ᶠ θ : ℝ in 𝓝[≠] 0, b * Circle.exp θ ∈ U ∧ HN15.tilt * (b*Circle.exp θ) ∈ U := by
  let f := fun θ : ℝ => b*Circle.exp θ
  have hc : Continuous f := continuous_const.mul Circle.exp.continuous
  have ho : IsOpenMap f := (isOpenMap_mul_left b).comp isLocalHomeomorph_circleExp.isOpenMap
  have hb' : (0 : ℝ) ∈ closure (f ⁻¹' U) := by
    rw [← ho.preimage_closure_eq_closure_preimage hc]; simpa [f] using hb
  have hnow : ∀ᶠ θ : ℝ in 𝓝 0, HN15.tilt * f θ ∈ U :=
    (continuous_const.mul hc).continuousAt.eventually (hU.mem_nhds (by simpa [f] using hh))
  rw [frequently_nhdsWithin_iff]
  refine ((mem_closure_iff_frequently.mp hb').and_eventually hnow).mono ?_
  rintro θ ⟨ht,hht⟩
  exact ⟨⟨ht,hht⟩,fun e => hu (by simpa [f, show θ=0 from e] using ht)⟩

private theorem even_in {U V : Set Circle} (hUV : ∀ z, step60*z ∈ U ↔ z ∈ V)
    (hVU : ∀ z, step60*z ∈ V ↔ z ∈ U) (j : ℕ) (z : Circle) :
    step60^(2*j)*z ∈ U ↔ z ∈ U := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, pow_two]
    simpa only [mul_assoc, mul_left_comm (step60^(2*j)) step60] using
      (hUV (step60*(step60^(2*j)*z))).trans ((hVU (step60^(2*j)*z)).trans ih)

/-- For a nontransporting contact point, any sufficiently small punctured window
contains an angle whose three tips are simultaneously inside the normalized domain. -/
theorem frequently_tips {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ z, step60*z ∈ U ↔ z ∈ V) (hVU : ∀z, step60*z ∈ V ↔ z ∈ U)
    (neg : ∀z : Circle, z∈U ↔ -z∈V) (b : Circle) (hb : b∈closure U ∩ closure V)
    (hgap : b∉U ∪ V) (hh : HN15.tilt*b ∈ U ∪ V) :
    ∃ᶠ θ : ℝ in 𝓝[≠] 0, ∀ j : Fin 3, T j.val θ ∈ Framed b U V := by
  have H : ∃ᶠ θ : ℝ in 𝓝[≠] 0, (b*Circle.exp θ ∈ U ∧ HN15.tilt*(b*Circle.exp θ) ∈ U) ∨
        (b*Circle.exp θ ∈ V ∧ HN15.tilt*(b*Circle.exp θ) ∈ V) := by
    rcases hh with hu|hv
    · exact (hi_same hU hb.1 (fun hu' => hgap (Or.inl hu')) hu).mono fun _ h => Or.inl h
    · exact (hi_same hV hb.2 (fun hv' => hgap (Or.inr hv')) hv).mono fun _ h => Or.inr h
  apply H.mono
  intro θ hs j
  let r := step60^(2*j.val)
  let x := r*Circle.exp θ
  have hcoe : (x:ℂ) = R^(2*j.val)*E θ := by
    simp only [x,r,step60,Circle.coe_mul,Circle.coe_pow,Circle.coe_exp,R_eq_cis,E_eq_cis,HNRibbon.cis]
  have he : T j.val θ = (1-h)*(x:ℂ) := by rw [hcoe,T]; ring
  rw [he]
  have hbx : b*x = r*(b*Circle.exp θ) := by dsimp [x]; ac_rfl
  have htb : HN15.tilt*(b*x) = r * (HN15.tilt*(b*Circle.exp θ)) := by rw [hbx]; ac_rfl
  apply same_tip_mem neg
  rw [htb,hbx]
  rcases hs with ⟨a,c⟩|⟨a,c⟩
  · exact .inl ⟨(even_in hUV hVU _ _).mpr a,(even_in hUV hVU _ _).mpr c⟩
  · exact .inr ⟨(even_in hVU hUV _ _).mpr a,(even_in hVU hUV _ _).mpr c⟩

/-- Strict endpoint packet from a single nontransporting angular contact. -/
theorem packet_of_end {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V) (hd : Dense (U∪V))
    (hUV : ∀ z, step60*z ∈ U ↔ z ∈ V) (hVU : ∀z, step60*z ∈ V ↔ z ∈ U)
    (neg : ∀z : Circle, z∈U ↔ -z∈V) (b : Circle) (hb : b∈closure U ∩ closure V)
    (hgap : b∉U ∪ V) (hh : HN15.tilt*b ∈ U ∪ V) {L : ℝ} (hL : 0<L)
    {s cut : ℕ→ℝ} (sc : Scales s cut) : Nonempty (StrictPacket (Framed b U V) L s cut) := by
  obtain ⟨θ,hmem,hx⟩ := ((frequently_tips hU hV hUV hVU neg b hb hgap hh).and_eventually
    (packet_tip_cross hL sc)).exists
  exact ⟨⟨packet_oo hL sc, packet_oi hL sc, packet_center_oppositeSums hL sc b hU hV hd neg,
    fun j => T j.val θ, hmem, packet_tips_unit θ, hx⟩⟩

/-- Final normalized endgame at an endpoint; `rotO/I` path inputs obtained from the
ribbon-chart proof. All choice of near-origin witnesses, terminal tips and contact angles
in this step is internal to the proof. -/
theorem transport_of_arcs {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V) (hd : Dense (U∪V))
    (hUV : ∀ z, step60*z ∈ U ↔ z ∈ V) (hVU : ∀z, step60*z ∈ V ↔ z ∈ U)
    (neg : ∀z : Circle, z∈U ↔ -z∈V) (b : Circle) (hb : b∈closure U ∩ closure V)
    (hgap : b∉U ∪ V) {L : ℝ} (hL : 0<L) {s cut : ℕ→ℝ} (sc : Scales s cut)
    (outer : ∀ n k, HNRibbon.ArcsNear (HNRibbon.TriLocus (Framed b U V)) (-L) (cut n) (rotO s n k))
    (inner : ∀ n k, HNRibbon.ArcsNear (HNRibbon.TriLocus (Framed b U V)) (-L) (cut n) (rotI s n k))
    {c : ℂ→Fin 3} (hE : IsOpen (Framed b U V)) (hc : HN15.UnitProperOn c (Framed b U V))
    (hcov : HNRibbon.TriLocus (Framed b U V) ⊆ ⋃ i, HN15.hueOpen c (Framed b U V) i) :
    HN15.tilt*b ∉ U ∪ V := by
  intro hh
  obtain ⟨Z⟩ := packet_of_end hU hV hd hUV hVU neg b hb hgap hh hL sc
  exact Z.false_of_cover outer inner hE hc hcov

end
end Erdos508.Contact
#print axioms Erdos508.Contact.transport_of_arcs
