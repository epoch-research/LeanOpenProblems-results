import Submission.Proof.FiberPacketTemplate
import Submission.Proof.MesoPackFinite

/-! # Passing from mark density to a child with minimum degree
Restrict *both* the site set and the vertex types. Density alone cannot
control placements of irrelevant labels or of a detached sparse component.
The pruned template is chosen from the incidence maps, before any drawing. -/
namespace Audit104.FiberPacket.Template
noncomputable section
open Finset
open scoped Classical
variable {V : Role → Type} {E : Type} (T : Template V E)

def usedAt (S : Finset E) (r : Role) := S.image (T.vertex r)

def restrict (S : Finset E) : Template (fun r ↦ ↥(T.usedAt S r)) S where
  vertex r e := ⟨T.vertex r e.val,mem_image_of_mem _ e.property⟩
  pair a b ne := fun _ _ eq ↦ Subtype.ext (T.pair a b ne (congrArg (fun u ↦ (u.1.val,u.2.val)) eq))

/-- Forget all entries outside the used labels. -/
def restrictFrame (S : Finset E) (w : Frame V E) : Frame (fun r ↦ ↥(T.usedAt S r)) S :=
  Sum.elim (fun u ↦ pin w u.1 u.2.val) (fun e ↦ site w e.val)

theorem restrict_proper (S : Finset E) {w : Frame V E} (ok : T.Proper w) :
    (T.restrict S).Proper (T.restrictFrame S w) :=
  ⟨fun r _ _ eq ↦ Subtype.ext (ok.pins r eq),fun _ _ eq ↦ Subtype.ext (ok.sites eq),
    fun e ↦ ok.distinct e.val,fun e ↦ ok.unit e.val⟩

theorem restrict_width [∀ r, Fintype (V r)] (S : Finset E) {n : ℕ} (width : Width (V := V) n) :
    Width (V := fun r ↦ ↥(T.usedAt S r)) n := fun r ↦ by
  rw [Fintype.card_coe]; exact (card_le_univ _).trans (width r)

theorem restrict_degree (S : Finset E) (r : Role) (v : T.usedAt S r) :
    ((T.restrict S).star univ r v).card = (T.star S r v.val).card := by
  let U := (T.restrict S).star univ r v
  have eq : U.image Subtype.val = T.star S r v.val := by
    ext e; constructor
    · intro h; obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      simp only [U,star,mem_filter,mem_univ,true_and] at hu
      exact mem_filter.mpr ⟨u.property,congrArg Subtype.val hu⟩
    · intro h; obtain ⟨hs,eq⟩ := mem_filter.mp h
      refine mem_image.mpr ⟨⟨e,hs⟩,?_,rfl⟩
      simp only [U,star,mem_filter,mem_univ,true_and]; exact Subtype.ext eq
  rw [← eq,card_image_of_injective _ Subtype.val_injective]

private def keys (e : E) : Finset (Sigma V) := univ.image fun r ↦ ⟨r,T.vertex r e⟩

private theorem mem_keys (e : E) (r : Role) (v : V r) : Sigma.mk r v ∈ T.keys e ↔ T.vertex r e = v := by
  constructor
  · intro h; obtain ⟨t,_,ht⟩ := mem_image.mp h
    obtain rfl : t = r := congrArg Sigma.fst ht
    exact eq_of_heq (Sigma.mk.inj ht).2
  · rintro rfl; exact mem_image_of_mem _ (mem_univ r)

/-- A `b*t²` mark hypothesis at width `B*t` suffices on a deterministically
choosable restriction: lose at most half the marks and gain minimum degree
`(b/(6B))*t` on every remaining label of every role. -/
theorem dense_core [∀ r, Fintype (V r)] [Fintype E] {t B : ℕ} (hB : 0 < B)
    {b : ℝ} (hb : 0 ≤ b) (width : Width (V := V) (B*t)) (mass : b*(t:ℝ)^2 ≤ Fintype.card E) :
    ∃ S : Finset E, (b/2)*(t:ℝ)^2 ≤ S.card ∧
      ∀ r (v : T.usedAt S r), (b/(6*B))*t ≤ (((T.restrict S).star univ r v).card : ℝ) := by
  let q : ℝ := b/(6*B)*t
  have hq : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨S,_,cost,deg⟩ := MesoPack.prune T.keys univ q hq
  have sz : Fintype.card (Sigma V) ≤ 3*(B*t) := by
    rw [Fintype.card_sigma,Fin.sum_univ_three]; have := width 0; have := width 1; have := width 2; omega
  have sz' : ((MesoPack.used T.keys univ).card : ℝ) ≤ 3*(B:ℝ)*t := by
    have le := (card_le_univ (MesoPack.used T.keys univ)).trans sz
    simpa [Nat.cast_mul,mul_assoc] using (Nat.cast_le (α := ℝ)).mpr le
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have pay : q*(3*B*t) = (b/2)*(t:ℝ)^2 := by dsimp only [q]; field_simp; ring
  rw [card_univ] at cost
  refine ⟨S,by linarith only [mass,cost,mul_le_mul_of_nonneg_left sz' hq,pay],?_⟩
  intro r v; rw [restrict_degree]
  have hv : Sigma.mk r v.val ∈ MesoPack.used T.keys S := by
    obtain ⟨e,he,eq⟩ := mem_image.mp v.property
    simp only [MesoPack.used,mem_biUnion]; exact ⟨e,he,(T.mem_keys ..).mpr eq⟩
  simpa only [MesoPack.degree,mem_keys,star] using deg _ hv

end
end Audit104.FiberPacket.Template
