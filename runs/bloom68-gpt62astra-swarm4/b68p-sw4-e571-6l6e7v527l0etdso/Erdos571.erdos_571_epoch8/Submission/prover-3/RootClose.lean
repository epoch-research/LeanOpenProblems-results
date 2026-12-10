import Submission.ConeCard
import Submission.ConeColors
import Submission.ConePower
import Submission.ExponentDescent
import Submission.RootBase

/-!
Iterating the apex subdivision gives a rooted template with the required ratio
for every rational exponent. We need an upper estimate on every fixed finite
power; for the lower estimate we then choose one sufficiently large power.
-/

open Filter Asymptotics Fintype SimpleGraph Erdos571.Lower

namespace Erdos571.Apex

/-- The upper estimate for one application of the subdivision-and-apex operation. -/
def ConeUpper : Prop := ∀ {V : Type} [Fintype V] (S : Skel V), S.G.Connected →
    ∀ (m : ℕ) (β : ℝ), 0 ≤ β → β < 1 → Upper S.G (1+β) →
      Upper (S.cone m) (1+1/((m:ℝ)+2-β))

private def attachedEquiv (R U : Type) : {x : R ⊕ U // x.isRight} ≃ U where
  toFun x := x.val.getRight x.property
  invFun u := ⟨.inr u, rfl⟩
  left_inv := by rintro ⟨(r|u),h⟩ <;> simp_all
  right_inv _ := rfl

noncomputable def RootFamily.next {u e : ℕ} (T : RootFamily u e) (hU : ConeUpper) (m : ℕ) :
    RootFamily (u+m*e) (u+(m+1)*e) := by
  classical
  let attach : T.R ⊕ T.U → Prop := fun x => x.isRight
  let S' : Skel (NewR T.R ⊕ NewU T.S m) := {
    G := T.S.nextGraph m
    side := T.S.coneSide m ∘ T.S.relabel m
    proper := T.S.coneSide_proper m attach }
  let eqG : S'.G ≃g T.S.coneOn m attach := Iso.comap _ _
  have att (b : Bool) : ∃ x, attach x ∧ T.S.side x = b := by
    obtain ⟨x,hx⟩ := T.both b
    exact ⟨.inr x, rfl, hx⟩
  have unroots : Nat.card (NewU T.S m) = u+m*e := by
    rw [NewU, Nat.card_sum, Nat.card_prod, Nat.card_fin, T.cardU, T.S.card_edge, T.cardE,
      Nat.mul_comm]
  have edges : Nat.card S'.G.edgeSet = u+(m+1)*e := by
    rw [Nat.card_congr eqG.mapEdgeSet, T.S.card_coneOn_edgeSet, T.S.card_edge, T.cardE]
    exact congrArg (· + (m+1)*e) ((Nat.card_congr (attachedEquiv T.R T.U)).trans T.cardU)
  refine {
    R := NewR T.R
    U := NewU T.S m
    S := S'
    rootIndep := T.S.nextGraph_root_independent m T.rootIndep
    conn := eqG.connected_iff.mpr (T.S.coneOn_connected _ _ T.conn att)
    both := ?_
    cardU := unroots
    cardE := edges
    pos := T.pos.trans_le (Nat.le_add_right ..)
    le := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ m)) _
    upper := ?_ }
  · intro b
    rcases T.S.exists_nonroot_coneSide m attach T.conn att b with ⟨x,hx,hb⟩ | ⟨d,i,hi⟩
    · obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hx
      exact ⟨.inl v, hb⟩
    · exact ⟨.inr (d,i), hi⟩
  · intro p
    have hu : 0 < (u : ℝ) := by exact_mod_cast T.pos
    have he : 0 < (e : ℝ) := by exact_mod_cast T.pos.trans_le T.le
    have hue : (u : ℝ) ≤ e := by exact_mod_cast T.le
    let β := 1 - (u:ℝ)/e
    have hb₀ : 0 ≤ β := sub_nonneg.mpr ((div_le_one he).mpr hue)
    have hb₁ : β < 1 := sub_lt_self _ (div_pos hu he)
    have hab : 1+β = 2 - (u:ℝ)/e := by dsimp [β]; ring
    have hOld : Upper (T.S.powerSkel (Prefix p)).G (1+β) := hab ▸ T.upper p
    have hcone := hU (T.S.powerSkel (Prefix p)) (T.S.powerSkel_connected _ T.conn) m β hb₀ hb₁ hOld
    have frac : 2 - ((u+m*e:ℕ):ℝ) / (u+(m+1)*e:ℕ) = 1 + 1/((m:ℝ)+2-β) := by
      push_cast
      have hden : 0 < (u:ℝ) + ((m:ℝ)+1)*e := by positivity
      have hden' : 0 < (m:ℝ)+2-β := by
        have : 0 ≤ (m:ℝ) := by positivity
        linarith
      field_simp [hden.ne',hden'.ne',he.ne']
      dsimp only [β]
      field_simp
      ring
    rw [frac]
    refine (isBigO_of_le atTop fun n => ?_).trans hcone
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (T.S.power_nextGraph_le_cone m (Prefix p) T.rootIndep).extremalNumber_le (n:=n)

/-- Close the construction and reindex one suitable finite power by `Fin q`. -/
theorem rational_of_coneUpper (hU : ConeUpper) (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      (fun n : ℕ => (extremalNumber n G : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  classical
  obtain ⟨s, hs,hb⟩ := rootFamily_base
  obtain ⟨u,e,hu,hue,⟨T⟩,hα⟩ := exponent_descent (fun u e => Nonempty (RootFamily u e)) hs hb
    (fun _ _ m h => h.map (fun T => T.next hU m)) α h₁ h₂
  letI : Nonempty T.U := (Nat.card_pos_iff.mp (T.cardU.symm ▸ hu : 0 < Nat.card T.U)).1
  obtain ⟨p,hp⟩ := rooted_lower T.S.G T.rootIndep (a:=u) (b:=e) hue (hu.trans_le hue)
    (by rw [← Nat.card_eq_fintype_card, T.cardU, T.cardE])
  let H := power T.S.G (Prefix p)
  have h : (fun n : ℕ => (extremalNumber n H : ℝ)) =Θ[atTop] (fun n : ℕ => (n:ℝ)^(α:ℝ)) :=
    hα ▸ ⟨T.upper p, hp⟩
  let f := Fintype.equivFin (PowerV T.R T.U (Prefix p))
  refine ⟨_, H.map f, (power_bipartite T.S.bipartite _).map f.toEmbedding, ?_⟩
  simpa only [← extremalNumber_congr_right (Iso.map f H)] using h

end Erdos571.Apex
