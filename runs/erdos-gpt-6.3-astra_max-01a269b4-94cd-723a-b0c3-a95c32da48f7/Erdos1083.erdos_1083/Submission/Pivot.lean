import Submission.PivotChoose
/-! # Bounded block pivots of the Gram matrix -/
noncomputable section
namespace Erdos1083
open Module
variable {I K J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype J] [Fintype I]
    {F : Subfield K} {B : LinearMap.BilinForm K (I → K)} {W : Plane I K} {z : I → K}

namespace Pivot

/-- Keep the original `z` fixed. The weighted sum of the current vectors
only needs to agree with `z` on pairing with the remaining space. -/
structure State (F : Subfield K) (B : LinearMap.BilinForm K (I → K)) (z : I → K)
    (W : Plane I K) (u : J → I → K) (c : J → K) : Prop where
  defW : DefOver F W
  nd : W ⊓ ann B W = ⊥
  ov : ∀ j, Over F (u j)
  mem : ∀ j, u j ∈ W
  pairing : ∀ y ∈ W, B z y = ∑ j, B (c j • u j) y

abbrev rest (B : LinearMap.BilinForm K (I → K)) (W : Plane I K) (e : I → K) :=
  W ⊓ LinearMap.ker (B e)

variable {u : J → I → K} {c : J → K} {e : I → K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Remove one signed line, without requiring any bounds on that line.
This allows two successive removals to be estimated as a single block. -/
lemma remove (hb : BOver F B) (hs : B.IsSymm) (d : State F B z W u c) (he : UnitIn F B W e) :
    finrank K W = finrank K (rest B W e) + 1 ∧
    ∃ v : J → I → K, State F B z (rest B W e) v c ∧
      (∀ i y, y ∈ rest B W e → B (c i • v i) y = B (c i • u i) y) ∧
      ∀ i j, B (c i • v i) (c j • v j) = B (c i • u i) (c j • u j) -
        B e e * (B (c i • u i) e * B (c j • u j) e) := by
  let p (x : I → K) := x - (B x e * B e e) • e
  have pm {x : I → K} (hx : x ∈ W) : p x ∈ rest B W e := by
    refine ⟨W.sub_mem hx (W.smul_mem _ he.mem), LinearMap.mem_ker.mpr ?_⟩
    dsimp only [p]
    rw [B.sub_right, B.smul_right, hs.eq e x]
    rcases he.sq with h | h <;> rw [h] <;> ring
  constructor
  · have hn : B e e ≠ 0 := by rcases he.sq with h | h <;> simp [h]
    have hn' : e ≠ 0 := fun h => hn (by simp [h])
    have hdis : Disjoint (rest B W e) (Submodule.span K {e}) :=
      (Submodule.disjoint_span_singleton' hn').mpr (fun h => hn h.2)
    have hsup : rest B W e ⊔ Submodule.span K {e} = W := by
      refine le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
        he.mem)) ?_
      intro x hx
      exact Submodule.mem_sup.mpr ⟨p x, pm hx, (B x e * B e e) • e,
        Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, sub_add_cancel ..⟩
    have h := (rest B W e).finrank_sup_add_finrank_inf_eq (Submodule.span K {e})
    rw [hsup, hdis.eq_bot, finrank_bot, add_zero, finrank_span_singleton hn'] at h
    exact h
  have hnd : rest B W e ⊓ ann B (rest B W e) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply (Submodule.eq_bot_iff _).mp d.nd
    refine ⟨hx.1.1, fun y hy => ?_⟩
    have h := (mem_ann.mp hx.2) _ (pm hy)
    have hx0 : B x e = 0 := (hs.eq x e).trans hx.1.2
    dsimp only [p] at h
    rwa [B.sub_right, B.smul_right, hx0, mul_zero, sub_zero] at h
  let v (i : J) := p (u i)
  have hsame (i : J) (y : I → K) (hy : y ∈ rest B W e) : B (c i • v i) y = B (c i • u i) y := by
    have hy0 : B e y = 0 := hy.2
    dsimp only [v, p]
    rw [B.smul_left, B.sub_left, B.smul_left, hy0, mul_zero, sub_zero, B.smul_left]
  have ho : DOver F (B e) := fun x hx => hb _ _ he.ov hx
  refine ⟨v, ⟨d.defW.inf ho.ker, hnd, ?_, fun i => pm (d.mem i), ?_⟩, hsame, ?_⟩
  · intro i t
    exact F.sub_mem (d.ov i t) (F.mul_mem (F.mul_mem (hb _ _ (d.ov i) he.ov)
      (hb _ _ he.ov he.ov)) (he.ov t))
  · intro y hy
    exact (d.pairing y hy.1).trans (Finset.sum_congr rfl fun i _ => (hsame i y hy).symm)
  · intro i j
    rw [hsame i _ ((rest B W e).smul_mem (c j) (pm (d.mem j)))]
    simp only [p, smul_sub, B.sub_right, B.smul_left, B.smul_right]
    ring

/-- Successively split off bounded contributions, rather than separately
bounding the coordinates inside an indefinite pair. -/
lemma decompose (hF : Euclid F) (hb : BOver F B) (hs : B.IsSymm)
    (d : State F B z W u c) (hpair : ∀ i j, StdBound (B (c i • u i) (c j • u j))) :
    Steps F B z W := by
  induction hn : finrank K W using Nat.strong_induction_on generalizing W u with
  | h n ih =>
    by_cases hbot : W = ⊥
    · rw [hbot]; exact Steps.nil
    rcases choose hF hb hs d.defW d.nd hbot d.ov d.mem hpair with
      ⟨e, he, hline⟩ | ⟨e, f, hef, hblock⟩
    · obtain ⟨hdim, v, dv, _, hg⟩ := remove hb hs d he
      have hz : StdBound (B z e) := by
        apply StdBound.of_sq
        rw [d.pairing e he.mem, sq, Finset.sum_mul_sum]
        exact StdBound.sum _ fun i _ => StdBound.sum _ fun j _ => hline i j
      have hq : StdBound (B e e) := by
        rcases he.sq with h | h
        · rw [h]; exact StdBound.one
        · rw [h]; exact StdBound.one.neg
      have hv (i j : J) : StdBound (B (c i • v i) (c j • v j)) := by
        rw [hg]
        exact (hpair i j).sub (hq.mul (hline i j))
      have hlt : finrank K (rest B W e) < n := by omega
      refine Steps.one inf_le_left hdim he.mem he.ov (fun _ h => h.2) he.sq hz ?_
      exact ih _ hlt dv hv rfl
    · have he : UnitIn F B W e := ⟨hef.em, hef.eo, Or.inl hef.ee⟩
      obtain ⟨hdim, v, dv, hsame, hg⟩ := remove hb hs d he
      have hf : UnitIn F B (rest B W e) f := ⟨⟨hef.fm, hef.ef⟩, hef.fo, Or.inr hef.ff⟩
      obtain ⟨hdim', w, dw, _, hg'⟩ := remove hb hs dv hf
      have hw (i j : J) : StdBound (B (c i • w i) (c j • w j)) := by
        rw [hg', hg, hsame i f hf.mem, hsame j f hf.mem, hef.ee, hef.ff,
          show ∀ a b t : K, a - 1 * b - -1 * t = a - (b-t) by intros; ring]
        exact (hpair i j).sub (hblock i j)
      have hz : StdBound ((B z e)^2 - (B z f)^2) := by
        rw [d.pairing e hef.em, d.pairing f hef.fm, sq, sq, Finset.sum_mul_sum,
          Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
        apply StdBound.sum
        intro i _
        rw [← Finset.sum_sub_distrib]
        exact StdBound.sum _ fun j _ => hblock i j
      let U := rest B (rest B W e) f
      have hdim₂ : finrank K W = finrank K U + 2 := by rw [hdim, hdim']
      have hlt : finrank K U < n := by omega
      have hle : U ≤ W := inf_le_left.trans inf_le_left
      refine Steps.pair hle hdim₂ hef.em hef.fm hef.eo hef.fo (fun _ h => h.1.2)
        (fun _ h => h.2) hef.ee hef.ff hef.ef hz ?_
      exact ih _ hlt dw hw rfl

end Pivot

lemma gram_steps (hF : Euclid F) (hb : BOver F B) (hs : B.IsSymm)
    (hW : DefOver F W) (hnd : W ⊓ ann B W = ⊥)
    (u : J → I → K) (c : J → K) (hu : ∀ j, Over F (u j)) (hw : ∀ j, u j ∈ W)
    (hz : (∑ j, c j • u j) = z)
    (hpair : ∀ i j, StdBound (B (c i • u i) (c j • u j))) : Steps F B z W := by
  refine Pivot.decompose hF hb hs ⟨hW, hnd, hu, hw, ?_⟩ hpair
  intro y _
  rw [← hz, B.sum_left]

end Erdos1083
