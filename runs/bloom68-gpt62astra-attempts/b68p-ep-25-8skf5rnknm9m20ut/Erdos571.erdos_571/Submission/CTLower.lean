import Submission.CTPower
import Submission.Lower.ExtremalLower

/-! Relabel the two vertex sorts and the edges for the verified clean-power
lower bound. Its forbidden graph embeds into the very same colored power used
for the upper estimate (enlarge the number of copies to at least two). -/
namespace E571.CT.Template
open SimpleGraph Function
noncomputable section

variable (T : Template)

private theorem orient (e : T.E) : ∃ (u : T.I) (w : T.V),
    s(Sum.inr u,w) = s(T.D.fst e,T.D.snd e) := by
  rcases T.touch e with ⟨u,hu⟩ | ⟨u,hu⟩
  · exact ⟨u, T.D.snd e, by rw [hu]⟩
  · refine ⟨u, T.D.fst e, ?_⟩; rw [hu, Sym2.eq_swap]

/-- BC's discrete template together with its endpoint correspondence. -/
private theorem relabel : ∃ B : BCResearch.Template (Fintype.card T.R) (Fintype.card T.I)
    (Fintype.card T.E), ∀ j, let v := Equiv.sumCongr (Fintype.equivFin T.R) (Fintype.equivFin T.I)
      let e := (Fintype.equivFin T.E).symm j
      s(v.symm (.inr (B.inside j)),v.symm (B.other j)) = s(T.D.fst e,T.D.snd e) := by
  let r := Fintype.equivFin T.R
  let a := Fintype.equivFin T.I
  let b := Fintype.equivFin T.E
  let v := Equiv.sumCongr r a
  choose u w hw using T.orient
  let ins (j) := a (u (b.symm j))
  let oth (j) := v (w (b.symm j))
  have pair (j) : s(v.symm (.inr (ins j)),v.symm (oth j)) =
      s(T.D.fst (b.symm j),T.D.snd (b.symm j)) := by simpa [ins,oth,v] using hw (b.symm j)
  refine ⟨⟨ins, oth, ?_, ?_⟩, pair⟩
  · intro j h
    rcases Sym2.eq_iff.mp (pair j) with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;>
      apply T.D.diff (b.symm j) <;> rw [← hx, ← hy, h]
  · intro i j h
    apply b.symm.injective
    apply T.D.uniq
    change s(T.D.fst _,T.D.snd _) = s(T.D.fst _,T.D.snd _)
    rw [← pair i, ← pair j]
    exact congrArg (Sym2.map v.symm) h

theorem lower (ha : 0 < Fintype.card T.I) (hb : 0 < Fintype.card T.E) :
    ∃ t N : ℕ, 2 ≤ t ∧ ∀ n ≥ N,
      (1/(8*2^(Fintype.card T.I)) : ℝ) * (n:ℝ)^(2-(Fintype.card T.I:ℝ)/Fintype.card T.E) ≤
        (extremalNumber n (T.power t).graph : ℝ) := by
  obtain ⟨B, hB⟩ := T.relabel
  obtain ⟨s,N,_,low⟩ := BCResearch.clean_power_lower B ha hb
  let r := Fintype.equivFin T.R
  let a := Fintype.equivFin T.I
  let b := Fintype.equivFin T.E
  let v := Equiv.sumCongr r a
  let i : Fin s ↪ Fin (s+2) := Fin.castLEEmb (by omega)
  let z := r.symm.toEmbedding.sumMap (i.prodMap a.symm.toEmbedding)
  have zslot (j : Fin s) (x : Fin (Fintype.card T.R) ⊕ Fin (Fintype.card T.I)) :
      z (BCResearch.Template.slot j x) = T.slot (i j) (v.symm x) := by cases x <;> rfl
  have cont : B.power s ⊑ (T.power (s+2)).graph := by
    refine ⟨⟨⟨z, ?_⟩, z.injective⟩⟩
    intro x y h
    obtain ⟨⟨⟨j,k⟩,he⟩, hne⟩ := (fromEdgeSet_adj _).mp h
    apply (fromEdgeSet_adj _).mpr
    refine ⟨⟨(i j,b.symm k), ?_⟩, z.injective.ne hne⟩
    change s(T.slot _ (T.D.fst _), T.slot _ (T.D.snd _)) = s(z x,z y)
    have he' := congrArg (Sym2.map z) he
    change s(z (BCResearch.Template.slot j (.inr (B.inside k))),
      z (BCResearch.Template.slot j (B.other k))) = s(z x,z y) at he'
    rw [zslot,zslot] at he'
    exact (congrArg (Sym2.map (T.slot (i j))) (hB k)).symm.trans he'
  exact ⟨s+2,N,by omega,fun n hn ↦ (low n hn).trans (by exact_mod_cast cont.extremalNumber_le)⟩

end
end E571.CT.Template
