import Submission.RunDiagram

/-! At one large actual node, a diagonal class or the four-coordinate tangent
cell furnished by the Sidon estimate contradicts balance. -/
noncomputable section
open scoped Classical
namespace Erdos104.RunSidon
open Finset RunExits ParabolicCells
variable {T : Type*} {E A B C F : T → Type*} [∀t, Field (F t)] [∀t, CharZero (F t)]
variable (R : ∀t, Row (E t) (A t) (B t) (C t)) (hs : ∀t, (R t).Strict)

private lemma loss_of_near {I J K H : Type*} {M U : Finset I} {a : I→J} {b : I→K} {c : I→H}
    {η : ℝ} (he : 0 ≤ η) (near : Near η M U a b c) : (actual M a b c).loss (actual U a b c) ≤ η := by
  have aux (n k : ℕ) (h : (1-η)*n < (k:ℝ)) : Profile.drop n k ≤ η := by
    by_cases hn : n=0
    · simp [hn,Profile.drop,he]
    · exact (div_le_iff₀ (by exact_mod_cast (Nat.pos_of_ne_zero hn))).mpr (by linarith)
  exact (Profile.loss_le_iff ..).mpr ⟨aux _ _ near.1,aux _ _ near.2.1,aux _ _ near.2.2⟩

/-- Direct handshake with the two native single-split estimates. -/
theorem nodes_of_choices
    (hc : ∀h : ℕ, ∃ N : ℕ, ∀ (t : T) (M : Finset (E t)), M ⊆ (R t).root →
      N ≤ (R t).width M → (R t).Choice (F t) M h) : NodeLaw (diagram R hs) := by
  intro η ρ K he he' hρ g
  obtain ⟨N,hN⟩ := hc g.h
  refine ⟨N, ?_⟩
  rintro ⟨t,⟨M,hM⟩⟩ L hN' hsize hbig hscale hden hlarge hbal
  let r := R t
  let n := r.width M
  have hm : M.Nonempty := by
    have hpos : 0 < M.card := (Nat.zero_le _).trans_lt hbig
    exact card_pos.mp hpos
  have hc' := hN t M hM hN'
  obtain ⟨_,hb,hc⟩ := (r.prof M).size_bounds
  have upper (U : Finset (E t)) (hu : r.cut M U) (h : L < U.card) :
      (U.card : ℝ) ≤ (ρ+g.r)*ParabolicCells.weight U r.a r.b r.c := by
    have hUM := (hs t hM hu).le
    exact hlarge ⟨t,⟨U,hUM.trans hM⟩⟩ (Child.mk hu) h
  have contra (U : Finset (E t)) (hu : r.cut M U) (hh : Near η M U r.a r.b r.c) : False := by
    have hUM := (hs t hM hu).le
    exact hbal ⟨t,⟨U,hUM.trans hM⟩⟩ ⟨Child.mk hu,loss_of_near he.le hh⟩
  rcases hc' with h|⟨s,f,hb',hc',ht⟩|⟨S,hS,ha',hb',hc',hdef,hS'⟩
  · exact (Nat.not_le_of_lt hbig) h
  · obtain ⟨i,hi,H⟩ := diagonal_near M r.a r.b r.c f hb' hc' he he' hρ g L n hsize hb hc hm
      hscale hden (fun e he h => upper _ (ht e he) h)
    exact contra _ (ht i hi) H
  · have H := S.near_native he he' hρ g L n hsize
    rw [hS,ha',hb',hc'] at H
    have hde : (g.h:ℝ)*((M.filter (fun i ↦ ¬S.Tangent i)).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hdef
    obtain ⟨i,hi,ht,hF⟩ := H hb hc hm hscale hden hde (fun e he ht h => upper _ (hS' e he ht) h)
    exact contra _ (hS' i hi ht) hF

end Erdos104.RunSidon
