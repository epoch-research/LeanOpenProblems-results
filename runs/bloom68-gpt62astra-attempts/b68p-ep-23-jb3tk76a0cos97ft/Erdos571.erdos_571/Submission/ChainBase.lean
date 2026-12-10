import Submission.ChainPower

/-! # The single rooted guard edge (unpowered-measure base case) -/
namespace E571.Chain.Word
open SimpleGraph Finset Piece

private theorem singleton_live {i k t : ℕ} {p : Name t} (hp : Live {Strand.guard i} k (Permanent k) p) :
    p = (none,.guard i) ∨ ∃ z : Fin t, p = (some z,.core i) := by
  obtain ⟨vtag,x⟩ := p
  obtain ⟨s,hs,d,hd,hx⟩ := mem_verts.mp hp.1
  obtain rfl := mem_singleton.mp hs
  change d ≤ 1 at hd
  change (Strand.guard i).point k d = x at hx
  interval_cases d <;> subst x
  · cases vtag with
    | none => exact (hp.2.mp rfl).elim
    | some z => exact Or.inr ⟨z,rfl⟩
  · exact Or.inl (Prod.ext (hp.2.mpr trivial) rfl)

open scoped Classical in
theorem single_occurs {W : Word} {i t n d K : ℕ} (single : W.shape = {Strand.guard i}) (H : Host n)
    (hn : 0 < n) (hr : H.Regular d K) (hd : max t 1 ≤ d) (b : Bool) : W.Occurs H b t := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let u : Fin n := ⟨0,hn⟩
  have hdu : 0 < (H.G.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]; exact (lt_of_lt_of_le (by positivity : 0 < 1) ((le_max_right _ _).trans hd)).trans_le (hr u).1
  obtain ⟨w,hw⟩ := card_pos.mp hdu
  let guardSide := side W.k b (.guard i)
  have uw := H.apart ((H.G.mem_neighborFinset _ _).mp hw)
  obtain ⟨g,hg⟩ : ∃ g, H.side g = guardSide := by
    by_cases he : H.side u = guardSide
    · exact ⟨u,he⟩
    · exact ⟨w,(show ∀ x y z : Bool, x ≠ y → x ≠ z → y = z by decide) _ _ _ uw he⟩
  obtain ⟨f⟩ : Nonempty (Fin t ↪ ↥(H.G.neighborFinset g)) := Function.Embedding.nonempty_iff_card_le.mpr (by
    rw [Fintype.card_fin,Fintype.card_coe,card_neighborFinset_eq_degree]; exact (le_max_left t 1).trans (hd.trans (hr g).1))
  let val (p : Name t) := p.1.elim g fun z => (f z).val
  have edge (z : Fin t) : H.G.Adj g ((f z).val) := (H.G.mem_neighborFinset _ _).mp (f z).property
  have labels (p : Name t) (hp : Live W.shape W.k (Permanent W.k) p) := singleton_live (single ▸ hp)
  let F : Placement H.G W.shape W.k (Permanent W.k) t := {
    get := val
    clean := by
      intro p hp q hq he
      rcases labels p hp with rfl|⟨a,rfl⟩ <;> rcases labels q hq with rfl|⟨z,rfl⟩
      · rfl
      · exact ((edge z).ne he).elim
      · exact ((edge a).ne he.symm).elim
      · obtain rfl := f.injective (Subtype.ext he); rfl
    edge := by
      intro z s hs d hd; rw [single,mem_singleton] at hs; subst s
      have hz : d = 0 := by simpa using hd
      subst d; exact (edge z).symm }
  apply (W.occurs_iff H b t).mpr
  refine ⟨F,fun p hp => ?_⟩
  rcases labels p hp with rfl|⟨z,rfl⟩
  · exact hg
  · have sides : side W.k b (.core i) ≠ guardSide := side_step (s := .guard i) b Nat.zero_lt_one
    exact (show ∀ x y z : Bool, x ≠ y → z ≠ x → y = z by decide) guardSide _ _ (hg ▸ H.apart (edge z)) sides

theorem single_forces {W : Word} {i P B t : ℕ} (single : W.shape = {Strand.guard i}) (b : Bool) :
    Forces P B (fun H => W.Occurs H b t) := by
  intro K; refine ⟨(max t 1)^B,fun n d H hn hr big => single_occurs single H hn hr ?_ b⟩
  by_contra! he
  have low : 1 ≤ n^P := Nat.one_le_pow _ _ hn
  have small := Nat.pow_le_pow_left he.le B
  have large := Nat.mul_le_mul_left ((max t 1)^B) low
  omega

end E571.Chain.Word
