import Submission.Shortlist
import Submission.Select

/-!
# Matching under local constraints with nonuniform row probabilities

First make lists of tentative labels satisfying both local and global
conditions. Then use independent randomized offers from the labels to
choose a matching. The estimates include distortion bounds for arbitrary
events determined by small sets of rows.
-/

noncomputable section
namespace Erdos181
open Law Finset Function
variable {I J U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype U] [DecidableEq U] {K M k t R : ℕ}

abbrev Valid (E : Tests U I J k) (u : I → J) := Injective u ∧ ∀ j, ¬ E.bad j u

/-- A numerical sufficient condition for a near-product matching law. -/
structure MatchConfig (p : Palette K) (M R k t N : ℕ) (ε c d L : ℝ) : Prop where
  bound : ∀ s, p.q s ≤ d
  nn : 0 ≤ d
  small : (t:ℝ)*d < 1
  scale : 1 ≤ c
  enough : 1 ≤ c*(1-(t:ℝ)*d)
  risk : ∃ b, p.Budget b ∧ p.risk M R b ≤ ε
  multiplicity : R ≤ M
  size : k ≤ t
  pos : 0 < ε
  local1 : (1 + (↑(1+k:ℕ):ℝ) * ↑(1+k:ℕ)) * ε ≤ 1/4
  local2 : 1 ≤ c * (1 - 2 * (↑(t+(R+1)):ℝ) * ↑(1+k:ℕ) * ε)
  overload : 1 ≤ c * (1 - N * (c * Real.exp (2*(M*L)) / 2^(R+1)))
  frame1 : let D : ℝ := ↑((1+k)*Palette.size M (K+2) : ℕ); (1+D*D)*ε ≤ 1/4
  frame2 : let D : ℝ := ↑((1+k)*Palette.size M (K+2) : ℕ)
           1 ≤ c * (1 - 2 * (↑(t * Palette.size M (K+2)):ℝ) * D * ε)

namespace MatchConfig
variable {p : Palette K} {ε a c d L : ℝ} [NeZero M]
  (h : MatchConfig p M R k t (Fintype.card J) ε c d L)
  (E : Tests U I J k) (q : I → Law J)

include h

/-- Select from a fixed system of shortlists. -/
lemma tickets (l : I → Fin M → J) (hi : ∀ i, Injective (l i))
    (hb : ∀ j, (Law.pi fun _ ↦ p.marginal M).P ((E.pull l).bad j) ≤ ε / c^t)
    (hR : Capped R l) :
    ∃ ν : Law (I → Fin M), (∀ x, 0 < ν.mass x → Valid E (fun i ↦ l i (x i))) ∧
      ν.Bounded (fun _ ↦ p.marginal M) t (c * c^t) := by
  classical
  let l' (i : I) : Fin M ↪ J := ⟨l i, hi i⟩
  have hr (y : J) : #(Palette.bidders l' y) ≤ R := by
    refine (card_le_card ?_).trans (hR y)
    exact fun _ hh ↦ mem_filter.mpr ⟨mem_univ _,(Palette.mem_bidders l').mp hh⟩
  have hc := h.scale
  obtain ⟨b,hbud,hb'⟩ := h.risk
  exact p.select l' (E.pull l) hr h.multiplicity b hbud h.bound h.nn h.size h.small
    hc h.enough h.pos.le hb' (fun j ↦ by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (hb j))
    h.frame1 (by positivity) h.frame2

set_option linter.style.existsImplication false in
/-- A distribution on injections avoiding all the prescribed local events,
with every marginal on at most `t` positions bounded by a product law. -/
theorem matching (ha : ∀ i y, (q i).mass y ≤ a) (hl : ∀ y, ∑ i, (q i).mass y ≤ L)
    (hatom : M * (M * a) ≤ ε) (hb : ∀ j, (Law.pi q).P (E.bad j) ≤ ε / c^t * ε) :
    ∃ ν : Law (I → J), (∀ x, 0 < ν.mass x → Valid E x) ∧ ν.Bounded q t (c^(t+3)) := by
  classical
  have hc := h.scale
  have he := h.pos
  let m : Law (I → Fin M) := Law.pi fun _ ↦ p.marginal M
  obtain ⟨μ,hμ,hcomp⟩ := E.lists m (ε / c^t) q (c := c) (c' := c) (by positivity)
    (by positivity) (by positivity) he.le (Nat.le_add_left _ _) ha hl hatom hb
    h.local1 h.local2 h.overload
  have hp (l : I → Fin M → J) : ∃ r : Law (I → Fin M), 0 < μ.mass l →
      (∀ x, 0 < r.mass x → Valid E (fun i ↦ l i (x i))) ∧
      r.Bounded (fun _ ↦ p.marginal M) t (c * c^t) := by
    by_cases hw : 0 < μ.mass l
    · obtain ⟨hi,hb',hR⟩ := hμ l hw
      obtain ⟨r,hr⟩ := h.tickets E l hi hb' hR
      exact ⟨r,fun _ ↦ hr⟩
    · exact ⟨m,fun h' ↦ False.elim (hw h')⟩
  choose r hr using hp
  let f (l : I → Fin M → J) (x : I → Fin M) i := l i (x i)
  refine ⟨μ.bind (fun l ↦ (r l).push (f l)), ?_, ?_⟩
  · intro x hx
    obtain ⟨l,hl,hl'⟩ := bind_support μ _ x hx
    obtain ⟨a,ha,rfl⟩ := (r l).push_support _ hl'
    exact (hr l hl).1 _ ha
  · intro S hS g hg
    rw [P_bind]
    calc
      _ ≤ μ.E (fun l ↦ c * c^t * m.P (g ∘ f l)) := by
        apply E_le_on
        intro l hl
        rw [P_push]
        exact (hr l hl).2 S hS _ fun u v huv ↦ hg _ _ fun i hi ↦ congrArg (l i) (huv i hi)
      _ ≤ _ := by
        rw [E_mul']
        exact (mul_le_mul_of_nonneg_left (hcomp.E_select m S (hS.trans (Nat.le_add_right ..)) g hg)
          (by positivity : 0 ≤ c * c^t)).trans_eq (by rw [pow_add]; ring)

end MatchConfig
end Erdos181
