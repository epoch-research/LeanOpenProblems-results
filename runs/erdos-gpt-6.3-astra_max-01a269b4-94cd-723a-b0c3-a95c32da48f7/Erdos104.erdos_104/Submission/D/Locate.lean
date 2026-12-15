import Submission.D.Paint
import Submission.D.LocateMass
import Submission.D.LocateRank

/-!
## Localizing a dense system at a prescribed scale

Assign each first vertex its last level in a large color class. At a common
central rank `k`, either many edges give a suitable box at level `k`, or many
would have small first classes at `k+1` and very large middle classes at `k`.
Charging the latter to the children rules this second case out.
-/

noncomputable section
namespace Erdos104.D.Locate
open Finset

variable {E : System} {D M t T : ℕ}

/-- Pairs of edges not yet distinguished at a level of the mosaic. -/
def together (E : System) (p : Paint) :=
  (E ×ˢ E).filter fun z => p.showAt z.1 = p.showAt z.2

lemma together_step (m : Mosaic D E) (k : ℕ) :
    together E (m.p (k+1)) ⊆ together E (m.p k) := by
  rintro ⟨e,f⟩ h
  obtain ⟨hm, hp⟩ := mem_filter.mp h
  obtain ⟨he,hf⟩ := mem_product.mp hm
  obtain ⟨ha,hb,hc⟩ := m.step k
  refine mem_filter.mpr ⟨hm, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · exact ha.1 _ (mem_image_of_mem fst he) _ (mem_image_of_mem fst hf) (congrArg fst hp)
  · exact hb.1 _ (mem_image_of_mem mid he) _ (mem_image_of_mem mid hf) (congrArg mid hp)
  · exact hc.1 _ (mem_image_of_mem lst he) _ (mem_image_of_mem lst hf) (congrArg lst hp)

lemma terminal (m : Mosaic D E) (t : ℕ) :
    ∃ T, t ≤ T ∧ ∀ F ⊆ E, oneTag (m.p T) F → ∀ k, oneTag (m.p k) F := by
  let R := fun k => together E (m.p k)
  have hmono : Antitone R := antitone_nat_of_succ_le (together_step m)
  let s : Set ℕ := {n | ∃ k, t ≤ k ∧ (R k).card = n}
  have hne : s.Nonempty := ⟨_, t, le_rfl, rfl⟩
  obtain ⟨T, ht, hT⟩ := Nat.sInf_mem hne
  have hsub (k : ℕ) : R T ⊆ R k := by
    rcases le_total k T with hk | hk
    · exact hmono hk
    · have hle : (R T).card ≤ (R k).card :=
        hT.trans_le (Nat.sInf_le (s := s) ⟨k, ht.trans hk, rfl⟩)
      exact (eq_of_subset_of_card_le (hmono hk) hle).symm.subset
  refine ⟨T, ht, ?_⟩
  intro F hf hp k e he f hf'
  have h : (e,f) ∈ R T := mem_filter.mpr ⟨mem_product.mpr ⟨hf he, hf hf'⟩, hp _ he _ hf'⟩
  exact (mem_filter.mp (hsub k h)).2

lemma first_count (m : Mosaic D E) (k : ℕ) : #((E.image fst).image (m.p k).a) ≤ D^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
    exact congrArg fst (m.init e he f hf)
  | succ k ih =>
    rw [pow_succ']
    exact (child_count (m.step k).1).trans (Nat.mul_le_mul_left _ ih)

/-- At the starting level there are few colors, so we can ensure that every
first color is charged at least `M` even if its true size is small. -/
def firstCost (m : Mosaic D E) (M t k : ℕ) : ℕ → ℝ :=
  if k = t then fun i => mass (E.image fst) (m.p k).a i + M
  else mass (E.image fst) (m.p k).a

lemma paid_first (m : Mosaic D E) (hD : 0 < D) (hn : D^t * M ≤ N E) (k : ℕ) :
    Paid D (N E) (E.image fst) (m.p k).a (firstCost m M t k) := by
  unfold firstCost
  split
  · subst k
    exact paid_pad hD (le_max_left _ _) ((Nat.mul_le_mul_right M (first_count m t)).trans hn)
  · exact paid_mass _ (le_max_left _ _)

lemma ranks (m : Mosaic D E) (M : ℕ) (ht : t ≤ T) :
    ∃ j : ℕ → ℕ, (∀ a, t ≤ j a ∧ j a ≤ T) ∧
      (∀ k a, a ∈ E.image fst → t ≤ k → k ≤ j a →
        M ≤ firstCost m M t k ((m.p k).a a)) ∧
      ∀ k a, j a ≤ k → k < T →
        mass (E.image fst) (m.p (k+1)).a ((m.p (k+1)).a a) < M := by
  let P := fun a k => k = t ∨ (M : ℝ) ≤ mass (E.image fst) (m.p k).a ((m.p k).a a)
  let j := fun a => Nat.findGreatest (P a) T
  have ht' (a) : P a t := Or.inl rfl
  refine ⟨j, fun a => ⟨Nat.le_findGreatest ht (ht' a), Nat.findGreatest_le _⟩, ?_, ?_⟩
  · intro k a ha hk hj
    unfold firstCost
    split
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · have hg : P a (j a) := Nat.findGreatest_spec ht (ht' a)
      have hm : Antitone (fun k => mass (E.image fst) (m.p k).a ((m.p k).a a)) :=
        antitone_nat_of_succ_le (fun i => mass_le (m.step i).1 ha)
      exact (hg.resolve_left (by omega)).trans (hm hj)
  · intro k a hj hk
    apply lt_of_not_ge
    intro h
    have : k+1 ≤ j a := Nat.le_findGreatest hk (show P a (k+1) from Or.inr h)
    omega

lemma choose_rate (D : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ q * factor D < r^2 := by
  have hf : 0 ≤ factor D := by unfold factor; positivity
  have hp : 0 < factor D + r^2 := by positivity
  refine ⟨r^2 / (factor D + r^2), by positivity, (div_le_one hp).mpr
    (le_add_of_nonneg_left hf), ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) (sq_pos_of_pos hr)

end Erdos104.D.Locate

namespace Erdos104.D
open Finset Locate

theorem locate {δ : ℝ} (hd : 0 < δ) {D : ℕ} (hD : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ ∀ M t : ℕ, 0 < M → ∃ L : ℕ, ∀ {E : System},
      Slim E → Large δ E → L ≤ N E → ∀ m : Mosaic D E,
      ∃ F ⊆ E, Large η F ∧ η * M ≤ N F ∧
        ((N F ≤ (M : ℝ) / η ∧ ∃ k, t ≤ k ∧ oneTag (m.p k) F) ∨
          ∀ k, oneTag (m.p k) F) := by
  let r := δ / 5
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨q, hq, hq', hrate⟩ := choose_rate D hr
  refine ⟨q^3, by positivity, fun M t hM => ⟨D^t * M, ?_⟩⟩
  intro E hs hl hL m
  have hn : 0 < N E := lt_of_lt_of_le (by positivity) hL
  have hB : (E.image mid).card ≤ N E := le_max_of_le_right (le_max_left _ _)
  obtain ⟨T, ht, hterm⟩ := terminal m t
  obtain ⟨j, hj, hfirst, hlast⟩ := ranks m M ht
  let P := fun k b => k = T ∨ q * mass (E.image mid) (m.p k).b ((m.p k).b b) ≤ M
  have hl' : Large (5*r) E := by rw [show 5*r = δ by unfold r; ring]; exact hl
  obtain ⟨a, S, hS, hbig, hsplit⟩ := rank_split hs hr hl' hn j P
  let k := j a
  rcases hsplit with h | h
  · -- On the upper side of the rank, the charged first mass is at least M.
    obtain ⟨e, he, F, hF, htag, hdens, hlo, hup, _⟩ :=
      dense_tag hq hq' hrate hs hn (m.law k) (paid_first m hD hL k)
        (paid_mass _ hB) hS hbig
    obtain ⟨hje, hp⟩ := h e he
    have hm := hfirst k (fst e) (mem_image_of_mem fst (hS he)) (hj a).1 hje
    refine ⟨F, hF, hdens, ?_, ?_⟩
    · exact (mul_le_mul (pow_le_of_le_one hq.le hq' (by decide)) hm
        (Nat.cast_nonneg _) hq.le).trans hlo
    · rcases hp with heq | hb
      · exact .inr (hterm F hF (by rw [← heq]; exact htag))
      · refine .inl ⟨(le_div_iff₀' (by positivity)).mpr ?_, k, (hj a).1, htag⟩
        calc
          _ ≤ q^2 * N F := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hq.le hq' (by decide : 2 ≤ 3)) (Nat.cast_nonneg _)
          _ = q * (q * N F) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hup hq.le).trans hb
  · -- A large parent on the lower side contradicts the small first class at k+1.
    obtain ⟨Y, hY, hparent⟩ := paid_parent hB (m.step k).2.1
    obtain ⟨e, he, _, _, _, _, _, _, hcomp⟩ :=
      dense_tag hq hq' hrate hs hn (m.law (k+1)) (paid_mass _ (le_max_left _ _)) hY hS hbig
    obtain ⟨hje, hp⟩ := h e he
    have hk : k < T := lt_of_le_of_ne (hj a).2 (fun heq => hp (.inl heq))
    rw [hparent (mid e) (mem_image_of_mem mid (hS he))] at hcomp
    exact (hp (.inr (hcomp.trans (hlast k (fst e) hje hk).le))).elim

end Erdos104.D
