import Submission.Proof.F160UpperBasics

/-! Actual frozen-codegree cleaning, proved by finite score maximization.
The score is only a termination/accounting device: both local rules are
proved by comparing with real one-edge / incidence-set deletions.
No desired cleaned graph is assumed. The carrier is never changed. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace F160.Upper
open SimpleGraph Finset
open scoped Classical
attribute [local instance 2000] graphDecidable
universe u
variable {V : Type u} [Fintype V]

noncomputable def bad (F H : SimpleGraph V) (t : ℕ) (p a : V) : Finset V :=
  (H.neighborFinset p).filter (fun b => codeg F a b < t)
@[simp] theorem mem_bad (F H : SimpleGraph V) (t : ℕ) (p a b : V) :
    b ∈ bad F H t p a ↔ H.Adj p b ∧ codeg F a b < t := by simp [bad]

/-- Frozen eligibility, CURRENT common-neighbor count. Its sum counts all
ordered bad triples exactly, including diagonal pairs. -/
noncomputable def frozenWeight (F H : SimpleGraph V) (t : ℕ) (a b : V) : ℕ :=
  if codeg F a b < t then codeg H a b else 0
noncomputable def potential (F H : SimpleGraph V) (t : ℕ) : ℕ :=
  ∑ a : V, ∑ b : V, frozenWeight F H t a b

theorem frozenWeight_mono (F : SimpleGraph V) {H K : SimpleGraph V}
    (h : K ≤ H) (t : ℕ) (a b : V) : frozenWeight F K t a b ≤ frozenWeight F H t a b := by
  unfold frozenWeight
  split_ifs
  · exact codeg_mono h a b
  · exact le_rfl

theorem potential_mono (F : SimpleGraph V) {H K : SimpleGraph V} (h : K ≤ H) (t : ℕ) :
    potential F K t ≤ potential F H t :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => frozenWeight_mono F h t a b

theorem potential_bound (F : SimpleGraph V) (t : ℕ) :
    potential F F t ≤ t * Fintype.card V ^ 2 := by
  have hp (a b : V) : frozenWeight F F t a b ≤ t := by
    unfold frozenWeight; split_ifs with h
    · exact h.le
    · exact Nat.zero_le _
  calc
    potential F F t ≤ ∑ _a : V, ∑ _b : V, t :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => hp a b
    _ = _ := by simp; ring

theorem cutEdge_potential_drop (F H : SimpleGraph V) (t : ℕ) (p a : V)
    (hpa : H.Adj p a) :
    (bad F H t p a).card + potential F (cutEdge H p a) t ≤ potential F H t := by
  have pointwise (b : V) : frozenWeight F (cutEdge H p a) t a b +
      (if b ∈ bad F H t p a then 1 else 0) ≤ frozenWeight F H t a b := by
    by_cases hb : b ∈ bad F H t p a
    · obtain ⟨hpb,hb⟩ := (mem_bad F H t p a b).1 hb
      simp only [if_pos ((mem_bad F H t p a b).2 ⟨hpb,hb⟩), frozenWeight, if_pos hb]
      exact cutEdge_codeg_drop H p a b hpa hpb
    · simpa only [if_neg hb, Nat.add_zero] using frozenWeight_mono F (cutEdge_le H p a) t a b
  have hrow : (∑ b : V, frozenWeight F (cutEdge H p a) t a b) + (bad F H t p a).card ≤
      ∑ b : V, frozenWeight F H t a b := by
    have h := sum_le_sum (s := (univ : Finset V)) (fun b _ => pointwise b)
    simpa only [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id] using h
  have h := sum_le_sum (s := (univ : Finset V)) (fun v _ => show
      (∑ b : V, frozenWeight F (cutEdge H p a) t v b) +
        (if v = a then (bad F H t p a).card else 0) ≤ ∑ b : V, frozenWeight F H t v b from by
    by_cases hv : v = a
    · simpa [hv] using hrow
    · simp only [if_neg hv, Nat.add_zero]
      exact sum_le_sum fun b _ => frozenWeight_mono F (cutEdge_le H p a) t v b)
  simpa [sum_add_distrib, potential, Nat.add_comm] using h

/-- The retained graph is spanning. Bad partners use frozen F-codegrees;
local degrees and neighbor sets belong to the final current H. -/
structure CleanLevel (F H : SimpleGraph V) (t : ℕ) (d : ℝ) : Prop where
  subgraph : H ≤ F
  minDegree : ∀ p, H.degree p = 0 ∨ d ≤ (H.degree p : ℝ)
  compatible : ∀ p a, H.Adj p a → 4 * (bad F H t p a).card ≤ H.degree p

/-- Unconditional finite quarter-cleaning, with division-free exact cost.
There is no maximum-degree, density, or no-isolates premise. -/
theorem exists_clean_level (F : SimpleGraph V) (t : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ H : SimpleGraph V, CleanLevel F H t d ∧
      (d/4) * (F.edgeFinset.card : ℝ) ≤
        (d/4) * (H.edgeFinset.card : ℝ) + (d/4)*d*Fintype.card V + t*(Fintype.card V : ℝ)^2 := by
  let w : ℝ := d/4
  have hw : 0 < w := by dsimp [w]; positivity
  let score (H : SimpleGraph V) : ℝ :=
    w * H.edgeFinset.card - (w*d) * activeCount H - potential F H t
  obtain ⟨H, hH, hmax⟩ := Finset.exists_max_image
    (univ.filter (fun K : SimpleGraph V => K ≤ F)) score
    (show (univ.filter (fun K : SimpleGraph V => K ≤ F)).Nonempty from ⟨F, by simp⟩)
  have hHF : H ≤ F := (mem_filter.1 hH).2
  have hmax' (K : SimpleGraph V) (hK : K ≤ F) : score K ≤ score H :=
    hmax K (by simp [hK])
  have hmin : ∀ p, H.degree p = 0 ∨ d ≤ (H.degree p : ℝ) := by
    intro p
    by_cases hz : H.degree p = 0
    · exact Or.inl hz
    right
    by_contra hn
    have hs : (H.degree p : ℝ) < d := lt_of_not_ge hn
    let K := H.deleteIncidenceSet p
    have hKH : K ≤ H := deleteIncidenceSet_le H p
    have hm := hmax' K (hKH.trans hHF)
    have he : (K.edgeFinset.card : ℝ) + H.degree p = H.edgeFinset.card := by
      exact_mod_cast cutVertex_edges H p
    have ha : (activeCount K : ℝ) + 1 ≤ activeCount H := by
      exact_mod_cast cutVertex_active H p (Nat.pos_of_ne_zero hz)
    have hp : (potential F K t : ℝ) ≤ potential F H t := by
      exact_mod_cast potential_mono F hKH t
    have hwa := mul_le_mul_of_nonneg_left ha (le_of_lt (mul_pos hw hd))
    have hws := mul_lt_mul_of_pos_left hs hw
    dsimp [score] at hm
    nlinarith
  have hcomp : ∀ p a, H.Adj p a → 4 * (bad F H t p a).card ≤ H.degree p := by
    intro p a hpa
    by_contra hn
    have hl : (H.degree p : ℝ) < 4 * (bad F H t p a).card := by
      exact_mod_cast (lt_of_not_ge hn)
    have hpos : 0 < H.degree p := (H.degree_pos_iff_exists_adj p).2 ⟨a,hpa⟩
    have hdeg : d ≤ (H.degree p : ℝ) := (hmin p).resolve_left (by omega)
    have hlow : w < (bad F H t p a).card := by dsimp [w]; linarith
    let K := cutEdge H p a
    have hKH : K ≤ H := cutEdge_le H p a
    have hm := hmax' K (hKH.trans hHF)
    have he : (K.edgeFinset.card : ℝ) + 1 = H.edgeFinset.card := by
      exact_mod_cast cutEdge_edges H p a hpa
    have ha : (activeCount K : ℝ) ≤ activeCount H := by exact_mod_cast activeCount_mono hKH
    have hp : (bad F H t p a).card + (potential F K t : ℝ) ≤ potential F H t := by
      exact_mod_cast cutEdge_potential_drop F H t p a hpa
    have hwa := mul_le_mul_of_nonneg_left ha (le_of_lt (mul_pos hw hd))
    dsimp [score] at hm
    nlinarith
  refine ⟨H, ⟨hHF,hmin,hcomp⟩, ?_⟩
  have hm := hmax' F le_rfl
  have ha : (activeCount F : ℝ) ≤ Fintype.card V := by exact_mod_cast activeCount_le_order F
  have hp : (potential F F t : ℝ) ≤ t*(Fintype.card V : ℝ)^2 := by exact_mod_cast potential_bound F t
  have hz1 : 0 ≤ (w*d) * (activeCount H : ℝ) := by positivity
  have hz2 : (0 : ℝ) ≤ potential F H t := Nat.cast_nonneg _
  have hwa := mul_le_mul_of_nonneg_left ha (le_of_lt (mul_pos hw hd))
  dsimp [score] at hm
  change w * (F.edgeFinset.card : ℝ) ≤ w * (H.edgeFinset.card : ℝ) + w*d*Fintype.card V + t*(Fintype.card V : ℝ)^2
  nlinarith

/-- The explicit 52 n sqrt(n) cost of ONE frozen clean level. -/
theorem exists_clean_52 (F : SimpleGraph V) (hn : 0 < Fintype.card V) :
    ∃ H : SimpleGraph V, CleanLevel F H 160 (32 * Real.sqrt (Fintype.card V)) ∧
      (F.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + 52 * Fintype.card V * Real.sqrt (Fintype.card V) := by
  let n : ℝ := Fintype.card V
  have hn0 : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hs2 : (Real.sqrt n)^2 = n := Real.sq_sqrt hn0.le
  obtain ⟨H,hH,hcost⟩ := exists_clean_level F 160 (32 * Real.sqrt n) (by positivity)
  refine ⟨H,hH,?_⟩
  change (F.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + 52*n*Real.sqrt n
  have hw : 0 < 8 * Real.sqrt n := by positivity
  have hc : (8 * Real.sqrt n) * (F.edgeFinset.card : ℝ) ≤
      (8 * Real.sqrt n) * (H.edgeFinset.card + 52*n*Real.sqrt n) := by
    convert hcost using 1 <;> push_cast <;> nlinarith [hs2]
  exact (mul_le_mul_iff_right₀ hw).1 hc

/-- Pool paid for both compatibility conditions at once, on the CURRENT
neighborhood and in its specified immediate predecessor. -/
noncomputable def compatiblePool (F H : SimpleGraph V) (t : ℕ) (p a c : V) : Finset V :=
  (H.neighborFinset p).filter (fun b => t ≤ codeg F a b ∧ t ≤ codeg F c b)
@[simp] theorem mem_compatiblePool (F H : SimpleGraph V) (t : ℕ) (p a c b : V) :
    b ∈ compatiblePool F H t p a c ↔
      H.Adj p b ∧ t ≤ codeg F a b ∧ t ≤ codeg F c b := by simp [compatiblePool, and_assoc]

theorem compatiblePool_card {F H : SimpleGraph V} {d : ℝ}
    (h : CleanLevel F H 160 d) (hd : 320 ≤ d) (p a c : V)
    (hpa : H.Adj p a) (hpc : H.Adj p c) : 160 ≤ (compatiblePool F H 160 p a c).card := by
  have cover : H.neighborFinset p ⊆
      compatiblePool F H 160 p a c ∪ bad F H 160 p a ∪ bad F H 160 p c := by
    intro b hb
    have hpb : H.Adj p b := by simpa using hb
    by_cases ha : 160 ≤ codeg F a b
    · by_cases hc : 160 ≤ codeg F c b
      · exact mem_union_left _ (mem_union_left _ ((mem_compatiblePool _ _ _ _ _ _ _).2 ⟨hpb,ha,hc⟩))
      · exact mem_union_right _ ((mem_bad _ _ _ _ _ _).2 ⟨hpb,by omega⟩)
    · exact mem_union_left _ (mem_union_right _ ((mem_bad _ _ _ _ _ _).2 ⟨hpb,by omega⟩))
  have hcount : H.degree p ≤ (compatiblePool F H 160 p a c).card +
      (bad F H 160 p a).card + (bad F H 160 p c).card := by
    calc
      _ = (H.neighborFinset p).card := (H.card_neighborFinset_eq_degree p).symm
      _ ≤ _ := (card_le_card cover).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
  have h1 := h.compatible p a hpa
  have h2 := h.compatible p c hpc
  have hpos : 0 < H.degree p := (H.degree_pos_iff_exists_adj p).2 ⟨a,hpa⟩
  have hdeg : (320 : ℝ) ≤ H.degree p := hd.trans ((h.minDegree p).resolve_left (by omega))
  have hdegN : 320 ≤ H.degree p := by exact_mod_cast hdeg
  omega
end F160.Upper
