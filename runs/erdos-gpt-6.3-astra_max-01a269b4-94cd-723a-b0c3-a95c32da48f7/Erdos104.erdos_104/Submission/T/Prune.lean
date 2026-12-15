import Submission.T.Fast
import Submission.T.Opt
import Submission.T.Flags

noncomputable section
namespace Erdos104.T
open Erdos104 D A M W Filter Topology
variable {s : Stream} {g : Pay}

namespace PruneAux
open Finset

def jump (c : Clock) (f : Pair → ℝ) := c.avg fun p => |f (c.step p) - f p|

def corr (c : Clock) (g f : Pair → ℝ) := c.avg fun p => f p * g p

lemma jump_nonneg (c : Clock) (f : Pair → ℝ) : 0 ≤ jump c f :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) c.pos.le

def merit (c : Clock) (g : Pair → ℝ) (d r : ℝ) (f : Pair → ℝ) :=
  c.avg fun p => d * (f p * g p) - r * |f (c.step p) - f p|

lemma merit_eq (c : Clock) (g : Pair → ℝ) (d r : ℝ) (f : Pair → ℝ) :
    merit c g d r f = d * corr c g f - r * jump c f := by
  simp only [merit, corr, jump, Clock.avg, ← mul_div_assoc, ← sub_div, mul_sum,
    sum_sub_distrib]

lemma layer_jump {x y a b t : ℝ} (ht : 0 ≤ t)
    (hx : x = 0 ∧ a = 0 ∨ t ≤ x ∧ a = 1) (hy : y = 0 ∧ b = 0 ∨ t ≤ y ∧ b = 1) :
    |x-y| = |(x-t*a)-(y-t*b)| + t * |a-b| := by
  rcases hx with ⟨rfl,rfl⟩|⟨hx,rfl⟩ <;> rcases hy with ⟨rfl,rfl⟩|⟨hy,rfl⟩
  · simp
  · simp [abs_of_nonneg (ht.trans hy), abs_sub_comm t y, abs_of_nonneg (sub_nonneg.mpr hy)]
  · simp [abs_of_nonneg (ht.trans hx), abs_of_nonneg (sub_nonneg.mpr hx)]
  · simp

/-- Peel off the bottom positive layer; the jumps split exactly at every step. -/
lemma layer_bound {c : Clock} {g f : Pair → ℝ} {d r K M : ℝ}
    (hk : ∀ S ⊆ c.P, merit c g d r (flag S) ≤ K) (hM : 0 ≤ M)
    (hf : ∀ p ∈ c.P, f p ∈ Set.Icc (0:ℝ) M) : merit c g d r f ≤ M * K := by
  generalize hN : (c.P.filter (fun p => 0 < f p)).card = n
  induction n using Nat.strong_induction_on generalizing f M with
  | h n ih =>
    let S := c.P.filter fun p => 0 < f p
    by_cases hs : S.Nonempty
    · obtain ⟨p,hp,hm⟩ := S.exists_min_image f hs
      let t := f p
      have ht : 0 < t := (mem_filter.mp hp).2
      have htM : t ≤ M := (hf p (mem_filter.mp hp).1).2
      have hv (q) (hq : q ∈ c.P) : f q = 0 ∧ flag S q = 0 ∨ t ≤ f q ∧ flag S q = 1 := by
        by_cases h : q ∈ S
        · exact Or.inr ⟨hm q h, by simp [flag,h]⟩
        · have hz := le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hq,h'⟩))
          exact Or.inl ⟨le_antisymm hz (hf q hq).1, by simp [flag,h]⟩
      let y q := f q - t * flag S q
      have hy : ∀ q ∈ c.P, y q ∈ Set.Icc (0:ℝ) (M-t) := by
        intro q hq
        rcases hv q hq with ⟨h,h'⟩|⟨h,h'⟩
        · simp [y,h,h',sub_nonneg.mpr htM]
        · simp [y,h',sub_nonneg.mpr h,(hf q hq).2]
      have hsub : c.P.filter (fun q => 0 < y q) ⊆ S := by
        intro q hq
        obtain ⟨hq,hyq⟩ := mem_filter.mp hq
        by_contra h
        simp [y,flag,h] at hyq
        exact h (mem_filter.mpr ⟨hq,hyq⟩)
      have hn := card_lt_card ((ssubset_iff_of_subset hsub).mpr
        ⟨p,hp,by simp [y,flag,hp,t]⟩)
      have hi := ih _ (hn.trans_eq hN) (sub_nonneg.mpr htM) hy rfl
      have split : merit c g d r f = merit c g d r y + t * merit c g d r (flag S) := by
        unfold merit Clock.avg
        rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
        refine congrArg (· / c.m) (sum_congr rfl fun q hq => ?_)
        dsimp only
        rw [layer_jump ht.le (hv _ (c.bij.mapsTo hq)) (hv q hq)]
        unfold y
        ring
      rw [split]
      refine (add_le_add hi (mul_le_mul_of_nonneg_left (hk S (filter_subset _ _)) ht.le)).trans ?_
      exact le_of_eq (by ring)
    · have hz (p) (hp : p ∈ c.P) : f p = 0 :=
        le_antisymm (le_of_not_gt fun h => hs ⟨p,mem_filter.mpr ⟨hp,h⟩⟩) (hf p hp).1
      have hk0 : 0 ≤ K := by simpa [merit,Clock.avg,flag] using hk ∅ (empty_subset _)
      refine le_trans (le_of_eq ?_) (mul_nonneg hM hk0)
      unfold merit Clock.avg
      rw [sum_eq_zero, zero_div]
      intro p hp
      simp [hz p hp,hz _ (c.bij.mapsTo hp)]

lemma round {c : Clock} {g f : Pair → ℝ} (hf : ∀ p ∈ c.P, f p ∈ Set.Icc (0:ℝ) 1)
    (d r : ℝ) : ∃ b ⊆ c.P,
      d * corr c g f - r * jump c f ≤ d * corr c g (flag b) - r * jump c (flag b) := by
  obtain ⟨b,hb,hmax⟩ := c.P.powerset.exists_max_image (fun b => merit c g d r (flag b))
    c.P.powerset_nonempty
  refine ⟨b,mem_powerset.mp hb,?_⟩
  rw [← merit_eq, ← merit_eq]
  simpa only [one_mul] using layer_bound (fun S h => hmax S (mem_powerset.mpr h)) zero_le_one hf

lemma corr_upper {c : Clock} {g : Pair → ℝ} {B M : ℝ}
    (hc : (c.P.card : ℝ) ≤ B * c.m) (hM : 0 < M) (hg : ∀ p ∈ c.P, |g p| ≤ M)
    (b : Finset Pair) : corr c g (flag b) ≤ B*M := by
  apply (div_le_iff₀ c.pos).mpr
  calc
    _ ≤ ∑ _p ∈ c.P, M := by
      refine sum_le_sum fun p hp => ?_
      by_cases h : p ∈ b
      · simpa [flag,h] using (abs_le.mp (hg p hp)).2
      · simpa [flag,h] using hM.le
    _ = (c.P.card:ℝ) * M := by rw [sum_const,nsmul_eq_mul]
    _ ≤ B*c.m*M := mul_le_mul_of_nonneg_right hc hM.le
    _ = _ := by ring

/-- Scaling the reward by `jump f + 1/(i+1)` makes the relative penalty diverge,
while a test exceeding ε can still be rounded with reward at least ε/2. -/
lemma cheap_of_flags (h : Limited s) (hg : Bounded s g)
    (ht : ∀ b : ℕ → Finset Pair, (∀ᶠ i in s.U, b i ⊆ (s i).P) → Slow s (fun i => flag (b i)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U, corr (s i) (g i) (flag (b i)) ≤ ε) : Cheap s g := by
  apply cheap_of_test h hg
  obtain ⟨B,_,hc⟩ := h
  obtain ⟨M,hM,hg⟩ := hg
  intro f hf hs ε he
  by_contra hn
  have hl : ∀ᶠ i in s.U, ε < corr (s i) (g i) (f i) :=
    (Ultrafilter.eventually_not.mpr hn).mono fun _ hi => lt_of_not_ge hi
  let d (i : ℕ) := jump (s i) (f i) + 1 / ((i:ℝ)+1)
  have hd (i) : 0 < d i := add_pos_of_nonneg_of_pos (jump_nonneg _ _) (by positivity)
  have hd' : Tendsto d s.U (𝓝 0) := by
    have hh := hs.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left s.Utop)
    rwa [zero_add] at hh
  have hr : ∀ᶠ i in s.U, ∃ b ⊆ (s i).P,
      d i * (ε/2) ≤ d i * corr (s i) (g i) (flag b) - ε/2 * jump (s i) (flag b) := by
    filter_upwards [hf,hl] with i hi hli
    obtain ⟨b,hb,hr⟩ := round (g := g i) hi (d i) (ε/2)
    refine ⟨b,hb,le_trans ?_ hr⟩
    have hle : jump (s i) (f i) ≤ d i := le_add_of_nonneg_right (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hli.le (hd i).le, mul_le_mul_of_nonneg_left hle he.le]
  obtain ⟨b,hb⟩ := pickU (s := s) hr
  have hsb : Slow s (fun i => flag (b i)) := by
    have hu := (hd'.mul_const (B*M)).div_const (ε/2)
    rw [zero_mul,zero_div] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun i => jump_nonneg _ _) ?_
    filter_upwards [hb,hc,hg] with i hi hci hgi
    change jump (s i) (flag (b i)) ≤ d i * (B*M) / (ε/2)
    rw [le_div_iff₀ (half_pos he)]
    have hle := corr_upper hci hM hgi (b i)
    linarith only [hi.2, mul_nonneg (hd i).le he.le, mul_le_mul_of_nonneg_left hle (hd i).le]
  obtain ⟨i,hi,hle⟩ := (hb.and (ht b (hb.mono fun _ hi => hi.1) hsb (ε/4) (by positivity))).exists
  linarith only [hi.2,mul_le_mul_of_nonneg_left hle (hd i).le,mul_pos (hd i) he,
    mul_nonneg he.le (jump_nonneg (s i) (flag (b i)))]

lemma flag_abs (a : Finset Pair) (p : Pair) : |flag a p| ≤ 1 := by
  unfold flag; split <;> simp

lemma jump_diff (a b : Finset Pair) (p q : Pair) :
    |flag (a \ b) p - flag (a \ b) q| ≤ |flag a p - flag a q| + |flag b p - flag b q| := by
  by_cases h : p ∈ a <;> by_cases h' : q ∈ a <;>
    by_cases k : p ∈ b <;> by_cases k' : q ∈ b <;> norm_num [flag,h,h',k,k']

lemma slow_diff {a b : ℕ → Finset Pair} (ha : Slow s (fun i => flag (a i)))
    (hb : Slow s (fun i => flag (b i))) : Slow s (fun i => flag (a i \ b i)) := by
  have ht := ha.add hb
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => jump_nonneg _ _) ?_
  intro i
  dsimp only [Clock.avg]
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => jump_diff _ _ _ _) (s i).pos.le

def kept (E : System) (a : Finset Pair) := E.filter fun e => dots e ⊆ a

def worth (c : Clock) (E : System) (τ : ℝ) (a : Finset Pair) :=
  ((kept E a).card - τ * a.card) / c.m

variable {D : ℝ} {n : Net D} {E : System} {c : Clock}

lemma card_le (h : Marks n E) : E.card ≤ n.P.card := by
  refine card_le_card_of_injOn (fun e => (v e 0, v e 1)) (fun _ he => h.pair he (by decide)) ?_
  intro e he f hf heq
  exact h.unique he hf (congrArg n.x heq)

lemma full (h : Marks n E) (hp : c.P = n.P) : kept E c.P = E := by
  rw [hp]
  exact filter_true_of_mem fun e he _ hpe => (dotted h).1 (mem_biUnion.mpr ⟨e,he,hpe⟩)

/-- Deleting `b` gains the charge for its dots in `a`; each lost edge is
accounted for at least once in the removed marked dots. -/
lemma gain (h : Marks n E) (hp : c.P = n.P) {a b : Finset Pair} (ha : a ⊆ c.P)
    (hb : b ⊆ c.P) (τ : ℝ) :
    worth c E τ a + corr c (fun p => τ * flag a p - flag (marked (kept E a)) p) (flag b) ≤
      worth c E τ (a \ b) := by
  have hsum : (∑ p ∈ c.P, flag b p * flag a p) = ((a ∩ b).card:ℝ) := by
    simp only [flag, mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, inter_eq_right.mpr ha, sum_boole, filter_mem_eq_inter]
  have hcard : ((a \ b).card:ℝ) + (a ∩ b).card = (a.card:ℝ) := by
    rw [← Nat.cast_add, card_sdiff_add_card_inter]
  have hd := prune_cost h hp a b ha hb
  unfold worth corr Clock.avg kept
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ c.pos.le
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (flag b _) τ, ← mul_sum, hsum]
  linarith only [hd, congrArg (τ * ·) hcard]

end PruneAux
open PruneAux

theorem prune {D : ℝ} {n : ℕ → Net D} {E : ℕ → System} (h : Limited s)
    (hn : ∀ i, Marks (n i) (E i)) (hp : ∀ i, (s i).P = (n i).P)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in s.U, δ * (s i).m ≤ (E i).card) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ (A : ℕ → Finset Pair) (F : ℕ → System),
      (∀ i, F i ⊆ E i) ∧ Live s F A τ := by
  obtain ⟨B,hB,hc⟩ := h
  obtain ⟨δ,hδ,hf⟩ := hf
  let τ := δ / (2*B)
  have hτ : 0 < τ := by unfold τ; positivity
  have hτB : τ * B = δ/2 := by unfold τ; field_simp
  let P (i : ℕ) (a : Finset Pair) := a ⊆ (s i).P
  let cost (i : ℕ) (a : Finset Pair) := jump (s i) (flag a)
  let score (i : ℕ) := worth (s i) (E i) τ
  let w (i : ℕ) := (s i).P
  have hz : ∀ᶠ i in s.U, ∀ a, P i a → 0 ≤ cost i a :=
    Eventually.of_forall fun _ _ _ => jump_nonneg _ _
  have hb : ∀ᶠ i in s.U, ∀ a, P i a → score i a ≤ B := by
    filter_upwards [hc] with i hi a _
    apply (div_le_iff₀ (s i).pos).mpr
    refine (sub_le_self _ (mul_nonneg hτ.le (Nat.cast_nonneg _))).trans (le_trans ?_ hi)
    rw [hp i]
    exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (card_le (hn i)))
  have hw : ∀ᶠ i in s.U, P i (w i) ∧ cost i (w i) = 0 ∧ δ/2 ≤ score i (w i) := by
    filter_upwards [hc,hf] with i hi hfi
    refine ⟨Finset.Subset.refl _,?_,?_⟩
    · unfold cost jump Clock.avg w
      rw [Finset.sum_eq_zero,zero_div]
      intro p hpi
      have hq : (s i).step p ∈ (s i).P := (s i).bij.mapsTo hpi
      simp [flag,hpi,hq]
    · unfold score worth w
      rw [full (hn i) (hp i),le_div_iff₀ (s i).pos]
      have he := mul_le_mul_of_nonneg_left hi hτ.le
      rw [← mul_assoc,hτB] at he
      linarith only [he,hfi]
  obtain ⟨A,t,hA,hs,ht,hopt⟩ := attain s P cost score hz ⟨B,hb⟩ ⟨w,δ/2,hw⟩
  have slow : Slow s (fun i => flag (A i)) := hs
  refine ⟨τ,hτ,A,(fun i => kept (E i) (A i)),(fun _ => Finset.filter_subset _ _),
    ⟨?_,?_,slow,?_⟩⟩
  · have hu := hopt w (hw.mono fun _ h => h.1)
      (tendsto_const_nhds.congr' (hw.mono fun _ h => h.2.1.symm)) (δ/8) (by positivity)
    have hl : ∀ᶠ i in s.U, t - δ/8 < score i (A i) :=
      ht.eventually (lt_mem_nhds (sub_lt_self _ (by positivity)))
    refine ⟨δ/4,by positivity,?_⟩
    filter_upwards [hw,hu,hl] with i hi hui hli
    have hscore : δ/4 ≤ score i (A i) := by linarith only [hi.2.2,hui,hli]
    exact ((le_div_iff₀ (s i).pos).mp hscore).trans
      (sub_le_self _ (mul_nonneg hτ.le (Nat.cast_nonneg _)))
  · filter_upwards [hA] with i hi
    refine ⟨?_,hi⟩
    intro p hpi
    obtain ⟨e,he,hpe⟩ := Finset.mem_biUnion.mp hpi
    exact (Finset.mem_filter.mp he).2 hpe
  · refine cheap_of_flags ⟨B,hB,hc⟩ ⟨τ+1,by positivity,?_⟩ ?_
    · filter_upwards with i p _
      refine (abs_sub _ _).trans (add_le_add ?_ (flag_abs _ _))
      rw [abs_mul,abs_of_pos hτ]
      exact mul_le_of_le_one_right hτ.le (flag_abs _ _)
    · intro b hb hslow ε he
      have hy : ∀ᶠ i in s.U, P i (A i \ b i) := hA.mono fun _ hi => Finset.sdiff_subset.trans hi
      have hu := hopt (fun i => A i \ b i) hy (slow_diff slow hslow) (ε/2) (half_pos he)
      have hl : ∀ᶠ i in s.U, t - ε/2 < score i (A i) :=
        ht.eventually (lt_mem_nhds (sub_lt_self _ (half_pos he)))
      filter_upwards [hA,hb,hu,hl] with i hi hbi hui hli
      unfold score at hui hli
      linarith only [gain (hn i) (hp i) hi hbi τ,hui,hli]

end Erdos104.T
