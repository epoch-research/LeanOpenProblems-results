import Mathlib
import Submission.E101.Extract.CuspSmallRank
import Submission.E101.Extract.CuspSmallTree

/-! # Good paths on the candidate-pair tree

Work in units of rows, so the charge at an internal node is `#s * J(s)`.
Discard a subtree at its first bad node. The induction carries the number
of surviving rows, the lost mass charged to candidate area, and their log
path length. In particular the information charges are on ordinary node
rows, *not* on an experiment conditioned on survival.
-/
namespace E101.CuspSmall

noncomputable section
open Finset Real E101.CuspInfo
open scoped Classical

variable {ρ K : Type*} {N : ℕ}

/-- The diagonal pairs see the same bit; only the receiver's information is billed. -/
def nodeInfo (F : Roles ρ N) (s : Finset ρ) (d : Sender) (T : ρ → Bool) : ℝ :=
  cutInfo s (F .fst false) (F .snd false) d T + cutInfo s (F .fst true) (F .snd true) d T

lemma nodeInfo_recv (F : Roles ρ N) (s : Finset ρ) (d : Sender) (T : ρ → Bool) :
    nodeInfo F s d T = mutualInfo s (F (other d) false) T + mutualInfo s (F (other d) true) T := by
  cases d <;> rfl

def bill (F : Roles ρ N) (t : CuspInfo.Tree ρ) (s : Finset ρ) : ℝ :=
  t.sumInternal s (fun u d T => (u.card:ℝ)*nodeInfo F u d T)

lemma bill_cut (F : Roles ρ N) (s : Finset ρ) (d : Sender) (T : ρ → Bool) (lo hi : CuspInfo.Tree ρ) :
    bill F (.cut d T lo hi) s = s.card*nodeInfo F s d T +
      bill F lo (fiber s T false) + bill F hi (fiber s T true) := rfl

lemma bill_nonneg (F : Roles ρ N) (t : CuspInfo.Tree ρ) (s : Finset ρ) : 0 ≤ bill F t s := by
  induction t generalizing s with
  | leaf => exact le_rfl
  | cut d T lo hi il ir =>
    rw [bill_cut, nodeInfo_recv]; exact add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (mutualInfo_nonneg ..) (mutualInfo_nonneg ..))) (il _)) (ir _)

private lemma bill_scale (F : Roles ρ N) (t : CuspInfo.Tree ρ) (s : Finset ρ) {m : ℝ} (hm : m ≠ 0) :
    bill F t s = m*(t.sumInternal s (fun u d T => (u.card:ℝ)/m * cutInfo u (F .fst false) (F .snd false) d T) +
      t.sumInternal s (fun u d T => (u.card:ℝ)/m * cutInfo u (F .fst true) (F .snd true) d T)) := by
  induction t generalizing s with
  | leaf => simp [bill, CuspInfo.Tree.sumInternal]
  | cut d T lo hi il ir =>
    rw [bill_cut, il, ir]; simp only [CuspInfo.Tree.sumInternal, nodeInfo]; field_simp; ring

/-- The *same* certified tree spends at most the checked two-pair root budget. -/
theorem Certified.bill_budget [LT K] {F : Roles ρ N} {t : CuspInfo.Tree ρ} {s : Finset ρ}
    (cert : Certified K F t s) (hn : s.Nonempty)
    (diagonal : ∀ i, Set.InjOn (joint (F .fst i) (F .snd i)) s) :
    bill F t s ≤ s.card*(2*log (1/density s N)) := by
  have hx (d i) : (s.image (F d i)).card ≤ N := by simpa using card_le_univ (s.image (F d i))
  rw [bill_scale F t s (m := s.card) (Nat.cast_ne_zero.mpr hn.card_pos.ne')]
  exact mul_le_mul_of_nonneg_left (t.diagonal_budget hn _ _ _ _ (cert.readable false) (cert.readable true)
    (diagonal false) (diagonal true) (hx .fst false) (hx .snd false) (hx .fst true) (hx .snd true))
    (Nat.cast_nonneg _)

/-- Relative log cost of a rare good child; the common child costs at most the minority mass. -/
def logFactor (a : ℝ) := 1 + 2*log (1/a)

def pathRate (a : ℝ) := (512/a^4)*logFactor a

lemma logFactor_nonneg {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : 0 ≤ logFactor a := by
  unfold logFactor; linarith only [log_nonneg ((one_le_div ha).mpr h1)]

lemma pathRate_nonneg {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : 0 ≤ pathRate a :=
  mul_nonneg (by positivity) (logFactor_nonneg ha h1)

private lemma edge {a m k g : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hk : 0 < k) (hkm : k ≤ m)
    (hg : 0 ≤ g) (hgl : g ≤ k) (jump : 0 < g → a^2*m ≤ k) :
    g*(log m-log k) ≤ m-k ∧ g*(log m-log k) ≤ 2*log (1/a)*k := by
  have hm := hk.trans_le hkm
  have hpos := div_pos hm hk
  have he := mul_le_mul_of_nonneg_right hgl (sub_nonneg.mpr (log_le_log hk hkm))
  rw [← log_div hm.ne' hk.ne'] at he ⊢
  constructor
  · apply he.trans
    calc k*log (m/k) ≤ k*(m/k-1) := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hpos) hk.le
         _ = m-k := by field_simp
  · by_cases hp : 0 < g
    · have hratio : m/k ≤ (1/a)^2 := by
        rw [div_le_iff₀ hk, div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (sq_pos_of_pos ha)]
        linarith only [jump hp]
      have hh := log_le_log hpos hratio
      rw [log_pow, Nat.cast_ofNat] at hh
      exact he.trans ((mul_le_mul_of_nonneg_left hh hk.le).trans_eq (mul_comm ..))
    · rw [le_antisymm (le_of_not_gt hp) hg, zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) (log_nonneg ((one_le_div ha).mpr h1))) hk.le

private lemma edges {a m l r p q : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hl : 0 < l) (hr : 0 < r)
    (hm : l+r=m) (hp : 0 ≤ p) (hpl : p ≤ l) (hq : 0 ≤ q) (hqr : q ≤ r)
    (jl : 0 < p → a^2*m ≤ l) (jr : 0 < q → a^2*m ≤ r) :
    p*(log m-log l) + q*(log m-log r) ≤ logFactor a * min l r := by
  have el := edge ha h1 hl (by linarith : l ≤ m) hp hpl jl
  have er := edge ha h1 hr (by linarith : r ≤ m) hq hqr jr
  unfold logFactor; rcases le_total l r with hh | hh
  · rw [min_eq_left hh]; linarith only [el.2,er.1,hm]
  · rw [min_eq_right hh]; linarith only [er.2,el.1,hm]

/-- Payment in row units: the rarer child size, not its squared probability. -/
private lemma pay [LinearOrder K] {F : Roles ρ N} {s : Finset ρ} {d : Sender} {T : ρ → Bool}
    (cut : Ordered K s (F (other d)) (F d) T) {C : Frame N} (cov : C.Covers s F)
    (inj : ∀ j, Set.InjOn (joint (F j false) (F j true)) s) {a : ℝ}
    (ha : 0 < a) (h1 : a ≤ 1) (good : C.Good a s) :
    logFactor a * min ((fiber s T false).card:ℝ) (fiber s T true).card ≤
      pathRate a * (s.card * nodeInfo F s d T) := by
  have hn := (cut.nonempty false).mono (fiber_subset s T false)
  have hm : (0:ℝ) < s.card := Nat.cast_pos.mpr hn.card_pos
  have hc := cut.charge (cov (other d)) (inj _) (Frame.good_square cov hn inj ha.le good _)
  rw [← nodeInfo_recv] at hc
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hm.le) (pathRate_nonneg ha h1))
  apply le_of_eq
  rw [law, law, min_div_div_right hm.le]; unfold pathRate; field_simp

/-- `g` counts rows surviving to singleton leaves without a bad ancestor. -/
private structure Kept (a area m cost g : ℝ) : Prop where
  nonneg : 0 ≤ g
  le_rows : g ≤ m
  good : 0 < g → a*area ≤ m
  loss : m-g ≤ a*area
  work : g*log m ≤ pathRate a*cost

private lemma stop_bad {F : Roles ρ N} {s : Finset ρ} (t : CuspInfo.Tree ρ) {C : Frame N}
    {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (bad : ¬ C.Good a s) :
    Kept a C.area s.card (bill F t s) 0 := by
  refine ⟨le_rfl, Nat.cast_nonneg _, by simp, ?_, ?_⟩
  · simpa only [sub_zero] using (lt_of_not_ge bad).le
  · simpa only [zero_mul] using mul_nonneg (pathRate_nonneg ha h1) (bill_nonneg F t s)

/-- Unnormalized path ledger. Lost mass is bounded by `a` times the candidate
area of this subtree, not by a fresh copy of root area at every depth. -/
private theorem paths [LinearOrder K] {F : Roles ρ N} {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1)
    (t : CuspInfo.Tree ρ) (s : Finset ρ) (C : Frame N) (cert : Certified K F t s)
    (cov : C.Covers s F) (inj : ∀ j, Set.InjOn (joint (F j false) (F j true)) s) (hn : s.Nonempty) :
    ∃ g, Kept a C.area s.card (bill F t s) g := by
  induction t generalizing s C with
  | leaf =>
    by_cases good : C.Good a s
    · have he : s.card = 1 := le_antisymm cert hn.card_pos
      refine ⟨s.card, Nat.cast_nonneg _, le_rfl, fun _ => good, ?_, ?_⟩
      · rw [sub_self]; exact mul_nonneg ha.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      · simp [he, bill, CuspInfo.Tree.sumInternal]
    · exact ⟨0,stop_bad _ ha h1 good⟩
  | cut d T lo hi il ir =>
    by_cases good : C.Good a s
    swap
    · exact ⟨0,stop_bad _ ha h1 good⟩
    obtain ⟨cut,cl,cr⟩ := cert
    obtain ⟨bit,hb⟩ := cut.partition
    have cinj (b j) := (inj j).mono (show ↑(fiber s T b) ⊆ (s : Set ρ) from fiber_subset ..)
    obtain ⟨p,lp⟩ := il _ _ cl (cov.child hb false) (cinj false) (cut.nonempty false)
    obtain ⟨q,rq⟩ := ir _ _ cr (cov.child hb true) (cinj true) (cut.nonempty true)
    have hm : ((fiber s T false).card:ℝ) + (fiber s T true).card = s.card := by exact_mod_cast card_branches s T
    have jump (b) := Frame.child_jump cov inj hb b (cut.nonempty b) ha.le
    have ee := edges ha h1 (Nat.cast_pos.mpr (cut.nonempty false).card_pos)
      (Nat.cast_pos.mpr (cut.nonempty true).card_pos) hm lp.nonneg lp.le_rows rq.nonneg rq.le_rows
      (fun h => jump false (lp.good h)) (fun h => jump true (rq.good h))
    have paid := ee.trans (pay cut cov inj ha h1 good)
    refine ⟨p+q, add_nonneg lp.nonneg rq.nonneg, by linarith only [hm,lp.le_rows,rq.le_rows],
      fun _ => good, ?_, ?_⟩
    · rw [← C.area_children d bit]; linarith only [lp.loss,rq.loss,hm]
    · rw [bill_cut]; linarith only [paid,lp.work,rq.work]

/-- Consequence of the two stopping estimates, exposed without any good-path
or entropy assumption. `R` need not itself have uniform marginal labels. -/
theorem Certified.path_bound [LinearOrder K] {F : Roles ρ N} {t : CuspInfo.Tree ρ} {R : Finset ρ}
    (cert : Certified K F t R) (hn : R.Nonempty)
    (inj : ∀ j, Set.InjOn (joint (F j false) (F j true)) R)
    (diag : ∀ i, Set.InjOn (joint (F .fst i) (F .snd i)) R)
    {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (harea : a*(N:ℝ)^2 ≤ R.card/2) :
    log R.card ≤ 4*pathRate a*log (1/density R N) := by
  let C : Frame N := fun _ => univ
  have cov : C.Covers R F := fun _ _ _ _ => mem_univ _
  obtain ⟨g,hg⟩ := paths ha h1 t R C cert cov inj hn
  have eqn : C.area = (N:ℝ)^2 := by simp [Frame.area, C, sq]
  have hloss := hg.loss; rw [eqn] at hloss
  have hhalf : (R.card:ℝ)/2 ≤ g := by linarith only [hloss,harea]
  have hlog : 0 ≤ log (R.card:ℝ) := log_nonneg (by exact_mod_cast hn.card_pos)
  have paid := ((mul_le_mul_of_nonneg_right hhalf hlog).trans hg.work).trans
    (mul_le_mul_of_nonneg_left (cert.bill_budget hn diag) (pathRate_nonneg ha h1))
  apply le_of_mul_le_mul_right (a := (R.card:ℝ)) _ (Nat.cast_pos.mpr hn.card_pos)
  linarith only [paid]

end
end E101.CuspSmall
