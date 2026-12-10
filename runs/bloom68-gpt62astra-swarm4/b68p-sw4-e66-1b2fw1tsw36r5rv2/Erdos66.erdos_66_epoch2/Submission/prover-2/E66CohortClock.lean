import Submission.E66CohortStage
import Submission.E66Slow

/-! Quantifier order: one tape, one inner clock, all finite stage costs, THEN
one outer clock. `birth` is a least *round*, not a least edge or sort visit. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort
open E66DynamicSigns E66SlopeIDs Filter Finset
abbrev Clock := E66Slow.Clock 4

def TapeLaw (ω : RowTape) : Prop := ∀ (n) (p : Pattern (n/32))
    (J : ZMod (2*2^(32+n))) (a b : ℕ),
    |((∑ i ∈ SignBalance.tagInterval (2*2^(32+n)) a b, mixed p ω J i : ℤ) : ℝ)| ≤
      4*((2:ℝ)^(32+n)/2^(n/32))+4

def setting (q : Requests) (shape : Clock) (s : ℕ) : Spec := ⟨s,shape (s+4),q⟩

structure Factory (q : Requests) where
  tape : RowTape
  balanced : TapeLaw tape
  shape : Clock
  tag : Clock
  stage : ∀ s, Stage (setting q shape s) tape
  rows_fit : ∀ᶠ s : ℕ in atTop, (setting q shape s).R ≤ (s-32)/32
  budget : ∀ᶠ n : ℕ in atTop, ∀ s ≤ tag (n+4)+4, (stage s).cost ≤ n

/-- No boundedness, monotonicity or effectiveness is required of the size knobs. -/
theorem Factory.exists_of_supplies (branch : BranchAPI) (ap : GapAPI) (q : Requests) : Nonempty (Factory q) := by
  obtain ⟨ω,hω⟩ := exists_explicit_tape (·/32) (fun _ => le_rfl)
  obtain ⟨shape,hs⟩ := E66Slow.exists_clock (fun k => 32+32*(2*(4*2^k)^2)) 4 0
  let stage (s : ℕ) := Stage.prepare branch ap (setting q shape s) ω
  obtain ⟨tag,ht⟩ := E66Slow.exists_clock (fun s => (stage s).cost) 4 4
  refine ⟨⟨ω,hω,shape,tag,stage,?_,ht⟩⟩
  filter_upwards [hs] with s hs
  have hb := hs (shape (s+4)) (by omega)
  change 2*(4*2^(shape (s+4)))^2 ≤ (s-32)/32
  omega

def Factory.of_supplies (branch : BranchAPI) (ap : GapAPI) (q : Requests) : Factory q :=
  (Factory.exists_of_supplies branch ap q).some

namespace Factory
variable {q : Requests} (F : Factory q)

def level (n : ℕ) := F.shape (F.tag n)
theorem level_le (n : ℕ) : F.level n ≤ n := (F.shape.le_round _).trans (F.tag.le_round _)
theorem level_mono : Monotone F.level := F.shape.mono.comp F.tag.mono
theorem level_grows : Tendsto F.level atTop atTop := F.shape.grows.comp F.tag.grows

theorem level_step (n : ℕ) : F.level (n+1) = F.level n ∨ F.level (n+1) = F.level n+1 := by
  rcases F.tag.step (by decide) n with h|h
  · left; simp [level,h]
  · simpa only [level,h] using F.shape.step (by decide) (F.tag n)

theorem level_space (n : ℕ) : F.level (n+2) ≤ F.level n+1 := by
  exact (F.shape.mono (F.tag.within (by omega : n+2 ≤ n+4))).trans (F.shape.within (by omega))

def width (n : ℕ) := 2 ^ widthExp F.level n
/-- All widths possibly present at a physical round, including the new widths
in a partial round. An unused natural width is assigned stage 0 by convention. -/
def Seen (n bits : ℕ) := bits = F.width n ∨ bits = F.width (n+1)

def birth (bits : ℕ) : ℕ := by
  classical exact if H : ∃ n, F.Seen n bits then Nat.find H else 0

theorem birth_spec {n b : ℕ} (hb : F.Seen n b) : F.Seen (F.birth b) b ∧ F.birth b ≤ n := by
  classical
  have H : ∃ n, F.Seen n b := ⟨_,hb⟩
  simpa only [birth,dif_pos H] using And.intro (Nat.find_spec H) (Nat.find_min' H hb)

private theorem seen_log {n b : ℕ} (hb : F.Seen n b) :
    widthExp F.level n = b.log2 ∨ widthExp F.level (n+1) = b.log2 := by
  rcases hb with rfl|rfl <;> simp [width,Nat.log2_two_pow]

/-- The last possible query in the ENTIRE width cohort is at most two rounds
after its first appearance, irrespective of permutations or layout repetitions. -/
theorem span {n b : ℕ} (hb : F.Seen n b) : n ≤ F.birth b+2 :=
  cohort_span F.level F.level_le (fun t => by rcases F.level_step t with h|h <;> omega)
    F.level_space (F.seen_log (F.birth_spec hb).1) (F.seen_log hb)

def birthTag (b : ℕ) := F.tag (F.birth b)
abbrev spec (b : ℕ) := setting q F.shape (F.birthTag b)
def cohort (b : ℕ) : Stage (F.spec b) F.tape := F.stage (F.birthTag b)
def guard (b : ℕ) := (F.spec b).h
def prime (b : ℕ) := (F.cohort b).p b
instance primeFact (b : ℕ) : Fact (F.prime b).Prime := (F.cohort b).factPrime b

theorem birthTag_le {n b : ℕ} (hb : F.Seen n b) : F.birthTag b ≤ F.tag n := F.tag.mono (F.birth_spec hb).2

theorem lookahead {n b t : ℕ} (hb : F.Seen n b) (ht : t ≤ n+1) : F.tag t ≤ F.birthTag b+1 :=
  F.tag.within (by have := F.span hb; omega)

theorem tag_dvd_guard {n b t : ℕ} (hb : F.Seen n b) (ht : t ≤ n+1) : 2^(F.tag t) ∣ F.guard b := by
  apply pow_dvd_pow; have := F.lookahead hb ht
  change F.tag t ≤ F.birthTag b + 4 + q.extraGuard (F.birthTag b); omega

theorem tag_le_pitch {n b t : ℕ} (hb : F.Seen n b) (ht : t ≤ n+1) : 2^(F.tag t) ≤ (F.spec b).Q :=
  Nat.pow_le_pow_right (by decide) ((F.lookahead hb ht).trans (by change F.birthTag b+1 ≤ F.birthTag b+4; omega))

theorem slots_le {n b : ℕ} (hb : F.Seen n b) : 4*2^(F.level n) ≤ (F.spec b).P := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  exact F.shape.mono ((F.lookahead hb n.le_succ).trans (by omega))

theorem tag_birth_eventually (s : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ b, F.Seen n b → s ≤ F.birthTag b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (F.tag.grows.eventually_ge_atTop s)
  filter_upwards [eventually_ge_atTop (N+2)] with n hn b hb
  exact hN _ (by have := F.span hb; omega)

theorem need_le_log_at {n b : ℕ} (hb : F.Seen n b) (hb' : (F.stage (F.tag n)).cost ≤ n) :
    (F.stage (F.tag n)).need ≤ b.log2 := by
  have hc : F.tag n + (F.stage (F.tag n)).need ≤ n := by
    exact (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)).trans hb'
  have hl := F.shape.le_round (F.tag n)
  have hd : (F.stage (F.tag n)).need ≤ widthExp F.level n := by
    change F.level n ≤ F.tag n at hl; unfold widthExp; omega
  have he : widthExp F.level n ≤ widthExp F.level (n+1) := by
    have hs := F.level_step n; unfold widthExp; omega
  rcases F.seen_log hb with e|e
  · exact hd.trans e.le
  · exact (hd.trans he).trans e.le

private theorem budget_birth {N n b : ℕ} (H : ∀ n ≥ N, ∀ s ≤ F.tag (n+4)+4, (F.stage s).cost ≤ n)
    (hn : N+2 ≤ n) (hb : F.Seen n b) : (F.cohort b).cost ≤ F.birth b := by
  have hs := F.span hb
  apply H _ (by omega)
  exact (F.tag.mono (show F.birth b ≤ F.birth b+4 by omega)).trans (by omega)

/-- Eventual at first use, not a prime replacement after the width has been in
use for some rounds. Both bounds consequently hold for every later visit. -/
theorem eventually_fit : ∀ᶠ n : ℕ in atTop, ∀ b, F.Seen n b →
    (F.cohort b).cost ≤ F.birth b ∧ (F.cohort b).need ≤ 2^b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 F.budget
  filter_upwards [eventually_ge_atTop (N+2)] with n hn b hb
  have hc := F.budget_birth hN hn hb
  exact ⟨hc,((F.need_le_log_at (F.birth_spec hb).1 hc).trans (Nat.log2_le_self _)).trans Nat.lt_two_pow_self.le⟩

/-- Even on unused natural widths the fallback stage is fitted for large bits. -/
theorem eventually_fit_bits : ∀ᶠ b : ℕ in atTop, (F.cohort b).need ≤ 2^b := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 F.eventually_fit
  filter_upwards [eventually_gt_atTop (2^(N+1)), eventually_ge_atTop ((F.stage (F.tag 0)).need)] with b hb hh
  by_cases ex : ∃ n, F.Seen n b
  · obtain ⟨n,h⟩ := ex
    apply (hN n ?_ b h).2
    by_contra! hn
    have he : ∀ i ≤ N+1, F.width i ≤ 2^(N+1) := fun i hi =>
      Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans hi)
    rcases h with e|e <;> rw [e] at hb
    · exact hb.not_ge (he n (by omega))
    · exact hb.not_ge (he (n+1) (by omega))
  · have hb0 : F.birth b = 0 := dif_neg ex
    exact (congrArg (fun n => (F.stage (F.tag n)).need) hb0).le.trans (hh.trans Nat.lt_two_pow_self.le)

end Factory
end E66Cohort
