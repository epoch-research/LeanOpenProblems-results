import Submission.E66PaidMediumBudget
import Submission.E66Assemble

/-! # From the physical row bill to the global near and medium receivers

The ordinary target determines both sites. In particular the assembler's near set
uses `n.log2`, identified with the paid dyad `k` by band membership.
-/
noncomputable section
namespace E66PaidMedium
open E66Layout E66Layout.SitePlan E66Calendar E66PhysicalPay E66Incidence E66RowLocal
open E66Near E66NearCaps E66Medium E66Certificate Filter Asymptotics

variable {P : SitePlan} {C : Shape} {f : Bill} {T : E66Time.Calendar} {level : ℕ → ℕ}

/-- The receiver works for any near degree with the assembler's numerical scale;
`E66NearGlue.degree_bigO` supplies that field at the tuned degree, independently of
which deterministic near mask is used. All three matrix fields are constructed. -/
def nearGatesOfScale (g : Grid P) (pay : Paid P C f) (sched : P.layout = C.layout)
    (priced : P = P.withModelPrices) (active : ∀ t, firstLinks (P.layout t) 32 ⊆ P.active t)
    (mono : Monotone P.era) (calendar : ∀ᶠ k in atTop, NearDyad P k)
    {D : ℕ → ℕ} (scale : (fun k => (D k : ℝ)) =O[atTop] quadScale) : E66Assemble.NearGates P D where
  m := f.m
  b := f.b
  loss := fun k => (loss f k : ℝ)
  del := fun _ _ => Policy.closeDel P.layout
  cells := by
    filter_upwards [calendar,pay.sites] with k hk hs n hn
    simpa only [E66Assemble.near,E66Medium.band_log2 hn] using
      near_cells g pay sched priced active mono hk (Finset.mem_Ico.mp hn).2 hs
  cost := near_cost pay
  degree_scale := scale

/-- The concrete medium degree includes *all* old epochs through the end of the
represented round, not just the maximum number of epochs in one round. -/
abbrev mediumDegree (C : Shape) (f : Bill) (k : ℕ) :=
  degree (f.m k) (f.b k) (E66Time.first C.count (k.log2+1))

/-- The f119 certificate for the installed 128-width read and the physical 12-cut.
The numerical calendar and layout schedule agree in round counts (`rounds` is `rfl`
for the physical factory). Neither a tail nor a cost asymptotic is an input. -/
theorem certificate (g : Grid P) (pay : Paid P C f) (sched : P.layout = C.layout)
    (priced : P = P.withModelPrices) (active : ∀ t, firstLinks (P.layout t) 32 ⊆ P.active t)
    (extra : ∀ t, topSlot P (Policy.span C) t ∈ P.extra t)
    (he : P.era = T.era) (hq : ∀ t, (P.layout t).period = T.Q t)
    (rounds : T.N = C.count) (geom : T.Geometry (E66Time.width level))
    (hj : ∀ i, level i ≤ i) (hd : E66Time.PolyBound (E66Time.pieces level))
    (hN : E66Time.PolyBound T.N) (hL : E66Time.PolyBound T.L)
    (space : ∀ᶠ r in atTop, (r+1)^4 ≤ T.L r) :
    Bad1Certificate P (Policy.few P.layout) (mediumDegree C f) := by
  have mono : Monotone P.era := he ▸ T.era_mono
  unfold mediumDegree
  rw [← rounds]
  apply certificate_of_time (delAt := fun _ _ => Policy.closeDel P.layout) (span := Policy.span C)
    (loss := fun k => (loss f k : ℝ)) he hq geom hj hd hN hL space
  · rw [rounds]; exact medium_slow pay
  · filter_upwards [pay.sites] with k hs n hn
    exact medium_cells g pay sched priced active mono (Finset.mem_Ico.mp hn).2 hs
  · apply Eventually.of_forall
    intro k n _ a ha
    have ord := mono (ordered (medium_sub _ _ _ _ ha)).le
    have few := (mem_medium.mp ha).2.2.2
    refine ⟨⟨sched ▸ C.half_monotone ord,?_⟩,extra _⟩
    change 2*(P.layout _).half - Policy.span C _ ≤ 2*(P.layout _).half
    rw [sched] at few ⊢
    exact Policy.few_top ord few

end E66PaidMedium
