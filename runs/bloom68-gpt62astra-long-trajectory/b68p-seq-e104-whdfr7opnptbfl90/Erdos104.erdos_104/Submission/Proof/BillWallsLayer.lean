import Submission.Proof.BillWallsBudget
import Submission.Proof.MinorExtract
import Submission.Proof.StaticPayoffOrdinary

/-! # From the hereditary one-place input to a single bill-paying restriction
No long edge, sampled partner, or high-load endpoint is an input. All three
pair projections and both field coordinates are those of the supplied frame. -/
namespace BillWalls
noncomputable section
open Audit104 Audit104.Height Audit104.FollowForce Audit104.FollowLocal Audit104.PoleLayer Finset
open scoped Classical
universe u i j

abbrev Tail (f : ℕ → ℝ) := ∀ ρ : ℝ, 0 < ρ → ∃ m : ℕ, ∀ n ≥ m, f n ≤ ρ*(n:ℝ)^2

def tolerance : ℝ := 1/4

variable {F : Type u} {I : Type i} {E : Type j} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
  [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] [Fintype E]

/-- Keep the actual model, hub, axis, and graph fixed even as `k` varies. -/
structure Core (P : Prices) (D : Frame I E F) (n : ℕ) (J : ℝ) (r : Hub) (a : Axis) (G : Finset E) : Prop where
  fits : D.n ≤ n
  cap : D.Caps ℂ (P.C*J)
  positive : 0 < J
  long : G ⊆ (D.selectedModel ℂ tolerance r a).longSites P.L (P.a/4*J)
  large : P.coreRate*(n:ℝ)^2 ≤ G.card
  minimum : ∀ i, ((D.nominate r).T.incident G i).Nonempty → P.coreRate*n ≤ (((D.nominate r).T.incident G i).card:ℝ)
  loaded : ∀ i, ((D.nominate r).T.incident G i).Nonempty → let M := D.selectedModel ℂ tolerance r a
    P.load*n*J ≤ (∑ l ∈ M.layers, (M.neighbors G P.L l i).card : ℕ)

omit [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] [Fintype E] in
private theorem nominated_pins (D : Frame I E F) (r : Hub) : (D.nominate r).T.pins.card ≤ D.n := by
  simpa only [Frame.n,Frame.nominate_pool] using card_le_card (D.nominate r).within

omit [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] [Fintype E] in
theorem ends_fit (D : Frame I E F) (r : Hub) : (D.nominate r).T.ends.card ≤ D.n :=
  (card_le_card (subset_union_right (s₁ := (D.nominate r).T.hubs))).trans (nominated_pins D r)

omit [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] in
theorem site_capacity (D : Frame I E F) : Fintype.card E ≤ D.n^2 :=
  D.T.sites_le.trans (Nat.pow_le_pow_left (ends_fit D .first) 2)

/-- `ε` is the calibration floor on the active frame of width `D.n`.
`P.η` is the retained mark floor relative to the original width `n`.
In particular no equality of those widths or densities is presupposed. -/
def Initializes (P : Prices) (N : ℕ) (ε : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ {F : Type u} {I : Type i} {E : Type j} [Field F] [CharZero F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] [Fintype E] (D : Frame I E F) (O : MinorExtract.Ordinary D)
    {n : ℕ} {J : ℝ}, N ≤ n → D.n ≤ n → P.η*(n:ℝ)^2 ≤ Fintype.card E → O.Matched →
    D.Calibration ℂ ε P.C J → D.UniformMixed ℂ f → ∃ r a G, Core P D n J r a G

/-- Pay `PoorCarriers 128` statically. Choose the explicit large-class tail
at `δ = a/(20C)` before field, place, seed arity, or batch size. We only
use the bill/caps of `follow_of_static`; thus there is no positivity or
monotonicity requirement on its existential long-edge cutoff. -/
theorem setup : ∃ Q : ℕ, 0 < Q ∧ ∀ {ε η C : ℝ} {f : ℕ → ℝ}, 0 < ε → 0 < η → 0 < C → Tail f →
    ∃ (P : Prices) (N : ℕ), P.a = rate ε Q ∧ P.C = C ∧ P.η = η ∧
      (∀ m ≥ P.L, f m ≤ (P.a/(20*P.C))^2*(m:ℝ)^2) ∧ Initializes.{u,i,j} P N ε f := by
  obtain ⟨Q,hQ,force⟩ := MinorExtract.follow_of_static.{u,0,i,j}
  refine ⟨Q,hQ,?_⟩; intro ε η C f he hη hC tail
  let a := rate ε (Q:ℝ)
  have ha : 0 < a := div_pos he (by positivity)
  let δ := a/(20*C)
  have hδ : 0 < δ := div_pos ha (by positivity)
  obtain ⟨L,htail⟩ := tail (δ^2) (by positivity)
  let P : Prices := ⟨a,C,η,L+1,ha,hC,hη,Nat.succ_pos _⟩
  have ht (m : ℕ) (hm : P.L ≤ m) := htail m ((Nat.le_succ L).trans hm)
  obtain ⟨N,_,bill⟩ := force (StaticPayoff.poor_carriers 128) he hC (show 0<tolerance by norm_num [tolerance])
    (show tolerance < 1/2 by norm_num [tolerance]) tail
  refine ⟨P,ambientStart η N,rfl,rfl,rfl,ht,?_⟩
  intro F I E _ _ _ _ _ _ _ D O n J hn fits den gen cal mix
  have hm : η*(n:ℝ)^2 ≤ (D.n:ℝ)^2 := den.trans (by exact_mod_cast site_capacity D)
  obtain ⟨r,ax,caps,pays,_⟩ := bill D O (active_large hη hn hm) gen cal mix
  let M := D.selectedModel ℂ tolerance r ax
  have hlong := M.dense_bill_longEdges (D.model_onePlace _ tolerance r ax mix) (nominated_pins D r)
    ha hC cal.scale_pos hδ.le (show 20*δ*C ≤ a by dsimp only [δ]; field_simp; linarith) ht caps pays
  have ambient : P.longRate*(n:ℝ)^2 ≤ (M.longEdges P.L (P.a/4*J)).card := by
    rw [Prices.longRate,mul_assoc]; exact (mul_le_mul_of_nonneg_left hm (by dsimp [P]; positivity)).trans hlong
  obtain ⟨G,sub,large,load⟩ := M.prune_longEdges ((nominated_pins D r).trans fits)
    (show 0 ≤ P.a/4*J by have := cal.scale_pos; dsimp only [P]; positivity) P.long_pos.le ambient
  refine ⟨r,ax,G,fits,cal.caps,cal.scale_pos,sub,large.trans (Nat.cast_le.mpr card_image_le),fun i hi ↦ (load i hi).1,?_⟩
  intro i hi; exact (le_of_eq (by dsimp only [Prices.load,Prices.coreRate]; ring)).trans (load i hi).2

end
end BillWalls
