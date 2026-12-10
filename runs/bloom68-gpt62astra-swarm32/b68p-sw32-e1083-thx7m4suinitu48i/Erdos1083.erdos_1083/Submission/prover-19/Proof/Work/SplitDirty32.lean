import Submission.Proof.Work.PolarInputs32
import Submission.Proof.Work12.SplitPacking

/-! # Strict leaves of the split polar induction

Each selected edge lies in the parent's ordinary mask. A promoted query has an
actual donor among those edges; a maximal null exempting the query would already
have exempted the donor. Only the residual child's ordinary count uses the
smaller-radius hypothesis.
-/

noncomputable section
namespace Erdos1083.PolarPeel32
open Finset PolarClaims5 PolarForest32 QuadraticMap

section Selection
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {B : LinearMap.BilinForm ℝ V} {d e f r R L M k : ℕ}
  {Cn : ℕ → Space V → Prop} {Xc Yc X Y : Finset (Space V)}
  {E : Finset (Space V × Space V)}

private theorem rich_of_subfamily {a S T : ℕ} {J : Space V} (hY : Yc ⊆ Y)
    (hR : R ≤ S) (hL : L ≤ T) (hr : Rich Yc a S T J) : Rich Y a R L J := calc
  L * R^(a-1) ≤ T * S^(a-1) := Nat.mul_le_mul hL (Nat.pow_le_pow_left hR _)
  _ < (inside Yc J).card := hr
  _ ≤ (inside Y J).card := card_le_card fun _ h =>
    mem_inside.mpr ⟨hY (mem_inside.mp h).1, (mem_inside.mp h).2⟩

/-- Containment of just the selected queries in the higher-order ordinary mask. This
uses `rich_up` even when the promoted shore has only one power of budget left. -/
theorem split_queries_sub_ordinary (C : PeelCert Cn d e r Xc) (hscale : R ≤ M*r)
    (hX : Xc ⊆ X) (hY : Yc ⊆ Y) (hk : e+k < d) (hel : E ⊆ ordinary B d e f R L X Y) :
    queries C k (Perp B) E Yc ⊆ ordinary B d (e+k) f (expansion d M * R)
      (L * expansion d M) (batch C k) Yc := by
  intro z hz
  obtain ⟨hz₁,hz₂,hp⟩ := mem_flags.mp (queries_sub C hz)
  refine mem_flags.mpr ⟨hz₁,hz₂,hp,?_⟩
  rintro ⟨J,hJ,h₁,h₂,hrx,hry⟩
  obtain ⟨t,_,ht,_,_,x,hx,hxy⟩ := (mem_queries C).mp hz
  have hxt : x ≤ t.space := (OwnPeel.mem_trace.mp hx).2.2
  have htJ : t.space ≤ J := ht ▸ h₁
  have hL : L ≤ L * expansion d M := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left L (expansion_pos d M)
  exact (mem_flags.mp (hel hxy)).2.2.2 ⟨J,hJ,hxt.trans htJ,h₂,rich_up C hscale hX hk hrx,
    rich_of_subfamily hY (expansion_le_scale d M R) hL hry⟩

private theorem perp_flip_eq (hs : B.IsSymm) : flip (Perp B) = Perp B := by
  funext U S
  apply propext
  change Perp B S U ↔ Perp B U S
  rw [perp_iff, perp_iff]
  exact ⟨fun h u hu s hs' => hs.eq_iff.mp (h s hs' u hu),
    fun h s hs' u hu => hs.eq_iff.mp (h u hu s hs')⟩

private theorem transpose_eligible (hs : B.IsSymm) (hel : E ⊆ ordinary B d e f R L X Y) :
    transpose E ⊆ ordinary B d f e R L Y X := by
  rintro ⟨y,x⟩ h
  obtain ⟨hx,hy,hp,hn⟩ := mem_flags.mp (hel (mem_transpose.mp h))
  refine mem_flags.mpr ⟨hy,hx,?_,?_⟩
  · exact (congrFun (congrFun (perp_flip_eq hs) y) x) ▸ hp
  · rintro ⟨J,hJ,hyJ,hxJ,hry,hrx⟩
    exact hn ⟨J,hJ,hxJ,hyJ,hrx,hry⟩

end Selection

section Pricing
variable {d e f L M k : ℕ} {ε : ℝ}

/-- Uniform query bound before choosing a parent, a packet, or a particular peel.
It will be used again after exchanging the two shores. -/
private def QueryBound (d e f L M k : ℕ) (ε H : ℝ) : Prop :=
  ∀ (i : SplitInput RealCanon d e f L) {r : ℕ} {Xc Yc : Finset (Space i.A.V)}
    (C : PeelCert (RealCanon (associated i.A.Q)) d e r Xc) {E : Finset (Space i.A.V × Space i.A.V)},
    i.R ≤ M*r → Xc ⊆ i.X → Yc ⊆ i.Y → E ⊆ ordinary (associated i.A.Q) d e f i.R L i.X i.Y →
    ((queries C k (Perp (associated i.A.Q)) E Yc).card : ℝ) ≤
      H * price (d-(e+k)) (d-f) (expansion d M * i.R) ε

private theorem split_query_cost (hk : e+k < d)
    (claim : SplitClaim RealCanon d (e+k) f (L * expansion d M) ε) :
    ∃ H : ℝ, 0 < H ∧ QueryBound d e f L M k ε H := by
  obtain ⟨H,hH,bound⟩ := claim
  refine ⟨H,hH,?_⟩
  intro i r Xc Yc C E hscale hX hY hel
  have hs : LinearMap.BilinForm.IsSymm (associated i.A.Q) := ⟨associated_isSymm ℝ i.A.Q⟩
  have hr := expansion_le_scale d M i.R
  exact (Nat.cast_le.mpr (card_le_card (split_queries_sub_ordinary C hscale hX hY hk hel))).trans <|
    bound i.A.V i.A.Q i.hdim i.hpos i.hneg _ (i.R_one.trans hr) _ _
      (batch_good C (unique_realCanon hs) hscale hX i.hX hk) (good_enlarge (i.hY.mono hY) hr)

private theorem real_split_packing (he : e < d) (hL : 2 ≤ L) :
    ResidualRich32.SplitPacking RealCanon d e L 4 := by
  intro V _ _ _ Q hd hp hn R hR
  exact SplitPacking.good_packing Q hd hp hn he hR hL

/-- Choose all the promoted constants at the common larger threshold, using only
claims which were supplied at the original fixed `L`. -/
private theorem split_grade_costs (hf : f < d) (hε : 0 ≤ ε) (hL : 2 ≤ L)
    (outer : ∀ k ∈ Ioo 0 (d-e), SplitClaim RealCanon d (e+k) f L ε) :
    ∃ H : ℕ → ℝ, (∀ k ∈ Ioo 0 (d-e), 0 ≤ H k) ∧
      ∀ k ∈ Ioo 0 (d-e), QueryBound d e f L M k ε (H k) := by
  apply costs
  intro k h
  have hk : e+k < d := by have := (mem_Ioo.mp h).2; omega
  exact split_query_cost hk <| ResidualRich32.splitClaim_amplify hk hf hε
    (real_split_packing hk hL) (real_split_packing hf hL) (outer k h)

/-- The split dirty bill for the actual f311 family. The only induction on orders
is on the sum of the two remaining budgets, at the *same* `d`, `ε`, and `L`.
The cost is chosen before the parent; its residual overhead is `8*L`, and each
canonical proper cut uses at most two pieces. -/
theorem split_dirty (he : e < d) (hf : f < d) (hε : 0 ≤ ε) (hL : 2 ≤ L)
    (lower : ∀ e' f' : ℕ, e' < d → f' < d →
      (d-e') + (d-f') < (d-e) + (d-f) → SplitClaim RealCanon d e' f' L ε) :
    DirtyBill (splitFamily RealCanon d e f L) ε := by
  intro M
  obtain ⟨Hx,hHx,px⟩ := split_grade_costs (M := M) (e := e) hf hε hL fun k hk => by
    obtain ⟨h0,hk⟩ := mem_Ioo.mp hk
    exact lower (e+k) f (by omega) hf (by omega)
  obtain ⟨Hy,hHy,py⟩ := split_grade_costs (M := M) (e := f) he hε hL fun k hk => by
    obtain ⟨h0,hk⟩ := mem_Ioo.mp hk
    exact lower (f+k) e (by omega) he (by omega)
  let A := promotionBill d e (d-f) M ε Hx
  let D := promotionBill d f (d-e) M ε Hy
  have hA : 0 ≤ A := promotionBill_nonneg Hx hHx
  have hD : 0 ≤ D := promotionBill_nonneg Hy hHy
  refine ⟨((8*L : ℕ) : ℝ) + ((2+2 : ℕ) : ℝ) + A + D, by positivity, ?_⟩
  intro i c K _ small
  change SplitInput RealCanon d e f L at i
  let B : LinearMap.BilinForm ℝ i.A.V := associated i.A.Q
  have hs : B.IsSymm := ⟨associated_isSymm ℝ i.A.Q⟩
  obtain ⟨C⟩ : Nonempty (PeelCert (RealCanon B) d e c.r c.Xc) := OwnPeel.exists_cert _ _ _ _
  obtain ⟨T⟩ : Nonempty (PeelCert (RealCanon B) d f c.r c.Yc) := OwnPeel.exists_cert _ _ _ _
  have hrR : c.r ≤ i.R := by have hh : 2*c.r ≤ i.R := c.half; omega
  have hel : c.E ⊆ ordinary B d e f i.R L i.X i.Y := c.eligible
  have hflags : c.E ⊆ flags (Perp B) c.Xc c.Yc := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (c.ends hz)
    exact mem_flags.mpr ⟨hx,hy,(mem_flags.mp (hel hz)).2.2.1⟩
  have gx := residual_good C (fun U h => i.hX.mem_carrier U (c.X_sub h)) c.X_size
  have gy := residual_good T (fun S h => i.hY.mem_carrier S (c.Y_sub h)) c.Y_size
  let child := i.child c.r c.r_one C.rest T.rest gx gy
  have child_cost : ((ordinary B d e f c.r L C.rest T.rest).card : ℝ) ≤
      K * price (d-e) (d-f) c.r ε := small child c.half
  let sub := subslice c.E C.rest T.rest
  have eligible : sub ⊆ ordinary B d e f i.R L i.X i.Y := fun _ h => hel (mem_subslice.mp h).1
  have ends : sub ⊆ C.rest ×ˢ T.rest := fun _ h => mem_product.mpr (mem_subslice.mp h).2
  have lift := ResidualRich32.selected_residual_price sub eligible ends he hf c.r_one hrR
    (C.rest_subset.trans c.X_sub) (T.rest_subset.trans c.Y_sub)
    (SplitPacking.good_packing i.A.Q i.hdim i.hpos i.hneg he c.r_one hL C.rest gx)
    (SplitPacking.good_packing i.A.Q i.hdim i.hpos i.hneg hf c.r_one hL T.rest gy) hε
  have res : (sub.card : ℝ) ≤ ((8*L : ℕ) : ℝ) * price (d-e) (d-f) i.R ε +
      K * price (d-e) (d-f) c.r ε :=
    (lift.trans (add_le_add_left child_cost _)).trans_eq (add_comm ..)
  apply leaf_price C T (unique_realCanon hs) (unique_realCanon hs) c.E hflags
    (cutLaw_perp hs) (cutLaw_flip_perp hs) c.r_one hrR he hf hε c.X_size c.Y_size
    i.hX i.hY c.X_sub c.Y_sub res hHx hHy
  · intro k hk
    exact px k hk i C c.comparable c.X_sub c.Y_sub hel
  · intro k hk
    rw [perp_flip_eq hs]
    let j : SplitInput RealCanon d f e L :=
      ⟨i.A,i.hdim,i.hpos,i.hneg,i.R,i.R_one,i.Y,i.X,i.hY,i.hX⟩
    exact py k hk j T c.comparable c.Y_sub c.X_sub (transpose_eligible hs hel)

end Pricing
end Erdos1083.PolarPeel32
