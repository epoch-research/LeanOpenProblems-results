import Submission.BlockShadow

/-! Scale choices for the shadow count. The forbidden-label budget in `usable` grows
as a fixed positive multiple of `√n` (after the fixed tail cutoff has been chosen). -/
namespace E713.Block
open Finset SimpleGraph Function Capture
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Realizing the support by its two distinguished colors is an ordinary subgraph on
the original labels, not an estimate of codegrees in an arbitrary quotient. -/
def Stars.graph {G : SimpleGraph V} (S : Stars G) : SimpleGraph V where
  Adj := Edge S.E
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => (S.sub e).ne rfl) (fun e => (S.sub e).ne rfl)⟩
omit [Fintype V] in
lemma Stars.graph_le {G : SimpleGraph V} (S : Stars G) : S.graph ≤ G :=
  fun _ _ h => h.elim S.sub (fun e => (S.sub e).symm)
lemma support_inherits {G : SimpleGraph V} (S : Stars G) (T : ℕ) :
    (∀ x, S.graph.degree x ≤ G.degree x) ∧ tailMass S.graph T ≤ tailMass G T := by
  have ns (x : V) : N S.graph x ⊆ N G x := fun _ h => memN.mpr (S.graph_le (memN.mp h))
  refine ⟨fun x => card_le_card (ns x),sum_le_sum fun x _ => sum_le_sum fun y _ => ?_⟩
  have c : cg S.graph x y ≤ cg G x y := card_le_card (inter_subset_inter (ns x) (ns y))
  split_ifs <;> omega

/-- A degree core containing an embedded private shadow and permitting arbitrarily
many (fixed in advance) further tree extensions. -/
theorem denseNetShadow (hu : TailBound) (D δ : ℝ) (hD : 0 < D) (hδ : 0 < δ) (L : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (E : Net V) (col : V → Bool),
    (∀ ⦃x y⦄, (x,y) ∈ E → G.Adj x y) → (∀ ⦃x y⦄, (x,y) ∈ E → col x = true ∧ col y = false) →
    H.Free G → DegTrim D G → N₀ ≤ Fintype.card V → δ * size32 (Fintype.card V) ≤ (E.card : ℝ) →
    ∃ J ⊆ E, (∀ ⦃x y⦄, (x,y) ∈ J → L < (out J x).card ∧ L < (inn J y).card) ∧
      Nonempty (Model J col coreSide coreLink) := by
  let a := δ/8
  have ap : 0 < a := by dsimp [a]; positivity
  let A := a^3
  have Ap : 0 < A := pow_pos ap _
  let τ := A/(8*D)
  have tp : 0 < τ := div_pos Ap (by positivity)
  obtain ⟨T,Nt,tail⟩ := hu D τ hD tp
  let β := A/(8*((T:ℝ)+1))
  have bp : 0 < β := div_pos Ap (by positivity)
  let d := ⌈2*D*((T:ℝ)+1)/A⌉₊
  let Z := max (((L:ℝ)+2)/a) (101/β)
  refine ⟨max (max Nt (drcSize d)) ⌈Z^2⌉₊,?_⟩
  intro W _ G E col edges sides free trim size dense
  let n := Fintype.card W
  let s := Real.sqrt (n:ℝ)
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have zs : Z ≤ s := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr (show ⌈Z^2⌉₊ ≤ n by omega)))
  have ra : (L:ℝ)+2 ≤ a*s := by simpa only [mul_comm s] using (div_le_iff₀ ap).mp ((le_max_left ..).trans zs)
  have rb : (101:ℝ) ≤ β*s := by simpa only [mul_comm s] using (div_le_iff₀ bp).mp ((le_max_right ..).trans zs)
  have sp : 0 < s := by by_contra! h; nlinarith only [mul_nonpos_of_nonneg_of_nonpos bp.le h,rb]
  let k := ⌊a*s⌋₊
  let b := ⌊β*s⌋₊
  let M := ⌊D*s⌋₊
  have mr : (M:ℝ) ≤ D*s := Nat.floor_le (mul_nonneg hD.le sn)
  have kr : (k:ℝ) ≤ a*s := Nat.floor_le (mul_nonneg ap.le sn)
  have br : (b:ℝ) ≤ β*s := Nat.floor_le (mul_nonneg bp.le sn)
  have klo : a/2*s ≤ (k:ℝ) := by have := Nat.lt_floor_add_one (a*s); change a*s < (k:ℝ)+1 at this; linarith [Nat.cast_nonneg (α := ℝ) L]
  have kL : L < k := by have bound : (L+1:ℕ) ≤ ⌊a*s⌋₊ := Nat.le_floor (by push_cast; linarith); omega
  have bl : 100 ≤ b := Nat.le_floor (by norm_num; linarith only [rb])
  have dg (x : W) : G.degree x ≤ M := Nat.le_floor (trim x)
  obtain ⟨J,sub,loss,big⟩ := peel E k
  have loss' : (E.card:ℝ) ≤ J.card + 2*(n:ℝ)*k := by exact_mod_cast loss
  have jl : 4*a*(n:ℝ)*s ≤ J.card := by
    change δ*((n:ℝ)*s) ≤ _ at dense
    have le := mul_le_mul_of_nonneg_left kr (by positivity : 0 ≤ 2*(n:ℝ))
    dsimp only [a] at le ⊢; linarith only [le,dense,loss',mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg hδ.le sn)]
  have lower : A*(n:ℝ)^2*s ≤ J.card*(k:ℝ)^2 := calc
    _ = (4*a*(n:ℝ)*s)*(a/2*s)^2 := by rw [←ss]; dsimp only [A]; ring
    _ ≤ _ := mul_le_mul jl (by gcongr) (sq_nonneg _) (by positivity)
  let goods := (pairs (usable G J T b) univ univ).card
  have counts := walk_count T b (fun _ _ e => edges (sub e)) dg big
  have counts' : J.card*(k:ℝ)^2 ≤ 2*M*(tailMass G T:ℝ) + (n:ℝ)^2*(2*b*T) + goods*((M:ℝ)*T) := by exact_mod_cast counts
  have tail' : (tailMass G T:ℝ) ≤ τ*(n:ℝ)^2 := tail G free (by omega) trim
  have e₁ : 2*M*(tailMass G T:ℝ) ≤ A/4*(n:ℝ)^2*s := calc
    _ ≤ 2*(D*s)*(τ*(n:ℝ)^2) := by gcongr
    _ = _ := by dsimp [τ]; field_simp; ring
  have e₂ : (n:ℝ)^2*(2*b*T) ≤ A/4*(n:ℝ)^2*s := calc
    _ ≤ (n:ℝ)^2*(2*(β*s)*((T:ℝ)+1)) := by gcongr; linarith
    _ = _ := by dsimp [β]; field_simp; ring
  have e₃ : goods*((M:ℝ)*T) ≤ goods*(D*((T:ℝ)+1))*s := calc
    _ ≤ goods*((D*s)*((T:ℝ)+1)) := by gcongr; linarith
    _ = _ := by ring
  have cmp : A*(n:ℝ)^2 ≤ (2*D*((T:ℝ)+1))*goods := by
    apply le_of_mul_le_mul_right (a := s) _ sp
    nlinarith only [lower,counts',e₁,e₂,e₃]
  have hd : (n:ℝ)^2 ≤ (d:ℝ)*goods := calc
    _ ≤ (2*D*((T:ℝ)+1)/A)*goods := by rw [div_mul_eq_mul_div,le_div_iff₀ Ap,mul_comm ((n:ℝ)^2)]; exact cmp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  refine ⟨J,sub,fun _ _ e => ⟨kL.trans_le (big e).1,kL.trans_le (big e).2⟩,?_⟩
  apply privateShadow (G := G) (T := T) (b := b) (d := d) (fun _ _ e => edges (sub e))
    (fun _ _ e => sides (sub e)) bl (by omega)
  exact_mod_cast hd

/-- Apply the support lemma to the representatives of the extracted blocks. -/
theorem denseShadow (hu : TailBound) (D δ : ℝ) (hD : 0 < D) (hδ : 0 < δ) (L : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (S : Stars G),
    H.Free G → DegTrim D G → N₀ ≤ Fintype.card V → δ * size32 (Fintype.card V) ≤ (S.E.card : ℝ) →
    ∃ J ⊆ S.E, (∀ ⦃x y⦄, (x,y) ∈ J → L < (out J x).card ∧ L < (inn J y).card) ∧
      Nonempty (Model J S.spread coreSide coreLink) := by
  obtain ⟨N₀,test⟩ := denseNetShadow hu D δ hD hδ L
  exact ⟨N₀,fun G S => test G S.E S.spread (fun _ _ e => S.sub e) (fun _ _ e => ⟨(S.sides e).1,(S.sides e).2.1⟩)⟩

end
end E713.Block
