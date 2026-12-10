import Submission.Proof.PacketStrataBudget

/-! # Conditional physical packet power, uniform over arbitrary numerical lists
Initial state dimension `2k+2k+2`. No two preliminary opposite anchors are
required, and there is no bounded-degree assumption on any of the lists. -/
namespace PacketStrata.Physical
set_option maxHeartbeats 700000
noncomputable section
open Finset Audit104
open scoped Classical
variable {k : ℕ} {b : Type} [Fintype b]

/-- Start on any fixed-format algebraic chart. All parameters may move with
the lists (and with their occupancies). The constant precedes `G,p,S`. -/
theorem on_chart {R : IntermediateField ℚ ℝ → Row k → Prop}
    (up : ∀ {A B : IntermediateField ℚ ℝ}, A ≤ B → ∀ w, R A w → R B w)
    (gen : Generic k R) (H : (b ⊕ Slot k → ℝ) → Prop) (reg : Regular H)
    (inc : ∀ p w, H (Sum.elim p w) → R (Base p) w) :
    ∃ C : ℕ, ∀ (G : Graph k), Marked G → ∀ (p : b → ℝ) S, S ⊆ G.rows → (∀ i ∈ S, H (Sum.elim p (G.w i))) →
      (S.card:ℝ) ≤ C*mass (4*k+2) G.n := by
  let good (K : IntermediateField ℚ ℝ) (w : Row k) := Proper w ∧ R K w
  let H' (z : b ⊕ Slot k → ℝ) := H z ∧ Proper (z ∘ Sum.inr)
  obtain ⟨C,hC⟩ := descend (terminals k) (P := good) (fun le w h ↦ ⟨h.1,up le w h.2⟩)
    (fun p w ok free ↦ classified_leaf p w (gen p w ok.1 ok.2 free)) (4*k+2) (full k) H' dimension (fun _ ↦ Finset.Subset.rfl)
    (reg.and (proper_regular.pull (fun i ↦ Read.var (Sum.inr (α := b) i)))) (fun p w h ↦
      ⟨⟨h.2,inc p w h.1⟩,fun a j hj ↦ hull_coord (Sum.elim p (state (full k) w a)) (.inr ⟨j,hj⟩)⟩)
  refine ⟨C,fun G hg p S sub h ↦ ?_⟩
  by_cases hn : 0 < G.n
  · exact hC G hg hn p S sub (fun i hi ↦ ⟨h i hi,hg.1 _ (sub hi)⟩)
  · have h0 : G.n=0 := by omega
    have sz := G.size 0; rw [h0,Nat.le_zero,card_eq_zero,image_eq_empty] at sz
    have eq : S=∅ := subset_empty.mp (sz ▸ sub)
    rw [eq,card_empty,Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

abbrev Unrestricted (k : ℕ) := Generic k (fun _ _ ↦ True)

theorem graph_power (gen : Unrestricted k) : ∃ C : ℕ, ∀ (G : Graph k), Marked G → (G.rows.card:ℝ) ≤ C*mass (4*k+2) G.n := by
  obtain ⟨C,hC⟩ := on_chart (b := Empty) (fun _ _ _ ↦ trivial) gen (fun _ ↦ True) Regular.top (fun _ _ _ ↦ trivial)
  exact ⟨C,fun G hg ↦ hC G hg Empty.elim G.rows Finset.Subset.rfl (fun _ _ ↦ trivial)⟩

/-- Pack exactly the supplied sites and pins, with only one copy of the
decoration and without auxiliary distinctness conditions across tuples. -/
def pack (x y : Fin k → ℂ) (c : ℂ) (h : Fin k → ℂ) : Row k :=
  Sum.elim (fun u ↦ MesoPack.coord (![x,y,h] u.1 u.2.1) u.2.2) (MesoPack.coord c)

@[simp] theorem pin_pack (x y : Fin k → ℂ) (c : ℂ) (h : Fin k → ℂ) (a : Role) (j : Fin k) :
    pin (pack x y c h) a j = ![x j,y j,c] a := by fin_cases a <;> rfl
@[simp] theorem hub_pack (x y : Fin k → ℂ) (c : ℂ) (h : Fin k → ℂ) (j : Fin k) : hub (pack x y c h) j = h j := rfl

private theorem image_transfer {I X Y : Type*} [DecidableEq X] [DecidableEq Y] (S : Finset I) (f : I → X) (g : I → Y) (e : X → Y)
    (he : ∀ i, g i=e (f i)) : (S.image g).card ≤ (S.image f).card := by
  rw [show g = e ∘ f from funext he,← image_image]; exact card_image_le

/-- The usual tuple list sizes imply all three measured-state sizes. -/
theorem packed_sizes {I : Type} (S : Finset I) (x y : I → Fin k → ℂ) (c : I → ℂ) (h : I → Fin k → ℂ)
    {n : ℕ} (hx : (S.image x).card ≤ n) (hy : (S.image y).card ≤ n) (hc : (S.image c).card ≤ n) (a : Role) :
    (S.image fun i ↦ state (full k) (pack (x i) (y i) (c i) (h i)) a).card ≤ n := by
  fin_cases a
  · apply (image_transfer S x (fun i ↦ state (full k) (pack (x i) (y i) (c i) (h i)) 0) (fun x ↦ state (full k) (pack x 0 0 0) 0) ?_).trans hx
    intro i; funext j
    have hj : j.val ∈ univ.image (IX (k := k) 0) := j.property
    obtain ⟨u,_,hu⟩ := mem_image.mp hj
    change pack (x i) (y i) (c i) (h i) j.val = pack (x i) 0 0 0 j.val
    rw [← hu]; rfl
  · apply (image_transfer S y (fun i ↦ state (full k) (pack (x i) (y i) (c i) (h i)) 1) (fun y ↦ state (full k) (pack 0 y 0 0) 1) ?_).trans hy
    intro i; funext j
    have hj : j.val ∈ univ.image (IX (k := k) 1) := j.property
    obtain ⟨u,_,hu⟩ := mem_image.mp hj
    change pack (x i) (y i) (c i) (h i) j.val = pack 0 (y i) 0 0 j.val
    rw [← hu]; rfl
  · apply (image_transfer S c (fun i ↦ state (full k) (pack (x i) (y i) (c i) (h i)) 2) (fun c ↦ state (full k) (pack 0 0 c 0) 2) ?_).trans hc
    intro i; funext j
    have hj : j.val ∈ univ.image ((Sum.inr : Fin 2 → Slot k)) := j.property
    obtain ⟨u,_,hu⟩ := mem_image.mp hj
    change pack (x i) (y i) (c i) (h i) j.val = pack 0 0 (c i) 0 j.val
    rw [← hu]; rfl

/-- Arbitrary actual numerical pools; only the *within-role* image counts
are bounded. A center in position `j` must not repeat in position `j` across
rows. This statement even works without simplicity of the tuple-pair graph. -/
theorem numerical_power (j₀ : Fin k) (gen : Unrestricted k) : ∃ C : ℕ, ∀ {I : Type} (S : Finset I)
    (x y : I → Fin k → ℂ) (c : I → ℂ) (h : I → Fin k → ℂ) (n : ℕ),
    (S.image x).card ≤ n → (S.image y).card ≤ n → (S.image c).card ≤ n →
    (∀ i ∈ S, Proper (pack (x i) (y i) (c i) (h i))) → (∀ j, Set.InjOn (fun i ↦ h i j) S) →
    (S.card:ℝ) ≤ C*mass (4*k+2) n := by
  obtain ⟨C,hC⟩ := graph_power gen
  refine ⟨C,?_⟩; intro I S x y c h n hx hy hc ok distinct
  let w i := pack (x i) (y i) (c i) (h i)
  let G : Graph k := ⟨I,S,w,n,packed_sizes S x y c h hx hy hc,fun a t ne u v ↦ state_two w S j₀ a t ne u v ok (distinct j₀)⟩
  exact hC G ⟨ok,distinct⟩

/-- Natural-number budget required by the actual synchronized packet API. -/
theorem packetCap_of_generic (gen : Unrestricted 7) : ∃ C : ℕ, ∀ M : VelocityReflect.Table,
    PacketBlock.Seven.PacketCap M ⌊(C:ℝ)*mass 30 M.pins.card⌋₊ := by
  obtain ⟨C,hC⟩ := numerical_power 0 gen
  refine ⟨C,?_⟩; intro M E hx hy h distinct inj spec
  let x (i : E) := i.val.1; let y (i : E) := i.val.2; let c (i : E) := M.pivot (h i 0)
  have sizes {X : Type} [DecidableEq X] (f : PacketBlock.Seven.Edge → X) : ((univ : Finset E).image (fun i ↦ f i.val)) = E.image f := by ext; simp
  have dc : ((univ : Finset E).image c) ⊆ M.pins := by
    intro z hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz; exact (M.labels _ (spec i 0).1).1
  have units (i : E) (j : Fin 7) (a : Role) : dist (![x i j,y i j,c i] a) (h i j)=1 := by
    obtain ⟨hm,hl,hr,hc⟩ := spec i j; have bars := M.bars _ hm
    rw [dist_eq_norm]; fin_cases a
    · change ‖i.val.1 j-h i j‖=1; rw [← hl]; exact bars.2.1.1
    · change ‖i.val.2 j-h i j‖=1; rw [← hr]; exact bars.2.2.1
    · change ‖M.pivot (h i 0)-h i j‖=1; rw [← hc]; exact bars.1.1
  have diff (i : E) (j : Fin 7) : Function.Injective (![x i j,y i j,c i]) := by
    obtain ⟨hm,hl,hr,hc⟩ := spec i j; obtain ⟨pc,pb,ab⟩ := M.distinct _ hm
    rw [hl,hc] at pc; rw [hr,hc] at pb; rw [hl,hr] at ab
    change Function.Injective ![i.val.1 j,i.val.2 j,M.pivot (h i 0)]
    intro a b e; fin_cases a <;> fin_cases b <;> first | rfl | exact (pc e).elim | exact (pb e).elim | exact (ab e).elim | exact (pc e.symm).elim | exact (pb e.symm).elim | exact (ab e.symm).elim
  have ok (i : E) : Proper (pack (x i) (y i) (c i) (h i)) := by
    simp only [Proper,pin_pack,hub_pack]; refine ⟨fun a j ↦ units i j a,diff i,?_,(inj i).1,(inj i).2⟩
    intro a b he; exact congrArg Prod.snd (distinct (a₁ := (i,a)) (a₂ := (i,b)) he)
  have sx : (univ.image x).card ≤ M.pins.card := by dsimp only [x]; rw [sizes Prod.fst]; exact hx
  have sy : (univ.image y).card ≤ M.pins.card := by dsimp only [y]; rw [sizes Prod.snd]; exact hy
  have H := hC univ x y c h M.pins.card sx sy (card_le_card dc)
    (fun i _ ↦ ok i) (fun j i _ t _ e ↦ congrArg Prod.fst (distinct (a₁ := (i,j)) (a₂ := (t,j)) e))
  apply Nat.le_floor; simpa only [card_univ,Fintype.card_coe] using H

end
end PacketStrata.Physical
