import Submission.Proof.StaticPayoffPacket

/-! # Static amplification with independent auxiliary plane alphabets

The labels need not be coordinates of the physical points. Block *their*
images, pull capacities back by injectivity, and amplify on the original unit
triples. No uniformity of the coefficients as functions of the pivot is used.
-/
namespace StaticPayoff
noncomputable section
open Finset MesoPack MateGate PacketBlock
open PacketBlock.Seven (depth scalePower coefficient)
open scoped Classical
variable {T : Table} {B N : ℕ}

/-- A layout may order the three witnesses differently at every site. -/
theorem label_bill {v : Type*} [Fintype v] (M : Layout T) (packet : PacketCap T N)
    (X Y : ℂ → Plane) (hx : Set.InjOn X T.pins) (hy : Set.InjOn Y T.pins)
    {L r m : ℕ} (hr : 0 < r) (hL : 0 < L) (hn : T.pins.card ≤ L*(r^2)^m)
    (R : ℂ → Plane → Plane → Prop) (rep : ∀ c, Presentation v (R c))
    (cost : ∀ c, TestCost (rep c).atoms ≤ B) (fin : ∀ c, BothFinite (R c))
    (S : Finset ℂ) (hs : S ⊆ T.sites) (ok : ∀ z ∈ S, R (M.pivot z) (X (M.left z)) (Y (M.right z))) :
    S.card ≤ 28*T.pins.card*visits (Fintype.card v) B r m + 4*L^15*N := by
  obtain ⟨l,g,_,hl,hg,vis⟩ := blocking (v := v) (T.pins.image X) (T.pins.image Y) hL hr m
    (card_image_le.trans hn) (card_image_le.trans hn)
  have cap (f : ℂ → Plane) (hf : Set.InjOn f T.pins) (a : Plane → Addr r m)
      (h : ∀ j, ((T.pins.image f).filter (fun x => a x=j)).card ≤ L) (j) :
      (T.pins.filter (fun x => a (f x)=j)).card ≤ L := by
    apply le_trans _ (h j); apply card_le_card_of_injOn f _ (hf.mono (filter_subset ..))
    intro x h; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  apply MateGate.amplify M hL packet (l ∘ X) (g ∘ Y) (cap X hx l hl) (cap Y hy g hg) S hs
  intro c; apply le_trans _ ((vis _ (rep c) (fin c)).trans ?_)
  · apply card_le_card; intro a ha; obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨hz,hc⟩ := mem_filter.mp hz; have hp := (M.labels _ (hs hz)).2
    exact mem_image.mpr ⟨(X (M.left z),Y (M.right z)),mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hp.1,mem_image_of_mem _ hp.2⟩,hc ▸ ok _ hz⟩,rfl⟩
  · unfold visits price; gcongr <;> exact cost _

theorem visits_mono_dim {v w : ℕ} (h : v ≤ w) (B r m : ℕ) : visits v B r m ≤ visits w B r m := by
  have p (b : ℕ) : price v b ≤ price w b := by
    unfold price; apply (Nat.pow_le_pow_left (by gcongr : 100*(v+2)*(v+2)*(b+1) ≤ 100*(w+2)*(w+2)*(b+1)) _).trans
    apply Nat.pow_le_pow_right (by positivity); omega
  unfold visits; gcongr <;> apply p

/-- Power form for projected sign tests in up to twelve real coordinates.
For more coordinates `label_bill` still supplies the unrounded bill. -/
theorem label_power_of_cap {v : Type*} [Fintype v] (vd : Fintype.card v ≤ 12) {k C : ℕ}
    (M : Layout T) (hk : 0 < k) (hn : 0 < T.pins.card) (cap : PacketCap T N)
    (rate : N^k ≤ C*T.pins.card^(2*k-1)) (X Y : ℂ → Plane) (hx : Set.InjOn X T.pins) (hy : Set.InjOn Y T.pins)
    (R : ℂ → Plane → Plane → Prop) (rep : ∀ c, Presentation v (R c))
    (cost : ∀ c, TestCost (rep c).atoms ≤ B) (fin : ∀ c, BothFinite (R c))
    (S : Finset ℂ) (hs : S ⊆ T.sites) (ok : ∀ z ∈ S, R (M.pivot z) (X (M.left z)) (Y (M.right z))) :
    S.card^(scalePower k) ≤ (coefficient B k C)^(scalePower k)*T.pins.card^(2*scalePower k-14) := by
  apply bill_power hk hn rate; intro r hr h
  apply (label_bill M cap X Y hx hy hr (Nat.pow_pos hr) h R rep cost fin S hs ok).trans
  gcongr; apply visits_mono_dim vd

abbrev H := scalePower k0
abbrev graphPrice (B : ℕ) := coefficient B k0 packetConstant

theorem label_power {v : Type*} [Fintype v] (vd : Fintype.card v ≤ 12) (M : Layout T) (hn : 0 < T.pins.card)
    (X Y : ℂ → Plane) (hx : Set.InjOn X T.pins) (hy : Set.InjOn Y T.pins)
    (R : ℂ → Plane → Plane → Prop) (rep : ∀ c, Presentation v (R c))
    (cost : ∀ c, TestCost (rep c).atoms ≤ B) (fin : ∀ c, BothFinite (R c))
    (S : Finset ℂ) (hs : S ⊆ T.sites) (ok : ∀ z ∈ S, R (M.pivot z) (X (M.left z)) (Y (M.right z))) :
    S.card^H ≤ (graphPrice B)^H*T.pins.card^(2*H-14) := by
  obtain ⟨N,cap,rate⟩ := static_seven T
  exact label_power_of_cap vd M k0_pos hn cap rate X Y hx hy R rep cost fin S hs ok

/-- Direct four-coordinate Boolean-sign version. The polynomial list AND
truth function may be chosen independently for every physical pivot. -/
theorem qf_power (M : Layout T) (hn : 0 < T.pins.card)
    (X Y : ℂ → Plane) (hx : Set.InjOn X T.pins) (hy : Set.InjOn Y T.pins)
    (A : ℂ → Finset (Pol (Fin 2 ⊕ Fin 2))) (F : ∀ c, (A c → Bool × Bool) → Prop)
    (cost : ∀ c, TestCost (A c) ≤ B) (fin : ∀ c, BothFinite (qf (A c) (F c)))
    (S : Finset ℂ) (hs : S ⊆ T.sites)
    (ok : ∀ z ∈ S, qf (A (M.pivot z)) (F (M.pivot z)) (X (M.left z)) (Y (M.right z))) :
    S.card^H ≤ (graphPrice B)^H*T.pins.card^(2*H-14) :=
  label_power (v := Fin 2 ⊕ Fin 2) (by decide) M hn X Y hx hy _
    (fun c ↦ qfPresentation (A c) (F c)) cost fin S hs ok

end
end StaticPayoff
