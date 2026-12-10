import Submission.Proof.StaticPayoffGraph
import Submission.Proof.StaticPayoffRates

/-! # Repeated auxiliary coordinates

For one representative per occupied chart point the physical-to-auxiliary
assignment need not even be injective. Throw away popular *values*, not all
marks through a popular physical pin. Pull the remaining blocks back with a
multiplicity charge. This is deterministic and makes no disjoint-role assumption.
-/
namespace StaticPayoff
noncomputable section
open Finset MesoPack MateGate PacketBlock
open PacketBlock.Seven (coefficient scalePower)
open scoped Classical

private def popular (P : Finset ℂ) (X : ℂ → Plane) (K : ℕ) :=
  (P.image X).filter (fun x ↦ K < (P.filter (fun p ↦ X p=x)).card)

private theorem popular_cost (P : Finset ℂ) (X : ℂ → Plane) (K : ℕ) :
    (popular P X K).card*K ≤ P.card := calc
  _ = ∑ _ ∈ popular P X K, K := by simp
  _ ≤ ∑ x ∈ popular P X K, (P.filter (fun p ↦ X p=x)).card := sum_le_sum (fun _ h ↦ (mem_filter.mp h).2.le)
  _ ≤ ∑ x ∈ P.image X, (P.filter (fun p ↦ X p=x)).card := sum_le_sum_of_subset (filter_subset ..)
  _ = _ := (card_eq_sum_card_image X P).symm

/-- Use singleton tags for unused heavy pins so the capacity contract is
valid on *all* physical pins, including ones used in other roles. -/
private theorem pull_blocks {α : Type*} (P : Finset ℂ) (X : ℂ → Plane) {K L : ℕ} (hk : 0<K) (hl : 0<L)
    (a : Plane → α) (cap : ∀ j, ((P.image X).filter (fun x ↦ a x=j)).card ≤ L) :
    ∃ b : ℂ → α ⊕ ℂ, (∀ j, (P.filter (fun p ↦ b p=j)).card ≤ K*L) ∧
      ∀ p, X p ∉ popular P X K → b p = Sum.inl (a (X p)) := by
  let b (p : ℂ) : α ⊕ ℂ := if X p ∈ popular P X K then .inr p else .inl (a (X p))
  refine ⟨b,?_,fun p h ↦ if_neg h⟩
  rintro (j|p)
  · let S := P.filter fun p ↦ b p = .inl j
    have ok (p) (h : p ∈ S) : p ∈ P ∧ X p ∉ popular P X K ∧ a (X p)=j := by
      obtain ⟨hp,hp'⟩ := mem_filter.mp h
      by_cases hv : X p ∈ popular P X K <;> simp_all [b]
    apply (card_le_mul_card_image_of_maps_to (s := S) (t := (P.image X).filter (fun x ↦ a x=j))
      (f := X) (fun p h ↦ mem_filter.mpr ⟨mem_image_of_mem _ (ok p h).1,(ok p h).2.2⟩) K ?_).trans (Nat.mul_le_mul_left K (cap j))
    intro x hx; by_cases h : (S.filter fun p ↦ X p=x).Nonempty
    · obtain ⟨p,hp⟩ := h; obtain ⟨hs,rfl⟩ := mem_filter.mp hp
      apply (card_le_card (filter_subset_filter _ (filter_subset ..))).trans
      exact not_lt.mp (fun bad ↦ (ok p hs).2.1 (mem_filter.mpr ⟨(mem_filter.mp hx).1,bad⟩))
    · rw [not_nonempty_iff_eq_empty.mp h]; simp
  · apply (card_le_card (t := {p}) ?_).trans; simp only [card_singleton]; exact Nat.mul_pos hk hl
    intro q h; have eq := (mem_filter.mp h).2; by_cases hv : X q ∈ popular P X K
    · simpa [b,hv] using eq
    · simp [b,hv] at eq

/-- Either both alphabets are injective (`label_power`), or one can count
one site per distinct auxiliary pair. This version quantifies even the
cutoff *before* both arbitrary physical assignments and all coefficients. -/
theorem assigned_small (B : ℕ) (ε : ℝ) (he : 0 < ε) : ∃ n₀ : ℕ, ∀ {T : Table} (M : Layout T), n₀ ≤ T.pins.card →
    ∀ (X Y : ℂ → Plane) (R : ℂ → Plane → Plane → Prop) (rep : ∀ c, Presentation (Fin 6 × Bool) (R c)),
    (∀ c, TestCost (rep c).atoms ≤ B) → (∀ c, BothFinite (R c)) → ∀ S : Finset ℂ, S ⊆ T.sites →
    Set.InjOn (fun z ↦ (X (M.left z),Y (M.right z))) S → (∀ z ∈ S, R (M.pivot z) (X (M.left z)) (Y (M.right z))) →
    (S.card:ℝ) ≤ ε*(T.pins.card:ℝ)^2 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (4/ε); have kp : 0<K := Nat.cast_pos.mp (lt_trans (by positivity) hK)
  let A := coefficient B k0 ((K^15)^k0*packetConstant)
  obtain ⟨n₀,cut⟩ := density_threshold A (show 0 < ε/2 by positivity)
  refine ⟨max n₀ 1,?_⟩; intro T M hn X Y R rep cost fin S hs inj ok
  let P := T.pins; let n := P.card
  have np : 0<n := by dsimp [n,P]; omega
  let U := popular P X K; let V := popular P Y K
  let S₁ := S.filter (fun z ↦ X (M.left z) ∈ U); let S₂ := S.filter (fun z ↦ Y (M.right z) ∈ V)
  let G := S \ (S₁ ∪ S₂)
  have gs : G ⊆ S := sdiff_subset
  have good (z : ℂ) (hz : z ∈ G) : X (M.left z) ∉ U ∧ Y (M.right z) ∉ V := by
    obtain ⟨hz,nh⟩ := mem_sdiff.mp hz
    exact ⟨fun h ↦ nh (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)),fun h ↦ nh (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))⟩
  let read z := (X (M.left z),Y (M.right z))
  have a : S₁.card ≤ U.card*n := calc
    _ ≤ (U ×ˢ P.image Y).card := card_le_card_of_injOn read (fun z h ↦ mem_product.mpr
      ⟨(mem_filter.mp h).2,mem_image_of_mem _ (M.labels z (hs (mem_filter.mp h).1)).2.2⟩) (inj.mono (filter_subset ..))
    _ ≤ _ := (card_product ..).le.trans (Nat.mul_le_mul_left _ card_image_le)
  have b : S₂.card ≤ V.card*n := calc
    _ ≤ (P.image X ×ˢ V).card := card_le_card_of_injOn read (fun z h ↦ mem_product.mpr
      ⟨mem_image_of_mem _ (M.labels z (hs (mem_filter.mp h).1)).2.1,(mem_filter.mp h).2⟩) (inj.mono (filter_subset ..))
    _ ≤ _ := (card_product ..).le.trans ((Nat.mul_le_mul_right _ card_image_le).trans_eq (Nat.mul_comm ..))
  have loss : (S₁ ∪ S₂).card*K ≤ 2*n^2 := calc
    _ ≤ (U.card*n+V.card*n)*K := Nat.mul_le_mul_right _ ((card_union_le ..).trans (Nat.add_le_add a b))
    _ = U.card*K*n+V.card*K*n := by ring
    _ ≤ n*n+n*n := Nat.add_le_add (Nat.mul_le_mul_right _ (popular_cost ..)) (Nat.mul_le_mul_right _ (popular_cost ..))
    _ = _ := by ring
  obtain ⟨N,packet,rate⟩ := static_seven T
  have rate' : (K^15*N)^k0 ≤ (K^15)^k0*packetConstant*n^(2*k0-1) := by
    rw [mul_pow,mul_assoc]; exact Nat.mul_le_mul_left _ rate
  have bound : G.card^H ≤ A^H*n^(2*H-14) := by
    apply bill_power k0_pos np rate'; intro r hr cap
    let L := r^28; have lp : 0<L := Nat.pow_pos hr
    obtain ⟨l,g,_,hl,hg,vis⟩ := blocking (v := Fin 6 × Bool) (P.image X) (P.image Y) lp hr _ (card_image_le.trans cap) (card_image_le.trans cap)
    obtain ⟨l',hl',el⟩ := pull_blocks P X kp lp l hl; obtain ⟨g',hg',er⟩ := pull_blocks P Y kp lp g hg
    let _ : DecidableEq (Addr r (Seven.depth k0) ⊕ ℂ) := Classical.decEq _
    have bill := MateGate.amplify M (Nat.mul_pos kp lp) packet l' g' (fun j ↦ by convert hl' j using 1; congr 1; ext; simp [P]) (fun j ↦ by convert hg' j using 1; congr 1; ext; simp [P]) G (gs.trans hs) (J := visits 12 B r (PacketBlock.Seven.depth k0)) ?_
    · dsimp only [n,L,P] at *; apply bill.trans_eq; ring
    intro c; let Z := ((P.image X ×ˢ P.image Y).filter fun p ↦ R c p.1 p.2).image (fun p ↦ (l p.1,g p.2))
    apply (card_le_card (t := Z.image (fun p ↦ (Sum.inl p.1,Sum.inl p.2))) ?_).trans
      (card_image_le.trans ((vis _ (rep c) (fin c)).trans ?_))
    · intro t ht; obtain ⟨z,hz,rfl⟩ := mem_image.mp ht; obtain ⟨hz,hc⟩ := mem_filter.mp hz
      rw [el _ (good z hz).1,er _ (good z hz).2]
      refine mem_image.mpr ⟨(l (X (M.left z)),g (Y (M.right z))),?_,rfl⟩
      apply mem_image_of_mem (f := fun p ↦ (l p.1,g p.2)) (a := read z)
      have hh := (M.labels z (hs (gs hz))).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hh.1,mem_image_of_mem _ hh.2⟩,hc ▸ ok _ (gs hz)⟩
    · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; unfold visits price; gcongr <;> exact cost _
  have c := (relative_of_count np (real_of_power (scale_ge k0) bound)).trans (cut n (by dsimp [n,P]; omega))
  have gr := (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp c
  have ls : ((S₁ ∪ S₂).card:ℝ)*K ≤ 2*(n:ℝ)^2 := by exact_mod_cast loss
  have eps := (div_lt_iff₀ he).mp hK
  have exc : ((S₁ ∪ S₂).card:ℝ) ≤ ε/2*(n:ℝ)^2 := by
    apply le_of_mul_le_mul_right (a := (K:ℝ)) _ (Nat.cast_pos.mpr kp)
    nlinarith only [ls,mul_le_mul_of_nonneg_right eps.le (sq_nonneg (n:ℝ))]
  have sum : (S.card:ℝ) ≤ G.card+((S₁ ∪ S₂).card:ℝ) := by exact_mod_cast card_le_card_sdiff_add_card
  change (S.card:ℝ) ≤ ε*(n:ℝ)^2; linarith only [gr,exc,sum]

/-- Constant function pivots do not give a finite-to-finite graph. At a
light ordinate use the **physical** pivot/right codegree; at a heavy one count
occupied auxiliary pairs. No distinctness of ordinates across pins. -/
theorem constant_bill {T : Table} (M : Layout T) (X Y f : ℂ → Plane) (K : ℕ) (S : Finset ℂ) (hs : S ⊆ T.sites)
    (inj : Set.InjOn (fun z ↦ (X (M.left z),Y (M.right z))) S) (ok : ∀ z ∈ S, Y (M.right z)=f (M.pivot z)) :
    S.card*K ≤ T.pins.card^2 + 2*K^2*T.pins.card := by
  let U := popular T.pins Y K; let A := S.filter (fun z ↦ Y (M.right z) ∈ U); let G := S \ A
  have sub : G ⊆ S := sdiff_subset
  have light {z : ℂ} (hz : z ∈ G) : Y (M.right z) ∉ U := fun h ↦ (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨sub hz,h⟩)
  have pop : A.card*K ≤ T.pins.card^2 := calc
    _ ≤ (T.pins.image X ×ˢ U).card*K := Nat.mul_le_mul_right K (card_le_card_of_injOn
      (fun z ↦ (X (M.left z),Y (M.right z))) (fun z h ↦ mem_product.mpr
        ⟨mem_image_of_mem _ (M.labels z (hs (mem_filter.mp h).1)).2.1,(mem_filter.mp h).2⟩) (inj.mono (filter_subset ..)))
    _ ≤ T.pins.card*(U.card*K) := by rw [card_product,mul_assoc]; gcongr; exact card_image_le
    _ ≤ _ := (Nat.mul_le_mul_left _ (popular_cost ..)).trans_eq (sq _).symm
  have cheap : G.card ≤ (2*K)*T.pins.card := by
    apply card_le_mul_card_image_of_maps_to (f := M.pivot) (fun z hz ↦ (M.labels z (hs (sub hz))).1)
    intro c _; let row := G.filter (fun z ↦ M.pivot z=c)
    rcases row.eq_empty_or_nonempty with eq|⟨z,hz⟩
    · change row.card ≤ _; simp [eq]
    have lab {s} (h : s ∈ row) : Y (M.right s)=f c := (ok s (sub (mem_filter.mp h).1)).trans (congrArg f (mem_filter.mp h).2)
    have zpin := (M.labels z (hs (sub (mem_filter.mp hz).1))).2.2
    have small : (T.pins.filter (fun p ↦ Y p=f c)).card ≤ K := not_lt.mp (fun bad ↦
      light (mem_filter.mp hz).1 (by rw [lab hz]; exact mem_filter.mpr ⟨lab hz ▸ mem_image_of_mem _ zpin,bad⟩))
    apply (card_le_mul_card_image_of_maps_to (s := row) (f := M.right)
      (fun s h ↦ mem_filter.mpr ⟨(M.labels s (hs (sub (mem_filter.mp h).1))).2.2,lab h⟩) 2 ?_).trans (Nat.mul_le_mul_left 2 small)
    intro p _; apply Seven.two_sites _ c p; intro s h
    obtain ⟨hr,hp⟩ := mem_filter.mp h; obtain ⟨hg,hc⟩ := mem_filter.mp hr
    have h' := hs (sub hg); rw [←hc,←hp]; exact ⟨(M.distinct s h').2.1,(M.units s h').1,(M.units s h').2.2⟩
  have split : S.card ≤ G.card+A.card := card_le_card_sdiff_add_card
  nlinarith only [Nat.mul_le_mul_right K split,Nat.mul_le_mul_right K cheap,pop]

end
end StaticPayoff
